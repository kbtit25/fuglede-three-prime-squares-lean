module

public import PaqBRC.DeleteSupply
public import PaqBRC.PureListReflection
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# F1: the two deletion supply chains

Paper sources: note-168 §2 (higher witnessed orders ⇒ divisibility
criterion (ii)) and note-172 §§1–2 (inactive digit, complementary-prefix
rectangle norm versus the shared singular value).

Original inputs: an ordinary spectral pair in
`ZMod m × ZMod k × ZMod (p ^ (B + 1))`, `p` an odd prime coprime to
`m * k`, deleting data digit `d ≤ B` and reflected source digit `B - d`.

Proof products, kept as two separate routes (neither is used to prove
the other):

* **Route (a), note-168 §2.**  `childDivisible_of_higherWitnesses`:
  at least `f = v_p(N)` higher *actual* witnessed orders for every
  dangerous comparison imply `ChildDivisible` by the signed-tree
  divisibility of note-168 §2 (marked level = `p` equal child
  subtotals, unmarked level = sum of child subtotals), and
  `delete_spectral_pair_of_higherWitnesses` feeds both shores into
  `DeleteSupply.delete_spectral_pair_of_criterion`.
  Honest strengthening: a witness here is an actual row comparison
  with the *same horizontal difference* as the dangerous comparison.
  Note-168 §1 only needs the same horizontal *conductor* `τ`, with
  relative cyclotomy over the coprime horizontal field transferring
  between Galois-conjugate horizontal differences; that conductor
  transfer is **not** formalised here.
* **Route (b), note-172 §§1–2.**  `delete_spectral_pair_of_threshold_inactive`:
  from `X.card = p ^ f * M`, `¬ p ∣ M`, `m * k < p * M` and the
  inactive-digit hypothesis `¬ PureMark Y (B - d + 1)`, deletion holds
  with no zero family assumed.  The common off-block `B` of
  `CommonBlock` is killed directly: if `B ≠ 0` it has a positive
  eigenvalue `λ`, the identity `p (B²)_off = (p - 2) B` together with
  block Cauchy–Schwarz over the `p - 1` other digit blocks forces
  `λ ≥ (p - 1) / p` (the shared singular value `√p` of note-168 §8 /
  note-172 §2, in eigenvalue form), so the dephased rectangle Gram
  `Q + pB` has quadratic form `≥ p` on the eigenvector; but the
  horizontal multiplicity bound (`PrefixRankNorm.alias_bound` +
  Parseval, as in `bin_norm_upper`) bounds the dephased rectangle
  norm squared by `(m * k) / M < p`, using inactivity to make the
  alias exponent exactly `f` via `PureListReflection.reflected_of_mul_gt`.
  Contradiction, hence `B = 0`, hence the zero families, hence
  deletion by `ReflectTrue.delete_spectral_pair_of_zero_families`.

Next station: the conductor-strength version of route (a), and
iterating route (b) to trim to `B + 1 = f`; neither is claimed here.
The threshold branch is **not** shown to imply the divisibility
criterion, and route (a) is not used in route (b).
-/

namespace PaqBRC.DeleteSupplyF1

open Finset PaqBRC.ReflectTrue PaqBRC.ZeroFamilySupply PaqBRC.CommonBlock
  PaqBRC.PrefixRankNorm PaqBRC.PureListReflection

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]

/-- The ambient group, third axis exponent `B + 1` (as in
`ZeroFamilySupply.G`). -/
abbrev G (m k p B : ℕ) := ZMod m × ZMod k × ZMod (p ^ (B + 1))

/-! ## Route (a): higher witnessed orders (note-168 §2)

A dangerous comparison at data digit `d` has source order
`s = B - d + 1`.  A higher witness at level `ℓ > s` is an actual row
comparison whose horizontal difference equals that of the dangerous
comparison and whose axis difference has exact order `p ^ ℓ`, written
in the axis form `p ^ (B + 1 - ℓ) * s0`, `p ∤ s0`, consumed by
`ZeroFamilySupply.childMoment_common_of_axis`. -/

/-- Actual higher witnessed order `ℓ` for the comparison `Δ`:
some two distinct rows of `X` differ by `Δ` horizontally and by an
axis element of exact order `p ^ ℓ`.  This is the exact-horizontal-
difference strengthening of note-168 §1's conductor witness; see the
module header. -/
def HigherWitness (X : Finset (G m k p B)) (Δ : G m k p B) (ℓ : ℕ) : Prop :=
  ∃ x₁' ∈ X, ∃ x₂' ∈ X, x₁' ≠ x₂'
    ∧ (x₁' - x₂').1 = Δ.1 ∧ (x₁' - x₂').2.1 = Δ.2.1
    ∧ ∃ s0 : ℕ, ¬ p ∣ s0
      ∧ (x₁' - x₂').2.2 = ((p ^ (B + 1 - ℓ) * s0 : ℕ) : ZMod (p ^ (B + 1)))

/-- Horizontal moment of `Δ` over the source prefix bin of depth `j`
and value `w`: the node subtotal of the signed tree of note-168 §2.
At depth `j = B - d + 1`, `w = v`, this is the common child moment. -/
noncomputable def nodeMoment (Δ : G m k p B) (Y : Finset (G m k p B))
    (j w : ℕ) : ℂ :=
  ∑ y ∈ lowBin Y j w, hChar (Δ.1, Δ.2.1) (y.1, y.2.1)

/-- `hChar` values are algebraic integers. -/
theorem isIntegral_hChar (ξ η : ZMod m × ZMod k) :
    IsIntegral ℤ (hChar ξ η) := by
  unfold hChar
  exact (isIntegral_stdAddChar _).mul (isIntegral_stdAddChar _)

/-- Powers of `zeta t` are algebraic integers (`t ≠ 0`). -/
theorem isIntegral_zeta_pow {t : ℕ} (ht : t ≠ 0) (s : ℕ) :
    IsIntegral ℤ (zeta t ^ s) := by
  haveI : NeZero t := ⟨ht⟩
  have h : zeta t = ZMod.stdAddChar ((1 : ℕ) : ZMod t) := by
    rw [stdChar_natCast]
    simp
  rw [h]
  exact (isIntegral_stdAddChar _).pow s

/-- A node moment at depth `j + 1` is the child moment for deletion
digit `B - j` (`j ≤ B` first used here to identify `B - (B - j) = j`). -/
theorem nodeMoment_succ_eq_childMoment {j : ℕ} (hj : j ≤ B) (hp : 0 < p)
    (Δ : G m k p B) (Y : Finset (G m k p B)) {w t : ℕ}
    (hw : w < p ^ j) (ht : t < p) :
    nodeMoment Δ Y (j + 1) (w + t * p ^ j)
      = childMoment (d := B - j) Δ Y w t := by
  unfold nodeMoment childMoment
  rw [child_eq_lowBin (d := B - j) hp (by rwa [Nat.sub_sub_self hj]) ht,
    Nat.sub_sub_self hj]

/-- Node splitting: a depth-`j` node subtotal is the sum of its `p`
depth-`j + 1` child subtotals (note-168 §2, unmarked step). -/
theorem nodeMoment_split {j : ℕ} (hj : j ≤ B) (hp : 0 < p)
    (Δ : G m k p B) (Y : Finset (G m k p B)) {w : ℕ} (hw : w < p ^ j) :
    nodeMoment Δ Y j w
      = ∑ t ∈ Finset.range p, nodeMoment Δ Y (j + 1) (w + t * p ^ j) := by
  classical
  unfold nodeMoment
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun y : G m k p B => dig j y) (t := Finset.range p)
    (fun y _ => Finset.mem_range.mpr ReflectDigit.digitAt_lt)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  have hfiber : (lowBin Y j w).filter (fun y => dig j y = t)
      = child (B - j) Y w t := by
    ext y
    simp only [child, lowBin, Finset.mem_filter, low, Nat.sub_sub_self hj]
    tauto
  rw [hfiber, child_eq_lowBin (d := B - j) hp
    (by rwa [Nat.sub_sub_self hj]) ht, Nat.sub_sub_self hj]

/-- Marked level (note-168 §§1–2): a higher witness at level `ℓ`
forces all `p` child subtotals at depth `ℓ` over a fixed parent
`w < p ^ (ℓ - 1)` to be equal.  This is the relative `Φ_{p^ℓ}`
conclusion, via `childMoment_common_of_axis` applied to the witness
comparison (same horizontal difference, so same child moments). -/
theorem nodeMoment_eq_of_higherWitness (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k))
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    {Δ : G m k p B} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓB : ℓ ≤ B + 1)
    (hwit : HigherWitness X Δ ℓ)
    {w : ℕ} (hw : w < p ^ (ℓ - 1)) {t : ℕ} (ht : t < p) :
    nodeMoment Δ Y ℓ (w + t * p ^ (ℓ - 1)) = nodeMoment Δ Y ℓ w := by
  obtain ⟨x₁', hx₁', x₂', hx₂', hne, hH1, hH2, s0, hs0, haxis⟩ := hwit
  have hsum : ∑ y ∈ Y, productChar (x₁' - x₂') y = 0 :=
    row_gram_zero (m := m) (n := k) (r := p) (B := B + 1) hs hx₂' hx₁'
      (Ne.symm hne)
  have hd' : B + 1 - ℓ ≤ B := by omega
  have hv : w < p ^ (B - (B + 1 - ℓ)) := by
    have : B - (B + 1 - ℓ) = ℓ - 1 := by omega
    rwa [this]
  have hcommon := childMoment_common_of_axis (d := B + 1 - ℓ) hp hcop hd'
    hsum hs0 haxis hv t ht
  -- The witness comparison has the same horizontal difference as `Δ`,
  -- hence the same child moments.
  have hmoment : ∀ t' : ℕ,
      childMoment (d := B + 1 - ℓ) (x₁' - x₂') Y w t'
        = childMoment (d := B + 1 - ℓ) Δ Y w t' := by
    intro t'
    unfold childMoment
    rw [hH1, hH2]
  rw [hmoment t, hmoment 0] at hcommon
  have hj : ℓ - 1 ≤ B := by omega
  have h1 : nodeMoment Δ Y ℓ (w + t * p ^ (ℓ - 1))
      = childMoment (d := B + 1 - ℓ) Δ Y w t := by
    have := nodeMoment_succ_eq_childMoment hj hp.pos Δ Y hw ht
    rwa [show ℓ - 1 + 1 = ℓ by omega, show B - (ℓ - 1) = B + 1 - ℓ by omega]
      at this
  have h0 : nodeMoment Δ Y ℓ w
      = childMoment (d := B + 1 - ℓ) Δ Y w 0 := by
    have := nodeMoment_succ_eq_childMoment hj hp.pos Δ Y hw hp.pos
    rwa [show ℓ - 1 + 1 = ℓ by omega, show B - (ℓ - 1) = B + 1 - ℓ by omega,
      Nat.zero_mul, Nat.add_zero] at this
  rw [h1, h0]
  exact hcommon

/-- **Signed-tree divisibility** (note-168 §2): if `T` is a set of
witnessed levels, every depth-`j` node subtotal is divisible in the
algebraic integers by `p ^ #{ℓ ∈ T | ℓ > j}`.  Backwards induction
from the leaves at depth `B + 1`: a marked level contributes a factor
`p` (all child subtotals equal), an unmarked level contributes the
sum of the child divisibilities. -/
theorem nodeMoment_dvd_of_witnesses (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k))
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    {Δ : G m k p B} {T : Finset ℕ}
    (hT : ∀ ℓ ∈ T, 1 ≤ ℓ ∧ ℓ ≤ B + 1 ∧ HigherWitness X Δ ℓ) :
    ∀ (n j : ℕ), j + n = B + 1 → ∀ w : ℕ, w < p ^ j →
      ∃ α : ℂ, IsIntegral ℤ α ∧
        nodeMoment Δ Y j w
          = (p ^ (T.filter (fun ℓ => j < ℓ)).card : ℂ) * α := by
  intro n
  induction n with
  | zero =>
    intro j hj w _
    have hjB : j = B + 1 := by omega
    subst hjB
    have hfilter : T.filter (fun ℓ => B + 1 < ℓ) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ
      exact absurd hℓ.2 (not_lt.mpr (hT ℓ hℓ.1).2.1)
    refine ⟨nodeMoment Δ Y (B + 1) w, ?_, by rw [hfilter]; simp⟩
    unfold nodeMoment
    exact IsIntegral.sum _ fun y _ => isIntegral_hChar _ _
  | succ n ih =>
    intro j hj w hw
    have hjB : j ≤ B := by omega
    have hchild : ∀ t ∈ Finset.range p,
        ∃ α : ℂ, IsIntegral ℤ α ∧
          nodeMoment Δ Y (j + 1) (w + t * p ^ j)
            = (p ^ (T.filter (fun ℓ => j + 1 < ℓ)).card : ℂ) * α := by
      intro t ht
      rw [Finset.mem_range] at ht
      apply ih (j + 1) (by omega)
      calc w + t * p ^ j < p ^ j + t * p ^ j :=
            Nat.add_lt_add_right hw _
        _ = (t + 1) * p ^ j := by ring
        _ ≤ p * p ^ j := Nat.mul_le_mul_right _ ht
        _ = p ^ (j + 1) := by rw [pow_succ]; ring
    by_cases hmark : j + 1 ∈ T
    · -- Marked level: all child subtotals equal, sum is `p` times one.
      obtain ⟨hℓ1, hℓB, hwit⟩ := hT (j + 1) hmark
      obtain ⟨α, hα, hαeq⟩ := hchild 0 (Finset.mem_range.mpr hp.pos)
      have hfilter : (T.filter (fun ℓ => j < ℓ)).card
          = (T.filter (fun ℓ => j + 1 < ℓ)).card + 1 := by
        have hset : T.filter (fun ℓ => j < ℓ)
            = insert (j + 1) (T.filter (fun ℓ => j + 1 < ℓ)) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hℓT, hℓj⟩
            by_cases hℓ : ℓ = j + 1
            · exact Or.inl hℓ
            · exact Or.inr ⟨hℓT, by omega⟩
          · rintro (rfl | ⟨hℓT, hℓj⟩)
            · exact ⟨hmark, by omega⟩
            · exact ⟨hℓT, by omega⟩
        rw [hset, Finset.card_insert_of_notMem]
        simp
      refine ⟨α, hα, ?_⟩
      rw [nodeMoment_split hjB hp.pos Δ Y hw]
      have hequal : ∀ t ∈ Finset.range p,
          nodeMoment Δ Y (j + 1) (w + t * p ^ j)
            = nodeMoment Δ Y (j + 1) w := by
        intro t ht
        rw [Finset.mem_range] at ht
        have := nodeMoment_eq_of_higherWitness hp hcop hs hℓ1 hℓB hwit
          (w := w) (by rwa [show j + 1 - 1 = j by omega]) ht
        rwa [show j + 1 - 1 = j by omega] at this
      rw [Finset.sum_congr rfl hequal, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have hw0 : nodeMoment Δ Y (j + 1) w
          = (p ^ (T.filter (fun ℓ => j + 1 < ℓ)).card : ℂ) * α := by
        simpa using hαeq
      rw [hw0, hfilter, pow_succ]
      push_cast
      ring
    · -- Unmarked level: sum of the child divisibilities.
      have hfilter : T.filter (fun ℓ => j < ℓ)
          = T.filter (fun ℓ => j + 1 < ℓ) := by
        ext ℓ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hℓT, hℓj⟩
          refine ⟨hℓT, ?_⟩
          by_contra hle
          push_neg at hle
          have : ℓ = j + 1 := by omega
          exact hmark (this ▸ hℓT)
        · rintro ⟨hℓT, hℓj⟩
          exact ⟨hℓT, by omega⟩
      choose α hα hαeq using hchild
      refine ⟨∑ t : Finset.range p, α t.1 t.2,
        IsIntegral.sum _ fun t _ => hα t.1 t.2, ?_⟩
      rw [nodeMoment_split hjB hp.pos Δ Y hw, hfilter, Finset.mul_sum,
        ← Finset.sum_attach (Finset.range p)
          (fun t => nodeMoment Δ Y (j + 1) (w + t * p ^ j))]
      apply Finset.sum_congr rfl
      intro t _
      rw [hαeq t.1 t.2]

/-- Higher-witness supply on one shore (note-168 §3 criterion (i),
exact-horizontal-difference form): every dangerous comparison at
digit `d` has at least `f = v_p(|X|)` distinct witnessed levels
strictly above the dangerous order `B - d + 1`. -/
def HigherWitnessSupply (d : ℕ) (X : Finset (G m k p B)) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, low d x₁ = low d x₂ → dig d x₁ ≠ dig d x₂ →
    ∃ T : Finset ℕ, padicValNat p X.card ≤ T.card
      ∧ ∀ ℓ ∈ T, B - d + 1 < ℓ ∧ ℓ ≤ B + 1
        ∧ HigherWitness X (x₁ - x₂) ℓ

/-- **Criterion (i) ⇒ criterion (ii)** (note-168 §2): the higher
witness supply implies `ChildDivisible`.  The dangerous child
subtotal is a root-of-unity phase times the depth-`B - d + 1` node
moment, which the signed-tree divisibility divides by `p ^ |T|`,
hence by `p ^ f`. -/
theorem childDivisible_of_higherWitnesses (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hsupply : HigherWitnessSupply d X) :
    ChildDivisible d X Y := by
  intro x₁ hx₁ x₂ hx₂ hlow hdig v hv
  obtain ⟨T, hTcard, hT⟩ := hsupply x₁ hx₁ x₂ hx₂ hlow hdig
  obtain ⟨s0, -, haxis, -⟩ := exists_axis_form_of_same_low hp hd hlow hdig
  -- Node moment at depth `s = B - d + 1`, value `v`: divisible by
  -- `p ^ |T|` since every level of `T` is `> s`.
  have hnode := nodeMoment_dvd_of_witnesses hp hcop hs
    (Δ := x₁ - x₂) (T := T)
    (fun ℓ hℓ => ⟨by have := (hT ℓ hℓ).1; omega, (hT ℓ hℓ).2.1,
      (hT ℓ hℓ).2.2⟩)
    d (B - d + 1) (by omega) v
    (lt_of_lt_of_le hv (Nat.pow_le_pow_right hp.pos (by omega)))
  obtain ⟨α, hα, hαeq⟩ := hnode
  have hfilter : T.filter (fun ℓ => B - d + 1 < ℓ) = T := by
    apply Finset.filter_true_of_mem
    intro ℓ hℓ
    exact (hT ℓ hℓ).1
  rw [hfilter] at hαeq
  -- The child subtotal is a phase times this node moment.
  have hchild : (∑ y ∈ child d Y v 0,
        productChar x₁ y * star (productChar x₂ y))
      = zeta (p ^ (B - d + 1)) ^ (s0 * v) * nodeMoment (x₁ - x₂) Y
          (B - d + 1) v := by
    have hsum : (∑ y ∈ child d Y v 0,
          productChar x₁ y * star (productChar x₂ y))
        = ∑ y ∈ child d Y v 0, productChar (x₁ - x₂) y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← star_char_mul_char (m := m) (n := k) (r := p) (B := B + 1)
        x₂ x₁ y]
      ring
    rw [hsum, child_subtotal_eq hd haxis hv hp.pos]
    have hmoment : childMoment (d := d) (x₁ - x₂) Y v 0
        = nodeMoment (x₁ - x₂) Y (B - d + 1) v := by
      have := nodeMoment_succ_eq_childMoment (j := B - d) (by omega)
        hp.pos (x₁ - x₂) Y hv hp.pos
      simpa only [Nat.sub_sub_self hd, Nat.zero_mul, Nat.add_zero] using this.symm
    rw [hmoment]
    simp
  refine ⟨(p ^ (T.card - padicValNat p X.card) : ℂ)
      * (zeta (p ^ (B - d + 1)) ^ (s0 * v) * α), ?_, ?_⟩
  · apply IsIntegral.mul _ ((isIntegral_zeta_pow (pow_ne_zero _ hp.ne_zero) _).mul hα)
    exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := ℂ)
      (x := ((p ^ (T.card - padicValNat p X.card) : ℕ) : ℤ))
  · rw [hchild, hαeq]
    have hpow : (p ^ (padicValNat p X.card) : ℂ)
        * (p ^ (T.card - padicValNat p X.card) : ℂ)
        = (p ^ T.card : ℂ) := by
      rw [← pow_add, Nat.add_sub_cancel' hTcard]
    calc zeta (p ^ (B - d + 1)) ^ (s0 * v)
          * ((p ^ T.card : ℂ) * α)
        = ((p ^ (padicValNat p X.card) : ℂ)
            * (p ^ (T.card - padicValNat p X.card) : ℂ))
          * (zeta (p ^ (B - d + 1)) ^ (s0 * v) * α) := by
          rw [hpow]; ring
      _ = (p ^ (padicValNat p X.card) : ℂ)
          * ((p ^ (T.card - padicValNat p X.card) : ℂ)
            * (zeta (p ^ (B - d + 1)) ^ (s0 * v) * α)) := by ring

/-- **Route (a) deletion theorem** (note-168 §§2–3, criterion (i) on
both shores): from the original spectral pair plus at least `f`
higher actual witnessed orders for every dangerous comparison on
each shore, reflected deletion is injective on both shores,
preserves cardinalities, and the deleted pair is an ordinary
spectral pair.  No zero family is assumed; the divisibility
criterion is supplied by `childDivisible_of_higherWitnesses` and
consumed by `DeleteSupply.delete_spectral_pair_of_criterion`. -/
theorem delete_spectral_pair_of_higherWitnesses (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hsupplyX : HigherWitnessSupply d X)
    (hsupplyY : HigherWitnessSupply (B - d) Y) :
    IsSpectralPair (X.image (ReflectDigit.deleteAxis d))
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (X.image (ReflectDigit.deleteAxis d)).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card
      ∧ Set.InjOn (ReflectDigit.deleteAxis d) (↑X : Set (G m k p B))
      ∧ Set.InjOn (ReflectDigit.deleteAxis (B - d)) (↑Y : Set (G m k p B)) :=
  DeleteSupply.delete_spectral_pair_of_criterion hp hp2 hcop hd hs
    (childDivisible_of_higherWitnesses hp hcop hd hs hsupplyX)
    (childDivisible_of_higherWitnesses hp hcop (by omega) hs.symm hsupplyY)

/-! ## Route (b): threshold inactive deletion (note-172 §§1–2)

The rectangle is `lowBin X d L × lowBin Y (B - d) v`: complementary
prefixes whose depths sum to `B`, one less than the ambient exponent
`B + 1`, so the next digits `i = dig d x`, `t = dig (B - d) y`
interact through the phase `ζ_p ^ (i * t)`.  Removing it
(`dephasedChar`) leaves a literal horizontal Fourier matrix up to
row/column gauges. -/

/-- Dephased rectangle character: remove `ζ_p ^ (i * t)` from
`productChar` (note-172 §2, `K_local`). -/
noncomputable def dephasedChar (d : ℕ) (x y : G m k p B) : ℂ :=
  (zeta p ^ (dig d x * dig (B - d) y))⁻¹ * productChar x y

/-- Row gauge of the dephased rectangle character. -/
noncomputable def rowPhase (d L v : ℕ) (x : G m k p B) : ℂ :=
  zeta (p ^ (B + 1)) ^ (L * v + v * p ^ d * (x.2.2.val / p ^ d))

/-- Column gauge of the dephased rectangle character. -/
noncomputable def colPhase (d L : ℕ) (y : G m k p B) : ℂ :=
  zeta (p ^ (B + 1)) ^ (L * p ^ (B - d) * (y.2.2.val / p ^ (B - d)))

theorem norm_rowPhase (d L v : ℕ) (x : G m k p B) :
    ‖rowPhase d L v x‖ = 1 := by
  simp [rowPhase, norm_zeta]

theorem norm_colPhase (d L : ℕ) (y : G m k p B) :
    ‖colPhase d L y‖ = 1 := by
  simp [colPhase, norm_zeta]

/-- **Dephasing the complementary-prefix rectangle** (note-172 §2):
on `lowBin X d L × lowBin Y (B - d) v` (`d ≤ B` first used for
`p ^ d * p ^ (B - d) = p ^ B`), the dephased character is a row gauge
times a column gauge times the horizontal character. -/
theorem dephasedChar_eq (hp : p.Prime) (hd : d ≤ B) {L v : ℕ}
    {X Y : Finset (G m k p B)} {x y : G m k p B}
    (hx : x ∈ lowBin X d L) (hy : y ∈ lowBin Y (B - d) v) :
    dephasedChar d x y
      = rowPhase d L v x * colPhase d L y
        * hChar (x.1, x.2.1) (y.1, y.2.1) := by
  have hxval : x.2.2.val = L + p ^ d * (x.2.2.val / p ^ d) := by
    have h := Nat.mod_add_div x.2.2.val (p ^ d)
    rw [(mem_lowBin.mp hx).2] at h
    exact h.symm
  have hyval : y.2.2.val = v + p ^ (B - d) * (y.2.2.val / p ^ (B - d)) := by
    have h := Nat.mod_add_div y.2.2.val (p ^ (B - d))
    rw [(mem_lowBin.mp hy).2] at h
    exact h.symm
  have haxis : ZMod.stdAddChar (x.2.2 * y.2.2)
      = rowPhase d L v x * colPhase d L y
        * zeta p ^ (dig d x * dig (B - d) y) := by
    have e : x.2.2 * y.2.2
        = ((x.2.2.val * y.2.2.val : ℕ) : ZMod (p ^ (B + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x.2.2,
        ← ZMod.natCast_zmod_val y.2.2]
      push_cast
      ring
    rw [e, stdChar_natCast]
    have hpow : p ^ d * p ^ (B - d) = p ^ B := by
      rw [← pow_add, Nat.add_sub_cancel' hd]
    have hexp : x.2.2.val * y.2.2.val
        = (L * v + v * p ^ d * (x.2.2.val / p ^ d))
          + (L * p ^ (B - d) * (y.2.2.val / p ^ (B - d)))
          + p ^ B * ((x.2.2.val / p ^ d) * (y.2.2.val / p ^ (B - d))) := by
      conv_lhs => rw [hxval, hyval]
      rw [← hpow]
      ring
    rw [hexp, pow_add, pow_add]
    have hlast : zeta (p ^ (B + 1))
          ^ (p ^ B * ((x.2.2.val / p ^ d) * (y.2.2.val / p ^ (B - d))))
        = zeta p ^ (dig d x * dig (B - d) y) := by
      have h1 : zeta (p ^ (B + 1))
            ^ (p ^ B * ((x.2.2.val / p ^ d) * (y.2.2.val / p ^ (B - d))))
          = zeta p ^ ((x.2.2.val / p ^ d) * (y.2.2.val / p ^ (B - d))) := by
        have h := zeta_pow_mul_div (s := p) (t := p ^ B)
          (k := (x.2.2.val / p ^ d) * (y.2.2.val / p ^ (B - d)))
          hp.ne_zero (pow_ne_zero B hp.ne_zero)
        rw [show p * p ^ B = p ^ (B + 1) by rw [pow_succ']] at h
        rw [← h]
        congr 1
        ring
      rw [h1]
      apply zeta_pow_modEq hp.ne_zero
      show (x.2.2.val / p ^ d) * (y.2.2.val / p ^ (B - d))
          ≡ dig d x * dig (B - d) y [MOD p]
      unfold dig ReflectDigit.digitAt
      exact Nat.ModEq.mul (Nat.mod_modEq _ p).symm (Nat.mod_modEq _ p).symm
    rw [hlast]
    rfl
  unfold dephasedChar
  have hchar : productChar x y
      = hChar (x.1, x.2.1) (y.1, y.2.1)
        * ZMod.stdAddChar (x.2.2 * y.2.2) := by
    simp only [productChar, hChar]
  rw [hchar, haxis]
  have hz : zeta p ^ (dig d x * dig (B - d) y) ≠ 0 :=
    pow_ne_zero _ (zeta_ne_zero p)
  field_simp

/-- **Horizontal norm bound for the dephased rectangle**
(note-172 §§1–2): for any `u` on the source parent bin,
`‖K_local u‖² ≤ (m * k) * p ^ (b_X(d+1) + b_Y(B-d+1)) * ‖u‖²`,
where the exponents are the horizontal alias bounds on the two
shores.  Proof as in `PrefixRankNorm.bin_norm_upper`: dephase,
group rows by horizontal label (alias bound
`p ^ b_Y(B-d+1)`), Parseval on `H`, Cauchy–Schwarz on column
fibres (alias bound `p ^ b_X(d+1)`). -/
theorem rectangle_norm_upper (hp : p.Prime)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hd : d ≤ B) (L v : ℕ) (u : G m k p B → ℂ) :
    ∑ x ∈ lowBin X d L,
        ‖∑ y ∈ lowBin Y (B - d) v, dephasedChar d x y * u y‖ ^ 2
      ≤ ((m * k) * p ^ (pureCount X (d + 1)
            + pureCount Y (B - d + 1)) : ℕ)
          * ∑ y ∈ lowBin Y (B - d) v, ‖u y‖ ^ 2 := by
  classical
  set XL := lowBin X d L with hXL
  set Yv := lowBin Y (B - d) v with hYv
  set U : ZMod m × ZMod k → ℂ := fun η =>
    ∑ y ∈ Yv.filter (fun y => (y.1, y.2.1) = η), colPhase d L y * u y with hU
  set F : ZMod m × ZMod k → ℂ := fun ξ =>
    ∑ η : ZMod m × ZMod k, hChar ξ η * U η with hF
  -- Step 1: dephasing identifies each row sum with `F` of its `H` label.
  have step1 : ∀ x ∈ XL,
      ‖∑ y ∈ Yv, dephasedChar d x y * u y‖ ^ 2 = ‖F (x.1, x.2.1)‖ ^ 2 := by
    intro x hx
    have hsum : ∑ y ∈ Yv, dephasedChar d x y * u y
        = rowPhase d L v x * F (x.1, x.2.1) := by
      have hF_expand : F (x.1, x.2.1)
          = ∑ y ∈ Yv, hChar (x.1, x.2.1) (y.1, y.2.1)
              * (colPhase d L y * u y) := by
        rw [hF]
        simp only []
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun y : G m k p B => (y.1, y.2.1))
          (t := (Finset.univ : Finset (ZMod m × ZMod k)))
          (fun y _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro η _
        rw [hU]
        simp only []
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        have hyη : (y.1, y.2.1) = η := (Finset.mem_filter.mp hy).2
        rw [hyη]
      rw [hF_expand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [dephasedChar_eq hp hd hx hy]
      ring
    rw [hsum, norm_mul, norm_rowPhase, one_mul]
  -- Step 2: row alias bound.
  have step2 : ∑ x ∈ XL, ‖F (x.1, x.2.1)‖ ^ 2
      ≤ (p : ℝ) ^ pureCount Y (B - d + 1)
        * ∑ ξ : ZMod m × ZMod k, ‖F ξ‖ ^ 2 := by
    have hfiber : ∑ x ∈ XL, ‖F (x.1, x.2.1)‖ ^ 2
        = ∑ ξ : ZMod m × ZMod k,
            ((XL.filter (fun x => (x.1, x.2.1) = ξ)).card : ℝ)
              * ‖F ξ‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : G m k p B => (x.1, x.2.1))
        (t := (Finset.univ : Finset (ZMod m × ZMod k)))
        (fun x _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [Finset.sum_congr rfl (g := fun _ => ‖F ξ‖ ^ 2) (by
        intro x hx
        have hxξ : (x.1, x.2.1) = ξ := (Finset.mem_filter.mp hx).2
        rw [hxξ])]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hfiber, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ξ _
    have halias : ((XL.filter (fun x => (x.1, x.2.1) = ξ)).card : ℝ)
        ≤ (p : ℝ) ^ pureCount Y (B - d + 1) := by
      have h := alias_bound (m := m) (n := k) (r := p) (B := B + 1)
        hp hs (d := d) (by omega) L ξ
      rw [show B + 1 - d = B - d + 1 by omega] at h
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right halias (sq_nonneg _)
  -- Step 3: column fibre Cauchy–Schwarz with alias bound.
  have step3 : ∑ η : ZMod m × ZMod k, ‖U η‖ ^ 2
      ≤ (p : ℝ) ^ pureCount X (d + 1)
        * ∑ y ∈ Yv, ‖u y‖ ^ 2 := by
    have hfiber : ∑ y ∈ Yv, ‖u y‖ ^ 2
        = ∑ η : ZMod m × ZMod k,
            ∑ y ∈ Yv.filter (fun y => (y.1, y.2.1) = η), ‖u y‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to
        (g := fun y : G m k p B => (y.1, y.2.1))
        (t := (Finset.univ : Finset (ZMod m × ZMod k)))
        (fun y _ => Finset.mem_univ _) (fun y => ‖u y‖ ^ 2)).symm
    rw [hfiber, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro η _
    set s := Yv.filter (fun y => (y.1, y.2.1) = η) with hs_def
    have hUη : U η = ∑ y ∈ s, colPhase d L y * u y := rfl
    have hCS : ‖U η‖ ^ 2 ≤ (s.card : ℝ) * ∑ y ∈ s, ‖u y‖ ^ 2 := by
      have hnorm : ‖U η‖ ≤ ∑ y ∈ s, ‖u y‖ := by
        rw [hUη]
        refine le_trans (norm_sum_le s _) ?_
        apply Finset.sum_le_sum
        intro y _
        rw [norm_mul, norm_colPhase, one_mul]
      have hsq : ‖U η‖ ^ 2 ≤ (∑ y ∈ s, ‖u y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      refine le_trans hsq ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
        (fun y => ‖u y‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one] at hcs
      exact hcs
    refine le_trans hCS ?_
    have halias : (s.card : ℝ) ≤ (p : ℝ) ^ pureCount X (d + 1) := by
      have h := alias_bound (m := m) (n := k) (r := p) (B := B + 1)
        hp hs.symm (d := B - d) (by omega) v η
      rw [show B + 1 - (B - d) = d + 1 by omega] at h
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right halias
      (Finset.sum_nonneg fun y _ => sq_nonneg _)
  -- Combine.
  calc ∑ x ∈ XL, ‖∑ y ∈ Yv, dephasedChar d x y * u y‖ ^ 2
      = ∑ x ∈ XL, ‖F (x.1, x.2.1)‖ ^ 2 :=
        Finset.sum_congr rfl step1
    _ ≤ (p : ℝ) ^ pureCount Y (B - d + 1)
          * ∑ ξ : ZMod m × ZMod k, ‖F ξ‖ ^ 2 := step2
    _ = (p : ℝ) ^ pureCount Y (B - d + 1)
          * ((m * k : ℝ) * ∑ η : ZMod m × ZMod k, ‖U η‖ ^ 2) := by
        rw [hF]
        simp only []
        rw [hChar_parseval (m := m) (n := k) U]
    _ ≤ (p : ℝ) ^ pureCount Y (B - d + 1)
          * ((m * k : ℝ)
            * ((p : ℝ) ^ pureCount X (d + 1)
              * ∑ y ∈ Yv, ‖u y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left step3 (by positivity))
          (by positivity)
    _ = ((m * k) * p ^ (pureCount X (d + 1)
            + pureCount Y (B - d + 1)) : ℕ)
          * ∑ y ∈ Yv, ‖u y‖ ^ 2 := by
        push_cast
        rw [pow_add]
        ring


/-- `star (ζ_p ^ s) = (ζ_p ^ s)⁻¹`. -/
theorem star_zeta_pow (s : ℕ) : star (zeta p ^ s) = (zeta p ^ s)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (star_mul_self_of_norm_eq_one (by simp [norm_zeta]))

/-- **Gram of the dephased rectangle**: summing the dephased
character Gram over the source parent bin groups by child digit
`t` and gives `N` times the sum of the dephased child Grams
(note-172 §2: `K_local K_local^* = ∑_t K_t`). -/
theorem sum_dephasedChar_mul_star (hp : p.Prime) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} {x a : G m k p B} (hx : x ∈ X)
    {v : ℕ} (hv : v < p ^ (B - d)) :
    ∑ y ∈ lowBin Y (B - d) v,
        dephasedChar d x y * star (dephasedChar d a y)
      = (X.card : ℂ) * ∑ t ∈ Finset.range p,
          dephasedGram (d := d) X Y v t x a := by
  classical
  have hN : (X.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun y : G m k p B => dig (B - d) y) (t := Finset.range p)
    (fun y _ => Finset.mem_range.mpr ReflectDigit.digitAt_lt)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  have hfiber : (lowBin Y (B - d) v).filter (fun y => dig (B - d) y = t)
      = child d Y v t := by
    ext y
    simp only [lowBin, Finset.mem_filter, child, low]
    constructor
    · rintro ⟨⟨hyY, hv'⟩, ht'⟩
      exact Finset.mem_filter.mpr ⟨hyY, hv', ht'⟩
    · intro hy
      obtain ⟨hyY, hv', ht'⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨hyY, hv'⟩, ht'⟩
  rw [hfiber]
  have hterm : ∀ y ∈ child d Y v t,
      dephasedChar d x y * star (dephasedChar d a y)
        = (zeta p ^ (t * dig d x))⁻¹ * zeta p ^ (t * dig d a)
          * (productChar x y * star (productChar a y)) := by
    intro y hy
    have hdigy : dig (B - d) y = t := (Finset.mem_filter.mp hy).2.2
    unfold dephasedChar
    rw [hdigy, star_mul, star_inv₀, star_zeta_pow, inv_inv]
    rw [show dig d x * t = t * dig d x from Nat.mul_comm _ _,
      show dig d a * t = t * dig d a from Nat.mul_comm _ _]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgram : ∑ y ∈ child d Y v t,
        productChar x y * star (productChar a y)
      = (X.card : ℂ) * gramBin X (child d Y v t) x a := by
    unfold gramBin
    field_simp
  rw [hgram]
  unfold dephasedGram
  ring

/-- Entry form of `∑_t K_t = Q + pB` (`CommonBlock.kmat_eq_add` and
`sum_amat_eq_qmat`): the dephased rectangle Gram is the parent
projection plus `p` times the common off-block. -/
theorem sum_dephasedGram_eq (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    {L v : ℕ} (hv : v < p ^ (B - d)) (a b : lowBin X d L) :
    ∑ t ∈ Finset.range p, dephasedGram (d := d) X Y v t a.1 b.1
      = Qmat d X Y L v a b + (p : ℂ) * Bmat d X Y L v a b := by
  have hsum : ∑ t ∈ Finset.range p, Kmat d X Y L v t
      = Qmat d X Y L v + (p : ℂ) • Bmat d X Y L v := by
    calc ∑ t ∈ Finset.range p, Kmat d X Y L v t
        = ∑ t ∈ Finset.range p,
            (Amat d X Y L v t + Bmat d X Y L v) :=
          Finset.sum_congr rfl fun t ht =>
            kmat_eq_add hp hcop hd hs hv (Finset.mem_range.mp ht)
      _ = (∑ t ∈ Finset.range p, Amat d X Y L v t)
            + ∑ _t ∈ Finset.range p, Bmat d X Y L v :=
          Finset.sum_add_distrib
      _ = Qmat d X Y L v + (p : ℂ) • Bmat d X Y L v := by
          rw [sum_amat_eq_qmat hp hcop hd hs, Finset.sum_const,
            Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hentry := congrArg
    (fun M : Matrix (lowBin X d L) (lowBin X d L) ℂ => M a b) hsum
  simpa only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Kmat, Matrix.of_apply] using hentry

/-- `gramBin` is Hermitian in its row arguments. -/
theorem gramBin_star {X : Finset (G m k p B)}
    (S : Finset (G m k p B)) (a b : G m k p B) :
    star (gramBin X S a b) = gramBin X S b a := by
  unfold gramBin
  rw [star_mul, star_sum,
    show star ((X.card : ℂ)⁻¹) = (X.card : ℂ)⁻¹ by simp]
  rw [Finset.sum_congr rfl
    (g := fun y => productChar b y * star (productChar a y))
    (fun y _ => by rw [star_mul, star_star])]
  ring

/-- The common off-block `B` is Hermitian. -/
theorem bmat_isHermitian {X Y : Finset (G m k p B)} {L v : ℕ} :
    (Bmat d X Y L v).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply]
  by_cases h : dig d a.1 = dig d b.1
  · simp only [Bmat, Matrix.of_apply, if_pos h, if_pos h.symm, star_zero]
  · simp only [Bmat, Matrix.of_apply, if_neg h,
      if_neg (fun hh : dig d b.1 = dig d a.1 => h hh.symm), dephasedGram_zero_t]
    exact gramBin_star _ _ _

/-- The common off-block `B` has trace zero (zero diagonal blocks). -/
theorem bmat_trace_eq_zero {X Y : Finset (G m k p B)} {L v : ℕ} :
    (Bmat d X Y L v).trace = 0 := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_eq_zero
  intro a _
  simp only [Bmat, Matrix.of_apply]
  rfl


/-- Quadratic form `ξ^* M ξ` on a finite index type. -/
noncomputable def quadForm {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ξ : ι → ℂ) : ℂ :=
  dotProduct (star ξ) (Matrix.mulVec M ξ)

/-- Quadratic form at an eigenvector (unit `ξ`, real eigenvalue). -/
theorem quadForm_eigen {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} {ξ : ι → ℂ} {lam : ℝ}
    (hξnorm : ∑ a, ‖ξ a‖ ^ 2 = 1) (hξ : Matrix.mulVec M ξ = lam • ξ) :
    quadForm M ξ = (lam : ℂ) := by
  unfold quadForm dotProduct
  rw [hξ]
  have hterm : ∀ a : ι, star ξ a * (lam • ξ) a
      = (lam : ℂ) * ((‖ξ a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    simp only [Pi.star_apply, Pi.smul_apply, Complex.real_smul]
    rw [norm_sq_cast (ξ a)]
    ring
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum,
    ← Complex.ofReal_sum, hξnorm]
  simp

/-- For Hermitian `M`, `ξ^* (M²) ξ = ‖Mξ‖²`. -/
theorem quadForm_mul_self {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ξ : ι → ℂ) :
    quadForm (M * M) ξ
      = ((∑ a, ‖(Matrix.mulVec M ξ) a‖ ^ 2 : ℝ) : ℂ) := by
  unfold quadForm
  have hvec : Matrix.vecMul (star ξ) M = star (Matrix.mulVec M ξ) := by
    rw [Matrix.star_mulVec, hM.eq]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
  unfold dotProduct
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Pi.star_apply, norm_sq_cast]

/-- Cauchy–Schwarz for a finite sum of complex numbers, squared form. -/
theorem norm_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    ‖∑ i ∈ s, w i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ s, w i‖ ≤ ∑ i ∈ s, ‖w i‖ := norm_sum_le s w
  have hsq : ‖∑ i ∈ s, w i‖ ^ 2 ≤ (∑ i ∈ s, ‖w i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine le_trans hsq ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun i => ‖w i‖)
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    using hcs

/-- Digit-block projection of a row vector: keep the components in
digit block `j`, zero the others. -/
noncomputable def digitProj {X : Finset (G m k p B)} {L : ℕ} (d j : ℕ)
    (ξ : lowBin X d L → ℂ) : lowBin X d L → ℂ :=
  fun a => if dig d a.1 = j then ξ a else 0


/-- **Shared singular value, eigenvalue form** (note-168 §8,
note-172 §2): a positive eigenvalue `lam` of the common off-block
`B` satisfies `lam ≥ (p - 1) / p`.  Proof: block Cauchy–Schwarz
over the `p - 1` digit blocks other than the row's own gives
`lam² ≤ (p - 1) s`, where `s = ∑_j ‖B ξ_j‖²` for the digit-block
components `ξ_j` of the eigenvector; the identity
`p (B²)_off = (p - 2) B` (`CommonBlock.bmat_identity`) in quadratic
form gives `p (lam² - s) = (p - 2) lam`.  Combining yields
`(p - 2) lam (p lam - (p - 1)) ≥ 0`. -/
theorem bmat_pos_eigenvalue_ge (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    {L v : ℕ} (hv : v < p ^ (B - d))
    {ξ : lowBin X d L → ℂ} {lam : ℝ}
    (hξnorm : ∑ a, ‖ξ a‖ ^ 2 = 1)
    (hξ : Matrix.mulVec (Bmat d X Y L v) ξ = lam • ξ)
    (hlam : 0 < lam) :
    ((p : ℝ) - 1) / p ≤ lam := by
  classical
  set Bm := Bmat d X Y L v with hBm
  set s : ℝ := ∑ j ∈ Finset.range p,
    ∑ a, ‖(Matrix.mulVec Bm (digitProj d j ξ)) a‖ ^ 2 with hs_def
  have hBdiag : ∀ a b : lowBin X d L, dig d a.1 = dig d b.1 → Bm a b = 0 := by
    intro a b h
    simp only [hBm, Bmat, Matrix.of_apply, if_pos h]
  have hproj_zero : ∀ a : lowBin X d L,
      (Matrix.mulVec Bm (digitProj d (dig d a.1) ξ)) a = 0 := by
    intro a
    unfold Matrix.mulVec dotProduct digitProj
    apply Finset.sum_eq_zero
    intro b _
    show Bm a b * (if dig d b.1 = dig d a.1 then ξ b else 0) = 0
    by_cases hb : dig d b.1 = dig d a.1
    · rw [hBdiag a b hb.symm, zero_mul]
    · rw [if_neg hb, mul_zero]
  have hdecomp : ∀ a : lowBin X d L,
      (Matrix.mulVec Bm ξ) a
        = ∑ j ∈ (Finset.range p).erase (dig d a.1),
            (Matrix.mulVec Bm (digitProj d j ξ)) a := by
    intro a
    have htotal : ∑ j ∈ Finset.range p,
          (Matrix.mulVec Bm (digitProj d j ξ)) a
        = (Matrix.mulVec Bm ξ) a := by
      unfold Matrix.mulVec dotProduct digitProj
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite_eq (Finset.range p) (dig d b.1)
        (fun _ => ξ b)]
      rw [if_pos (show dig d b.1 ∈ Finset.range p from Finset.mem_range.mpr ReflectDigit.digitAt_lt)]
    rw [← htotal,
      ← Finset.sum_erase_add (Finset.range p)
        (fun j => (Matrix.mulVec Bm (digitProj d j ξ)) a)
        (show dig d a.1 ∈ Finset.range p from Finset.mem_range.mpr ReflectDigit.digitAt_lt),
      hproj_zero a, add_zero]
  have hnormBξ : ∑ a, ‖(Matrix.mulVec Bm ξ) a‖ ^ 2 = lam ^ 2 := by
    rw [hξ]
    have hterm : ∀ a : lowBin X d L, ‖(lam • ξ) a‖ ^ 2
        = lam ^ 2 * ‖ξ a‖ ^ 2 := by
      intro a
      simp [Pi.smul_apply, norm_smul, mul_pow, sq_abs]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum,
      hξnorm, mul_one]
  -- Block Cauchy–Schwarz: `lam² ≤ (p - 1) s`.
  have hCauchy : lam ^ 2 ≤ ((p : ℝ) - 1) * s := by
    have hswap : ∑ a, ∑ j ∈ (Finset.range p).erase (dig d a.1),
          ‖(Matrix.mulVec Bm (digitProj d j ξ)) a‖ ^ 2 = s := by
      rw [hs_def, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_erase_add (Finset.range p)
        (fun j => ‖(Matrix.mulVec Bm (digitProj d j ξ)) a‖ ^ 2)
        (show dig d a.1 ∈ Finset.range p from Finset.mem_range.mpr ReflectDigit.digitAt_lt),
        hproj_zero a]
      simp
    calc lam ^ 2 = ∑ a, ‖(Matrix.mulVec Bm ξ) a‖ ^ 2 := hnormBξ.symm
      _ ≤ ∑ a, ((p : ℝ) - 1)
            * ∑ j ∈ (Finset.range p).erase (dig d a.1),
                ‖(Matrix.mulVec Bm (digitProj d j ξ)) a‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          rw [hdecomp a]
          have h := norm_sum_sq_le_card_mul
            ((Finset.range p).erase (dig d a.1))
            (fun j => (Matrix.mulVec Bm (digitProj d j ξ)) a)
          rw [Finset.card_erase_of_mem
            (show dig d a.1 ∈ Finset.range p from Finset.mem_range.mpr ReflectDigit.digitAt_lt),
            Finset.card_range] at h
          have hcast : (((p - 1 : ℕ)) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub hp.pos, Nat.cast_one]
          rwa [hcast] at h
      _ = ((p : ℝ) - 1) * s := by
          rw [← Finset.mul_sum, hswap]
  -- Quadratic form of the identity: `p (lam² - s) = (p - 2) lam`.
  have hquadB : quadForm Bm ξ = (lam : ℂ) :=
    quadForm_eigen hξnorm hξ
  have hquadBB : quadForm (Bm * Bm) ξ = (lam : ℂ) ^ 2 := by
    rw [quadForm_mul_self bmat_isHermitian, hnormBξ]
    push_cast
    ring
  set D : ℂ := ∑ a, star (ξ a)
    * ∑ b ∈ Finset.univ.filter (fun b => dig d b.1 = dig d a.1),
        (Bm * Bm) a b * ξ b with hD_def
  set O : ℂ := ∑ a, star (ξ a)
    * ∑ b ∈ Finset.univ.filter (fun b => dig d b.1 ≠ dig d a.1),
        (Bm * Bm) a b * ξ b with hO_def
  have hsplit : quadForm (Bm * Bm) ξ = D + O := by
    simp only [quadForm, dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_add, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b => dig d b.1 = dig d a.1) (fun b => (Bm * Bm) a b * ξ b)]
  have hD : D = (s : ℂ) := by
    have hs_cast : (s : ℂ) = ∑ j ∈ Finset.range p,
        quadForm (Bm * Bm) (digitProj d j ξ) := by
      rw [hs_def, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [quadForm_mul_self bmat_isHermitian]
    rw [hs_cast, hD_def]
    simp only [quadForm, dotProduct, Matrix.mulVec, digitProj, Pi.star_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_congr rfl
      (g := fun j => ∑ b, star (if dig d a.1 = j then ξ a else 0)
        * ((Bm * Bm) a b * (if dig d b.1 = j then ξ b else 0)))
      (fun j _ => Finset.mul_sum _ _ _), Finset.sum_comm]
    -- Inner sum over `j` collapses to the diagonal-block condition.
    have hinner : ∀ b : lowBin X d L,
        (∑ j ∈ Finset.range p,
          star (if dig d a.1 = j then ξ a else 0)
            * ((Bm * Bm) a b * (if dig d b.1 = j then ξ b else 0)))
        = if dig d b.1 = dig d a.1
            then star (ξ a) * ((Bm * Bm) a b * ξ b) else 0 := by
      intro b
      by_cases hb : dig d b.1 = dig d a.1
      · rw [if_pos hb]
        rw [Finset.sum_eq_single (dig d a.1)]
        · simp [hb]
        · intro j _ hj
          have hja : dig d a.1 ≠ j := fun h => hj h.symm
          simp [hja]
        · intro hmem
          exact absurd (show dig d a.1 ∈ Finset.range p from Finset.mem_range.mpr ReflectDigit.digitAt_lt) hmem
      · rw [if_neg hb]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hja : dig d a.1 = j
        · have hjb : dig d b.1 ≠ j := by
            intro h
            exact hb (h.trans hja.symm)
          simp [hjb]
        · simp [hja]
    rw [Finset.sum_congr rfl (fun b _ => hinner b),
      ← Finset.sum_filter, Finset.mul_sum]
  have hO : (p : ℂ) * O = ((p : ℂ) - 2) * (lam : ℂ) := by
    have hterm : ∀ a : lowBin X d L,
        (p : ℂ) * (star (ξ a)
          * ∑ b ∈ Finset.univ.filter (fun b => dig d b.1 ≠ dig d a.1),
              (Bm * Bm) a b * ξ b)
        = ((p : ℂ) - 2) * (star (ξ a)
            * ∑ b, Bm a b * ξ b) := by
      intro a
      have hinner : ∑ b ∈ Finset.univ.filter
            (fun b => dig d b.1 ≠ dig d a.1),
            (p : ℂ) * ((Bm * Bm) a b * ξ b)
          = ∑ b, ((p : ℂ) - 2) * (Bm a b * ξ b) := by
        have hsubset := Finset.sum_subset (s₁ := Finset.univ.filter
            (fun b => dig d b.1 ≠ dig d a.1)) (s₂ := Finset.univ)
          (f := fun b => ((p : ℂ) - 2) * (Bm a b * ξ b))
          (Finset.filter_subset _ _) (by
            intro b _ hbnot
            rw [Finset.mem_filter] at hbnot
            push Not at hbnot
            have hdig : dig d a.1 = dig d b.1 :=
              (hbnot (Finset.mem_univ b)).symm
            rw [hBdiag a b hdig]
            simp)
        rw [← hsubset]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_filter] at hb
        have hdig : dig d a.1 ≠ dig d b.1 := fun h => hb.2 h.symm
        have hid := bmat_identity hp hcop hd hs hv hdig
        rw [← hBm] at hid
        calc (p : ℂ) * ((Bm * Bm) a b * ξ b)
            = ((p : ℂ) * (Bm * Bm) a b) * ξ b := by ring
          _ = (((p : ℂ) - 2) * Bm a b) * ξ b := by rw [hid]
            _ = ((p : ℂ) - 2) * (Bm a b * ξ b) := by ring
      calc (p : ℂ) * (star (ξ a)
            * ∑ b ∈ Finset.univ.filter (fun b => dig d b.1 ≠ dig d a.1),
                (Bm * Bm) a b * ξ b)
          = star (ξ a) * ∑ b ∈ Finset.univ.filter
              (fun b => dig d b.1 ≠ dig d a.1),
              (p : ℂ) * ((Bm * Bm) a b * ξ b) := by
            rw [show (p : ℂ) * (star (ξ a)
                  * ∑ b ∈ Finset.univ.filter
                      (fun b => dig d b.1 ≠ dig d a.1),
                      (Bm * Bm) a b * ξ b)
                = star (ξ a) * ((p : ℂ)
                  * ∑ b ∈ Finset.univ.filter
                      (fun b => dig d b.1 ≠ dig d a.1),
                      (Bm * Bm) a b * ξ b) by ring,
              Finset.mul_sum]
        _ = star (ξ a) * ∑ b, ((p : ℂ) - 2) * (Bm a b * ξ b) := by
            rw [hinner]
        _ = ((p : ℂ) - 2) * (star (ξ a) * ∑ b, Bm a b * ξ b) := by
            rw [← Finset.mul_sum]
            ring
    calc (p : ℂ) * O
        = ∑ a, ((p : ℂ) - 2) * (star (ξ a) * ∑ b, Bm a b * ξ b) := by
          rw [hO_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => hterm a
      _ = ((p : ℂ) - 2) * quadForm Bm ξ := by
          simp only [quadForm, dotProduct, Matrix.mulVec, Pi.star_apply,
            Finset.mul_sum]
      _ = ((p : ℂ) - 2) * (lam : ℂ) := by rw [hquadB]
  have hidentity : (p : ℝ) * (lam ^ 2 - s) = ((p : ℝ) - 2) * lam := by
    have hC : ((p : ℂ)) * ((lam : ℂ) ^ 2 - (s : ℂ))
        = ((p : ℂ) - 2) * (lam : ℂ) := by
      have h1 : (p : ℂ) * quadForm (Bm * Bm) ξ
          = (p : ℂ) * (s : ℂ) + ((p : ℂ) - 2) * (lam : ℂ) := by
        rw [hsplit, hD, mul_add, hO]
      rw [hquadBB] at h1
      linear_combination h1
    have hC' : (((p : ℝ) * (lam ^ 2 - s) : ℝ) : ℂ)
        = ((((p : ℝ) - 2) * lam : ℝ) : ℂ) := by
      push_cast
      linear_combination hC
    exact_mod_cast hC'
  -- Combine: `(p-2) lam (p lam - (p-1)) = p ((p-1) s - lam²) ≥ 0`.
  have hp3 : (3 : ℝ) ≤ p := by
    have : 3 ≤ p := by
      have h2 := hp.two_le
      omega
    exact_mod_cast this
  have hkey : ((p : ℝ) - 2) * lam * ((p : ℝ) * lam - ((p : ℝ) - 1))
      = (p : ℝ) * (((p : ℝ) - 1) * s - lam ^ 2) := by
    linear_combination ((p : ℝ) - 1) * hidentity
  have hnonneg : 0 ≤ ((p : ℝ) - 2) * lam
      * ((p : ℝ) * lam - ((p : ℝ) - 1)) := by
    rw [hkey]
    apply mul_nonneg (by positivity)
    linarith [hCauchy]
  have hfactor : 0 ≤ (p : ℝ) * lam - ((p : ℝ) - 1) := by
    have hpos : 0 < ((p : ℝ) - 2) * lam :=
      mul_pos (by linarith) hlam
    exact nonneg_of_mul_nonneg_left (by rwa [mul_comm] at hnonneg) hpos
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
  linarith [hfactor]


/-- **Route (b) core (note-172 §§1–2).**  Under the threshold
`m * k < p * M` (first use: the final cancellation) and inactivity
`¬ PureMark Y (B - d + 1)` (first use: making the alias exponent in
`rectangle_norm_upper` exactly `f`, via `reflected_of_mul_gt`), the
common off-block `B` vanishes on every complementary-prefix rectangle.
This is *not* proved through `ChildDivisible`; route (a) is not used. -/
theorem bmat_eq_zero_of_threshold_inactive (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty)
    {f M : ℕ} (hN : X.card = p ^ f * M) (hM : ¬ p ∣ M)
    (hK : m * k < p * M)
    (hinactive : ¬ PureMark Y (B - d + 1))
    {L v : ℕ} (hv : v < p ^ (B - d)) :
    Bmat d X Y L v = 0 := by
  classical
  by_contra hBne
  -- A positive eigenvalue of the nonzero Hermitian trace-zero block `B`.
  obtain ⟨i0⟩ : Nonempty (lowBin X d L) := by
    by_contra h
    apply hBne
    ext a b
    exact (h ⟨a⟩).elim
  set hH := bmat_isHermitian (d := d) (X := X) (Y := Y) (L := L) (v := v)
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ
    hH.eigenvalues ⟨i0, Finset.mem_univ i0⟩
  set lam := hH.eigenvalues i with hlam_def
  have htrace : ∑ j, hH.eigenvalues j = 0 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [bmat_trace_eq_zero] at h
    have h' : ((∑ j, hH.eigenvalues j : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]
      exact h.symm
    exact_mod_cast h'
  have hlampos : 0 < lam := by
    by_contra hle
    push Not at hle
    have hall : ∀ j ∈ Finset.univ, hH.eigenvalues j = 0 := by
      have hnonpos : ∀ j ∈ Finset.univ, hH.eigenvalues j ≤ 0 :=
        fun j _ => le_trans (himax j (Finset.mem_univ j)) hle
      exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp htrace
    apply hBne
    rw [← hH.eigenvalues_eq_zero_iff]
    funext j
    exact hall j (Finset.mem_univ j)
  set ξ : lowBin X d L → ℂ := ⇑(hH.eigenvectorBasis i) with hξ_def
  have hξnorm : ∑ a, ‖ξ a‖ ^ 2 = 1 := by
    have h1 : ‖hH.eigenvectorBasis i‖ = 1 :=
      hH.eigenvectorBasis.orthonormal.1 i
    have h2 := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
    rw [h1] at h2
    simpa using h2.symm
  have hξeig : Matrix.mulVec (Bmat d X Y L v) ξ = lam • ξ :=
    hH.mulVec_eigenvectorBasis i
  have hgap : ((p : ℝ) - 1) / p ≤ lam :=
    bmat_pos_eigenvalue_ge hp hp2 hcop hd hs hv hξnorm hξeig hlampos
  -- `Q ξ = ξ`, since `Q B = B` and `lam ≠ 0`.
  have hξeigC : Matrix.mulVec (Bmat d X Y L v) ξ = (lam : ℂ) • ξ := by
    simpa [RCLike.real_smul_eq_coe_smul] using hξeig
  have hQξ : Matrix.mulVec (Qmat d X Y L v) ξ = ξ := by
    have hQB : Matrix.mulVec (Qmat d X Y L v)
        (Matrix.mulVec (Bmat d X Y L v) ξ)
        = Matrix.mulVec (Bmat d X Y L v) ξ := by
      rw [Matrix.mulVec_mulVec, qmat_mul_bmat hp hcop hd hs]
    rw [hξeigC, Matrix.mulVec_smul] at hQB
    have hlamne : (lam : ℂ) ≠ 0 := by exact_mod_cast hlampos.ne'
    exact smul_right_injective _ hlamne hQB
  -- The dephased rectangle Gram `Q + pB` acts on `ξ` by `c = 1 + p lam ≥ p`.
  set c : ℝ := 1 + p * lam with hc_def
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcge : (p : ℝ) ≤ c := by
    have h := (div_le_iff₀ hppos).mp hgap
    rw [hc_def]
    nlinarith
  have hcpos : 0 < c := lt_of_lt_of_le hppos hcge
  have hGramξ : Matrix.mulVec (Qmat d X Y L v + (p : ℂ) • Bmat d X Y L v) ξ
      = (c : ℂ) • ξ := by
    funext a
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hQξ, hξeigC]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hc_def]
    push_cast
    ring
  -- Alias exponent is exactly `f`: reflection plus inactivity.
  have hexp : pureCount X (d + 1) + pureCount Y (B - d + 1) = f := by
    have hrefl := reflected_of_mul_gt (m := m) (n := k) (r := p)
      (B := B + 1) hp hcop hs hX hN hM hK
    have hsum := hrefl.1 (d + 1) (by omega)
    rw [show B + 1 - (d + 1) = B - d by omega] at hsum
    have hstep := pureCount_succ (m := m) (n := k) (r := p) (B := B + 1)
      Y (B - d)
    rw [if_neg hinactive, add_zero] at hstep
    omega
  -- Test vector on the source parent bin.
  set u : G m k p B → ℂ := fun y =>
    ∑ a : lowBin X d L, star (dephasedChar d a.1 y) * ξ a with hu_def
  have hinner : ∀ a : lowBin X d L,
      (∑ y ∈ lowBin Y (B - d) v, dephasedChar d a.1 y * u y)
        = (X.card : ℂ) * (c : ℂ) * ξ a := by
    intro a
    have hmem : a.1 ∈ X := (mem_lowBin.mp a.2).1
    calc (∑ y ∈ lowBin Y (B - d) v, dephasedChar d a.1 y * u y)
        = ∑ y ∈ lowBin Y (B - d) v, ∑ b : lowBin X d L,
            dephasedChar d a.1 y * (star (dephasedChar d b.1 y) * ξ b) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hu_def]
          simp only []
          rw [Finset.mul_sum]
      _ = ∑ b : lowBin X d L, ∑ y ∈ lowBin Y (B - d) v,
            dephasedChar d a.1 y * (star (dephasedChar d b.1 y) * ξ b) :=
          Finset.sum_comm
      _ = ∑ b : lowBin X d L,
            (∑ y ∈ lowBin Y (B - d) v,
              dephasedChar d a.1 y * star (dephasedChar d b.1 y)) * ξ b := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = (X.card : ℂ) * ∑ b : lowBin X d L,
            (Qmat d X Y L v a b + (p : ℂ) * Bmat d X Y L v a b) * ξ b := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [sum_dephasedChar_mul_star hp hd hmem hv,
            sum_dephasedGram_eq hp hcop hd hs hv a b]
          ring
      _ = (X.card : ℂ) * (c : ℂ) * ξ a := by
          have hentry : (∑ b : lowBin X d L,
                (Qmat d X Y L v a b + (p : ℂ) * Bmat d X Y L v a b) * ξ b)
              = (c : ℂ) * ξ a := by
            have h := congrFun hGramξ a
            simpa only [Matrix.mulVec, dotProduct, Matrix.add_apply,
              Matrix.smul_apply, smul_eq_mul, Pi.smul_apply] using h
          rw [hentry]
          ring
  have hnormC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    intro z
    push_cast
    rw [← Complex.mul_conj', mul_comm]
    rfl
  have hξstar : ∑ a, star (ξ a) * ξ a = 1 := by
    have h : ((∑ a, ‖ξ a‖ ^ 2 : ℝ) : ℂ) = ∑ a, star (ξ a) * ξ a := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ => hnormC (ξ a)
    rw [hξnorm] at h
    simpa using h.symm
  have hsumu : ∑ y ∈ lowBin Y (B - d) v, ‖u y‖ ^ 2
      = (X.card : ℝ) * c := by
    have hC : ((∑ y ∈ lowBin Y (B - d) v, ‖u y‖ ^ 2 : ℝ) : ℂ)
        = ((X.card : ℝ) * c : ℂ) := by
      rw [Complex.ofReal_sum]
      calc (∑ y ∈ lowBin Y (B - d) v, ((‖u y‖ ^ 2 : ℝ) : ℂ))
          = ∑ y ∈ lowBin Y (B - d) v, star (u y) * u y :=
            Finset.sum_congr rfl fun y _ => hnormC (u y)
        _ = ∑ y ∈ lowBin Y (B - d) v, ∑ a : lowBin X d L,
              (dephasedChar d a.1 y * star (ξ a)) * u y := by
            apply Finset.sum_congr rfl
            intro y _
            have hstar : star (u y)
                = ∑ b : lowBin X d L, dephasedChar d b.1 y * star (ξ b) := by
              rw [hu_def]
              simp [star_sum, star_mul, mul_comm]
            rw [hstar, Finset.sum_mul]
        _ = ∑ a : lowBin X d L, ∑ y ∈ lowBin Y (B - d) v,
              (dephasedChar d a.1 y * star (ξ a)) * u y :=
            Finset.sum_comm
        _ = ∑ a : lowBin X d L, star (ξ a)
              * (∑ y ∈ lowBin Y (B - d) v, dephasedChar d a.1 y * u y) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            ring
        _ = ((X.card : ℝ) * c : ℂ) := by
            rw [Finset.sum_congr rfl (fun a _ => by rw [hinner a])]
            have hfactor : (∑ a : lowBin X d L,
                  star (ξ a) * ((X.card : ℂ) * (c : ℂ) * ξ a))
                = ((X.card : ℂ) * (c : ℂ))
                  * ∑ a, star (ξ a) * ξ a := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _
              ring
            rw [hfactor, hξstar, mul_one]
            push_cast
            ring
    exact_mod_cast hC
  have hLHS : (∑ x ∈ lowBin X d L,
        ‖∑ y ∈ lowBin Y (B - d) v, dephasedChar d x y * u y‖ ^ 2)
      = ((X.card : ℝ) * c) ^ 2 := by
    rw [← Finset.sum_coe_sort]
    calc (∑ a : lowBin X d L,
          ‖∑ y ∈ lowBin Y (B - d) v, dephasedChar d a.1 y * u y‖ ^ 2)
        = ∑ a : lowBin X d L, ((X.card : ℝ) * c) ^ 2 * ‖ξ a‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hinner a]
          simp [norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg hcpos.le]
      _ = ((X.card : ℝ) * c) ^ 2 := by
          rw [← Finset.mul_sum, hξnorm, mul_one]
  -- The rectangle norm bound contradicts `c ≥ p` and `m * k < p * M`.
  have hbound := rectangle_norm_upper hp hs hd L v u
  rw [hLHS, hsumu, hexp] at hbound
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, mul_zero] at hN
      exact absurd hN (Finset.card_pos.mpr hX).ne'
    · exact h
  have hNreal : (X.card : ℝ) = (p : ℝ) ^ f * M := by
    rw [hN]
    push_cast
    ring
  have hApos : (0 : ℝ) < (p : ℝ) ^ f := pow_pos hppos f
  have hMc : (M : ℝ) * c ≤ (m * k : ℕ) := by
    have hKpos : (0 : ℝ) < ((p : ℝ) ^ f) ^ 2 * M * c := by positivity
    refine le_of_mul_le_mul_right ?_ hKpos
    have hb : (((p : ℝ) ^ f * M) * c) ^ 2
        ≤ (((m * k) * p ^ f : ℕ) : ℝ) * (((p : ℝ) ^ f * M) * c) := by
      rw [← hNreal]
      exact hbound
    push_cast at hb ⊢
    nlinarith [hb]
  have hpm : (p : ℝ) * M ≤ (M : ℝ) * c := by
    have h := mul_le_mul_of_nonneg_left hcge (Nat.cast_nonneg M)
    linarith [h]
  have hKreal : (m : ℝ) * k < (p : ℝ) * M := by
    have h : ((m * k : ℕ) : ℝ) < ((p * M : ℕ) : ℝ) := by
      exact_mod_cast hK
    push_cast at h
    exact h
  push_cast at hMc
  linarith

/-- **Route (b) child subtotals (note-172 §§1–2).**  Same proof shape as
`CommonBlock.childSubtotalZero_of_criterion`, but the off-block entry is
killed by `bmat_eq_zero_of_threshold_inactive`, not by divisibility. -/
theorem childSubtotalZero_of_threshold_inactive (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty)
    {f M : ℕ} (hN : X.card = p ^ f * M) (hM : ¬ p ∣ M)
    (hK : m * k < p * M)
    (hinactive : ¬ PureMark Y (B - d + 1)) :
    ChildSubtotalZero d X Y := by
  intro x₁ hx₁ x₂ hx₂ _ hlow hdig v t
  by_cases hr : v < p ^ (B - d) ∧ t < p
  swap
  · rw [child_eq_empty_of_not_lt hp.pos hr, Finset.sum_empty]
  obtain ⟨hv, ht⟩ := hr
  set L := low d x₁ with hL
  have ha_mem : x₂ ∈ lowBin X d L := mem_lowBin.mpr ⟨hx₂, hlow.symm⟩
  have hb_mem : x₁ ∈ lowBin X d L := mem_lowBin.mpr ⟨hx₁, rfl⟩
  have hdig' : dig d x₂ ≠ dig d x₁ := fun h => hdig h.symm
  have hB0 : Bmat d X Y L v ⟨x₂, ha_mem⟩ ⟨x₁, hb_mem⟩ = 0 := by
    have h := bmat_eq_zero_of_threshold_inactive (L := L) hp hp2 hcop hd hs hX hN hM
      hK hinactive hv
    rw [h]
    rfl
  have hdeph : dephasedGram (d := d) X Y v t x₂ x₁ = 0 := by
    rw [dephasedGram_common hp hcop hd hs hx₂ hx₁ hlow.symm hdig' hv ht]
    simpa only [Bmat, Matrix.of_apply, if_neg hdig'] using hB0
  have hgram : gramBin X (child d Y v t) x₂ x₁ = 0 := by
    unfold dephasedGram at hdeph
    rcases mul_eq_zero.mp hdeph with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (inv_ne_zero (pow_ne_zero _ (zeta_ne_zero p)))
      · exact h
    · exact absurd h (pow_ne_zero _ (zeta_ne_zero p))
  unfold gramBin at hgram
  have hNne : (X.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x₁, hx₁⟩).ne'
  have hsum : (∑ y ∈ child d Y v t,
      productChar x₂ y * star (productChar x₁ y)) = 0 :=
    (mul_eq_zero.mp hgram).resolve_left (inv_ne_zero hNne)
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- **Route (b) deletion (note-172 §§1–2), kept separate from route (a).**
Original spectral pair + threshold `m * k < p * M` + inactive reflected
digit `¬ PureMark Y (B - d + 1)` ⇒ deletion conclusion, with no zero
family assumed and no `ChildDivisible` proved or used.  The mirror shore
uses reflection `PureMark X (d + 1) ↔ PureMark Y (B - d + 1)` from
`reflected_of_mul_gt` to get its inactivity hypothesis. -/
theorem delete_spectral_pair_of_threshold_inactive (hp : p.Prime)
    (hp2 : p ≠ 2) (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty)
    {f M : ℕ} (hN : X.card = p ^ f * M) (hM : ¬ p ∣ M)
    (hK : m * k < p * M)
    (hinactive : ¬ PureMark Y (B - d + 1)) :
    IsSpectralPair (X.image (ReflectDigit.deleteAxis d))
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (X.image (ReflectDigit.deleteAxis d)).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card
      ∧ Set.InjOn (ReflectDigit.deleteAxis d) (↑X : Set (G m k p B))
      ∧ Set.InjOn (ReflectDigit.deleteAxis (B - d)) (↑Y : Set (G m k p B)) := by
  have hA : RowZeroFamily d X Y :=
    rowZeroFamily_of_prefixZero_childSubtotalZero
      (prefixZero_of_spectralPair hp hcop hd hs)
      (childSubtotalZero_of_threshold_inactive hp hp2 hcop hd hs hX hN hM
        hK hinactive)
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  have hNY : Y.card = p ^ f * M := by rw [← hs.card_eq, hN]
  have hinactive' : ¬ PureMark X (d + 1) := by
    have hrefl := reflected_of_mul_gt (m := m) (n := k) (r := p)
      (B := B + 1) hp hcop hs hX hN hM hK
    have hiff := hrefl.2.2.2 d (by omega)
    rw [show B + 1 - d = B - d + 1 by omega] at hiff
    exact fun h => hinactive (hiff.mp h)
  have hA' : RowZeroFamily (B - d) Y X :=
    rowZeroFamily_of_prefixZero_childSubtotalZero
      (prefixZero_of_spectralPair hp hcop (by omega) hs.symm)
      (childSubtotalZero_of_threshold_inactive (d := B - d) hp hp2 hcop
        (by omega) hs.symm hY hNY hM hK (by
          rwa [show B - (B - d) + 1 = d + 1 by omega]))
  exact delete_spectral_pair_of_zero_families hd hs hA
    (DeleteSupply.colZeroFamily_of_rowZeroFamily_mirror hd hA')


#check @childDivisible_of_higherWitnesses
#check @delete_spectral_pair_of_higherWitnesses
#check @rectangle_norm_upper
#check @bmat_pos_eigenvalue_ge
#check @bmat_eq_zero_of_threshold_inactive
#check @childSubtotalZero_of_threshold_inactive
#check @delete_spectral_pair_of_threshold_inactive
#print axioms childDivisible_of_higherWitnesses
#print axioms delete_spectral_pair_of_higherWitnesses
#print axioms rectangle_norm_upper
#print axioms bmat_pos_eigenvalue_ge
#print axioms bmat_eq_zero_of_threshold_inactive
#print axioms childSubtotalZero_of_threshold_inactive
#print axioms delete_spectral_pair_of_threshold_inactive


end PaqBRC.DeleteSupplyF1
