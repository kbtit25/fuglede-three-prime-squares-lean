module

public import PaqBRC.ReflectTrue
public import PaqBRC.ComplementLift
public import PaqBRC.PureListReflection

@[expose] public section

/-!
# Inactive carry: independent upper shifts, no-accidental pure list, common complement lift

Paper sources: note-172 §2 "Inactive carry detail"; note-110 §5
(exact canonical carry induction, variant uniformity); note-118 §1
(digit avoidance / no-accidental variant, forced bucket coefficients).

Setting: ambient `ZMod m × ZMod k × ZMod (p ^ (B + 1))`, data digit `d ≤ B`
deleted, reflected source digit `B - d` deleted, as in
`PaqBRC.ReflectTrue`.  The input is an ordinary spectral pair together
with the two Fourier-zero families `RowZeroFamily` / `ColZeroFamily`
(the endpoint of the true inactive cut; deriving those families from
the pair alone is the separate note-168 input, not reproved here).

## What is proved

* **B1 (legal shifted variants are true spectral pairs).**
  For *every* shift function `σ : ℕ → ℕ → ℕ`, the variant
  `shiftedVariant d σ X`, obtained by deleting digit `d` and then
  adding `σ (low_d x) (dig_d x) * p ^ d` in the small third axis
  (independent upper shift per old bin `(low_d, dig_d)`, opposite
  smaller mate `Y.image (deleteAxis (B - d))` fixed), forms an ordinary
  spectral pair with that fixed mate; the shifted map is injective on
  `X` and both cardinalities are preserved
  (`shifted_spectral_pair_of_zero_families`).  The extra character
  factor of a shift depends only on the bin and on `low_{B-d} y`
  (`shifted_productChar_eq`), so the Gram three-way split of
  `ReflectTrue` goes through verbatim: same bin ⇒ phases cancel;
  different bins ⇒ group by source child / data fibre and use the zero
  families.

* **B2 (no-accidental pure list).**  Bucket coefficients
  `bucketCoeff d X ℓ L i` govern variant pure moments at levels
  `ℓ > d` (`variant_moment_eq`, `original_moment_eq`); levels `ℓ ≤ d`
  are shift-invariant (`pureMark_variant_of_le`); forced marks are
  exactly the bucket-vanishing levels
  (`pureMark_variant_of_bucket_eq_zero`,
  `bucket_eq_zero_of_forall_variant_pureMark`); low-to-high digit
  avoidance (`exists_shift_avoid_level`) produces a variant with no
  accidental pure zeros (`exists_noAccidental_variant`); and an
  original pure mark at `ℓ + 1` forces all bucket coefficients at
  `ℓ` to vanish by Galois averaging
  (`bucket_eq_zero_of_pureMark_succ`), so the no-accidental variant's
  pure list is exactly the packed original list, deleted level
  `d + 1` removed (`exists_variant_packed_pureMarks`).

* **B3 (common canonical complement + target-dependent carry
  lift).**  With the recursive inputs made explicit — each variant
  tiles with a canonical complement `F` of its pure list, and every
  variant has exactly `f` pure marks — all variants share the forced
  pure list (`pureMarks_variant_eq_forced`) and hence one common
  complement (`exists_common_complement`); neither a common
  complement nor shift-invariance of the small complement is assumed.
  The full-fibre preimage of the common complement then tiles the
  original shore by the target-dependent carry `σ_z = λ - κ`
  (`existsUnique_lift_of_common_complement`,
  `tiles_of_canonical_recursion`,
  `both_shores_tiles_of_canonical_recursion`).

* **B4 (regressions).**  (a) `{0, 3, 7} ⊂ ZMod 9` restated from
  `ComplementLift.counterexample_missing_inputs`: the naive pure
  combinatorial lift is excluded.  (b) The true spectral pair
  `({0,3,6}, {0,1,2})` in `ZMod 1 × ZMod 1 × ZMod 9` satisfies both
  zero families at `d = 0`, its deleted image `{0,1,2} ⊂ ZMod 3` has
  tiling complement `{0}`, which is *not* invariant under the high
  shift `+1`, yet the original set tiles with complement `{0,1,2}`.
  Hence shift-invariance of the small complement (hypothesis (iii) of
  `ComplementLift.tiles_of_canonical_complement_lift`) cannot be
  required in the spectral setting; the variant family of B1 is the
  substitute.
-/

namespace PaqBRC.InactiveCarry

open Finset PaqBRC.ReflectTrue PaqBRC.PrefixRankNorm

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]

/-! ## B1. Independent upper shifts per old bin -/

/-- The extra character factor contributed by an upper shift of size
`s * p ^ d` in the small group, against a deleted source point with
low part `v = low_{B-d} y`: only `v` survives, because
`s * p ^ d * (v + z * p ^ (B - d)) ≡ s * p ^ d * v (mod p ^ B)`. -/
noncomputable def shiftPhase (p B d s v : ℕ) [NeZero p] : ℂ :=
  ZMod.stdAddChar (N := p ^ B) ((s * p ^ d * v : ℕ) : ZMod (p ^ B))

theorem shiftPhase_norm (p B d s v : ℕ) [NeZero p] :
    ‖shiftPhase p B d s v‖ = 1 := by
  simp [shiftPhase, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- One shifted point: delete digit `d`, then add the independent upper
shift `σ (low_d x) (dig_d x) * p ^ d` in the small third axis
(note-172 §2: "all independent upper shifts per old retained
low-prefix+removed-digit bin"). -/
def shiftedPoint (d : ℕ) (σ : ℕ → ℕ → ℕ)
    (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    ZMod m × ZMod k × ZMod (p ^ B) :=
  ReflectDigit.deleteAxis d x +
    (0, 0, ((σ (low d x) (dig d x) * p ^ d : ℕ) : ZMod (p ^ B)))

/-- The shifted variant `X_σ` of the data shore. -/
def shiftedVariant (d : ℕ) (σ : ℕ → ℕ → ℕ)
    (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) :
    Finset (ZMod m × ZMod k × ZMod (p ^ B)) :=
  X.image (shiftedPoint d σ)

omit [NeZero p] [NeZero m] [NeZero k] in
/-- The zero shift recovers plain deletion. -/
theorem shiftedVariant_zero (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) :
    shiftedVariant d (fun _ _ => 0) X = X.image (ReflectDigit.deleteAxis d) := by
  apply Finset.image_congr
  intro x _
  simp [shiftedPoint]

/-- Adding a third-axis shift multiplies the character by the character
of the shift against the source third coordinate. -/
theorem productChar_add_shift (a b : ZMod m × ZMod k × ZMod (p ^ B))
    (c : ZMod (p ^ B)) :
    productChar (a + (0, 0, c)) b
      = productChar a b * ZMod.stdAddChar (c * b.2.2) := by
  unfold productChar
  simp only [Prod.fst_add, Prod.snd_add, add_mul, zero_mul,
    AddChar.map_add_eq_mul, AddChar.map_zero_eq_one, mul_one,
    mul_comm c b.2.2]
  ring

omit [NeZero m] [NeZero k] in
/-- The shift character against a deleted source point depends only on
the low part `v = low_{B-d} y` (the high part contributes a multiple
of `p ^ B`). -/
theorem shift_char_eq (hd : d ≤ B) (s : ℕ)
    (y : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    ZMod.stdAddChar (N := p ^ B)
        (((s * p ^ d : ℕ) : ZMod (p ^ B)) *
          (ReflectDigit.deleteAxis (B - d) y).2.2)
      = shiftPhase p B d s (low (B - d) y) := by
  have hpowZ : (p : ZMod (p ^ B)) ^ d * (p : ZMod (p ^ B)) ^ (B - d) = 0 := by
    rw [← pow_add, show d + (B - d) = B by omega, ← Nat.cast_pow,
      ZMod.natCast_self]
  unfold shiftPhase ReflectDigit.deleteAxis ReflectDigit.deleteDigit
    ReflectDigit.deleteDigitNat low
  congr 1
  push_cast
  linear_combination
    ((s : ZMod (p ^ B)) *
      ((y.2.2.val / p ^ (B - d + 1) : ℕ) : ZMod (p ^ B))) * hpowZ

/-- **Shifted phase ratio.**  The shifted character is the original
character times the deletion phase of `ReflectTrue` times the shift
phase, the latter depending only on the old bin `(low_d x, dig_d x)`
(through `σ`) and on `low_{B-d} y`. -/
theorem shifted_productChar_eq (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    (x y : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    productChar (shiftedPoint d σ x) (ReflectDigit.deleteAxis (B - d) y)
      = productChar x y
        * phase p B d (low d x) (dig d x) (low (B - d) y) (dig (B - d) y)
        * shiftPhase p B d (σ (low d x) (dig d x)) (low (B - d) y) := by
  unfold shiftedPoint
  rw [productChar_add_shift, shift_char_eq hd, deleted_productChar_eq hd]

/-- Shifted Gram summand, factored through the two phases. -/
theorem shifted_term_eq (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    (x₁ x₂ y₁ y₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    star (productChar (shiftedPoint d σ x₁)
        (ReflectDigit.deleteAxis (B - d) y₁))
      * productChar (shiftedPoint d σ x₂)
          (ReflectDigit.deleteAxis (B - d) y₂)
    = (star (phase p B d (low d x₁) (dig d x₁) (low (B - d) y₁) (dig (B - d) y₁))
        * phase p B d (low d x₂) (dig d x₂) (low (B - d) y₂) (dig (B - d) y₂)
        * (star (shiftPhase p B d (σ (low d x₁) (dig d x₁)) (low (B - d) y₁))
            * shiftPhase p B d (σ (low d x₂) (dig d x₂)) (low (B - d) y₂)))
      * (star (productChar x₁ y₁) * productChar x₂ y₂) := by
  rw [shifted_productChar_eq hd σ x₁ y₁, shifted_productChar_eq hd σ x₂ y₂,
    star_mul, star_mul]
  ring

/-- Shifted row Gram vanishes for distinct rows: same bin ⇒ both phases
cancel termwise and this is the original row Gram; different bins ⇒
group by source child `(v, t)`, where the total phase factor is
constant, and apply the row zero family. -/
theorem shifted_row_gram_eq_zero
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y) (hA : RowZeroFamily d X Y)
    (σ : ℕ → ℕ → ℕ)
    {x₁ x₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hne : x₁ ≠ x₂) :
    ∑ y ∈ Y, star (productChar (shiftedPoint d σ x₁)
          (ReflectDigit.deleteAxis (B - d) y))
        * productChar (shiftedPoint d σ x₂)
            (ReflectDigit.deleteAxis (B - d) y) = 0 := by
  classical
  by_cases hpair : (low d x₁, dig d x₁) = (low d x₂, dig d x₂)
  · obtain ⟨hL, hi⟩ : low d x₁ = low d x₂ ∧ dig d x₁ = dig d x₂ := by
      simpa using hpair
    have hterm : ∀ y ∈ Y,
        star (productChar (shiftedPoint d σ x₁)
            (ReflectDigit.deleteAxis (B - d) y))
          * productChar (shiftedPoint d σ x₂)
              (ReflectDigit.deleteAxis (B - d) y)
        = star (productChar x₁ y) * productChar x₂ y := by
      intro y _
      rw [shifted_term_eq hd σ x₁ x₂ y y, hL, hi,
        star_mul_self_of_norm_eq_one (phase_norm p B d _ _ _ _),
        star_mul_self_of_norm_eq_one (shiftPhase_norm p B d _ _)]
      ring
    rw [Finset.sum_congr rfl hterm]
    have horth := hs.symm.orthogonal x₁ hx₁ x₂ hx₂ hne
    unfold Selector.gram at horth
    have hsymm : (∑ y ∈ Y, star (productChar x₁ y) * productChar x₂ y)
        = ∑ y ∈ Y, star (productChar y x₁) * productChar y x₂ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [productChar_comm x₁ y, productChar_comm x₂ y]
    rw [hsymm]
    exact horth
  · rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun y => (low (B - d) y, dig (B - d) y))
      (t := Y.image (fun y => (low (B - d) y, dig (B - d) y)))
      (fun y hy => Finset.mem_image_of_mem _ hy)]
    apply Finset.sum_eq_zero
    intro q _
    have hchild : Y.filter (fun y => (low (B - d) y, dig (B - d) y) = q)
        = child d Y q.1 q.2 := by
      ext y
      simp [child, Prod.ext_iff]
    rw [hchild]
    have hfactor :
        (∑ y ∈ child d Y q.1 q.2,
          star (productChar (shiftedPoint d σ x₁)
              (ReflectDigit.deleteAxis (B - d) y))
            * productChar (shiftedPoint d σ x₂)
                (ReflectDigit.deleteAxis (B - d) y))
        = (star (phase p B d (low d x₁) (dig d x₁) q.1 q.2)
            * phase p B d (low d x₂) (dig d x₂) q.1 q.2
            * (star (shiftPhase p B d (σ (low d x₁) (dig d x₁)) q.1)
                * shiftPhase p B d (σ (low d x₂) (dig d x₂)) q.1))
          * ∑ y ∈ child d Y q.1 q.2,
              star (productChar x₁ y) * productChar x₂ y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [child, Finset.mem_filter] at hy
      obtain ⟨-, hlow, hdig⟩ := hy
      rw [shifted_term_eq hd σ x₁ x₂ y y, hlow, hdig]
    rw [hfactor, hA x₁ hx₁ x₂ hx₂ hne hpair q.1 q.2, mul_zero]

/-- Shifted column Gram vanishes for distinct columns: same
`(low_{B-d}, dig_{B-d})` ⇒ phases cancel; otherwise group by data
fibre `(L, i)`, where the bin — hence `σ` and both phases — is
constant, and apply the column zero family. -/
theorem shifted_col_gram_eq_zero
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y) (hB : ColZeroFamily d X Y)
    (σ : ℕ → ℕ → ℕ)
    {y₁ y₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hne : y₁ ≠ y₂) :
    ∑ x ∈ X, star (productChar (shiftedPoint d σ x)
          (ReflectDigit.deleteAxis (B - d) y₁))
        * productChar (shiftedPoint d σ x)
            (ReflectDigit.deleteAxis (B - d) y₂) = 0 := by
  classical
  by_cases hpair : (low (B - d) y₁, dig (B - d) y₁)
      = (low (B - d) y₂, dig (B - d) y₂)
  · obtain ⟨hv, ht⟩ : low (B - d) y₁ = low (B - d) y₂
        ∧ dig (B - d) y₁ = dig (B - d) y₂ := by
      simpa using hpair
    have hterm : ∀ x ∈ X,
        star (productChar (shiftedPoint d σ x)
            (ReflectDigit.deleteAxis (B - d) y₁))
          * productChar (shiftedPoint d σ x)
              (ReflectDigit.deleteAxis (B - d) y₂)
        = star (productChar x y₁) * productChar x y₂ := by
      intro x _
      rw [shifted_term_eq hd σ x x y₁ y₂, hv, ht,
        star_mul_self_of_norm_eq_one (phase_norm p B d _ _ _ _),
        star_mul_self_of_norm_eq_one (shiftPhase_norm p B d _ _)]
      ring
    rw [Finset.sum_congr rfl hterm]
    have horth := hs.orthogonal y₁ hy₁ y₂ hy₂ hne
    unfold Selector.gram at horth
    exact horth
  · rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x => (low d x, dig d x))
      (t := X.image (fun x => (low d x, dig d x)))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    apply Finset.sum_eq_zero
    intro q _
    have hfiber : X.filter (fun x => (low d x, dig d x) = q)
        = dataFiber d X q.1 q.2 := by
      ext x
      simp [dataFiber, Prod.ext_iff]
    rw [hfiber]
    have hfactor :
        (∑ x ∈ dataFiber d X q.1 q.2,
          star (productChar (shiftedPoint d σ x)
              (ReflectDigit.deleteAxis (B - d) y₁))
            * productChar (shiftedPoint d σ x)
                (ReflectDigit.deleteAxis (B - d) y₂))
        = (star (phase p B d q.1 q.2 (low (B - d) y₁) (dig (B - d) y₁))
            * phase p B d q.1 q.2 (low (B - d) y₂) (dig (B - d) y₂)
            * (star (shiftPhase p B d (σ q.1 q.2) (low (B - d) y₁))
                * shiftPhase p B d (σ q.1 q.2) (low (B - d) y₂)))
          * ∑ x ∈ dataFiber d X q.1 q.2,
              star (productChar x y₁) * productChar x y₂ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [dataFiber, Finset.mem_filter] at hx
      obtain ⟨-, hlow, hdig⟩ := hx
      rw [shifted_term_eq hd σ x x y₁ y₂, hlow, hdig]
    rw [hfactor, hB y₁ hy₁ y₂ hy₂ hne hpair q.1 q.2, mul_zero]

/-- The shifted map is injective on `X` for every `σ`: a collision
would make the shifted row Gram equal `|Y| = |X| > 0`. -/
theorem injOn_shiftedPoint
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y) (hA : RowZeroFamily d X Y)
    (σ : ℕ → ℕ → ℕ) :
    Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe] at hx₁ hx₂
  by_contra hne
  have hgram := shifted_row_gram_eq_zero hd hs hA σ hx₁ hx₂ hne
  have hdiag : (∑ y ∈ Y, star (productChar (shiftedPoint d σ x₁)
        (ReflectDigit.deleteAxis (B - d) y))
      * productChar (shiftedPoint d σ x₂)
          (ReflectDigit.deleteAxis (B - d) y)) = (Y.card : ℂ) := by
    calc (∑ y ∈ Y, star (productChar (shiftedPoint d σ x₁)
            (ReflectDigit.deleteAxis (B - d) y))
          * productChar (shiftedPoint d σ x₂)
              (ReflectDigit.deleteAxis (B - d) y))
        = ∑ _y ∈ Y, (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [← heq]
          exact star_mul_self_of_norm_eq_one (productChar_norm _ _)
      _ = (Y.card : ℂ) := by simp
  rw [hdiag] at hgram
  have hY0 : Y.card = 0 := by exact_mod_cast hgram
  have hXpos : 0 < X.card := Finset.card_pos.mpr ⟨x₁, hx₁⟩
  have hcard := hs.card_eq
  omega

/-- **B1: every legal independent upper shift is a true spectral
pair** (note-172 §2 inactive carry detail; note-110 §5: "allow
independently arbitrary higher suffix translations on each original
row bucket … keep the opposite reduced set unshifted").  For every
`σ : ℕ → ℕ → ℕ`, `shiftedVariant d σ X` and the fixed smaller mate
`Y.image (deleteAxis (B - d))` form an ordinary spectral pair, both
cardinalities are preserved, and both maps are injective on their
shores. -/
theorem shifted_spectral_pair_of_zero_families
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y)
    (hA : RowZeroFamily d X Y) (hB : ColZeroFamily d X Y)
    (σ : ℕ → ℕ → ℕ) :
    IsSpectralPair (shiftedVariant d σ X)
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (shiftedVariant d σ X).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card
      ∧ Set.InjOn (shiftedPoint d σ)
          (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
      ∧ Set.InjOn (ReflectDigit.deleteAxis (B - d))
          (↑Y : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) := by
  classical
  have hinjX := injOn_shiftedPoint hd hs hA σ
  have hinjY := injOn_deleteAxis_right hd hs hB
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn hinjX,
    Finset.card_image_of_injOn hinjY, hinjX, hinjY⟩
  · show (X.image (shiftedPoint d σ)).card =
        (Y.image (ReflectDigit.deleteAxis (B - d))).card
    rw [Finset.card_image_of_injOn hinjX, Finset.card_image_of_injOn hinjY,
      hs.card_eq]
  · intro y' hy' z' hz' hne'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hyz : y ≠ z := fun e => hne' (congrArg _ e)
    unfold Selector.gram
    show (∑ x ∈ X.image (shiftedPoint d σ),
        star (productChar x (ReflectDigit.deleteAxis (B - d) y)) *
          productChar x (ReflectDigit.deleteAxis (B - d) z)) = 0
    rw [Finset.sum_image (fun x hx x' hx' he =>
      hinjX (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
    exact shifted_col_gram_eq_zero hd hs hB σ hy hz hyz

/-! ## B4. Regressions -/

/-- Regression (a): `{0, 3, 7} ⊂ ZMod 9` — injective deletion, tiling
deleted image and uniform fibres do **not** lift; the set fails both
extra inputs (digit evidence and shift-invariant canonical complement)
of `ComplementLift.tiles_of_canonical_complement_lift`.  Restated from
`ComplementLift.counterexample_missing_inputs`: the wrong pure
combinatorial lift is excluded, so any general lift must use the
spectral-side data (here: the zero families and the variant family). -/
theorem regression_037_missing_inputs :
    ¬ ReflectDigit.Tiles ({0, 3, 7} : Finset (ZMod 9)) ∧
      ReflectDigit.Tiles
        (({0, 3, 7} : Finset (ZMod 9)).image
          (ReflectDigit.deleteDigit (p := 3) (n := 1) 0)) ∧
      Set.InjOn (ReflectDigit.deleteDigit (p := 3) (n := 1) 0)
        ↑({0, 3, 7} : Finset (ZMod 9)) ∧
      (¬ ∀ x₁ ∈ ({0, 3, 7} : Finset (ZMod 9)),
          ∀ x₂ ∈ ({0, 3, 7} : Finset (ZMod 9)),
          x₁.val % 3 ^ 0 = x₂.val % 3 ^ 0 →
          ReflectDigit.digitAt 3 0 x₁.val = ReflectDigit.digitAt 3 0 x₂.val) ∧
      ¬ ∃ T' : Finset (ZMod 3),
        (∀ z' : ZMod 3,
          ∃! a : (({0, 3, 7} : Finset (ZMod 9)).image
              (ReflectDigit.deleteDigit (p := 3) (n := 1) 0)) × T',
            a.1.val + a.2.val = z') ∧
        ∀ t' ∈ T', t' + (3 ^ 0 : ZMod 3) ∈ T' ∧ t' - (3 ^ 0 : ZMod 3) ∈ T' :=
  ComplementLift.counterexample_missing_inputs

/-- Regression (b), data shore `{0, 3, 6}` in the three-axis form with
trivial horizontal axes `m = k = 1`, `p = 3`, `B = 1` (so the ambient
third axis is `ZMod (3 ^ (1 + 1)) = ZMod 9`). -/
def exampleX : Finset (ZMod 1 × ZMod 1 × ZMod 9) :=
  ({0, 3, 6} : Finset (ZMod 9)).image fun a => ((0, 0, a) : ZMod 1 × ZMod 1 × ZMod 9)

/-- Regression (b), source shore `{0, 1, 2}`. -/
def exampleY : Finset (ZMod 1 × ZMod 1 × ZMod 9) :=
  ({0, 1, 2} : Finset (ZMod 9)).image fun a => ((0, 0, a) : ZMod 1 × ZMod 1 × ZMod 9)

theorem productChar_example (a b : ZMod 9) :
    productChar ((0, 0, a) : ZMod 1 × ZMod 1 × ZMod 9)
        ((0, 0, b) : ZMod 1 × ZMod 1 × ZMod 9)
      = ZMod.stdAddChar (a * b) := by
  simp [productChar]

/-- `1 + ζ₃ + ζ₃² = 0`, in `ZMod 9` character form. -/
theorem one_add_stdAddChar_three_add_six :
    (1 : ℂ) + ZMod.stdAddChar (3 : ZMod 9) + ZMod.stdAddChar (6 : ZMod 9)
      = 0 := by
  have e3 : ZMod.stdAddChar (3 : ZMod 9) = zeta 3 := by
    have h : (3 : ZMod 9) = ((3 : ℕ) : ZMod 9) := by norm_num
    rw [h, stdChar_natCast]
    have h2 := zeta_pow_mul_div (s := 3) (t := 3) (k := 1)
      (by norm_num) (by norm_num)
    simpa using h2
  have e6 : ZMod.stdAddChar (6 : ZMod 9) = zeta 3 ^ 2 := by
    have h : (6 : ZMod 9) = ((6 : ℕ) : ZMod 9) := by norm_num
    rw [h, stdChar_natCast]
    have h2 := zeta_pow_mul_div (s := 3) (t := 3) (k := 2)
      (by norm_num) (by norm_num)
    simpa using h2
  rw [e3, e6]
  have hω : zeta 3 ^ 3 = 1 := (zeta_primitive (by norm_num)).pow_eq_one
  have hne : zeta 3 ≠ 1 := (zeta_primitive (by norm_num)).ne_one (by norm_num)
  have hfac : (1 + zeta 3 + zeta 3 ^ 2) * (zeta 3 - 1) = 0 := by
    linear_combination hω
  rcases mul_eq_zero.mp hfac with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hne

/-- Regression (b): `({0,3,6}, {0,1,2})` is a true ordinary spectral
pair (direct Gram computation: for distinct `b, c ∈ {0,1,2}` the column
Gram is `1 + χ₉(3(c-b)) + χ₉(6(c-b)) = 1 + ζ₃^{±1} + ζ₃^{±2} = 0`). -/
theorem example_spectral_pair : IsSpectralPair exampleX exampleY := by
  classical
  constructor
  · decide
  · intro y hy z hz hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    have hbc : b ≠ c := fun e => hne (by rw [e])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
    unfold Selector.gram exampleX
    rw [Finset.sum_image (fun a _ a' _ h =>
      congrArg (fun w : ZMod 1 × ZMod 1 × ZMod 9 => w.2.2) h)]
    have hterm : ∀ a : ZMod 9,
        star (productChar ((0, 0, a) : ZMod 1 × ZMod 1 × ZMod 9)
            ((0, 0, b) : ZMod 1 × ZMod 1 × ZMod 9))
          * productChar ((0, 0, a) : ZMod 1 × ZMod 1 × ZMod 9)
              ((0, 0, c) : ZMod 1 × ZMod 1 × ZMod 9)
          = ZMod.stdAddChar ((c - b) * a) := by
      intro a
      rw [← productChar_example (c - b) a,
        char_symm (m := 1) (n := 1) (r := 3) (B := 2)
          ((0, 0, a) : ZMod 1 × ZMod 1 × ZMod 9)
          ((0, 0, b) : ZMod 1 × ZMod 1 × ZMod 9),
        char_symm (m := 1) (n := 1) (r := 3) (B := 2)
          ((0, 0, a) : ZMod 1 × ZMod 1 × ZMod 9)
          ((0, 0, c) : ZMod 1 × ZMod 1 × ZMod 9),
        star_char_mul_char (m := 1) (n := 1) (r := 3) (B := 2)]
      congr 1
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact absurd rfl hbc
    · simp only [Finset.sum_insert (by decide : (0 : ZMod 9) ∉ ({3, 6} : Finset (ZMod 9))),
        Finset.sum_insert (by decide : (3 : ZMod 9) ∉ ({6} : Finset (ZMod 9))),
        Finset.sum_singleton]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [show ((1 : ZMod 9) - 0) * 3 = 3 by decide,
        show ((1 : ZMod 9) - 0) * 6 = 6 by decide]
      linear_combination one_add_stdAddChar_three_add_six
    · simp only [Finset.sum_insert (by decide : (0 : ZMod 9) ∉ ({3, 6} : Finset (ZMod 9))),
        Finset.sum_insert (by decide : (3 : ZMod 9) ∉ ({6} : Finset (ZMod 9))),
        Finset.sum_singleton]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [show ((2 : ZMod 9) - 0) * 3 = 6 by decide,
        show ((2 : ZMod 9) - 0) * 6 = 3 by decide, ]
      linear_combination one_add_stdAddChar_three_add_six
    · simp only [Finset.sum_insert (by decide : (0 : ZMod 9) ∉ ({3, 6} : Finset (ZMod 9))),
        Finset.sum_insert (by decide : (3 : ZMod 9) ∉ ({6} : Finset (ZMod 9))),
        Finset.sum_singleton]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [show ((0 : ZMod 9) - 1) * 3 = 6 by decide,
        show ((0 : ZMod 9) - 1) * 6 = 3 by decide, ]
      linear_combination one_add_stdAddChar_three_add_six
    · exact absurd rfl hbc
    · simp only [Finset.sum_insert (by decide : (0 : ZMod 9) ∉ ({3, 6} : Finset (ZMod 9))),
        Finset.sum_insert (by decide : (3 : ZMod 9) ∉ ({6} : Finset (ZMod 9))),
        Finset.sum_singleton]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [show ((2 : ZMod 9) - 1) * 3 = 3 by decide,
        show ((2 : ZMod 9) - 1) * 6 = 6 by decide]
      linear_combination one_add_stdAddChar_three_add_six
    · simp only [Finset.sum_insert (by decide : (0 : ZMod 9) ∉ ({3, 6} : Finset (ZMod 9))),
        Finset.sum_insert (by decide : (3 : ZMod 9) ∉ ({6} : Finset (ZMod 9))),
        Finset.sum_singleton]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [show ((0 : ZMod 9) - 2) * 3 = 3 by decide,
        show ((0 : ZMod 9) - 2) * 6 = 6 by decide]
      linear_combination one_add_stdAddChar_three_add_six
    · simp only [Finset.sum_insert (by decide : (0 : ZMod 9) ∉ ({3, 6} : Finset (ZMod 9))),
        Finset.sum_insert (by decide : (3 : ZMod 9) ∉ ({6} : Finset (ZMod 9))),
        Finset.sum_singleton]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [show ((1 : ZMod 9) - 2) * 3 = 6 by decide,
        show ((1 : ZMod 9) - 2) * 6 = 3 by decide, ]
      linear_combination one_add_stdAddChar_three_add_six
    · exact absurd rfl hbc

/-- Every point of `exampleX` has deleted digit `0` at `d = 0`
(the units digits of `0, 3, 6` are all `0`), so the row zero family at
`d = 0` holds vacuously: no two rows have different `(low₀, dig₀)`. -/
theorem example_rowZeroFamily :
    RowZeroFamily (p := 3) (m := 1) (k := 1) (B := 1) 0 exampleX exampleY := by
  intro x₁ hx₁ x₂ hx₂ _ hpair
  exfalso
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
  apply hpair
  rcases ha with rfl | rfl | rfl <;> rcases ha' with rfl | rfl | rfl <;> decide

/-- The column zero family at `d = 0` for the example: every data fibre
is either empty or all of `exampleX` (all rows have `(low₀, dig₀) =
(0, 0)`), and the full fibre subtotal is the column Gram, which
vanishes by `example_spectral_pair`.  Hence deleting digit `0` is a
legal inactive cut for this pair in the sense of B1. -/
theorem example_colZeroFamily :
    ColZeroFamily (p := 3) (m := 1) (k := 1) (B := 1) 0 exampleX exampleY := by
  intro y₁ hy₁ y₂ hy₂ hne _ L i
  by_cases hLi : L = 0 ∧ i = 0
  · obtain ⟨rfl, rfl⟩ := hLi
    have hfiber : dataFiber (p := 3) (m := 1) (k := 1) (B := 1) 0 exampleX 0 0
        = exampleX := by
      ext x
      simp only [dataFiber, Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    rw [hfiber]
    have horth := example_spectral_pair.orthogonal y₁ hy₁ y₂ hy₂ hne
    unfold Selector.gram at horth
    exact horth
  · have hempty : dataFiber (p := 3) (m := 1) (k := 1) (B := 1) 0 exampleX L i
        = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [dataFiber, Finset.mem_filter] at hx
      obtain ⟨hxX, hlow, hdig⟩ := hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxX
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      apply hLi
      rcases ha with rfl | rfl | rfl <;>
        exact ⟨by rw [← hlow]; decide, by rw [← hdig]; decide⟩
    rw [hempty, Finset.sum_empty]

/-- Deleted image of `exampleX` at digit `0` is `{0, 1, 2}` in the
small group `ZMod 1 × ZMod 1 × ZMod 3`. -/
theorem example_deleted_image :
    exampleX.image (ReflectDigit.deleteAxis (p := 3) (m := 1) (k := 1) (B := 1) 0)
      = ({(0, 0, 0), (0, 0, 1), (0, 0, 2)} :
          Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))) := by
  decide

/-- The small complement `{(0,0,0)}` tiles the deleted image
`{0,1,2} ⊂ ZMod 3` (which is the whole small group), but it is **not**
invariant under the high shift `(0, 0, 3 ^ 0) = (0, 0, 1)`:
`(0,0,0) + (0,0,1) = (0,0,1) ∉ {(0,0,0)}`.  So hypothesis (iii) of
`ComplementLift.tiles_of_canonical_complement_lift` fails for this
legal spectral cut, while the original set still tiles
(`example_tiles`): shift-invariance of the small complement cannot be
required. -/
theorem example_small_complement_not_shift_invariant :
    (∀ z' : ZMod 1 × ZMod 1 × ZMod (3 ^ 1),
      ∃! a : (exampleX.image
          (ReflectDigit.deleteAxis (p := 3) (m := 1) (k := 1) (B := 1) 0)) ×
        ({(0, 0, 0)} : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))),
        a.1.val + a.2.val = z') ∧
    ¬ ∀ t' ∈ ({(0, 0, 0)} : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))),
      t' + (0, 0, (3 ^ 0 : ZMod (3 ^ 1))) ∈
          ({(0, 0, 0)} : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))) ∧
        t' - (0, 0, (3 ^ 0 : ZMod (3 ^ 1))) ∈
          ({(0, 0, 0)} : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))) := by
  constructor
  · intro z'
    have hz : z' ∈ exampleX.image
        (ReflectDigit.deleteAxis (p := 3) (m := 1) (k := 1) (B := 1) 0) := by
      rw [example_deleted_image]
      rcases (by decide : ∀ z' : ZMod 1 × ZMod 1 × ZMod (3 ^ 1),
          z' = (0, 0, 0) ∨ z' = (0, 0, 1) ∨ z' = (0, 0, 2)) z' with
        rfl | rfl | rfl <;> simp
    refine ⟨(⟨z', hz⟩, ⟨(0, 0, 0), Finset.mem_singleton_self _⟩), by simp, ?_⟩
    intro b hb
    have hb2 : b.2.val = (0, 0, 0) := Finset.mem_singleton.mp b.2.property
    apply Prod.ext
    · apply Subtype.ext
      show b.1.val = z'
      rw [hb2] at hb
      calc b.1.val = b.1.val + ((0, 0, 0) : ZMod 1 × ZMod 1 × ZMod (3 ^ 1)) := by
            ext <;> simp
        _ = z' := hb
    · exact Subtype.ext hb2
  · intro hinv
    have h := (hinv (0, 0, 0) (Finset.mem_singleton_self _)).1
    rw [Finset.mem_singleton] at h
    exact (by decide :
      ((0, 0, 0) : ZMod 1 × ZMod 1 × ZMod (3 ^ 1)) +
          (0, 0, (3 ^ 0 : ZMod (3 ^ 1)))
        ≠ ((0, 0, 0) : ZMod 1 × ZMod 1 × ZMod (3 ^ 1))) h

/-- The original `exampleX = {0, 3, 6}` tiles `ZMod 9` (three-axis form)
with complement `exampleY = {0, 1, 2}`, despite the small complement
above not being shift-invariant. -/
theorem example_tiles : ReflectDigit.Tiles exampleX := by
  apply ReflectDigit.tiles_of_bijective_sum (T := exampleY)
  decide

/-! ## B2. Pure marks of the variants: bucket coefficients

Pure marks are `PrefixRankNorm.PureMark` on the third axis:
`PureMark Z ℓ ↔ ∑ z ∈ Z, ζ_{p^ℓ} ^ z.2.2.val = 0`.  For a variant
level `ℓ > d`, grouping the moment by old bins `(L, i)` gives
(note-110 §5, note-118 §1)

`moment_σ(ℓ) = ∑_{L,i} ζ_{p^ℓ} ^ (L + σ L i * p^d) * A_{L,i}(ℓ)`,

where `A_{L,i}(ℓ) = bucketCoeff d X ℓ L i` is the bucket coefficient
`∑_{x ∈ bin (L,i)} ζ_{p^(ℓ-d)} ^ (high x)`, independent of `σ`.
The original moment at level `ℓ + 1` is
`∑_{L,i} ζ_{p^(ℓ+1)} ^ (L + i * p^d) * A_{L,i}(ℓ)` with the *same*
bucket coefficients.  A level `ℓ > d` is forced (marked for every
variant) iff all bucket coefficients vanish; levels `ℓ ≤ d` are
unchanged by every shift. -/

/-- Bucket coefficient at variant level `ℓ` for the old bin `(L, i)`:
the high-part character sum over the bin, at level `ℓ - d`. -/
noncomputable def bucketCoeff (d : ℕ)
    (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) (ℓ L i : ℕ) : ℂ :=
  ∑ x ∈ dataFiber d X L i, zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1))

/-- Pure mark in exponential form. -/
theorem pureMark_iff_sum_zeta {Z : Finset (G m k p B)} {ℓ : ℕ} :
    PureMark Z ℓ ↔ ∑ z ∈ Z, zeta (p ^ ℓ) ^ z.2.2.val = 0 := by
  unfold PureMark
  constructor <;> intro h <;> rw [← h]
  · exact Finset.sum_congr rfl fun z _ => (stdChar_natCast z.2.2.val).symm
  · exact Finset.sum_congr rfl fun z _ => stdChar_natCast z.2.2.val

/-- Reduce a congruence modulo `p ^ B` to one modulo `p ^ ℓ`, `ℓ ≤ B`. -/
theorem modEq_pow_of_le {a b ℓ : ℕ} (hℓ : ℓ ≤ B) (h : a ≡ b [MOD p ^ B]) :
    a ≡ b [MOD p ^ ℓ] := by
  have hdvd : p ^ ℓ ∣ p ^ B := pow_dvd_pow p hℓ
  show a % p ^ ℓ = b % p ^ ℓ
  rw [← Nat.mod_mod_of_dvd a hdvd, ← Nat.mod_mod_of_dvd b hdvd]
  exact congrArg (· % p ^ ℓ) h

/-- The shifted third coordinate, modulo `p ^ ℓ` for `ℓ ≤ B`, is
`low_d x + (high x + σ (bin x)) * p ^ d`. -/
theorem shifted_val_modEq (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) {ℓ : ℕ} (hℓ : ℓ ≤ B) :
    (shiftedPoint d σ x).2.2.val
      ≡ low d x + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d
        [MOD p ^ ℓ] := by
  apply modEq_pow_of_le hℓ
  have hcast : (((shiftedPoint d σ x).2.2.val : ℕ) : ZMod (p ^ B))
      = ((low d x + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d
          : ℕ) : ZMod (p ^ B)) := by
    unfold shiftedPoint ReflectDigit.deleteAxis ReflectDigit.deleteDigit
      ReflectDigit.deleteDigitNat low
    rw [ZMod.natCast_zmod_val]
    simp only [Prod.snd_add]
    push_cast
    ring
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

/-- Variant character term at level `ℓ` with `d ≤ ℓ ≤ B`, factored
through the bin phase and the high part. -/
theorem shifted_zeta_term (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) {ℓ : ℕ}
    (hdℓ : d ≤ ℓ) (hℓ : ℓ ≤ B) :
    zeta (p ^ ℓ) ^ (shiftedPoint d σ x).2.2.val
      = zeta (p ^ ℓ) ^ (low d x + σ (low d x) (dig d x) * p ^ d)
        * zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)) := by
  have hp0 : p ≠ 0 := NeZero.ne p
  rw [zeta_pow_modEq (pow_ne_zero ℓ hp0) (shifted_val_modEq hd σ x hℓ)]
  have hexp : low d x + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d
      = (low d x + σ (low d x) (dig d x) * p ^ d)
        + (x.2.2.val / p ^ (d + 1)) * p ^ d := by ring
  rw [hexp, pow_add]
  congr 1
  have h := zeta_pow_mul_div (s := p ^ (ℓ - d)) (t := p ^ d)
    (k := x.2.2.val / p ^ (d + 1)) (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)
  rwa [← pow_add, show ℓ - d + d = ℓ by omega] at h

/-- Original character term at level `ℓ + 1` with `d ≤ ℓ`, factored
through the same high part. -/
theorem original_zeta_term (x : ZMod m × ZMod k × ZMod (p ^ (B + 1)))
    {ℓ : ℕ} (hdℓ : d ≤ ℓ) :
    zeta (p ^ (ℓ + 1)) ^ x.2.2.val
      = zeta (p ^ (ℓ + 1)) ^ (low d x + dig d x * p ^ d)
        * zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)) := by
  have hp0 : p ≠ 0 := NeZero.ne p
  have hdecomp : x.2.2.val
      = (low d x + dig d x * p ^ d)
        + (x.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
    nat_decomp p d x.2.2.val
  nth_rewrite 1 [hdecomp]
  rw [pow_add]
  congr 1
  have h := zeta_pow_mul_div (s := p ^ (ℓ - d)) (t := p ^ (d + 1))
    (k := x.2.2.val / p ^ (d + 1)) (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)
  rwa [← pow_add, show ℓ - d + (d + 1) = ℓ + 1 by omega] at h

/-- Grouping a sum over `X` by old bins `(low_d, dig_d)`. -/
theorem sum_bin_grouping (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (F : ℕ → ℕ → ℂ) (G : (ZMod m × ZMod k × ZMod (p ^ (B + 1))) → ℂ) :
    (∑ x ∈ X, F (low d x) (dig d x) * G x)
      = ∑ L ∈ Finset.range (p ^ d), ∑ i ∈ Finset.range p,
          F L i * ∑ x ∈ dataFiber d X L i, G x := by
  classical
  have hp0 : 0 < p := NeZero.pos p
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x => (low d x, dig d x))
    (t := Finset.range (p ^ d) ×ˢ Finset.range p)
    (fun x _ => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp0 d)),
        Finset.mem_range.mpr ReflectDigit.digitAt_lt⟩),
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro L _
  apply Finset.sum_congr rfl
  intro i _
  have hfiber : X.filter (fun x => (low d x, dig d x) = (L, i))
      = dataFiber d X L i := by
    ext x
    simp [dataFiber, Prod.ext_iff]
  rw [hfiber, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [dataFiber, Finset.mem_filter] at hx
  rw [hx.2.1, hx.2.2]

/-- **Variant moment formula** at level `d ≤ ℓ ≤ B` (note-110 §5):
the moment is the bin-phase-weighted sum of the bucket coefficients;
only the phases depend on `σ`. -/
theorem variant_moment_eq (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ : ℕ} (hdℓ : d ≤ ℓ) (hℓ : ℓ ≤ B) :
    (∑ z ∈ shiftedVariant d σ X, zeta (p ^ ℓ) ^ z.2.2.val)
      = ∑ L ∈ Finset.range (p ^ d), ∑ i ∈ Finset.range p,
          zeta (p ^ ℓ) ^ (L + σ L i * p ^ d) * bucketCoeff d X ℓ L i := by
  classical
  show (∑ z ∈ X.image (shiftedPoint d σ), zeta (p ^ ℓ) ^ z.2.2.val) = _
  rw [Finset.sum_image (fun x hx x' hx' he =>
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
  rw [Finset.sum_congr rfl (fun x _ => shifted_zeta_term hd σ x hdℓ hℓ)]
  exact sum_bin_grouping X
    (fun L i => zeta (p ^ ℓ) ^ (L + σ L i * p ^ d))
    (fun x => zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)))

/-- **Original moment formula** at level `ℓ + 1`, `d ≤ ℓ`, with the
same bucket coefficients. -/
theorem original_moment_eq
    (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    {ℓ : ℕ} (hdℓ : d ≤ ℓ) :
    (∑ x ∈ X, zeta (p ^ (ℓ + 1)) ^ x.2.2.val)
      = ∑ L ∈ Finset.range (p ^ d), ∑ i ∈ Finset.range p,
          zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d) * bucketCoeff d X ℓ L i := by
  rw [Finset.sum_congr rfl (fun x _ => original_zeta_term x hdℓ)]
  exact sum_bin_grouping X
    (fun L i => zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d))
    (fun x => zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)))

/-- Bucket coefficients outside the bin range vanish (empty fibre). -/
theorem bucketCoeff_eq_zero_of_not_mem_range
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {ℓ L i : ℕ} (h : ¬ (L < p ^ d ∧ i < p)) :
    bucketCoeff d X ℓ L i = 0 := by
  have hempty : dataFiber d X L i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [dataFiber, Finset.mem_filter] at hx
    apply h
    rw [← hx.2.1, ← hx.2.2]
    exact ⟨Nat.mod_lt _ (pow_pos (NeZero.pos p) d), ReflectDigit.digitAt_lt⟩
  simp [bucketCoeff, hempty]

/-- **Levels `ℓ ≤ d` are unchanged by every shift**: the variant has a
pure mark at level `ℓ ≤ d` iff the original does (shifts are multiples
of `p ^ d`, invisible modulo `p ^ ℓ`). -/
theorem pureMark_variant_of_le (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ : ℕ} (hℓ : ℓ ≤ d) :
    PureMark (m := m) (n := k) (r := p) (B := B) (shiftedVariant d σ X) ℓ
      ↔ PureMark (m := m) (n := k) (r := p) (B := B + 1) X ℓ := by
  classical
  rw [pureMark_iff_sum_zeta, pureMark_iff_sum_zeta]
  have hterm : ∀ x ∈ X,
      zeta (p ^ ℓ) ^ (shiftedPoint d σ x).2.2.val
        = zeta (p ^ ℓ) ^ x.2.2.val := by
    intro x _
    apply zeta_pow_modEq (pow_ne_zero ℓ (NeZero.ne p))
    have h1 := shifted_val_modEq hd σ x (le_trans hℓ hd)
    have h2 : low d x + (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d
        ≡ low d x [MOD p ^ ℓ] := by
      have hdvd : p ^ ℓ ∣ (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d :=
        dvd_mul_of_dvd_right (pow_dvd_pow p hℓ) _
      have h0 : (x.2.2.val / p ^ (d + 1) + σ (low d x) (dig d x)) * p ^ d
          ≡ 0 [MOD p ^ ℓ] := Nat.modEq_zero_iff_dvd.mpr hdvd
      simpa using Nat.ModEq.add_left (low d x) h0
    have h3 : x.2.2.val ≡ low d x [MOD p ^ ℓ] := by
      have hdecomp : x.2.2.val
          = low d x + (dig d x + (x.2.2.val / p ^ (d + 1)) * p) * p ^ d := by
        calc x.2.2.val
            = low d x + dig d x * p ^ d
              + (x.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
              nat_decomp p d x.2.2.val
          _ = low d x + (dig d x + (x.2.2.val / p ^ (d + 1)) * p) * p ^ d := by
              rw [show p ^ (d + 1) = p ^ d * p from pow_succ p d]; ring
      rw [hdecomp]
      have hdvd : p ^ ℓ ∣ (dig d x + (x.2.2.val / p ^ (d + 1)) * p) * p ^ d :=
        dvd_mul_of_dvd_right (pow_dvd_pow p hℓ) _
      have h0 : (dig d x + (x.2.2.val / p ^ (d + 1)) * p) * p ^ d
          ≡ 0 [MOD p ^ ℓ] := Nat.modEq_zero_iff_dvd.mpr hdvd
      simpa using Nat.ModEq.add_left (low d x) h0
    exact h1.trans (h2.trans h3.symm)
  show (∑ z ∈ shiftedVariant d σ X, zeta (p ^ ℓ) ^ z.2.2.val) = 0 ↔ _
  rw [show shiftedVariant d σ X = X.image (shiftedPoint d σ) from rfl,
    Finset.sum_image (fun x hx x' hx' he =>
      hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he),
    Finset.sum_congr rfl hterm]

/-- **Forced direction**: if all bucket coefficients at level `ℓ`
(`d ≤ ℓ ≤ B`) vanish, every variant is marked at `ℓ`, and the
original is marked at `ℓ + 1`. -/
theorem pureMark_variant_of_bucket_eq_zero (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ : ℕ} (hdℓ : d ≤ ℓ) (hℓ : ℓ ≤ B)
    (hA : ∀ L i, bucketCoeff d X ℓ L i = 0) :
    PureMark (m := m) (n := k) (r := p) (B := B) (shiftedVariant d σ X) ℓ := by
  rw [pureMark_iff_sum_zeta, variant_moment_eq hd σ hinj hdℓ hℓ]
  simp [hA]

theorem pureMark_original_succ_of_bucket_eq_zero
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {ℓ : ℕ} (hdℓ : d ≤ ℓ)
    (hA : ∀ L i, bucketCoeff d X ℓ L i = 0) :
    PureMark (m := m) (n := k) (r := p) (B := B + 1) X (ℓ + 1) := by
  rw [pureMark_iff_sum_zeta, original_moment_eq X hdℓ]
  simp [hA]

/-- `ζ_{p^ℓ} ^ (p^a) ≠ 1` for `a < ℓ` and `p > 1`: its order is
`p ^ (ℓ - a) > 1`. -/
theorem zeta_pow_pow_ne_one (hp : 1 < p) {a ℓ : ℕ} (ha : a < ℓ) :
    zeta (p ^ ℓ) ^ (p ^ a) ≠ 1 := by
  intro h
  have hdvd : p ^ ℓ ∣ p ^ a :=
    ((zeta_primitive (pow_ne_zero ℓ (by omega : p ≠ 0))).pow_eq_one_iff_dvd
      (p ^ a)).mp h
  have hle : p ^ ℓ ≤ p ^ a :=
    Nat.le_of_dvd (pow_pos (by omega) a) hdvd
  have hlt : p ^ a < p ^ ℓ := pow_lt_pow_right₀ hp ha
  omega

/-- Update a shift function at a single old bin. -/
def updateShift (σ : ℕ → ℕ → ℕ) (L0 i0 c : ℕ) : ℕ → ℕ → ℕ :=
  fun L i => if L = L0 ∧ i = i0 then c else σ L i

theorem updateShift_self (σ : ℕ → ℕ → ℕ) (L0 i0 c : ℕ) :
    updateShift σ L0 i0 c L0 i0 = c := by
  simp [updateShift]

theorem updateShift_of_ne (σ : ℕ → ℕ → ℕ) {L0 i0 c L i : ℕ}
    (h : ¬ (L = L0 ∧ i = i0)) :
    updateShift σ L0 i0 c L i = σ L i := by
  simp [updateShift, h]

/-- Changing the shift at one bin changes the level-`ℓ` moment by the
single corresponding term. -/
theorem variant_moment_update_sub (hd : d ≤ B) (σ : ℕ → ℕ → ℕ)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ L0 i0 c : ℕ} (hdℓ : d ≤ ℓ) (hℓ : ℓ ≤ B)
    (hL0 : L0 < p ^ d) (hi0 : i0 < p) :
    (∑ z ∈ shiftedVariant d (updateShift σ L0 i0 c) X, zeta (p ^ ℓ) ^ z.2.2.val)
      - (∑ z ∈ shiftedVariant d σ X, zeta (p ^ ℓ) ^ z.2.2.val)
    = (zeta (p ^ ℓ) ^ (L0 + c * p ^ d)
        - zeta (p ^ ℓ) ^ (L0 + σ L0 i0 * p ^ d))
      * bucketCoeff d X ℓ L0 i0 := by
  classical
  rw [variant_moment_eq hd _ (hinj _) hdℓ hℓ,
    variant_moment_eq hd σ (hinj σ) hdℓ hℓ, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single L0]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
    · rw [updateShift_self]
      ring
    · intro i _ hii0
      rw [updateShift_of_ne σ (fun h => hii0 h.2)]
      simp
    · intro hi
      exact absurd (Finset.mem_range.mpr hi0) hi
  · intro L _ hLL0
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [updateShift_of_ne σ (fun h => hLL0 h.1)]
    simp
  · intro hL
    exact absurd (Finset.mem_range.mpr hL0) hL

/-- **Intersection characterization** (note-172 §2: "the intersection of
r pure zeros is precisely the packed original r zeros"): at a level
`d < ℓ ≤ B`, if *every* variant is marked then all bucket coefficients
vanish — vary the shift at a single bin by `1`.  Together with
`pureMark_variant_of_bucket_eq_zero`, forced marks are exactly the
bucket-vanishing levels. -/
theorem bucket_eq_zero_of_forall_variant_pureMark (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ : ℕ} (hdℓ : d < ℓ) (hℓ : ℓ ≤ B)
    (hmark : ∀ σ : ℕ → ℕ → ℕ,
      PureMark (m := m) (n := k) (r := p) (B := B) (shiftedVariant d σ X) ℓ) :
    ∀ L i, bucketCoeff d X ℓ L i = 0 := by
  intro L0 i0
  by_cases hrange : L0 < p ^ d ∧ i0 < p
  · obtain ⟨hL0, hi0⟩ := hrange
    have h0 : (∑ z ∈ shiftedVariant d (fun _ _ => 0) X,
        zeta (p ^ ℓ) ^ z.2.2.val) = 0 :=
      pureMark_iff_sum_zeta.mp (hmark _)
    have h1 : (∑ z ∈ shiftedVariant d (updateShift (fun _ _ => 0) L0 i0 1) X,
        zeta (p ^ ℓ) ^ z.2.2.val) = 0 :=
      pureMark_iff_sum_zeta.mp (hmark _)
    have hdiff := variant_moment_update_sub hd (fun _ _ => 0) hinj
      (le_of_lt hdℓ) hℓ hL0 hi0 (c := 1)
    rw [h1, h0, sub_zero] at hdiff
    have hfactor : zeta (p ^ ℓ) ^ (L0 + 1 * p ^ d)
          - zeta (p ^ ℓ) ^ (L0 + (fun _ _ => 0) L0 i0 * p ^ d)
        = zeta (p ^ ℓ) ^ L0 * (zeta (p ^ ℓ) ^ (p ^ d) - 1) := by
      simp only [one_mul, zero_mul, add_zero]
      rw [pow_add]
      ring
    rw [hfactor] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ (zeta_ne_zero _))
      · have hone : zeta (p ^ ℓ) ^ (p ^ d) = 1 := by
          have := sub_eq_zero.mp h
          simpa using this
        exact absurd hone (zeta_pow_pow_ne_one hp.one_lt hdℓ)
    · exact h
  · exact bucketCoeff_eq_zero_of_not_mem_range hrange

/-- **Digit-avoidance step** (note-110 §5 / note-118 §1, low-to-high):
at a non-forced level `d < ℓ ≤ B` (some bucket coefficient nonzero),
starting from any `σ` one can reach a shift `σ'` — either `σ` itself
or `σ` with one bin incremented by `p ^ (ℓ - 1 - d)`, so the new
shift digit is at the first available power — which is *not* marked at
level `ℓ`, while all levels `< ℓ` keep their mark status.  The
increment multiplies the level-`ℓ` bin phase by the primitive
`p`-th root `ζ_{p^ℓ} ^ (p ^ (ℓ-1)) ≠ 1`, so at most one of the two
choices cancels; at levels `ℓ' < ℓ` the same increment is invisible
(`p ^ ℓ' ∣ p ^ (ℓ-1)`), and at levels `ℓ' ≤ d` every shift is
invisible. -/
theorem exists_shift_avoid_level (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {ℓ : ℕ} (hdℓ : d < ℓ) (hℓ : ℓ ≤ B)
    (hA : ∃ L i, bucketCoeff d X ℓ L i ≠ 0) (σ : ℕ → ℕ → ℕ) :
    ∃ σ', ¬ PureMark (m := m) (n := k) (r := p) (B := B)
          (shiftedVariant d σ' X) ℓ
        ∧ ∀ ℓ' ≤ B, ℓ' < ℓ →
          (PureMark (m := m) (n := k) (r := p) (B := B)
              (shiftedVariant d σ' X) ℓ'
            ↔ PureMark (m := m) (n := k) (r := p) (B := B)
              (shiftedVariant d σ X) ℓ') := by
  classical
  obtain ⟨L0, i0, hA0⟩ := hA
  have hrange : L0 < p ^ d ∧ i0 < p := by
    by_contra h
    exact hA0 (bucketCoeff_eq_zero_of_not_mem_range h)
  obtain ⟨hL0, hi0⟩ := hrange
  by_cases hmark : PureMark (m := m) (n := k) (r := p) (B := B)
      (shiftedVariant d σ X) ℓ
  · -- Increment one bin by `p ^ (ℓ - 1 - d)`; the moment moves by a
    -- nonzero amount, so the new variant is unmarked at `ℓ`.
    refine ⟨updateShift σ L0 i0 (σ L0 i0 + p ^ (ℓ - 1 - d)), ?_, ?_⟩
    · intro hmark'
      have hmom : (∑ z ∈ shiftedVariant d σ X, zeta (p ^ ℓ) ^ z.2.2.val) = 0 :=
        pureMark_iff_sum_zeta.mp hmark
      have hmom' : (∑ z ∈ shiftedVariant d
            (updateShift σ L0 i0 (σ L0 i0 + p ^ (ℓ - 1 - d))) X,
            zeta (p ^ ℓ) ^ z.2.2.val) = 0 :=
        pureMark_iff_sum_zeta.mp hmark'
      have hdiff := variant_moment_update_sub hd σ hinj (le_of_lt hdℓ) hℓ
        hL0 hi0 (c := σ L0 i0 + p ^ (ℓ - 1 - d))
      rw [hmom', hmom, sub_zero] at hdiff
      have hinc : p ^ (ℓ - 1 - d) * p ^ d = p ^ (ℓ - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hfactor : zeta (p ^ ℓ) ^ (L0 + (σ L0 i0 + p ^ (ℓ - 1 - d)) * p ^ d)
            - zeta (p ^ ℓ) ^ (L0 + σ L0 i0 * p ^ d)
          = zeta (p ^ ℓ) ^ (L0 + σ L0 i0 * p ^ d)
            * (zeta (p ^ ℓ) ^ (p ^ (ℓ - 1)) - 1) := by
        have hexp : L0 + (σ L0 i0 + p ^ (ℓ - 1 - d)) * p ^ d
            = (L0 + σ L0 i0 * p ^ d) + p ^ (ℓ - 1) := by
          rw [add_mul, ← hinc]
          ring
        rw [hexp, pow_add]
        ring
      rw [hfactor] at hdiff
      rcases mul_eq_zero.mp hdiff.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h (pow_ne_zero _ (zeta_ne_zero _))
        · have hone : zeta (p ^ ℓ) ^ (p ^ (ℓ - 1)) = 1 := by
            have := sub_eq_zero.mp h
            simpa using this
          exact absurd hone (zeta_pow_pow_ne_one hp.one_lt (by omega))
      · exact hA0 h
    · intro ℓ' hℓ'B hℓ'ℓ
      by_cases hℓ'd : ℓ' ≤ d
      · rw [pureMark_variant_of_le hd _ (hinj _) hℓ'd,
          pureMark_variant_of_le hd σ (hinj σ) hℓ'd]
      · -- `d < ℓ' < ℓ`: the increment is invisible at level `ℓ'`.
        have hdℓ' : d ≤ ℓ' := by omega
        have hdiff := variant_moment_update_sub hd σ hinj hdℓ' hℓ'B
          hL0 hi0 (c := σ L0 i0 + p ^ (ℓ - 1 - d)) (ℓ := ℓ')
        have hphase : zeta (p ^ ℓ') ^ (L0 + (σ L0 i0 + p ^ (ℓ - 1 - d)) * p ^ d)
            = zeta (p ^ ℓ') ^ (L0 + σ L0 i0 * p ^ d) := by
          have hinc : p ^ (ℓ - 1 - d) * p ^ d = p ^ (ℓ - 1) := by
            rw [← pow_add]
            congr 1
            omega
          have hexp : L0 + (σ L0 i0 + p ^ (ℓ - 1 - d)) * p ^ d
              = (L0 + σ L0 i0 * p ^ d) + p ^ (ℓ - 1) := by
            rw [add_mul, ← hinc]
            ring
          rw [hexp, pow_add]
          have hone : zeta (p ^ ℓ') ^ (p ^ (ℓ - 1)) = 1 := by
            rw [(zeta_primitive (pow_ne_zero ℓ' hp.ne_zero)).pow_eq_one_iff_dvd]
            exact pow_dvd_pow p (by omega)
          rw [hone, mul_one]
        rw [hphase, sub_self, zero_mul, sub_eq_zero] at hdiff
        rw [pureMark_iff_sum_zeta, pureMark_iff_sum_zeta, hdiff]
  · exact ⟨σ, hmark, fun ℓ' _ _ => Iff.rfl⟩

/-- **No-accidental variant at levels above `d`** (low-to-high digit
avoidance): there is a shift whose pure marks at levels `d < ℓ ≤ B`
are exactly the forced (bucket-vanishing) levels. -/
theorem exists_shift_forced_levels (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))) :
    ∃ σ, ∀ ℓ, d < ℓ → ℓ ≤ B →
      (PureMark (m := m) (n := k) (r := p) (B := B) (shiftedVariant d σ X) ℓ
        ↔ ∀ L i, bucketCoeff d X ℓ L i = 0) := by
  have aux : ∀ t : ℕ, ∃ σ, ∀ ℓ, d < ℓ → ℓ ≤ d + t → ℓ ≤ B →
      (PureMark (m := m) (n := k) (r := p) (B := B) (shiftedVariant d σ X) ℓ
        ↔ ∀ L i, bucketCoeff d X ℓ L i = 0) := by
    intro t
    induction t with
    | zero =>
      exact ⟨fun _ _ => 0, fun ℓ h1 h2 _ => by omega⟩
    | succ t ih =>
      obtain ⟨σ, hσ⟩ := ih
      by_cases htop : d + t + 1 ≤ B
      · by_cases hA : ∀ L i, bucketCoeff d X (d + t + 1) L i = 0
        · refine ⟨σ, fun ℓ h1 h2 h3 => ?_⟩
          by_cases hℓ : ℓ = d + t + 1
          · subst hℓ
            exact ⟨fun _ => hA,
              fun _ => pureMark_variant_of_bucket_eq_zero hd σ (hinj σ)
                (by omega) htop hA⟩
          · exact hσ ℓ h1 (by omega) h3
        · push Not at hA
          obtain ⟨σ', hnotmark, hpreserve⟩ :=
            exists_shift_avoid_level hp hd hinj (ℓ := d + t + 1)
              (by omega) htop hA σ
          refine ⟨σ', fun ℓ h1 h2 h3 => ?_⟩
          by_cases hℓ : ℓ = d + t + 1
          · subst hℓ
            exact ⟨fun h => absurd h hnotmark, fun h => absurd h (by
              push Not
              exact hA)⟩
          · rw [hpreserve ℓ h3 (by omega)]
            exact hσ ℓ h1 (by omega) h3
      · refine ⟨σ, fun ℓ h1 h2 h3 => hσ ℓ h1 (by omega) h3⟩
  obtain ⟨σ, hσ⟩ := aux (B - d)
  exact ⟨σ, fun ℓ h1 h2 => hσ ℓ h1 (by omega) h2⟩

/-- Forced pure mark of the variant family at level `ℓ`: levels
`ℓ ≤ d` are the original marks; levels `ℓ > d` are forced iff all
bucket coefficients vanish. -/
def ForcedMark (d : ℕ)
    (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) (ℓ : ℕ) : Prop :=
  (ℓ ≤ d ∧ PureMark (m := m) (n := k) (r := p) (B := B + 1) X ℓ)
    ∨ (d < ℓ ∧ ∀ L i, bucketCoeff d X ℓ L i = 0)

/-- **B2, no-accidental variant**: some legal shift `σ` has pure marks
at levels `ℓ ≤ B` exactly the forced marks — no accidental pure zeros
(note-172 §2: "Choose shift digits low-to-high to avoid all other
candidate r zeros simultaneously"). -/
theorem exists_noAccidental_variant (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))) :
    ∃ σ, ∀ ℓ ≤ B,
      PureMark (m := m) (n := k) (r := p) (B := B) (shiftedVariant d σ X) ℓ
        ↔ ForcedMark d X ℓ := by
  obtain ⟨σ, hσ⟩ := exists_shift_forced_levels hp hd hinj
  refine ⟨σ, fun ℓ hℓ => ?_⟩
  by_cases hℓd : ℓ ≤ d
  · rw [pureMark_variant_of_le hd σ (hinj σ) hℓd]
    constructor
    · intro h
      exact Or.inl ⟨hℓd, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · omega
  · have hdℓ : d < ℓ := by omega
    rw [hσ ℓ hdℓ hℓ]
    constructor
    · intro h
      exact Or.inr ⟨hdℓ, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · exact h

/-- Geometric sum of a nontrivial ratio of `N`-th roots of unity. -/
theorem geom_sum_zeta_ratio_eq_zero {N a a0 : ℕ} (hN : N ≠ 0)
    (ha : a < N) (ha0 : a0 < N) (hne : a ≠ a0) :
    ∑ t ∈ Finset.range N, (zeta N ^ a * (zeta N ^ a0)⁻¹) ^ t = 0 := by
  set r := zeta N ^ a * (zeta N ^ a0)⁻¹ with hr
  have hr1 : r ≠ 1 := by
    intro h
    have hω : zeta N ^ a = zeta N ^ a0 := by
      have h2 := congrArg (· * zeta N ^ a0) h
      simp only [hr, one_mul] at h2
      rwa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero a0 (zeta_ne_zero N)),
        mul_one] at h2
    exact hne ((zeta_primitive hN).pow_inj ha ha0 hω)
  have hrN : r ^ N = 1 := by
    rw [hr, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N,
      mul_comm a0 N, pow_mul, pow_mul, (zeta_primitive hN).pow_eq_one,
      one_pow, one_pow, inv_one, mul_one]
  have h := geom_sum_mul r N
  rw [hrN, sub_self] at h
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hr1

/-- **Bucket coefficients of an original pure mark vanish**
(note-118 §1: "relative primitive cyclotomy … original pure order
`r^j` zero iff each bucket coefficient is zero").  If the original is
marked at level `ℓ + 1` with `d < ℓ`, then every bucket coefficient
at variant level `ℓ` is zero.  Proof by Galois averaging: conjugate
the moment by units `u_t = 1 + t * p ^ (ℓ - d)`, `t < p ^ (d + 1)`
(`PrefixRankNorm.conj_zero`), which fix the bucket coefficients and
multiply the `(L, i)` bin phase by `ζ_{p^(d+1)} ^ (t * (L + i p^d))`;
averaging over `t` against the inverse phase isolates one bin by
geometric-sum orthogonality. -/
theorem bucket_eq_zero_of_pureMark_succ (hp : p.Prime)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {ℓ : ℕ} (hdℓ : d < ℓ)
    (hmark : PureMark (m := m) (n := k) (r := p) (B := B + 1) X (ℓ + 1)) :
    ∀ L i, bucketCoeff d X ℓ L i = 0 := by
  classical
  intro L0 i0
  by_cases hrange : L0 < p ^ d ∧ i0 < p
  · obtain ⟨hL0, hi0⟩ := hrange
    set a0 := L0 + i0 * p ^ d with ha0def
    have ha0lt : a0 < p ^ (d + 1) := by
      calc a0 < p ^ d + i0 * p ^ d := by
            rw [ha0def]
            exact Nat.add_lt_add_right hL0 _
        _ = (i0 + 1) * p ^ d := by ring
        _ ≤ p * p ^ d := Nat.mul_le_mul_right _ hi0
        _ = p ^ (d + 1) := (pow_succ' p d).symm
    have ha_ne : ∀ L i, L < p ^ d → i < p → (L, i) ≠ (L0, i0) →
        L + i * p ^ d ≠ a0 := by
      intro L i hL hi hne heq
      apply hne
      have hmod : L = L0 := by
        have h := congrArg (· % p ^ d) heq
        simp only [ha0def, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hL0] at h
        exact h
      subst hmod
      have hii : i = i0 := by
        have h : i * p ^ d = i0 * p ^ d := by
          rw [ha0def] at heq
          omega
        exact Nat.mul_right_cancel (pow_pos hp.pos d) h
      rw [hii]
    -- Twisted moments vanish and have a bin expansion.
    have hsum0 : (∑ x ∈ X, zeta (p ^ (ℓ + 1)) ^ x.2.2.val) = 0 :=
      pureMark_iff_sum_zeta.mp hmark
    have htwist : ∀ t : ℕ,
        (∑ x ∈ X, zeta (p ^ (ℓ + 1)) ^ ((1 + t * p ^ (ℓ - d)) * x.2.2.val))
          = ∑ L ∈ Finset.range (p ^ d), ∑ i ∈ Finset.range p,
              (zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d)
                * zeta (p ^ (d + 1)) ^ (t * (L + i * p ^ d)))
              * bucketCoeff d X ℓ L i := by
      intro t
      have hterm : ∀ x ∈ X,
          zeta (p ^ (ℓ + 1)) ^ ((1 + t * p ^ (ℓ - d)) * x.2.2.val)
            = (zeta (p ^ (ℓ + 1)) ^ (low d x + dig d x * p ^ d)
                * zeta (p ^ (d + 1)) ^ (t * (low d x + dig d x * p ^ d)))
              * zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)) := by
        intro x _
        have hdecomp : x.2.2.val
            = (low d x + dig d x * p ^ d)
              + (x.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
          nat_decomp p d x.2.2.val
        have hexp : (1 + t * p ^ (ℓ - d)) * x.2.2.val
            = ((low d x + dig d x * p ^ d)
                + (t * (low d x + dig d x * p ^ d)) * p ^ (ℓ - d))
              + ((1 + t * p ^ (ℓ - d)) * (x.2.2.val / p ^ (d + 1)))
                * p ^ (d + 1) := by
          nth_rewrite 1 [hdecomp]
          ring
        rw [hexp, pow_add, pow_add]
        have hhigh : zeta (p ^ (ℓ + 1))
              ^ (((1 + t * p ^ (ℓ - d)) * (x.2.2.val / p ^ (d + 1)))
                * p ^ (d + 1))
            = zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)) := by
          have h := zeta_pow_mul_div (s := p ^ (ℓ - d)) (t := p ^ (d + 1))
            (k := (1 + t * p ^ (ℓ - d)) * (x.2.2.val / p ^ (d + 1)))
            (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)
          rw [← pow_add, show ℓ - d + (d + 1) = ℓ + 1 by omega] at h
          rw [h]
          apply zeta_pow_modEq (pow_ne_zero _ hp.ne_zero)
          have heq : (1 + t * p ^ (ℓ - d)) * (x.2.2.val / p ^ (d + 1))
              = (x.2.2.val / p ^ (d + 1))
                + (t * (x.2.2.val / p ^ (d + 1))) * p ^ (ℓ - d) := by ring
          rw [heq]
          show ((x.2.2.val / p ^ (d + 1))
              + (t * (x.2.2.val / p ^ (d + 1))) * p ^ (ℓ - d)) % p ^ (ℓ - d)
            = (x.2.2.val / p ^ (d + 1)) % p ^ (ℓ - d)
          rw [Nat.add_mul_mod_self_right]
        have hphase : zeta (p ^ (ℓ + 1))
              ^ ((t * (low d x + dig d x * p ^ d)) * p ^ (ℓ - d))
            = zeta (p ^ (d + 1)) ^ (t * (low d x + dig d x * p ^ d)) := by
          have h := zeta_pow_mul_div (s := p ^ (d + 1)) (t := p ^ (ℓ - d))
            (k := t * (low d x + dig d x * p ^ d))
            (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)
          rwa [← pow_add, show d + 1 + (ℓ - d) = ℓ + 1 by omega] at h
        rw [hhigh, hphase]
      rw [Finset.sum_congr rfl hterm]
      exact sum_bin_grouping X
        (fun L i => zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d)
          * zeta (p ^ (d + 1)) ^ (t * (L + i * p ^ d)))
        (fun x => zeta (p ^ (ℓ - d)) ^ (x.2.2.val / p ^ (d + 1)))
    have htwist0 : ∀ t : ℕ,
        (∑ L ∈ Finset.range (p ^ d), ∑ i ∈ Finset.range p,
            (zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d)
              * zeta (p ^ (d + 1)) ^ (t * (L + i * p ^ d)))
            * bucketCoeff d X ℓ L i) = 0 := by
      intro t
      rw [← htwist t]
      have hcop_p : Nat.Coprime (1 + t * p ^ (ℓ - d)) p := by
        apply Nat.coprime_of_mul_modEq_one 1
        rw [mul_one]
        have hdvd : p ∣ t * p ^ (ℓ - d) :=
          dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t
        exact ((Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mpr (by
          simpa using hdvd)).symm
      have hcop : Nat.Coprime (1 + t * p ^ (ℓ - d)) (p ^ (ℓ + 1)) :=
        (Nat.coprime_pow_right_iff (by omega) _ _).mpr hcop_p
      exact conj_zero (pow_pos hp.pos (ℓ + 1)) X (fun x => x.2.2.val)
        (zeta_primitive (pow_ne_zero _ hp.ne_zero)) hsum0 hcop
    -- Average over `t` against the inverse phase of bin `(L0, i0)`.
    have havg : (∑ t ∈ Finset.range (p ^ (d + 1)),
          (zeta (p ^ (d + 1)) ^ a0)⁻¹ ^ t
            * ∑ L ∈ Finset.range (p ^ d), ∑ i ∈ Finset.range p,
                (zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d)
                  * zeta (p ^ (d + 1)) ^ (t * (L + i * p ^ d)))
                * bucketCoeff d X ℓ L i) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [htwist0 t, mul_zero]
    have hterm : ∀ t L i,
        (zeta (p ^ (d + 1)) ^ a0)⁻¹ ^ t
            * ((zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d)
                * zeta (p ^ (d + 1)) ^ (t * (L + i * p ^ d)))
              * bucketCoeff d X ℓ L i)
          = (zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d) * bucketCoeff d X ℓ L i)
            * (zeta (p ^ (d + 1)) ^ (L + i * p ^ d)
                * (zeta (p ^ (d + 1)) ^ a0)⁻¹) ^ t := by
      intro t L i
      rw [mul_comm t (L + i * p ^ d), pow_mul]
      have h1 : ((zeta (p ^ (d + 1)) ^ a0)⁻¹) ^ t
            * (zeta (p ^ (d + 1)) ^ (L + i * p ^ d)) ^ t
          = (zeta (p ^ (d + 1)) ^ (L + i * p ^ d)
              * (zeta (p ^ (d + 1)) ^ a0)⁻¹) ^ t := by
        rw [← mul_pow, mul_comm]
      linear_combination
        (zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d) * bucketCoeff d X ℓ L i) * h1
    rw [Finset.sum_congr rfl (g := fun t =>
        ∑ L ∈ Finset.range (p ^ d), ∑ i ∈ Finset.range p,
          (zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d) * bucketCoeff d X ℓ L i)
            * (zeta (p ^ (d + 1)) ^ (L + i * p ^ d)
                * (zeta (p ^ (d + 1)) ^ a0)⁻¹) ^ t)
      (fun t _ => by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro L _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hterm t L i),
      Finset.sum_comm] at havg
    rw [Finset.sum_congr rfl (g := fun L =>
        ∑ i ∈ Finset.range p,
          (zeta (p ^ (ℓ + 1)) ^ (L + i * p ^ d) * bucketCoeff d X ℓ L i)
            * ∑ t ∈ Finset.range (p ^ (d + 1)),
                (zeta (p ^ (d + 1)) ^ (L + i * p ^ d)
                  * (zeta (p ^ (d + 1)) ^ a0)⁻¹) ^ t)
      (fun L _ => by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum])] at havg
    rw [Finset.sum_eq_single L0 (fun L hL hLL0 => by
        apply Finset.sum_eq_zero
        intro i hi
        rw [geom_sum_zeta_ratio_eq_zero (pow_ne_zero _ hp.ne_zero)
          (by
            calc L + i * p ^ d < p ^ d + i * p ^ d :=
                  Nat.add_lt_add_right (Finset.mem_range.mp hL) _
              _ = (i + 1) * p ^ d := by ring
              _ ≤ p * p ^ d :=
                  Nat.mul_le_mul_right _ (Finset.mem_range.mp hi)
              _ = p ^ (d + 1) := (pow_succ' p d).symm)
          ha0lt
          (ha_ne L i (Finset.mem_range.mp hL) (Finset.mem_range.mp hi)
            (fun h => hLL0 (Prod.mk.injEq .. |>.mp h).1)),
          mul_zero])
      (fun hL => absurd (Finset.mem_range.mpr hL0) hL),
      Finset.sum_eq_single i0 (fun i hi hii0 => by
        rw [geom_sum_zeta_ratio_eq_zero (pow_ne_zero _ hp.ne_zero)
          (by
            calc L0 + i * p ^ d < p ^ d + i * p ^ d :=
                  Nat.add_lt_add_right hL0 _
              _ = (i + 1) * p ^ d := by ring
              _ ≤ p * p ^ d :=
                  Nat.mul_le_mul_right _ (Finset.mem_range.mp hi)
              _ = p ^ (d + 1) := (pow_succ' p d).symm)
          ha0lt
          (ha_ne L0 i hL0 (Finset.mem_range.mp hi)
            (fun h => hii0 (Prod.mk.injEq .. |>.mp h).2)),
          mul_zero])
      (fun hi => absurd (Finset.mem_range.mpr hi0) hi)] at havg
    -- The surviving term is `ζ ^ a0 * A_{L0,i0} * p ^ (d+1) = 0`.
    have hgeom : (∑ t ∈ Finset.range (p ^ (d + 1)),
          (zeta (p ^ (d + 1)) ^ (L0 + i0 * p ^ d)
            * (zeta (p ^ (d + 1)) ^ a0)⁻¹) ^ t) = (p ^ (d + 1) : ℂ) := by
      rw [ha0def, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero _))]
      simp
    rw [hgeom] at havg
    rcases mul_eq_zero.mp havg with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ (zeta_ne_zero _))
      · exact h
    · exfalso
      have : (p ^ (d + 1) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero _ hp.ne_zero
      exact this h
  · exact bucketCoeff_eq_zero_of_not_mem_range hrange

/-- **Forced marks are the packed original marks** (note-172 §2,
note-118 §1): at levels `ℓ ≤ d` the forced mark is the original mark
at `ℓ`; at levels `d < ℓ` it is the original mark at `ℓ + 1`.  The
deleted original level is `d + 1`, which has no variant counterpart.
Combined with `exists_noAccidental_variant`, some legal variant has
pure marks exactly the original marks with `d + 1` deleted and higher
levels packed down by one. -/
theorem forcedMark_iff_packed (hp : p.Prime)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))} {ℓ : ℕ} :
    ForcedMark d X ℓ
      ↔ (ℓ ≤ d ∧ PureMark (m := m) (n := k) (r := p) (B := B + 1) X ℓ)
        ∨ (d < ℓ ∧ PureMark (m := m) (n := k) (r := p) (B := B + 1) X (ℓ + 1)) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1,
        pureMark_original_succ_of_bucket_eq_zero (le_of_lt h1) h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, bucket_eq_zero_of_pureMark_succ hp h1 h2⟩

/-- **B2 complete form**: under the true-cut hypotheses (spectral pair
+ zero families, giving injectivity of every shifted map by B1), some
legal variant `X_σ` has pure marks at levels `ℓ ≤ B` exactly the
packed original marks: `ℓ ≤ d` unchanged, `ℓ > d` corresponding to
the original level `ℓ + 1` (deleted level `d + 1` removed). -/
theorem exists_variant_packed_pureMarks (hp : p.Prime) (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hs : IsSpectralPair X Y) (hA : RowZeroFamily d X Y) :
    ∃ σ, ∀ ℓ ≤ B,
      PureMark (m := m) (n := k) (r := p) (B := B) (shiftedVariant d σ X) ℓ
        ↔ (ℓ ≤ d ∧ PureMark (m := m) (n := k) (r := p) (B := B + 1) X ℓ)
          ∨ (d < ℓ ∧ PureMark (m := m) (n := k) (r := p) (B := B + 1)
              X (ℓ + 1)) := by
  obtain ⟨σ, hσ⟩ := exists_noAccidental_variant hp hd
    (fun τ => injOn_shiftedPoint hd hs hA τ)
  exact ⟨σ, fun ℓ hℓ => (hσ ℓ hℓ).trans (forcedMark_iff_packed hp)⟩

/-! ## B3. Common canonical complement and target-dependent carry lift

Recursive input (explicit, from the lower-dimensional theorem): every
variant `X_σ` tiles the small group with a canonical complement
`F (pureMarks (X_σ) B)` determined by its pure list.  The horizontal
(`H`) marks entering the canonical complement are the same for all
variants — shifts do not touch the `H` coordinates
(`shiftedPoint_fst`, `shiftedPoint_snd`) — so they are absorbed into
the fixed function `F`.  What must be proved here, and is *not*
assumed, is that all variants share one complement: this follows from
B2 plus the canonical pure-mark budget.  Indeed every variant's pure
list contains the forced list, the no-accidental variant's list
*equals* the forced list, and if every variant has exactly `f` pure
marks (the budget supplied by canonical tiling downstairs, again an
explicit recursive input), then every variant's list equals the forced
list.  Hence `F` of that common list is a common complement.  Neither
"the variants already have the same complement" nor shift-invariance
of the small complement is assumed (the latter is false in general,
see regression (b)). -/

theorem shiftedPoint_fst (σ : ℕ → ℕ → ℕ)
    (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    (shiftedPoint d σ x).1 = x.1 := by
  simp [shiftedPoint, ReflectDigit.deleteAxis]

theorem shiftedPoint_snd (σ : ℕ → ℕ → ℕ)
    (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    (shiftedPoint d σ x).2.1 = x.2.1 := by
  simp [shiftedPoint, ReflectDigit.deleteAxis]

/-- The forced pure list in `[1, B]`. -/
noncomputable def forcedMarks (d : ℕ)
    (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) (B : ℕ) : Finset ℕ :=
  letI := Classical.decPred (ForcedMark d X)
  (Finset.Icc 1 B).filter (ForcedMark d X)

theorem mem_forcedMarks {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {ℓ : ℕ} :
    ℓ ∈ forcedMarks d X B ↔ (1 ≤ ℓ ∧ ℓ ≤ B) ∧ ForcedMark d X ℓ := by
  classical
  simp [forcedMarks, Finset.mem_Icc]

/-- **All variants share the forced pure list**, given the canonical
budget that every variant has exactly `f` pure marks in `[1, B]`
(recursive input from canonical tiling downstairs).  Forced marks are
in every variant; the no-accidental variant has no others; equal
cardinality then forces equality for every variant. -/
theorem pureMarks_variant_eq_forced (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {f : ℕ}
    (hbudget : ∀ σ : ℕ → ℕ → ℕ,
      (pureMarks (shiftedVariant d σ X) B).card = f)
    (σ : ℕ → ℕ → ℕ) :
    pureMarks (shiftedVariant d σ X) B = forcedMarks d X B := by
  classical
  obtain ⟨σ0, hσ0⟩ := exists_noAccidental_variant hp hd hinj
  have hforced_eq : forcedMarks d X B = pureMarks (shiftedVariant d σ0 X) B := by
    ext ℓ
    rw [mem_forcedMarks, mem_pureMarks]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, (hσ0 ℓ h2).mpr h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, (hσ0 ℓ h2).mp h3⟩
  have hsubset : forcedMarks d X B ⊆ pureMarks (shiftedVariant d σ X) B := by
    intro ℓ hℓ
    rw [mem_forcedMarks] at hℓ
    obtain ⟨⟨h1, h2⟩, h3⟩ := hℓ
    rw [mem_pureMarks]
    refine ⟨⟨h1, h2⟩, ?_⟩
    rcases h3 with ⟨hℓd, hmark⟩ | ⟨hdℓ, hbucket⟩
    · exact (pureMark_variant_of_le hd σ (hinj σ) hℓd).mpr hmark
    · exact pureMark_variant_of_bucket_eq_zero hd σ (hinj σ)
        (le_of_lt hdℓ) h2 hbucket
  have hcard : (pureMarks (shiftedVariant d σ X) B).card
      ≤ (forcedMarks d X B).card := by
    rw [hforced_eq, hbudget σ, hbudget σ0]
  exact (Finset.eq_of_subset_of_card_le hsubset hcard).symm

/-- **Common canonical complement for the whole variant family.**
Recursive input: a function `F` assigning to each pure list a
canonical complement, such that every variant tiles with
`F (pureMarks (X_σ) B)`; plus the budget that every variant has
exactly `f` pure marks.  Conclusion: one complement `T'` works for
all variants simultaneously. -/
theorem exists_common_complement (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {f : ℕ}
    (hbudget : ∀ σ : ℕ → ℕ → ℕ,
      (pureMarks (shiftedVariant d σ X) B).card = f)
    (F : Finset ℕ → Finset (ZMod m × ZMod k × ZMod (p ^ B)))
    (hcanon : ∀ σ : ℕ → ℕ → ℕ, ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : shiftedVariant d σ X × F (pureMarks (shiftedVariant d σ X) B),
        a.1.val + a.2.val = z') :
    ∀ σ : ℕ → ℕ → ℕ, ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : shiftedVariant d σ X × F (forcedMarks d X B),
        a.1.val + a.2.val = z' := by
  intro σ z'
  have h := hcanon σ z'
  rw [pureMarks_variant_eq_forced hp hd hinj hbudget σ] at h
  exact h

/-! ### Target-dependent carry data

For a fixed target `z` and old bin `(L, i)`, the lower complement is
dictated by the variant equation; `lowCarry` is the carry `κ` out of
the low prefix, `insertedDigit` is the deleted complement digit `b`
forced by `i + b + κ ≡ dig_d z (mod p)`, `digitCarry` is the carry
`λ` out of digit `d`, and `targetShift` is the legal shift
`σ_z(L, i) = λ - κ` (represented modulo `p ^ (B - d)` by
`λ + p ^ (B - d) - κ`) imposed on that bin for this target
(note-110 §5: "Impose actual legal suffix shift `λ - κ` on that
tested-shore bucket for the target"). -/

/-- Insert digit `j` at position `d` in the third axis. -/
def insertAxis (d j : ℕ) (w' : ZMod m × ZMod k × ZMod (p ^ B)) :
    ZMod m × ZMod k × ZMod (p ^ (B + 1)) :=
  (w'.1, w'.2.1, ReflectDigit.insertDigit d j w'.2.2)

theorem deleteAxis_insertAxis (hd : d ≤ B) {j : ℕ} (hj : j < p)
    (w' : ZMod m × ZMod k × ZMod (p ^ B)) :
    ReflectDigit.deleteAxis d (insertAxis d j w') = w' := by
  unfold insertAxis ReflectDigit.deleteAxis
  rw [ReflectDigit.deleteDigit_insertDigit hd hj]

theorem insertAxis_deleteAxis (hd : d ≤ B)
    (w : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    insertAxis d (dig d w) (ReflectDigit.deleteAxis d w) = w := by
  unfold insertAxis ReflectDigit.deleteAxis dig
  rw [ReflectDigit.insertDigit_deleteDigit hd]

/-- Carry `κ ∈ {0, 1}` out of the low prefix for bin low part `L`
against target `z`: if the complement low part `Lt` satisfies
`L + Lt ≡ low_d z (mod p^d)` with `Lt < p^d`, then
`L + Lt = low_d z + κ * p^d`. -/
def lowCarry (d : ℕ) (z : ZMod m × ZMod k × ZMod (p ^ (B + 1))) (L : ℕ) : ℕ :=
  if L ≤ low d z then 0 else 1

theorem lowCarry_le (z : ZMod m × ZMod k × ZMod (p ^ (B + 1))) (L : ℕ) :
    lowCarry d z L ≤ 1 := by
  unfold lowCarry
  split <;> omega

/-- The forced deleted complement digit `b` for bin `(L, i)` and
target `z`: `i + b + κ ≡ dig_d z (mod p)`, `b < p`. -/
def insertedDigit (d : ℕ) (z : ZMod m × ZMod k × ZMod (p ^ (B + 1)))
    (L i : ℕ) : ℕ :=
  if i + lowCarry d z L ≤ dig d z then dig d z - (i + lowCarry d z L)
  else dig d z + p - (i + lowCarry d z L)

/-- Carry `λ ∈ {0, 1}` out of digit `d`: `i + b + κ = dig_d z + p * λ`. -/
def digitCarry (d : ℕ) (z : ZMod m × ZMod k × ZMod (p ^ (B + 1)))
    (L i : ℕ) : ℕ :=
  if i + lowCarry d z L ≤ dig d z then 0 else 1

theorem digitCarry_le (z : ZMod m × ZMod k × ZMod (p ^ (B + 1))) (L i : ℕ) :
    digitCarry d z L i ≤ 1 := by
  unfold digitCarry
  split <;> omega

theorem insertedDigit_lt {z : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    {L i : ℕ} (hi : i < p) : insertedDigit d z L i < p := by
  have hdig : dig d z < p := ReflectDigit.digitAt_lt
  have hκ := lowCarry_le (d := d) z L
  unfold insertedDigit
  by_cases h : i + lowCarry d z L ≤ dig d z <;> simp [h] <;> omega

theorem digit_carry_eq {z : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    {L i : ℕ} (hi : i < p) :
    i + insertedDigit d z L i + lowCarry d z L
      = dig d z + p * digitCarry d z L i := by
  have hκ := lowCarry_le (d := d) z L
  unfold insertedDigit digitCarry
  by_cases h : i + lowCarry d z L ≤ dig d z <;> simp [h] <;> omega

/-- The target-dependent legal shift `σ_z(L, i) = λ - κ`, represented
as `λ + p ^ (B - d) - κ` so that `σ_z + κ = λ + p ^ (B - d)` exactly
and the shift `σ_z * p^d` agrees with `(λ - κ) * p^d` modulo `p^B`. -/
def targetShift (d B : ℕ) (z : ZMod m × ZMod k × ZMod (p ^ (B + 1)))
    (L i : ℕ) : ℕ :=
  digitCarry d z L i + p ^ (B - d) - lowCarry d z L

theorem targetShift_add_lowCarry
    (z : ZMod m × ZMod k × ZMod (p ^ (B + 1))) (L i : ℕ) :
    targetShift d B z L i + lowCarry d z L
      = digitCarry d z L i + p ^ (B - d) := by
  unfold targetShift
  have hκ := lowCarry_le (d := d) z L
  have hP : 1 ≤ p ^ (B - d) := pow_pos (NeZero.pos p) _
  omega

/-- Low-prefix carry equation: if `L + Lt ≡ low_d z (mod p^d)` with
both summands below `p^d`, then `L + Lt = low_d z + κ * p^d`. -/
theorem low_add_eq {z : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    {L Lt : ℕ} (hL : L < p ^ d) (hLt : Lt < p ^ d)
    (h : L + Lt ≡ low d z [MOD p ^ d]) :
    L + Lt = low d z + lowCarry d z L * p ^ d := by
  have hlow : low d z < p ^ d := Nat.mod_lt _ (pow_pos (NeZero.pos p) d)
  have h' : (L + Lt) % p ^ d = low d z := by
    have h2 := h
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt hlow] at h2
  have hpd : 0 < p ^ d := pow_pos (NeZero.pos p) d
  set k := (L + Lt) / p ^ d with hkdef
  have hk : L + Lt = low d z + k * p ^ d := by
    calc L + Lt = (L + Lt) % p ^ d + p ^ d * ((L + Lt) / p ^ d) :=
          (Nat.mod_add_div (L + Lt) (p ^ d)).symm
      _ = low d z + k * p ^ d := by rw [h', hkdef]; ring
  have hklt : k < 2 := by
    rw [hkdef]
    exact Nat.div_lt_of_lt_mul (by omega)
  by_cases hcase : L ≤ low d z <;> simp [lowCarry, hcase] <;>
    interval_cases k <;> omega

/-- Third-axis value of a sum, modulo the ambient order. -/
theorem val_add_modEq (x t : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    (x + t).2.2.val ≡ x.2.2.val + t.2.2.val [MOD p ^ (B + 1)] := by
  have hcast : (((x + t).2.2.val : ℕ) : ZMod (p ^ (B + 1)))
      = ((x.2.2.val + t.2.2.val : ℕ) : ZMod (p ^ (B + 1))) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    rfl
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

/-- Digit `d` depends only on the value modulo `p ^ (d + 1)`. -/
theorem digitAt_congr_modEq {v w : ℕ}
    (h : v ≡ w [MOD p ^ (d + 1)]) :
    ReflectDigit.digitAt p d v = ReflectDigit.digitAt p d w := by
  have hp0 : 0 < p := NeZero.pos p
  have key : ∀ u : ℕ, ReflectDigit.digitAt p d u = (u % p ^ (d + 1)) / p ^ d := by
    intro u
    set q := u / p ^ (d + 1) with hq
    set r := u % p ^ (d + 1) with hrdef
    have hr : r < p ^ (d + 1) := Nat.mod_lt _ (pow_pos hp0 _)
    have hu : u = r + q * p ^ (d + 1) := by
      have h := Nat.mod_add_div u (p ^ (d + 1))
      rw [← hrdef, ← hq] at h
      linear_combination -h
    have hmod : u % p ^ (d + 1) = r := by
      rw [hu, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : u / p ^ d = r / p ^ d + q * p := by
      rw [hu, show p ^ (d + 1) = p ^ d * p from pow_succ p d,
        show q * (p ^ d * p) = (q * p) * p ^ d by ring,
        Nat.add_mul_div_right _ _ (pow_pos hp0 d)]
    unfold ReflectDigit.digitAt
    rw [hdiv, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
        rwa [pow_succ] at hr))]
  rw [key v, key w, h]

/-- High-part congruence: if two numbers with the same low part below
`p ^ (d + 1)` are congruent modulo `p ^ (B + 1)`, their high parts
are congruent modulo `p ^ (B - d)`. -/
theorem high_modEq_of_val_modEq (hd : d ≤ B) {r H H' : ℕ}
    (h : r + H * p ^ (d + 1) ≡ r + H' * p ^ (d + 1) [MOD p ^ (B + 1)]) :
    H ≡ H' [MOD p ^ (B - d)] := by
  have h2 := Nat.ModEq.add_left_cancel' r h
  have hmod : p ^ (B + 1) = p ^ (B - d) * p ^ (d + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hmod] at h2
  exact Nat.ModEq.mul_right_cancel' (pow_ne_zero _ (NeZero.ne p)) h2

/-- **Carry identification, forward direction**: if `x + t = z`, then
the deleted digit of `t` is forced to be `insertedDigit` for the bin
of `x`, and the target-shifted variant point of `x` plus the deleted
`t` equals the deleted target.  This is the uniqueness half of the
carry lift: every original representation maps to a representation of
the deleted target in the `σ_z`-variant. -/
theorem dig_eq_insertedDigit_and_shifted_add (hd : d ≤ B)
    {x t z : ZMod m × ZMod k × ZMod (p ^ (B + 1))} (hsum : x + t = z) :
    dig d t = insertedDigit d z (low d x) (dig d x)
      ∧ shiftedPoint d (targetShift d B z) x + ReflectDigit.deleteAxis d t
          = ReflectDigit.deleteAxis d z := by
  classical
  have hp0 : 0 < p := NeZero.pos p
  have hi : dig d x < p := ReflectDigit.digitAt_lt
  have hj : dig d t < p := ReflectDigit.digitAt_lt
  have hdigz : dig d z < p := ReflectDigit.digitAt_lt
  have hL : low d x < p ^ d := Nat.mod_lt _ (pow_pos hp0 d)
  have hLt : low d t < p ^ d := Nat.mod_lt _ (pow_pos hp0 d)
  have hcongB : x.2.2.val + t.2.2.val ≡ z.2.2.val [MOD p ^ (B + 1)] := by
    have h := val_add_modEq x t
    rw [hsum] at h
    exact h.symm
  have hx_decomp : x.2.2.val
      = low d x + dig d x * p ^ d + (x.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
    nat_decomp p d x.2.2.val
  have ht_decomp : t.2.2.val
      = low d t + dig d t * p ^ d + (t.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
    nat_decomp p d t.2.2.val
  have hz_decomp : z.2.2.val
      = low d z + dig d z * p ^ d + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
    nat_decomp p d z.2.2.val
  have hS : (low d x + low d t) + (dig d x + dig d t) * p ^ d
        + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))) * p ^ (d + 1)
      ≡ low d z + dig d z * p ^ d + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1)
        [MOD p ^ (d + 1)] := by
    have hcong1 := modEq_pow_of_le (B := B + 1) (ℓ := d + 1) (by omega) hcongB
    have e1 : x.2.2.val + t.2.2.val
        = (low d x + low d t) + (dig d x + dig d t) * p ^ d
          + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1)))
            * p ^ (d + 1) := by
      linear_combination hx_decomp + ht_decomp
    rw [e1, hz_decomp] at hcong1
    exact hcong1
  -- Low-prefix carry.
  have hlow_cong : low d x + low d t ≡ low d z [MOD p ^ d] := by
    have h := modEq_pow_of_le (B := d + 1) (ℓ := d) (by omega) hS
    have eL : (low d x + low d t) + (dig d x + dig d t) * p ^ d
          + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))) * p ^ (d + 1)
        ≡ low d x + low d t [MOD p ^ d] := by
      have hdvd : p ^ d ∣ (dig d x + dig d t) * p ^ d
          + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1)))
            * p ^ (d + 1) :=
        dvd_add (dvd_mul_left _ _)
          (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _)
      have h0 := Nat.ModEq.add_left (low d x + low d t)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
      simpa [add_assoc] using h0
    have eR : low d z + dig d z * p ^ d + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1)
        ≡ low d z [MOD p ^ d] := by
      have hdvd : p ^ d ∣ dig d z * p ^ d
          + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
        dvd_add (dvd_mul_left _ _)
          (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _)
      have h0 := Nat.ModEq.add_left (low d z)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
      simpa [add_assoc] using h0
    exact eL.symm.trans (h.trans eR)
  have hlow_eq : low d x + low d t
      = low d z + lowCarry d z (low d x) * p ^ d :=
    low_add_eq hL hLt hlow_cong
  -- Digit carry congruence.
  have hdigit_cong : lowCarry d z (low d x) + dig d x + dig d t
      ≡ dig d z [MOD p] := by
    have hS2 : low d z
          + (lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
          + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))) * p ^ (d + 1)
        ≡ low d z + dig d z * p ^ d + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1)
          [MOD p ^ (d + 1)] := by
      have e : (low d x + low d t) + (dig d x + dig d t) * p ^ d
            + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1)))
              * p ^ (d + 1)
          = low d z
            + (lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
            + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1)))
              * p ^ (d + 1) := by
        linear_combination hlow_eq
      rw [e] at hS
      exact hS
    have h3 : (lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
          + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))) * p ^ (d + 1)
        ≡ dig d z * p ^ d + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1)
          [MOD p ^ (d + 1)] := by
      apply Nat.ModEq.add_left_cancel' (low d z)
      rw [show low d z + ((lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
            + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1)))
              * p ^ (d + 1))
          = low d z + (lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
            + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1)))
              * p ^ (d + 1) by ring,
        show low d z + (dig d z * p ^ d
            + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1))
          = low d z + dig d z * p ^ d
            + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1) by ring]
      exact hS2
    have eL : (lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
          + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))) * p ^ (d + 1)
        ≡ (lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
          [MOD p ^ (d + 1)] := by
      have hdvd : p ^ (d + 1) ∣
          ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))) * p ^ (d + 1) :=
        dvd_mul_left _ _
      simpa using Nat.ModEq.add_left
        ((lowCarry d z (low d x) + dig d x + dig d t) * p ^ d)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
    have eR : dig d z * p ^ d + (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1)
        ≡ dig d z * p ^ d [MOD p ^ (d + 1)] := by
      have hdvd : p ^ (d + 1) ∣ (z.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
        dvd_mul_left _ _
      simpa using Nat.ModEq.add_left (dig d z * p ^ d)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
    have h4 : (lowCarry d z (low d x) + dig d x + dig d t) * p ^ d
        ≡ dig d z * p ^ d [MOD p ^ (d + 1)] :=
      eL.symm.trans (h3.trans eR)
    rw [show p ^ (d + 1) = p * p ^ d from pow_succ' p d] at h4
    exact Nat.ModEq.mul_right_cancel' (pow_ne_zero d hp0.ne') h4
  have hκ := lowCarry_le (d := d) z (low d x)
  have hdigit_cases : lowCarry d z (low d x) + dig d x + dig d t = dig d z
      ∨ lowCarry d z (low d x) + dig d x + dig d t = dig d z + p := by
    have hmod : (lowCarry d z (low d x) + dig d x + dig d t) % p = dig d z := by
      have h2 := hdigit_cong
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt hdigz] at h2
    set C := lowCarry d z (low d x) + dig d x + dig d t with hCdef
    set k := C / p with hkdef
    have hC : C = dig d z + k * p := by
      calc C = C % p + p * (C / p) := (Nat.mod_add_div C p).symm
        _ = dig d z + k * p := by rw [hmod, hkdef]; ring
    have hklt : k < 2 := by
      rw [hkdef]
      exact Nat.div_lt_of_lt_mul (by
        rw [hCdef]
        omega)
    interval_cases k
    · left
      omega
    · right
      omega
  have hdig_eq : dig d t = insertedDigit d z (low d x) (dig d x) := by
    unfold insertedDigit
    by_cases hcase : dig d x + lowCarry d z (low d x) ≤ dig d z <;>
      simp [hcase] <;> omega
  have hdigit_eq : dig d x + dig d t + lowCarry d z (low d x)
      = dig d z + p * digitCarry d z (low d x) (dig d x) := by
    have h := digit_carry_eq (d := d) (z := z) (L := low d x) hi
    rw [← hdig_eq] at h
    exact h
  -- High-part congruence.
  have hhigh_cong : (x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))
        + digitCarry d z (low d x) (dig d x)
      ≡ z.2.2.val / p ^ (d + 1) [MOD p ^ (B - d)] := by
    have e : x.2.2.val + t.2.2.val
        = low d z + dig d z * p ^ d
          + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))
              + digitCarry d z (low d x) (dig d x)) * p ^ (d + 1) := by
      linear_combination hx_decomp + ht_decomp + hlow_eq + p ^ d * hdigit_eq
    rw [e, hz_decomp] at hcongB
    exact high_modEq_of_val_modEq hd hcongB
  -- Third coordinate of the variant equation.
  have hthird : (shiftedPoint d (targetShift d B z) x
        + ReflectDigit.deleteAxis d t).2.2
      = (ReflectDigit.deleteAxis d z).2.2 := by
    have hcong_cast : (low d x + (x.2.2.val / p ^ (d + 1)) * p ^ d
          + targetShift d B z (low d x) (dig d x) * p ^ d)
        + (low d t + (t.2.2.val / p ^ (d + 1)) * p ^ d)
      ≡ low d z + (z.2.2.val / p ^ (d + 1)) * p ^ d [MOD p ^ B] := by
      have hσ := targetShift_add_lowCarry (d := d) (B := B) z (low d x) (dig d x)
      have e : (low d x + (x.2.2.val / p ^ (d + 1)) * p ^ d
            + targetShift d B z (low d x) (dig d x) * p ^ d)
          + (low d t + (t.2.2.val / p ^ (d + 1)) * p ^ d)
        = (low d z + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))
              + digitCarry d z (low d x) (dig d x)) * p ^ d) + p ^ B := by
        have hP : p ^ (B - d) * p ^ d = p ^ B := by
          rw [← pow_add]
          congr 1
          omega
        linear_combination hlow_eq + p ^ d * hσ + hP
      rw [e]
      have hmul : ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))
            + digitCarry d z (low d x) (dig d x)) * p ^ d
          ≡ (z.2.2.val / p ^ (d + 1)) * p ^ d [MOD p ^ B] := by
        have h := hhigh_cong.mul_right' (p ^ d)
        rwa [← pow_add, show B - d + d = B by omega] at h
      have h1 : (low d z + ((x.2.2.val / p ^ (d + 1))
              + (t.2.2.val / p ^ (d + 1))
              + digitCarry d z (low d x) (dig d x)) * p ^ d) + p ^ B
          ≡ low d z + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))
              + digitCarry d z (low d x) (dig d x)) * p ^ d [MOD p ^ B] := by
        show ((low d z + ((x.2.2.val / p ^ (d + 1))
              + (t.2.2.val / p ^ (d + 1))
              + digitCarry d z (low d x) (dig d x)) * p ^ d) + p ^ B) % p ^ B
          = (low d z + ((x.2.2.val / p ^ (d + 1)) + (t.2.2.val / p ^ (d + 1))
              + digitCarry d z (low d x) (dig d x)) * p ^ d) % p ^ B
        rw [Nat.add_mod_right]
      exact h1.trans (Nat.ModEq.add_left (low d z) hmul)
    have hcast : (((low d x + (x.2.2.val / p ^ (d + 1)) * p ^ d
            + targetShift d B z (low d x) (dig d x) * p ^ d)
          + (low d t + (t.2.2.val / p ^ (d + 1)) * p ^ d) : ℕ) : ZMod (p ^ B))
        = ((low d z + (z.2.2.val / p ^ (d + 1)) * p ^ d : ℕ) : ZMod (p ^ B)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong_cast
    simp only [Prod.snd_add, shiftedPoint, ReflectDigit.deleteAxis,
      ReflectDigit.deleteDigit, ReflectDigit.deleteDigitNat, low]
    unfold low at hcast
    push_cast at hcast ⊢
    linear_combination hcast
  refine ⟨hdig_eq, Prod.ext ?_ (Prod.ext ?_ hthird)⟩
  · have h1 := congrArg Prod.fst hsum
    simp only [Prod.fst_add] at h1 ⊢
    rw [shiftedPoint_fst]
    exact h1
  · have h2 := congrArg (fun w : ZMod m × ZMod k × ZMod (p ^ (B + 1)) => w.2.1)
      hsum
    simp only [Prod.snd_add] at h2
    show (shiftedPoint d (targetShift d B z) x).2.1
        + (ReflectDigit.deleteAxis d t).2.1
      = (ReflectDigit.deleteAxis d z).2.1
    rw [shiftedPoint_snd]
    exact h2

/-- **Carry identification, reverse direction**: if the target-shifted
variant point of `x` plus a small complement point `t'` equals the
deleted target, then inserting the forced digit into `t'` gives an
original representation `x + t = z`.  This is the existence half of
the carry lift. -/
theorem add_insertAxis_eq_of_variant_eq (hd : d ≤ B)
    {x z : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    {t' : ZMod m × ZMod k × ZMod (p ^ B)}
    (hvar : shiftedPoint d (targetShift d B z) x + t'
      = ReflectDigit.deleteAxis d z) :
    x + insertAxis d (insertedDigit d z (low d x) (dig d x)) t' = z := by
  classical
  have hp0 : 0 < p := NeZero.pos p
  have hi : dig d x < p := ReflectDigit.digitAt_lt
  have hb : insertedDigit d z (low d x) (dig d x) < p := insertedDigit_lt hi
  set t := insertAxis d (insertedDigit d z (low d x) (dig d x)) t' with htdef
  have hdel_t : ReflectDigit.deleteAxis d t = t' :=
    deleteAxis_insertAxis hd hb t'
  have hdig_t : dig d t = insertedDigit d z (low d x) (dig d x) :=
    ReflectDigit.digitAt_insertDigit_val hd hb t'.2.2
  have ht_decomp : t.2.2.val
      = t'.2.2.val % p ^ d + insertedDigit d z (low d x) (dig d x) * p ^ d
        + (t'.2.2.val / p ^ d) * p ^ (d + 1) := by
    show (ReflectDigit.insertDigit d (insertedDigit d z (low d x) (dig d x))
        t'.2.2).val = _
    rw [ReflectDigit.insertDigit_val hd hb]
    rfl
  have hx_decomp : x.2.2.val
      = low d x + dig d x * p ^ d + (x.2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
    nat_decomp p d x.2.2.val
  have hL : low d x < p ^ d := Nat.mod_lt _ (pow_pos hp0 d)
  have hLt' : t'.2.2.val % p ^ d < p ^ d := Nat.mod_lt _ (pow_pos hp0 d)
  -- Variant equation at the level of third-coordinate values.
  have hcongB : (shiftedPoint d (targetShift d B z) x).2.2.val + t'.2.2.val
      ≡ (ReflectDigit.deleteAxis d z).2.2.val [MOD p ^ B] := by
    have hthird := congrArg (fun w : ZMod m × ZMod k × ZMod (p ^ B) => w.2.2)
      hvar
    have hcast : (((shiftedPoint d (targetShift d B z) x).2.2.val
          + t'.2.2.val : ℕ) : ZMod (p ^ B))
        = (((ReflectDigit.deleteAxis d z).2.2.val : ℕ) : ZMod (p ^ B)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      exact hthird
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hdelz_val : (ReflectDigit.deleteAxis d z).2.2.val
      = low d z + (z.2.2.val / p ^ (d + 1)) * p ^ d := by
    show (ReflectDigit.deleteDigit d z.2.2).val = _
    rw [ReflectDigit.deleteDigit_val hd]
    rfl
  -- Low-prefix carry from the variant equation modulo `p^d`.
  have hlow_cong : low d x + t'.2.2.val % p ^ d ≡ low d z [MOD p ^ d] := by
    have h := modEq_pow_of_le (ℓ := d) hd hcongB
    have e1 : (shiftedPoint d (targetShift d B z) x).2.2.val
        ≡ low d x [MOD p ^ d] := by
      have h2 := shifted_val_modEq hd (targetShift d B z) x (ℓ := d) hd
      have hdvd : p ^ d ∣ ((x.2.2.val / p ^ (d + 1))
          + targetShift d B z (low d x) (dig d x)) * p ^ d :=
        dvd_mul_left _ _
      have h0 := Nat.ModEq.add_left (low d x)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
      exact h2.trans (by simpa using h0)
    have e2 : t'.2.2.val ≡ t'.2.2.val % p ^ d [MOD p ^ d] := by
      conv_lhs => rw [← Nat.mod_add_div t'.2.2.val (p ^ d)]
      have hdvd : p ^ d ∣ p ^ d * (t'.2.2.val / p ^ d) := dvd_mul_right _ _
      simpa using Nat.ModEq.add_left (t'.2.2.val % p ^ d)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
    have e3 : (ReflectDigit.deleteAxis d z).2.2.val ≡ low d z [MOD p ^ d] := by
      rw [hdelz_val]
      have hdvd : p ^ d ∣ (z.2.2.val / p ^ (d + 1)) * p ^ d :=
        dvd_mul_left _ _
      simpa using Nat.ModEq.add_left (low d z)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
    exact (e1.add e2).symm.trans (h.trans e3)
  have hlow_eq : low d x + t'.2.2.val % p ^ d
      = low d z + lowCarry d z (low d x) * p ^ d :=
    low_add_eq hL hLt' hlow_cong
  have hdigit_eq : dig d x + insertedDigit d z (low d x) (dig d x)
        + lowCarry d z (low d x)
      = dig d z + p * digitCarry d z (low d x) (dig d x) :=
    digit_carry_eq hi
  -- Exact sum identity.
  have hS : x.2.2.val + t.2.2.val
      = low d z + dig d z * p ^ d
        + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
            + digitCarry d z (low d x) (dig d x)) * p ^ (d + 1) := by
    linear_combination hx_decomp + ht_decomp + hlow_eq + p ^ d * hdigit_eq
  -- Deleted digit of the sum.
  have hdig_sum : dig d (x + t) = dig d z := by
    have hcong : (x + t).2.2.val ≡ low d z + dig d z * p ^ d
        [MOD p ^ (d + 1)] := by
      have h1 := modEq_pow_of_le (B := B + 1) (ℓ := d + 1) (by omega)
        (val_add_modEq x t)
      rw [hS] at h1
      have hdvd : p ^ (d + 1) ∣ ((x.2.2.val / p ^ (d + 1))
            + (t'.2.2.val / p ^ d)
            + digitCarry d z (low d x) (dig d x)) * p ^ (d + 1) :=
        dvd_mul_left _ _
      have h0 := Nat.ModEq.add_left (low d z + dig d z * p ^ d)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
      exact h1.trans (by simpa [add_assoc] using h0)
    have h := digitAt_congr_modEq (d := d) hcong
    have hdigz : dig d z < p := ReflectDigit.digitAt_lt
    have hlowz : low d z < p ^ d := Nat.mod_lt _ (pow_pos hp0 d)
    have hval : ReflectDigit.digitAt p d (low d z + dig d z * p ^ d)
        = dig d z := by
      unfold ReflectDigit.digitAt
      rw [Nat.add_mul_div_right _ _ (pow_pos hp0 d),
        Nat.div_eq_of_lt hlowz, zero_add, Nat.mod_eq_of_lt hdigz]
    rw [hval] at h
    exact h
  have hlow_sum : low d (x + t) = low d z := by
    have hcong : (x + t).2.2.val ≡ low d z + dig d z * p ^ d
        [MOD p ^ (d + 1)] := by
      have h1 := modEq_pow_of_le (B := B + 1) (ℓ := d + 1) (by omega)
        (val_add_modEq x t)
      rw [hS] at h1
      have hdvd : p ^ (d + 1) ∣ ((x.2.2.val / p ^ (d + 1))
            + (t'.2.2.val / p ^ d)
            + digitCarry d z (low d x) (dig d x)) * p ^ (d + 1) :=
        dvd_mul_left _ _
      have h0 := Nat.ModEq.add_left (low d z + dig d z * p ^ d)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
      exact h1.trans (by simpa [add_assoc] using h0)
    have h := modEq_pow_of_le (B := d + 1) (ℓ := d) (by omega) hcong
    have hlowz : low d z < p ^ d := Nat.mod_lt _ (pow_pos hp0 d)
    have e : low d z + dig d z * p ^ d ≡ low d z [MOD p ^ d] := by
      have hdvd : p ^ d ∣ dig d z * p ^ d := dvd_mul_left _ _
      simpa using Nat.ModEq.add_left (low d z)
        (Nat.modEq_zero_iff_dvd.mpr hdvd)
    have h2 := h.trans e
    unfold Nat.ModEq at h2
    rw [Nat.mod_eq_of_lt hlowz] at h2
    exact h2
  -- High-part congruence from the variant equation.
  have hhigh_cong : (x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
        + digitCarry d z (low d x) (dig d x)
      ≡ z.2.2.val / p ^ (d + 1) [MOD p ^ (B - d)] := by
    have hshift_val := shifted_val_modEq hd (targetShift d B z) x (le_refl B)
    have ht'_val : t'.2.2.val
        = t'.2.2.val % p ^ d + (t'.2.2.val / p ^ d) * p ^ d := by
      calc t'.2.2.val = t'.2.2.val % p ^ d + p ^ d * (t'.2.2.val / p ^ d) :=
            (Nat.mod_add_div t'.2.2.val (p ^ d)).symm
        _ = t'.2.2.val % p ^ d + (t'.2.2.val / p ^ d) * p ^ d := by ring
    have hcong : low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
            + digitCarry d z (low d x) (dig d x)) * p ^ d
        ≡ low d z + (z.2.2.val / p ^ (d + 1)) * p ^ d [MOD p ^ B] := by
      have hσ := targetShift_add_lowCarry (d := d) (B := B) z (low d x)
        (dig d x)
      have e : (low d x + ((x.2.2.val / p ^ (d + 1))
              + targetShift d B z (low d x) (dig d x)) * p ^ d)
            + (t'.2.2.val % p ^ d + (t'.2.2.val / p ^ d) * p ^ d)
          = (low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
              + digitCarry d z (low d x) (dig d x)) * p ^ d) + p ^ B := by
        have hP : p ^ (B - d) * p ^ d = p ^ B := by
          rw [← pow_add]
          congr 1
          omega
        linear_combination hlow_eq + p ^ d * hσ + hP
      have h1 : (shiftedPoint d (targetShift d B z) x).2.2.val + t'.2.2.val
          ≡ low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
              + digitCarry d z (low d x) (dig d x)) * p ^ d [MOD p ^ B] := by
        have h2 := hshift_val.add (Nat.ModEq.refl (a := t'.2.2.val))
        have e2 : (low d x + ((x.2.2.val / p ^ (d + 1))
                + targetShift d B z (low d x) (dig d x)) * p ^ d) + t'.2.2.val
            = (low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
                + digitCarry d z (low d x) (dig d x)) * p ^ d) + p ^ B := by
          nth_rewrite 1 [ht'_val]
          have hP : p ^ (B - d) * p ^ d = p ^ B := by
            rw [← pow_add]
            congr 1
            omega
          linear_combination hlow_eq + p ^ d * hσ + hP
        rw [e2] at h2
        have h3 : (low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
                + digitCarry d z (low d x) (dig d x)) * p ^ d) + p ^ B
            ≡ low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
                + digitCarry d z (low d x) (dig d x)) * p ^ d [MOD p ^ B] := by
          show ((low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
                + digitCarry d z (low d x) (dig d x)) * p ^ d) + p ^ B) % p ^ B
            = (low d z + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
                + digitCarry d z (low d x) (dig d x)) * p ^ d) % p ^ B
          rw [Nat.add_mod_right]
        exact h2.trans h3
      rw [hdelz_val] at hcongB
      exact h1.symm.trans hcongB
    have h3 := Nat.ModEq.add_left_cancel' (low d z) hcong
    have hmod : p ^ B = p ^ (B - d) * p ^ d := by
      rw [← pow_add]
      congr 1
      omega
    exact Nat.ModEq.mul_right_cancel' (pow_ne_zero d hp0.ne') (by
      rwa [← hmod])
  -- Deleted image of the sum.
  have hdel_sum : ReflectDigit.deleteAxis d (x + t)
      = ReflectDigit.deleteAxis d z := by
    have hH_cong : (x + t).2.2.val / p ^ (d + 1)
        ≡ (x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
            + digitCarry d z (low d x) (dig d x) [MOD p ^ (B - d)] := by
      have hval_decomp : (x + t).2.2.val
          = low d z + dig d z * p ^ d
            + ((x + t).2.2.val / p ^ (d + 1)) * p ^ (d + 1) := by
        have h : (x + t).2.2.val
            = low d (x + t) + dig d (x + t) * p ^ d
              + ((x + t).2.2.val / p ^ (d + 1)) * p ^ (d + 1) :=
          nat_decomp p d (x + t).2.2.val
        rw [hlow_sum, hdig_sum] at h
        exact h
      have hcong : low d z + dig d z * p ^ d
            + ((x + t).2.2.val / p ^ (d + 1)) * p ^ (d + 1)
          ≡ low d z + dig d z * p ^ d
            + ((x.2.2.val / p ^ (d + 1)) + (t'.2.2.val / p ^ d)
                + digitCarry d z (low d x) (dig d x)) * p ^ (d + 1)
            [MOD p ^ (B + 1)] := by
        rw [← hval_decomp, ← hS]
        exact val_add_modEq x t
      exact high_modEq_of_val_modEq hd hcong
    have hthird : (ReflectDigit.deleteAxis d (x + t)).2.2
        = (ReflectDigit.deleteAxis d z).2.2 := by
      have hcong_cast : low d z + ((x + t).2.2.val / p ^ (d + 1)) * p ^ d
          ≡ low d z + (z.2.2.val / p ^ (d + 1)) * p ^ d [MOD p ^ B] := by
        have hmul := (hH_cong.trans hhigh_cong).mul_right' (p ^ d)
        rw [← pow_add, show B - d + d = B by omega] at hmul
        exact Nat.ModEq.add_left (low d z) hmul
      have hcast : ((low d z + ((x + t).2.2.val / p ^ (d + 1)) * p ^ d : ℕ)
            : ZMod (p ^ B))
          = ((low d z + (z.2.2.val / p ^ (d + 1)) * p ^ d : ℕ)
            : ZMod (p ^ B)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong_cast
      show ReflectDigit.deleteDigit d (x + t).2.2
          = ReflectDigit.deleteDigit d z.2.2
      unfold ReflectDigit.deleteDigit ReflectDigit.deleteDigitNat
      rw [show (x + t).2.2.val % p ^ d = z.2.2.val % p ^ d from hlow_sum]
      unfold low at hcast
      push_cast at hcast ⊢
      linear_combination hcast
    refine Prod.ext ?_ (Prod.ext ?_ hthird)
    · show (x + t).1 = z.1
      have h1 := congrArg Prod.fst hvar
      simp only [Prod.fst_add] at h1
      rw [shiftedPoint_fst] at h1
      show x.1 + t.1 = z.1
      exact h1
    · show (x + t).2.1 = z.2.1
      have h2 : (shiftedPoint d (targetShift d B z) x).2.1 + t'.2.1 = z.2.1 :=
        congrArg (fun w : ZMod m × ZMod k × ZMod (p ^ B) => w.2.1) hvar
      rw [shiftedPoint_snd] at h2
      show x.2.1 + t.2.1 = z.2.1
      exact h2
  calc x + t = insertAxis d (dig d (x + t))
        (ReflectDigit.deleteAxis d (x + t)) :=
        (insertAxis_deleteAxis hd (x + t)).symm
    _ = insertAxis d (dig d z) (ReflectDigit.deleteAxis d z) := by
        rw [hdig_sum, hdel_sum]
    _ = z := insertAxis_deleteAxis hd z

/-- **Target-dependent carry lift**: if one complement `T'` tiles
every variant `X_σ` (the common complement derived above), then the
full-fibre preimage `{t | deleteAxis d t ∈ T'}` tiles the original
`X`.  For a fixed target `z`, impose the legal shift `σ_z` on each
bin; the common complement gives a unique variant representation of
`deleteAxis d z`, and inserting the forced digit
(`add_insertAxis_eq_of_variant_eq`) gives a representation of `z`.
Uniqueness: every original representation maps to a variant
representation for the same `σ_z`
(`dig_eq_insertedDigit_and_shifted_add`), so variant uniqueness plus
injectivity of the shifted map identifies it.  No shift-invariance of
`T'` is used. -/
theorem existsUnique_lift_of_common_complement (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (hinj : ∀ σ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d σ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hcommon : ∀ σ : ℕ → ℕ → ℕ, ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : shiftedVariant d σ X × T', a.1.val + a.2.val = z') :
    ∀ z : ZMod m × ZMod k × ZMod (p ^ (B + 1)),
      ∃! a : X × {t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) //
          ReflectDigit.deleteAxis d t ∈ T'}, a.1.val + a.2.val = z := by
  classical
  intro z
  obtain ⟨a, ha, huniq⟩ := hcommon (targetShift d B z)
    (ReflectDigit.deleteAxis d z)
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp a.1.property
  have hvar : shiftedPoint d (targetShift d B z) x + a.2.val
      = ReflectDigit.deleteAxis d z := by
    rw [hxeq]
    exact ha
  have hb : insertedDigit d z (low d x) (dig d x) < p :=
    insertedDigit_lt ReflectDigit.digitAt_lt
  set t := insertAxis d (insertedDigit d z (low d x) (dig d x)) a.2.val
    with htdef
  have ht_mem : ReflectDigit.deleteAxis d t ∈ T' := by
    rw [deleteAxis_insertAxis hd hb]
    exact a.2.property
  refine ⟨(⟨x, hx⟩, ⟨t, ht_mem⟩),
    add_insertAxis_eq_of_variant_eq hd hvar, ?_⟩
  rintro ⟨⟨x2, hx2⟩, ⟨t2, ht2⟩⟩ hb2
  change x2 + t2 = z at hb2
  obtain ⟨hdig2, hvar2⟩ := dig_eq_insertedDigit_and_shifted_add hd hb2
  have hpair : ((⟨shiftedPoint d (targetShift d B z) x2,
        Finset.mem_image_of_mem _ hx2⟩, ⟨ReflectDigit.deleteAxis d t2, ht2⟩) :
      shiftedVariant d (targetShift d B z) X × T') = a :=
    huniq _ hvar2
  have hshift_eq : shiftedPoint d (targetShift d B z) x2
      = shiftedPoint d (targetShift d B z) x := by
    have h := congrArg (fun w : shiftedVariant d (targetShift d B z) X × T' =>
      w.1.val) hpair
    simp only [] at h
    rw [hxeq]
    exact h
  have hx2_eq : x2 = x :=
    hinj _ (Finset.mem_coe.mpr hx2) (Finset.mem_coe.mpr hx) hshift_eq
  have hdel2_eq : ReflectDigit.deleteAxis d t2 = a.2.val :=
    congrArg (fun w : shiftedVariant d (targetShift d B z) X × T' =>
      w.2.val) hpair
  have ht2_eq : t2 = t := by
    calc t2 = insertAxis d (dig d t2) (ReflectDigit.deleteAxis d t2) :=
          (insertAxis_deleteAxis hd t2).symm
      _ = insertAxis d (insertedDigit d z (low d x) (dig d x)) a.2.val := by
          rw [hdig2, hx2_eq, hdel2_eq]
      _ = t := rfl
  exact Prod.ext (Subtype.ext hx2_eq) (Subtype.ext ht2_eq)

/-- **B3, one shore**: from the recursive canonical-complement input
(`F`, `hcanon`) and the pure-mark budget (`hbudget`), the original
shore tiles, with complement the full-fibre preimage of the common
canonical complement `F (forcedMarks d X B)`.  The common complement
is derived from B2 (`exists_common_complement`), not assumed; the
lift is the target-dependent carry
(`existsUnique_lift_of_common_complement`). -/
theorem tiles_of_canonical_recursion (hp : p.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    {f : ℕ}
    (hbudget : ∀ σ : ℕ → ℕ → ℕ,
      (pureMarks (shiftedVariant d σ X) B).card = f)
    (F : Finset ℕ → Finset (ZMod m × ZMod k × ZMod (p ^ B)))
    (hcanon : ∀ σ : ℕ → ℕ → ℕ, ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : shiftedVariant d σ X × F (pureMarks (shiftedVariant d σ X) B),
        a.1.val + a.2.val = z') :
    ReflectDigit.Tiles X
      ∧ ∀ z : ZMod m × ZMod k × ZMod (p ^ (B + 1)),
        ∃! a : X × {t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) //
            ReflectDigit.deleteAxis d t ∈ F (forcedMarks d X B)},
          a.1.val + a.2.val = z := by
  have hlift := existsUnique_lift_of_common_complement hd hinj
    (exists_common_complement hp hd hinj hbudget F hcanon)
  exact ⟨⟨{t | ReflectDigit.deleteAxis d t ∈ F (forcedMarks d X B)}, hlift⟩,
    hlift⟩

/-- Mirror zero family: the column family at digit `d` is the row
family at the reflected digit `B - d` for the swapped pair. -/
theorem rowZeroFamily_mirror (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hB : ColZeroFamily d X Y) : RowZeroFamily (B - d) Y X := by
  intro y₁ hy₁ y₂ hy₂ hne hpair v t
  have hchild : child (B - d) X v t = dataFiber d X v t := by
    ext x
    simp [child, dataFiber, show B - (B - d) = d by omega]
  rw [hchild]
  rw [Finset.sum_congr rfl (g := fun x =>
      star (productChar x y₁) * productChar x y₂)
    (fun x _ => by rw [productChar_comm y₁ x, productChar_comm y₂ x])]
  exact hB y₁ hy₁ y₂ hy₂ hne hpair v t

/-- **B3, both shores**: given the true inactive cut (spectral pair +
both zero families) and, on each shore, the recursive
canonical-complement input and pure-mark budget for its variant
family (data variants at digit `d`, source variants at the reflected
digit `B - d`, each with the opposite smaller mate fixed), both
original shores tile, by the full-fibre preimages of their common
canonical complements.  Mirror separately, as in note-172 §2. -/
theorem both_shores_tiles_of_canonical_recursion (hp : p.Prime) (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hs : IsSpectralPair X Y) (hA : RowZeroFamily d X Y)
    (hB : ColZeroFamily d X Y)
    {fX fY : ℕ}
    (hbudgetX : ∀ σ : ℕ → ℕ → ℕ,
      (pureMarks (shiftedVariant d σ X) B).card = fX)
    (hbudgetY : ∀ σ : ℕ → ℕ → ℕ,
      (pureMarks (shiftedVariant (B - d) σ Y) B).card = fY)
    (FX FY : Finset ℕ → Finset (ZMod m × ZMod k × ZMod (p ^ B)))
    (hcanonX : ∀ σ : ℕ → ℕ → ℕ, ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : shiftedVariant d σ X × FX (pureMarks (shiftedVariant d σ X) B),
        a.1.val + a.2.val = z')
    (hcanonY : ∀ σ : ℕ → ℕ → ℕ, ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : shiftedVariant (B - d) σ Y
          × FY (pureMarks (shiftedVariant (B - d) σ Y) B),
        a.1.val + a.2.val = z') :
    ReflectDigit.Tiles X ∧ ReflectDigit.Tiles Y
      ∧ (∀ z : ZMod m × ZMod k × ZMod (p ^ (B + 1)),
          ∃! a : X × {t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) //
              ReflectDigit.deleteAxis d t ∈ FX (forcedMarks d X B)},
            a.1.val + a.2.val = z)
      ∧ (∀ z : ZMod m × ZMod k × ZMod (p ^ (B + 1)),
          ∃! a : Y × {t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) //
              ReflectDigit.deleteAxis (B - d) t ∈ FY (forcedMarks (B - d) Y B)},
            a.1.val + a.2.val = z) := by
  have hX := tiles_of_canonical_recursion hp hd
    (fun σ => injOn_shiftedPoint hd hs hA σ) hbudgetX FX hcanonX
  have hY := tiles_of_canonical_recursion (d := B - d) hp (Nat.sub_le B d)
    (fun σ => injOn_shiftedPoint (Nat.sub_le B d) hs.symm
      (rowZeroFamily_mirror hd hB) σ) hbudgetY FY hcanonY
  exact ⟨hX.1, hY.1, hX.2, hY.2⟩

#check @shifted_spectral_pair_of_zero_families
#check @exists_noAccidental_variant
#check @exists_variant_packed_pureMarks
#check @exists_common_complement
#check @existsUnique_lift_of_common_complement
#check @tiles_of_canonical_recursion
#check @both_shores_tiles_of_canonical_recursion
#check @regression_037_missing_inputs
#check @example_spectral_pair
#check @example_small_complement_not_shift_invariant
#check @example_tiles
#print axioms shifted_spectral_pair_of_zero_families
#print axioms exists_noAccidental_variant
#print axioms exists_variant_packed_pureMarks
#print axioms bucket_eq_zero_of_pureMark_succ
#print axioms exists_common_complement
#print axioms existsUnique_lift_of_common_complement
#print axioms tiles_of_canonical_recursion
#print axioms both_shores_tiles_of_canonical_recursion
#print axioms regression_037_missing_inputs
#print axioms example_spectral_pair
#print axioms example_rowZeroFamily
#print axioms example_colZeroFamily
#print axioms example_small_complement_not_shift_invariant
#print axioms example_tiles

end PaqBRC.InactiveCarry
