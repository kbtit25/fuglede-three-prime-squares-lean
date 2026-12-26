module

public import PaqBRC.InactiveCarry
public import PaqBRC.IntegralSeparated

@[expose] public section

/-!
# Supplying the zero families from the original spectral pair (note-168 §§3–5)

`ReflectTrue.delete_spectral_pair_of_zero_families` takes the two Fourier-zero
families `RowZeroFamily` / `ColZeroFamily` as hypotheses.  This file derives
them from the original ordinary spectral pair, following note-168 §3/§5:

* **Prefix part** (`PrefixZero`): complementary-prefix projection reduction.
  If the low parts below digit `d` already differ, every source-child
  subtotal vanishes by `PrefixRankNorm.partial_gram_zero` at depth `d`
  (the child is the complementary bin of depth `B - d + 1`).
* **Common off-block** (`CommonOffBlock` shape): for rows agreeing below
  digit `d` and differing in digit `d`, the dephased child subtotals are
  *common* across the child digit `t`.  This is relative cyclotomy:
  conjugating the vanishing Gram sum by units `w` coprime to `p` (fixing the
  horizontal part, since `p ∤ m * k`) and filtering to the complementary bin
  gives the discrete Fourier transform of the horizontal child moments at
  every nonzero frequency mod `p`; inverse DFT gives commonality.
* **Eliminating the common block** (`B = 0`): the dephased child Gram
  matrices `K_t = A_t + B` on a fixed low rectangle are projections
  (`PrefixRankNorm.projMatrix_mul_self`), `A_t` block-diagonal in the deleted
  digit, `B` the common off-block part.  Summing the off-block entries of
  `K_t² = K_t` over `t` and using `∑ A_t = Q`, `Q B = B Q = B` (nested
  complementary-prefix projections) gives `p (B²)_off = (p - 2) B`.
  The entries of `B` are `p`-integral after dividing by `N` under the
  note-168 §3 criterion (ii): each dangerous child subtotal is divisible by
  `p ^ f`, `f = v_p(N)`, in the ring of algebraic integers.  For odd `p`
  the valuation lift of `ReflectAlgebra` (via
  `IntegralSeparated.offBlock_eq_zero_complex`) then forces `B = 0`.

The criterion is an explicit hypothesis (`ChildDivisible`), as in the paper:
criterion (i) (at least `f` higher witnessed orders) implies it by note-168
§2, and that implication is *not* formalised here.  When `f = 0`
(`p ∤ N`, odd spectator) the criterion is vacuous and the deletion is
unconditional (`delete_spectral_pair_spectator`).
-/

namespace PaqBRC.ZeroFamilySupply

open Finset PaqBRC.ReflectTrue PaqBRC.PrefixRankNorm

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]

/-- The ambient group, third axis exponent `B + 1`. -/
abbrev G (m k p B : ℕ) := ZMod m × ZMod k × ZMod (p ^ (B + 1))

/-! ## Children are complementary-prefix bins -/

/-- `val % p ^ (e+1) = val % p ^ e + digitAt p e val * p ^ e`. -/
theorem val_mod_pow_succ (p e val : ℕ) (hp : 0 < p) :
    val % p ^ (e + 1)
      = val % p ^ e + ReflectDigit.digitAt p e val * p ^ e := by
  haveI : NeZero p := ⟨hp.ne'⟩
  have hdecomp := nat_decomp p e val
  have hlt : val % p ^ e + ReflectDigit.digitAt p e val * p ^ e
      < p ^ (e + 1) := by
    have h1 : val % p ^ e < p ^ e := Nat.mod_lt _ (pow_pos hp e)
    have h2 : ReflectDigit.digitAt p e val < p := ReflectDigit.digitAt_lt
    have h3 : ReflectDigit.digitAt p e val * p ^ e
        ≤ (p - 1) * p ^ e := by
      apply Nat.mul_le_mul_right
      omega
    rw [pow_succ]
    have h4 : (p - 1) * p ^ e + p ^ e = p ^ e * p := by
      cases p with
      | zero => simp at hp
      | succ p' => simp [Nat.succ_mul]; ring
    omega
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- A source child is the complementary-prefix bin of depth `B - d + 1`
with value `v + t * p ^ (B - d)`, when `v` and `t` are in range. -/
theorem child_eq_lowBin (hp : 0 < p)
    {Y : Finset (G m k p B)} {v t : ℕ}
    (hv : v < p ^ (B - d)) (ht : t < p) :
    child d Y v t = lowBin Y (B - d + 1) (v + t * p ^ (B - d)) := by
  ext y
  simp only [child, lowBin, Finset.mem_filter]
  constructor
  · rintro ⟨hy, hlow, hdig⟩
    refine ⟨hy, ?_⟩
    have h := val_mod_pow_succ p (B - d) y.2.2.val hp
    simp only [low, dig] at hlow hdig
    rw [hlow, hdig] at h
    exact h
  · rintro ⟨hy, hbin⟩
    have h := val_mod_pow_succ p (B - d) y.2.2.val hp
    rw [hbin] at h
    have hlow_lt : low (B - d) y < p ^ (B - d) :=
      Nat.mod_lt _ (pow_pos hp _)
    have hdig_lt : dig (B - d) y < p := ReflectDigit.digitAt_lt
    have hlow : low (B - d) y = v := by
      have hmod := congrArg (· % p ^ (B - d)) h
      simp only [Nat.add_mul_mod_self_right] at hmod
      rw [Nat.mod_eq_of_lt hv, Nat.mod_mod] at hmod
      exact hmod.symm
    have hdig : dig (B - d) y = t := by
      show ReflectDigit.digitAt p (B - d) y.2.2.val = t
      have hlow' : y.2.2.val % p ^ (B - d) = v := hlow
      rw [hlow'] at h
      have hmul : ReflectDigit.digitAt p (B - d) y.2.2.val * p ^ (B - d)
          = t * p ^ (B - d) := by omega
      exact Nat.mul_right_cancel (pow_pos hp _) hmul
    exact ⟨hy, hlow, hdig⟩

/-- Children with out-of-range `v` or `t` are empty. -/
theorem child_eq_empty_of_not_lt (hp : 0 < p)
    {Y : Finset (G m k p B)} {v t : ℕ}
    (h : ¬ (v < p ^ (B - d) ∧ t < p)) :
    child d Y v t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  simp only [child, Finset.mem_filter] at hy
  obtain ⟨-, hlow, hdig⟩ := hy
  apply h
  constructor
  · rw [← hlow]; exact Nat.mod_lt _ (pow_pos hp _)
  · rw [← hdig]; exact ReflectDigit.digitAt_lt

/-! ## Prefix part from complementary-prefix projection reduction -/

/-- **Prefix part supplied** (note-168 §3/§5): if the low parts below
digit `d` differ, every source-child subtotal vanishes.  This is
`partial_gram_zero` at depth `d` in ambient exponent `B + 1`: the child
is the complementary bin of depth `(B + 1) - d = B - d + 1`. -/
theorem prefixZero_of_spectralPair (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y) :
    PrefixZero d X Y := by
  intro x₁ hx₁ x₂ hx₂ _ hlow v t
  by_cases hrange : v < p ^ (B - d) ∧ t < p
  · obtain ⟨hv, ht⟩ := hrange
    rw [child_eq_lowBin hp.pos hv ht]
    have h := partial_gram_zero (r := p) (B := B + 1) hp hcop hs
      (d := d) (by omega) hx₁ hx₂ hlow (v + t * p ^ (B - d))
    rwa [show B + 1 - d = B - d + 1 by omega] at h
  · rw [child_eq_empty_of_not_lt hp.pos hrange, Finset.sum_empty]

/-! ## Complementary-bin filtering for a dangerous comparison

Generalisation of the filter inside `partial_gram_zero`: if a character
sum over `Y` vanishes and the axis part of `Δ` has exact `p`-adic
valuation `d` (divisible by `p ^ d`, digit `d` nonzero), then the subtotal
over every complementary bin of depth `B - d` vanishes.  Proof: conjugate
by units `1 + t * p * u₀` (`u₀` inverse of the unit part of the axis
difference modulo `p ^ (B - d)`), which multiplies each term by
`ζ_{p^(B-d)} ^ (t * y.val)`, and average over `t` to isolate the bin. -/

theorem bin_sum_eq_zero_of_axis_dvd (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {Y : Finset (G m k p B)} {Δ : G m k p B}
    (hsum : ∑ y ∈ Y, productChar Δ y = 0)
    (hval : Δ.2.2.val % p ^ d = 0)
    (hdig : ReflectDigit.digitAt p d Δ.2.2.val ≠ 0) (v : ℕ) :
    ∑ y ∈ lowBin Y (B - d) v, productChar Δ y = 0 := by
  classical
  set E := B - d with hE
  by_cases hv : v < p ^ E
  swap
  · have hempty : lowBin Y E v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_lowBin] at hy
      have hlt : y.2.2.val % p ^ E < p ^ E :=
        Nat.mod_lt _ (pow_pos hp.pos E)
      omega
    rw [hempty, Finset.sum_empty]
  set a := Δ.2.2.val with ha
  set s0 := a / p ^ d with hs0_def
  have hdvd : p ^ d ∣ a := Nat.dvd_of_mod_eq_zero hval
  have ha_eq : a = p ^ d * s0 := (Nat.mul_div_cancel' hdvd).symm
  have hs0_ne : s0 ≠ 0 := by
    intro h0
    apply hdig
    show a / p ^ d % p = 0
    rw [← hs0_def, h0]
    simp
  have hp_not_dvd_s0 : ¬ p ∣ s0 := by
    intro hdvd'
    apply hdig
    show a / p ^ d % p = 0
    rw [← hs0_def]
    exact Nat.mod_eq_zero_of_dvd hdvd'
  have hcop_s0 : Nat.Coprime s0 (p ^ E) :=
    ((hp.coprime_iff_not_dvd).mpr hp_not_dvd_s0).symm.pow_right E
  obtain ⟨u0, hu0_pos, hu0⟩ := exists_inv_modEq hcop_s0
  obtain ⟨kk, hu0s0⟩ : ∃ kk, u0 * s0 = 1 + p ^ E * kk := by
    have h1 : 1 ≤ u0 * s0 :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hu0_pos.ne' hs0_ne)
    have hdvd' : p ^ E ∣ u0 * s0 - 1 :=
      (Nat.modEq_iff_dvd' h1).mp hu0.symm
    obtain ⟨kk, hk⟩ := hdvd'
    exact ⟨kk, by omega⟩
  have hconj : ∀ t : ℕ,
      ∑ y ∈ Y, productChar (Δ.1, Δ.2.1,
        ((1 + t * p * u0 : ℕ) : ZMod (p ^ (B + 1))) * Δ.2.2) y = 0 := by
    intro t
    apply conj_gram (r := p) (B := B + 1) hcop hsum
    have hdvd' : p ∣ t * p * u0 := by
      apply Dvd.dvd.mul_right
      exact dvd_mul_left p t
    have hmod : (1 + t * p * u0) ≡ 1 [MOD p] := by
      have h := Nat.modEq_of_dvd' (a := 1) (b := 1 + t * p * u0)
        (by omega) (by simpa using hdvd')
      exact h.symm
    exact Nat.coprime_of_mul_modEq_one 1 (by simpa using hmod)
  have hfactor : ∀ (t : ℕ) (y : G m k p B),
      productChar (Δ.1, Δ.2.1,
          ((1 + t * p * u0 : ℕ) : ZMod (p ^ (B + 1))) * Δ.2.2) y
        = productChar Δ y * zeta (p ^ E) ^ (t * y.2.2.val) := by
    intro t y
    have haxis : ZMod.stdAddChar
          ((((1 + t * p * u0 : ℕ) : ZMod (p ^ (B + 1))) * Δ.2.2) * y.2.2)
        = ZMod.stdAddChar (Δ.2.2 * y.2.2)
          * zeta (p ^ E) ^ (t * y.2.2.val) := by
      have esplit : (((1 + t * p * u0 : ℕ) : ZMod (p ^ (B + 1))) * Δ.2.2)
            * y.2.2
          = Δ.2.2 * y.2.2
            + ((t * p * u0 * a * y.2.2.val : ℕ) : ZMod (p ^ (B + 1))) := by
        have e2 : ((t * p * u0 * a * y.2.2.val : ℕ) : ZMod (p ^ (B + 1)))
            = ((t * p * u0 : ℕ) : ZMod (p ^ (B + 1))) * Δ.2.2 * y.2.2 := by
          conv_rhs => rw [← ZMod.natCast_zmod_val Δ.2.2,
            ← ZMod.natCast_zmod_val y.2.2]
          push_cast
          ring
        rw [e2]
        push_cast
        ring
      rw [esplit, AddChar.map_add_eq_mul, stdChar_natCast]
      congr 1
      have hexp : t * p * u0 * a * y.2.2.val
          = p ^ (d + 1) * (t * u0 * s0 * y.2.2.val) := by
        rw [ha_eq]
        calc t * p * u0 * (p ^ d * s0) * y.2.2.val
            = (p * p ^ d) * (t * u0 * s0 * y.2.2.val) := by ring
          _ = p ^ (d + 1) * (t * u0 * s0 * y.2.2.val) := by
              exact (congrArg (· * (t * u0 * s0 * y.2.2.val))
                (pow_succ' p d)).symm
      rw [hexp]
      have h1 : zeta (p ^ (B + 1)) ^ (p ^ (d + 1) * (t * u0 * s0 * y.2.2.val))
          = zeta (p ^ E) ^ (t * u0 * s0 * y.2.2.val) := by
        have h := zeta_pow_mul_div (s := p ^ E) (t := p ^ (d + 1))
          (k := t * u0 * s0 * y.2.2.val) (pow_ne_zero E hp.ne_zero)
          (pow_ne_zero _ hp.ne_zero)
        rw [show p ^ E * p ^ (d + 1) = p ^ (B + 1) by
          rw [← pow_add, hE]; congr 1; omega] at h
        rw [← h]
        congr 1
        ring
      rw [h1]
      have hexp2 : t * u0 * s0 * y.2.2.val
          = t * y.2.2.val + p ^ E * (t * kk * y.2.2.val) := by
        calc t * u0 * s0 * y.2.2.val = t * (u0 * s0) * y.2.2.val := by ring
          _ = t * y.2.2.val + p ^ E * (t * kk * y.2.2.val) := by
              rw [hu0s0]; ring
      rw [hexp2, pow_add, pow_mul (zeta (p ^ E)) (p ^ E) _,
        (zeta_primitive (pow_ne_zero E hp.ne_zero)).pow_eq_one, one_pow,
        mul_one]
    simp only [productChar]
    rw [haxis]
    ring
  have hfilter : (p ^ E : ℂ) * ∑ y ∈ lowBin Y E v, productChar Δ y = 0 := by
    have hLHS : ∑ t ∈ Finset.range (p ^ E),
        ((zeta (p ^ E) ^ v)⁻¹) ^ t
          * ∑ y ∈ Y, productChar Δ y * zeta (p ^ E) ^ (t * y.2.2.val) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have h0 := hconj t
      rw [Finset.sum_congr rfl (fun y _ => hfactor t y)] at h0
      rw [h0, mul_zero]
    rw [← hLHS]
    have hswap : ∑ t ∈ Finset.range (p ^ E),
          ((zeta (p ^ E) ^ v)⁻¹) ^ t
            * ∑ y ∈ Y, productChar Δ y * zeta (p ^ E) ^ (t * y.2.2.val)
        = ∑ y ∈ Y, productChar Δ y
            * ∑ t ∈ Finset.range (p ^ E),
                ((zeta (p ^ E) ^ v)⁻¹) ^ t * zeta (p ^ E) ^ (t * y.2.2.val) := by
      calc ∑ t ∈ Finset.range (p ^ E),
              ((zeta (p ^ E) ^ v)⁻¹) ^ t
                * ∑ y ∈ Y, productChar Δ y * zeta (p ^ E) ^ (t * y.2.2.val)
          = ∑ t ∈ Finset.range (p ^ E), ∑ y ∈ Y,
              ((zeta (p ^ E) ^ v)⁻¹) ^ t
                * (productChar Δ y * zeta (p ^ E) ^ (t * y.2.2.val)) :=
            Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
        _ = ∑ y ∈ Y, ∑ t ∈ Finset.range (p ^ E),
              ((zeta (p ^ E) ^ v)⁻¹) ^ t
                * (productChar Δ y * zeta (p ^ E) ^ (t * y.2.2.val)) :=
            Finset.sum_comm
        _ = ∑ y ∈ Y, productChar Δ y
              * ∑ t ∈ Finset.range (p ^ E),
                  ((zeta (p ^ E) ^ v)⁻¹) ^ t
                    * zeta (p ^ E) ^ (t * y.2.2.val) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
    rw [hswap]
    have hgeom : ∀ y : G m k p B,
        ∑ t ∈ Finset.range (p ^ E),
            ((zeta (p ^ E) ^ v)⁻¹) ^ t * zeta (p ^ E) ^ (t * y.2.2.val)
          = if y.2.2.val % p ^ E = v then (p ^ E : ℂ) else 0 := by
      intro y
      set q := zeta (p ^ E) ^ y.2.2.val * (zeta (p ^ E) ^ v)⁻¹ with hq_def
      have hterm : ∀ t : ℕ,
          ((zeta (p ^ E) ^ v)⁻¹) ^ t * zeta (p ^ E) ^ (t * y.2.2.val)
            = q ^ t := by
        intro t
        rw [hq_def, mul_pow, pow_mul']
        ring
      rw [Finset.sum_congr rfl (fun t _ => hterm t)]
      by_cases hcase : y.2.2.val % p ^ E = v
      · have hq : q = 1 := by
          have h1 : zeta (p ^ E) ^ y.2.2.val = zeta (p ^ E) ^ v :=
            zeta_pow_modEq (pow_ne_zero E hp.ne_zero) (by
              show y.2.2.val % p ^ E = v % p ^ E
              rw [hcase, Nat.mod_eq_of_lt hv])
          rw [hq_def, h1]
          exact mul_inv_cancel₀ (pow_ne_zero v (zeta_ne_zero _))
        rw [if_pos hcase]
        simp only [hq, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
        push_cast
        ring
      · have hq : q ≠ 1 := by
          intro hq1
          apply hcase
          have h1 : zeta (p ^ E) ^ y.2.2.val = zeta (p ^ E) ^ v := by
            have h2 := congrArg (· * zeta (p ^ E) ^ v) hq1
            simp only [hq_def, mul_assoc, inv_mul_cancel₀
              (pow_ne_zero v (zeta_ne_zero _)), mul_one, one_mul] at h2
            exact h2
          have h3 : zeta (p ^ E) ^ (y.2.2.val % p ^ E)
              = zeta (p ^ E) ^ (v % p ^ E) := by
            rw [zeta_pow_modEq (pow_ne_zero E hp.ne_zero)
                  (Nat.mod_modEq y.2.2.val (p ^ E)),
              zeta_pow_modEq (pow_ne_zero E hp.ne_zero)
                  (Nat.mod_modEq v (p ^ E))]
            exact h1
          have h4 := (zeta_primitive (pow_ne_zero E hp.ne_zero)).pow_inj
            (Nat.mod_lt _ (pow_pos hp.pos E))
            (Nat.mod_lt _ (pow_pos hp.pos E)) h3
          rw [h4, Nat.mod_eq_of_lt hv]
        have hqpow : q ^ (p ^ E) = 1 := by
          have e1 : (zeta (p ^ E) ^ y.2.2.val) ^ (p ^ E) = 1 := by
            rw [← pow_mul, mul_comm y.2.2.val (p ^ E), pow_mul,
              (zeta_primitive (pow_ne_zero E hp.ne_zero)).pow_eq_one, one_pow]
          have e2 : (zeta (p ^ E) ^ v) ^ (p ^ E) = 1 := by
            rw [← pow_mul, mul_comm v (p ^ E), pow_mul,
              (zeta_primitive (pow_ne_zero E hp.ne_zero)).pow_eq_one, one_pow]
          rw [hq_def, mul_pow, inv_pow, e1, e2, inv_one, mul_one]
        rw [if_neg hcase]
        have hgs := geom_sum_mul q (p ^ E)
        rw [hqpow] at hgs
        simp only [sub_self] at hgs
        exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hq)
    have hgeom_sum : ∑ y ∈ Y, productChar Δ y
          * ∑ t ∈ Finset.range (p ^ E),
              ((zeta (p ^ E) ^ v)⁻¹) ^ t * zeta (p ^ E) ^ (t * y.2.2.val)
        = ∑ y ∈ Y, productChar Δ y
            * (if y.2.2.val % p ^ E = v then (p ^ E : ℂ) else 0) :=
      Finset.sum_congr rfl fun y _ => by rw [hgeom y]
    rw [hgeom_sum, Finset.mul_sum, lowBin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hc : y.2.2.val % p ^ E = v <;> simp [hc] <;> ring
  exact (mul_eq_zero.mp hfilter).resolve_left
    (pow_ne_zero E (Nat.cast_ne_zero.mpr hp.ne_zero))


/-! ## Common off-block: horizontal child moments are common across `t` -/

/-- Horizontal child moment: sum of the horizontal character over a source
child.  In note-168 §1 this is the raw integral `H` moment `a_τ` summed
over the child; commonality across `t` is the relative `Φ_p` conclusion. -/
noncomputable def childMoment (Δ : G m k p B) (Y : Finset (G m k p B))
    (v t : ℕ) : ℂ :=
  ∑ y ∈ child d Y v t, hChar (Δ.1, Δ.2.1) (y.1, y.2.1)

/-- Axis character on a child, when the axis part of `Δ` is `p ^ d * s0`:
only `v` and `t` survive, through `ζ_{p^(B-d+1)} ^ (s0 * v)` and
`ζ_p ^ (s0 * t)`; the suffix `z` contributes a multiple of `p ^ (B + 1)`. -/
theorem axis_char_child (hd : d ≤ B) {Δ : G m k p B} {s0 : ℕ}
    (haxis : Δ.2.2 = ((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1))))
    {y : G m k p B} {v t : ℕ} (hy : y ∈ child d Y v t)
    (hv : v < p ^ (B - d)) (ht : t < p) :
    ZMod.stdAddChar (Δ.2.2 * y.2.2)
      = zeta (p ^ (B - d + 1)) ^ (s0 * v) * zeta p ^ (s0 * t) := by
  obtain ⟨-, hlow, hdig⟩ := Finset.mem_filter.mp hy
  set z := y.2.2.val / p ^ (B - d + 1) with hz
  have hyval : y.2.2.val = v + t * p ^ (B - d) + z * p ^ (B - d + 1) := by
    have h := nat_decomp p (B - d) y.2.2.val
    simp only [low, dig] at hlow hdig
    rw [hlow, hdig] at h
    rw [h]
  have hprod : Δ.2.2 * y.2.2
      = ((p ^ d * s0 * y.2.2.val : ℕ) : ZMod (p ^ (B + 1))) := by
    conv_lhs => rw [haxis, ← ZMod.natCast_zmod_val y.2.2]
    rw [← Nat.cast_mul]
  rw [hprod, stdChar_natCast]
  have hexp : p ^ d * s0 * y.2.2.val
      = p ^ d * (s0 * v) + p ^ B * (s0 * t)
        + p ^ (B + 1) * (s0 * z) := by
    rw [hyval]
    have h1 : p ^ d * (t * p ^ (B - d)) = p ^ B * t := by
      calc p ^ d * (t * p ^ (B - d)) = (p ^ d * p ^ (B - d)) * t := by ring
        _ = p ^ B * t := by rw [← pow_add, Nat.add_sub_cancel' hd]
    have h2 : p ^ d * (z * p ^ (B - d + 1)) = p ^ (B + 1) * z := by
      calc p ^ d * (z * p ^ (B - d + 1))
          = (p ^ d * p ^ (B - d + 1)) * z := by ring
        _ = p ^ (B + 1) * z := by
            rw [← pow_add]
            congr 2
            omega
    calc p ^ d * s0 * (v + t * p ^ (B - d) + z * p ^ (B - d + 1))
        = s0 * (p ^ d * v) + s0 * (p ^ d * (t * p ^ (B - d)))
          + s0 * (p ^ d * (z * p ^ (B - d + 1))) := by ring
      _ = p ^ d * (s0 * v) + p ^ B * (s0 * t)
          + p ^ (B + 1) * (s0 * z) := by rw [h1, h2]; ring
  rw [hexp, pow_add, pow_add]
  have e1 : zeta (p ^ (B + 1)) ^ (p ^ d * (s0 * v))
      = zeta (p ^ (B - d + 1)) ^ (s0 * v) := by
    have h := zeta_pow_mul_div (s := p ^ (B - d + 1)) (t := p ^ d)
      (k := s0 * v) (pow_ne_zero _ (NeZero.ne p)) (pow_ne_zero d (NeZero.ne p))
    rw [show p ^ (B - d + 1) * p ^ d = p ^ (B + 1) by
      rw [← pow_add]; congr 1; omega] at h
    rw [← h]
    congr 1
    ring
  have e2 : zeta (p ^ (B + 1)) ^ (p ^ B * (s0 * t))
      = zeta p ^ (s0 * t) := by
    have h := zeta_pow_mul_div (s := p) (t := p ^ B)
      (k := s0 * t) (NeZero.ne p) (pow_ne_zero B (NeZero.ne p))
    rw [show p * p ^ B = p ^ (B + 1) by rw [pow_succ']] at h
    rw [← h]
    congr 1
    ring
  have e3 : zeta (p ^ (B + 1)) ^ (p ^ (B + 1) * (s0 * z)) = 1 := by
    rw [pow_mul, (zeta_primitive (pow_ne_zero _ (NeZero.ne p))).pow_eq_one,
      one_pow]
  rw [e1, e2, e3, mul_one]

/-- Child subtotal factorisation: the full character subtotal over a child
is the axis phase times the horizontal child moment. -/
theorem child_subtotal_eq (hd : d ≤ B) {Δ : G m k p B} {s0 : ℕ}
    (haxis : Δ.2.2 = ((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1))))
    {Y : Finset (G m k p B)} {v t : ℕ}
    (hv : v < p ^ (B - d)) (ht : t < p) :
    ∑ y ∈ child d Y v t, productChar Δ y
      = zeta (p ^ (B - d + 1)) ^ (s0 * v) * zeta p ^ (s0 * t)
        * childMoment (d := d) Δ Y v t := by
  rw [childMoment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hchar : productChar Δ y
      = hChar (Δ.1, Δ.2.1) (y.1, y.2.1)
        * ZMod.stdAddChar (Δ.2.2 * y.2.2) := by
    simp only [productChar, hChar]
  rw [hchar, axis_char_child hd haxis hy hv ht]
  ring

/-- If the axis part is `p ^ d * s0` with `p ∤ s0`, its representative has
exact valuation `d`: divisible by `p ^ d`, digit `d` nonzero. -/
theorem axis_val_conditions (hp : p.Prime) (hd : d ≤ B) {s0 : ℕ}
    (hs0 : ¬ p ∣ s0) :
    (((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1)))).val % p ^ d = 0
      ∧ ReflectDigit.digitAt p d
          (((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1)))).val ≠ 0 := by
  set r := s0 % p ^ (B - d + 1) with hr
  have hr_lt : r < p ^ (B - d + 1) :=
    Nat.mod_lt _ (pow_pos hp.pos _)
  have hval : (((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1)))).val = p ^ d * r := by
    rw [ZMod.val_natCast]
    have hdecomp : s0 = r + p ^ (B - d + 1) * (s0 / p ^ (B - d + 1)) := by
      rw [hr]
      exact (Nat.mod_add_div s0 _).symm
    have hexp : p ^ d * s0
        = p ^ d * r + p ^ (B + 1) * (s0 / p ^ (B - d + 1)) := by
      conv_lhs => rw [hdecomp]
      have h1 : p ^ d * (p ^ (B - d + 1) * (s0 / p ^ (B - d + 1)))
          = p ^ (B + 1) * (s0 / p ^ (B - d + 1)) := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      calc p ^ d * (r + p ^ (B - d + 1) * (s0 / p ^ (B - d + 1)))
          = p ^ d * r + p ^ d * (p ^ (B - d + 1) * (s0 / p ^ (B - d + 1))) := by
            ring
        _ = p ^ d * r + p ^ (B + 1) * (s0 / p ^ (B - d + 1)) := by rw [h1]
    rw [hexp, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    calc p ^ d * r < p ^ d * p ^ (B - d + 1) :=
          Nat.mul_lt_mul_of_pos_left hr_lt (pow_pos hp.pos d)
      _ = p ^ (B + 1) := by rw [← pow_add]; congr 1; omega
  constructor
  · rw [hval]
    exact Nat.mul_mod_right _ _
  · show ((((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1)))).val / p ^ d) % p ≠ 0
    rw [hval, Nat.mul_div_cancel_left _ (pow_pos hp.pos d)]
    intro h0
    apply hs0
    have h1 : s0 % p = 0 := by
      rw [← h0, hr, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : B - d + 1 ≠ 0))]
    exact Nat.dvd_of_mod_eq_zero h1

/-- Inverse DFT at prime length: vanishing at every nonzero frequency
forces all values equal. -/
theorem eq_zero_of_dft_eq_zero (hp : p.Prime) (H : ℕ → ℂ)
    (hDFT : ∀ j : ℕ, 0 < j → j < p →
      ∑ t ∈ Finset.range p, zeta p ^ (j * t) * H t = 0) :
    ∀ t : ℕ, t < p → H t = H 0 := by
  have key : ∀ t : ℕ, t < p → (p : ℂ) * H t
      = ∑ t' ∈ Finset.range p, H t' := by
    intro t ht
    have hgeom : ∀ t' : ℕ, t' < p →
      ∑ j ∈ Finset.range p, ((zeta p ^ t)⁻¹) ^ j * zeta p ^ (j * t')
        = if t' = t then (p : ℂ) else 0 := by
      intro t' ht'
      set q := zeta p ^ t' * (zeta p ^ t)⁻¹ with hq_def
      have hterm : ∀ j : ℕ,
          ((zeta p ^ t)⁻¹) ^ j * zeta p ^ (j * t') = q ^ j := by
        intro j
        rw [hq_def, mul_pow, inv_pow, ← pow_mul, ← pow_mul]
        ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      by_cases hcase : t' = t
      · subst hcase
        have hq : q = 1 := by
          rw [hq_def]
          exact mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero p))
        rw [if_pos rfl]
        simp [hq]
      · have hq : q ≠ 1 := by
          intro hq1
          apply hcase
          have h1 : zeta p ^ t' = zeta p ^ t := by
            have h2 := congrArg (· * zeta p ^ t) hq1
            simp only [hq_def, mul_assoc, inv_mul_cancel₀
              (pow_ne_zero _ (zeta_ne_zero p)), mul_one, one_mul] at h2
            exact h2
          exact (zeta_primitive hp.ne_zero).pow_inj ht' ht h1
        have hqpow : q ^ p = 1 := by
          have e1 : (zeta p ^ t') ^ p = 1 := by
            rw [← pow_mul, mul_comm t' p, pow_mul,
              (zeta_primitive hp.ne_zero).pow_eq_one, one_pow]
          have e2 : (zeta p ^ t) ^ p = 1 := by
            rw [← pow_mul, mul_comm t p, pow_mul,
              (zeta_primitive hp.ne_zero).pow_eq_one, one_pow]
          rw [hq_def, mul_pow, inv_pow, e1, e2, inv_one, mul_one]
        rw [if_neg hcase]
        have hgs := geom_sum_mul q p
        rw [hqpow] at hgs
        simp only [sub_self] at hgs
        exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hq)
    have hmain : (p : ℂ) * H t = ∑ t' ∈ Finset.range p, H t' := by
      have hswap : ∑ j ∈ Finset.range p, ((zeta p ^ t)⁻¹) ^ j
            * ∑ t' ∈ Finset.range p, zeta p ^ (j * t') * H t'
          = ∑ t' ∈ Finset.range p, H t'
              * ∑ j ∈ Finset.range p, ((zeta p ^ t)⁻¹) ^ j * zeta p ^ (j * t') := by
        calc ∑ j ∈ Finset.range p, ((zeta p ^ t)⁻¹) ^ j
                * ∑ t' ∈ Finset.range p, zeta p ^ (j * t') * H t'
            = ∑ j ∈ Finset.range p, ∑ t' ∈ Finset.range p,
                ((zeta p ^ t)⁻¹) ^ j * (zeta p ^ (j * t') * H t') :=
              Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
          _ = ∑ t' ∈ Finset.range p, ∑ j ∈ Finset.range p,
                ((zeta p ^ t)⁻¹) ^ j * (zeta p ^ (j * t') * H t') :=
              Finset.sum_comm
          _ = ∑ t' ∈ Finset.range p, H t'
                * ∑ j ∈ Finset.range p,
                    ((zeta p ^ t)⁻¹) ^ j * zeta p ^ (j * t') := by
              apply Finset.sum_congr rfl
              intro t' _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
      have hleft : ∑ j ∈ Finset.range p, ((zeta p ^ t)⁻¹) ^ j
            * ∑ t' ∈ Finset.range p, zeta p ^ (j * t') * H t'
          = ∑ t' ∈ Finset.range p, H t' := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [Finset.mem_range] at hj
          rw [hDFT j (Nat.pos_of_ne_zero hj0) hj, mul_zero]
        · intro h0
          rw [Finset.mem_range] at h0
          exact absurd hp.pos h0
      have hright : ∑ t' ∈ Finset.range p, H t'
            * ∑ j ∈ Finset.range p, ((zeta p ^ t)⁻¹) ^ j * zeta p ^ (j * t')
          = (p : ℂ) * H t := by
        rw [Finset.sum_eq_single t]
        · rw [hgeom t ht, if_pos rfl]
          ring
        · intro t' ht' htne
          rw [Finset.mem_range] at ht'
          rw [hgeom t' ht', if_neg htne, mul_zero]
        · intro h0
          rw [Finset.mem_range] at h0
          exact absurd ht h0
      rw [← hleft, hswap, hright]
    exact hmain
  intro t ht
  have h1 := key t ht
  have h0 := key 0 hp.pos
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact mul_left_cancel₀ hp0 (by rw [h1, h0])


/-- **Commonality** (note-168 §3, relative `Φ_p`): for a dangerous
comparison `Δ` (axis part `p ^ d * s0`, `p ∤ s0`) whose character sum over
`Y` vanishes, the horizontal child moments at fixed parent `v` are the
same for every child digit `t < p`.  Conjugating by units `w` coprime to
`p` and filtering to the complementary bin gives the DFT of the moments
at every nonzero frequency; inverse DFT (`eq_zero_of_dft_eq_zero`) gives
commonality.  No逐项 character equality is assumed. -/
theorem childMoment_common_of_axis (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {Y : Finset (G m k p B)} {Δ : G m k p B}
    (hsum : ∑ y ∈ Y, productChar Δ y = 0)
    {s0 : ℕ} (hs0 : ¬ p ∣ s0)
    (haxis : Δ.2.2 = ((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1))))
    {v : ℕ} (hv : v < p ^ (B - d)) :
    ∀ t : ℕ, t < p →
      childMoment (d := d) Δ Y v t = childMoment (d := d) Δ Y v 0 := by
  classical
  apply eq_zero_of_dft_eq_zero hp (childMoment (d := d) Δ Y v)
  intro j hj0 hjp
  have hcop_s0 : Nat.Coprime s0 p :=
    ((hp.coprime_iff_not_dvd).mpr hs0).symm
  obtain ⟨u, -, hu⟩ := exists_inv_modEq hcop_s0
  set w := j * u with hw_def
  have hwcop : Nat.Coprime w p := by
    have hjcop : Nat.Coprime j p :=
      ((hp.coprime_iff_not_dvd).mpr (fun hdvd =>
        absurd (Nat.le_of_dvd hj0 hdvd) (not_le.mpr hjp))).symm
    have hucop : Nat.Coprime u p := Nat.coprime_of_mul_modEq_one s0 hu
    exact hjcop.mul_left hucop
  have hws0 : w * s0 ≡ j [MOD p] := by
    calc w * s0 = j * (u * s0) := by ring
      _ ≡ j * 1 [MOD p] := Nat.ModEq.mul_left j hu
      _ = j := mul_one j
  set Δw : G m k p B :=
    (Δ.1, Δ.2.1, ((w : ℕ) : ZMod (p ^ (B + 1))) * Δ.2.2) with hΔw
  have haxisw : Δw.2.2 = ((p ^ d * (w * s0) : ℕ) : ZMod (p ^ (B + 1))) := by
    show ((w : ℕ) : ZMod (p ^ (B + 1))) * Δ.2.2 = _
    rw [haxis]
    push_cast
    ring
  have hsumw : ∑ y ∈ Y, productChar Δw y = 0 :=
    conj_gram (r := p) (B := B + 1) hcop hsum hwcop
  have hws0_not_dvd : ¬ p ∣ w * s0 := by
    intro hdvd
    have h1 : w * s0 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have h2 : j ≡ 0 [MOD p] := hws0.symm.trans h1
    have : p ∣ j := Nat.modEq_zero_iff_dvd.mp h2
    exact absurd (Nat.le_of_dvd hj0 this) (not_le.mpr hjp)
  obtain ⟨hval, hdig⟩ := axis_val_conditions hp hd hws0_not_dvd
  have hbin : ∑ y ∈ lowBin Y (B - d) v, productChar Δw y = 0 := by
    apply bin_sum_eq_zero_of_axis_dvd hp hcop hd hsumw _ _ v
    · rw [haxisw]; exact hval
    · rw [haxisw]; exact hdig
  -- Group the bin by child digit.
  have hgroup : ∑ y ∈ lowBin Y (B - d) v, productChar Δw y
      = ∑ t ∈ Finset.range p, ∑ y ∈ child d Y v t, productChar Δw y := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun y => dig (B - d) y) (t := Finset.range p)
      (fun y _ => Finset.mem_range.mpr ReflectDigit.digitAt_lt)]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    ext y
    simp only [child, lowBin, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy, hlow⟩, hdig'⟩
      exact ⟨hy, hlow, hdig'⟩
    · rintro ⟨hy, hlow, hdig'⟩
      exact ⟨⟨hy, hlow⟩, hdig'⟩
  rw [hgroup] at hbin
  have hchild : ∀ t ∈ Finset.range p,
      ∑ y ∈ child d Y v t, productChar Δw y
        = zeta (p ^ (B - d + 1)) ^ ((w * s0) * v)
          * (zeta p ^ (j * t) * childMoment (d := d) Δ Y v t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [child_subtotal_eq hd haxisw hv ht]
    have hmoment : childMoment (d := d) Δw Y v t
        = childMoment (d := d) Δ Y v t := rfl
    rw [hmoment]
    have hz : zeta p ^ ((w * s0) * t) = zeta p ^ (j * t) :=
      zeta_pow_modEq hp.ne_zero (hws0.mul_right t)
    rw [hz]
    ring
  rw [Finset.sum_congr rfl hchild, ← Finset.mul_sum] at hbin
  exact (mul_eq_zero.mp hbin).resolve_left
    (pow_ne_zero _ (zeta_ne_zero _))


/-! ## Dangerous comparisons have axis form `p ^ d * s0`, `p ∤ s0` -/

/-- If `x, y` agree below digit `d` and differ in digit `d`, the axis part
of `x - y` is `p ^ d * s0` with `p ∤ s0` and `s0 + dig_d y ≡ dig_d x`
mod `p` (the dephasing congruence). -/
theorem exists_axis_form_of_same_low (hp : p.Prime) (hd : d ≤ B)
    {x y : G m k p B} (hlow : low d x = low d y)
    (hdig : dig d x ≠ dig d y) :
    ∃ s0 : ℕ, ¬ p ∣ s0
      ∧ (x - y).2.2 = ((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1)))
      ∧ s0 + dig d y ≡ dig d x [MOD p] := by
  set L := low d x with hL
  set ix := dig d x with hix
  set iy := dig d y with hiy
  set hx := x.2.2.val / p ^ (d + 1) with hhx
  set hy := y.2.2.val / p ^ (d + 1) with hhy
  have hxval : x.2.2.val = L + ix * p ^ d + hx * p ^ (d + 1) :=
    nat_decomp p d x.2.2.val
  have hyval : y.2.2.val = L + iy * p ^ d + hy * p ^ (d + 1) := by
    rw [hlow]
    exact nat_decomp p d y.2.2.val
  set K := iy + p * hy + 1 with hK
  set s0 := ix + p * hx + p ^ (B - d + 1) * K - (iy + p * hy) with hs0
  have hP : p ^ (B - d + 1) = p * p ^ (B - d) := pow_succ' p _
  have hs0_eq : s0 + (iy + p * hy)
      = ix + p * hx + p ^ (B - d + 1) * K := by
    rw [hs0]
    apply Nat.sub_add_cancel
    have hbound : iy + p * hy ≤ p ^ (B - d + 1) * K := by
      rw [hP]
      have h1 : iy + p * hy < p * K := by
        refine lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp.pos) ?_
        rw [hK]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
      have h2 : p * K ≤ p * p ^ (B - d) * K := by
        apply Nat.mul_le_mul_right
        calc p = p * 1 := (mul_one p).symm
          _ ≤ p * p ^ (B - d) :=
              Nat.mul_le_mul_left p (Nat.one_le_pow _ _ hp.pos)
      exact le_of_lt (lt_of_lt_of_le h1 h2)
    omega
  have hcong : s0 + iy ≡ ix [MOD p] := by
    have h1 : s0 + iy = ix + p * (hx + p ^ (B - d) * K - hy) := by
      have h2 : p ^ (B - d) * K ≥ hy := by
        calc hy ≤ K := by
              have hle : hy ≤ p * hy := Nat.le_mul_of_pos_left hy hp.pos
              rw [hK]; omega
          _ = 1 * K := (one_mul K).symm
          _ ≤ p ^ (B - d) * K :=
              Nat.mul_le_mul_right K (Nat.one_le_pow _ _ hp.pos)
      rw [hP] at hs0_eq
      have hassoc : p * p ^ (B - d) * K = p * (p ^ (B - d) * K) := by ring
      rw [hassoc] at hs0_eq
      rw [Nat.mul_sub, mul_add]
      have hle : hy ≤ p * hy := Nat.le_mul_of_pos_left hy hp.pos
      have hpr : p * hy ≤ p * (p ^ (B - d) * K) :=
        Nat.mul_le_mul_left p h2
      omega
    rw [h1]
    exact Nat.add_mul_mod_self_left ix p _
  refine ⟨s0, ?_, ?_, hcong⟩
  · intro hdvd
    have h1 : iy ≡ ix [MOD p] := by
      have h2 : s0 + iy ≡ 0 + iy [MOD p] :=
        Nat.ModEq.add_right iy (Nat.modEq_zero_iff_dvd.mpr hdvd)
      simpa using h2.symm.trans hcong
    have hix_lt : ix < p := ReflectDigit.digitAt_lt
    have hiy_lt : iy < p := ReflectDigit.digitAt_lt
    exact hdig (by
      have h3 := h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hiy_lt, Nat.mod_eq_of_lt hix_lt] at h3
      exact h3.symm)
  · have hkey : p ^ d * s0 + y.2.2.val
        = x.2.2.val + p ^ (B + 1) * K := by
      have hpow : p ^ d * p ^ (B - d + 1) = p ^ (B + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow2 : p ^ d * (p * hx) = hx * p ^ (d + 1) := by
        rw [pow_succ']; ring
      have hpow3 : p ^ d * (p * hy) = hy * p ^ (d + 1) := by
        rw [pow_succ']; ring
      have hmul : p ^ d * (s0 + (iy + p * hy))
          = p ^ d * (ix + p * hx + p ^ (B - d + 1) * K) := by
        rw [hs0_eq]
      calc p ^ d * s0 + y.2.2.val
          = p ^ d * (s0 + (iy + p * hy)) + L := by
            rw [hyval]
            have : p ^ d * (s0 + (iy + p * hy))
                = p ^ d * s0 + iy * p ^ d + hy * p ^ (d + 1) := by
              rw [mul_add, mul_add, hpow3]; ring
            omega
        _ = p ^ d * (ix + p * hx + p ^ (B - d + 1) * K) + L := by
            rw [hmul]
        _ = x.2.2.val + p ^ (B + 1) * K := by
            rw [hxval]
            have : p ^ d * (ix + p * hx + p ^ (B - d + 1) * K)
                = ix * p ^ d + hx * p ^ (d + 1) + p ^ (B + 1) * K := by
              rw [mul_add, mul_add, hpow2, ← mul_assoc, hpow]; ring
            omega
    have hcast : ((p ^ d * s0 : ℕ) : ZMod (p ^ (B + 1))) + y.2.2
        = x.2.2 := by
      have h := congrArg (fun n : ℕ => (n : ZMod (p ^ (B + 1)))) hkey
      push_cast at h
      have hpow0 : ((p : ZMod (p ^ (B + 1)))) ^ (B + 1) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hpow0, zero_mul, add_zero,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
      exact_mod_cast h
    have : (x - y).2.2 = x.2.2 - y.2.2 := rfl
    rw [this, ← hcast]
    abel

/-! ## Integrality of character values -/

/-- Standard additive character values are algebraic integers (roots of
unity). -/
theorem isIntegral_stdAddChar {n : ℕ} [NeZero n] (z : ZMod n) :
    IsIntegral ℤ (ZMod.stdAddChar z) := by
  refine ⟨Polynomial.X ^ n - 1, by simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (NeZero.ne n), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
  have h : (ZMod.stdAddChar z) ^ n = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have hz : n • z = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hz, AddChar.map_zero_eq_one]
  rw [h, sub_self]

/-- Product character values are algebraic integers. -/
theorem isIntegral_productChar (x y : G m k p B) :
    IsIntegral ℤ (productChar x y) := by
  simp only [productChar]
  exact ((isIntegral_stdAddChar _).mul (isIntegral_stdAddChar _)).mul
    (isIntegral_stdAddChar _)

/-- `star χ(x, y) = χ(-x, y)`, hence also an algebraic integer. -/
theorem star_productChar_eq (x y : G m k p B) :
    star (productChar x y) = productChar (-x) y := by
  have h := star_char_mul_char (r := p) (B := B + 1) x 0 y
  simp only [zero_sub] at h
  have h0 : productChar (0 : G m k p B) y = 1 := by
    simp only [productChar, Prod.fst_zero, Prod.snd_zero, zero_mul,
      AddChar.map_zero_eq_one, mul_one]
  rw [h0, mul_one] at h
  exact h


/-! ## Gram matrices on a low rectangle and the divisibility criterion -/

/-- Normalised Gram entry over a source bin:
`(1/N) ∑_{y ∈ Ybin} χ(x₁, y) conj χ(x₂, y)`. -/
noncomputable def gramBin (X : Finset (G m k p B))
    (Ybin : Finset (G m k p B)) (x₁ x₂ : G m k p B) : ℂ :=
  (X.card : ℂ)⁻¹
    * ∑ y ∈ Ybin, productChar x₁ y * star (productChar x₂ y)

/-- Dephased child Gram entry: remove the `ζ_p ^ (t * dig_d)` row/column
phases from the child Gram (note-168 §3: `K_t = A_t + B`). -/
noncomputable def dephasedGram (X Y : Finset (G m k p B)) (v t : ℕ)
    (x₁ x₂ : G m k p B) : ℂ :=
  (zeta p ^ (t * dig d x₁))⁻¹ * gramBin X (child d Y v t) x₁ x₂
    * zeta p ^ (t * dig d x₂)

/-- Note-168 §3 criterion (ii), in the form consumed here: every dangerous
child subtotal (rows agreeing below digit `d`, differing in digit `d`) is
divisible by `p ^ f`, `f = v_p(N)`, in the ring of algebraic integers.
Criterion (i) (at least `f` higher witnessed orders) implies this by
note-168 §2; that implication is not formalised here.  For `f = 0` it is
vacuous, since character values are algebraic integers. -/
def ChildDivisible (d : ℕ) (X Y : Finset (G m k p B)) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, low d x₁ = low d x₂ → dig d x₁ ≠ dig d x₂ →
    ∀ v : ℕ, v < p ^ (B - d) →
      ∃ α : ℂ, IsIntegral ℤ α ∧
        (∑ y ∈ child d Y v 0, productChar x₁ y * star (productChar x₂ y))
          = (p ^ (padicValNat p X.card) : ℂ) * α

/-- The criterion is vacuous when `p ∤ N` (odd spectator, `f = 0`). -/
theorem childDivisible_of_not_dvd (hp : p.Prime)
    {X Y : Finset (G m k p B)} (hN : ¬ p ∣ X.card) :
    ChildDivisible d X Y := by
  intro x₁ _ x₂ _ _ _ v _
  have hf : padicValNat p X.card = 0 :=
    padicValNat.eq_zero_of_not_dvd hN
  refine ⟨∑ y ∈ child d Y v 0, productChar x₁ y * star (productChar x₂ y),
    ?_, by rw [hf]; simp⟩
  apply IsIntegral.sum
  intro y _
  rw [star_productChar_eq]
  exact (isIntegral_productChar x₁ y).mul (isIntegral_productChar (-x₂) y)


end PaqBRC.ZeroFamilySupply
