module

public import PaqBRC.ZeroFamilySupply

@[expose] public section

/-!
# Eliminating the common block (note-168 §3, `B = 0`)

On a fixed low rectangle `ι = lowBin X d L` and fixed parent `v`, the
dephased child Gram matrices `K_t` split as `K_t = A_t + B`, where `A_t`
is the block-diagonal (in the deleted digit `dig d`) part and `B` is the
common off-block part, independent of `t` by the commonality proved in
`ZeroFamilySupply`.  Each `K_t` is idempotent (diagonal conjugation of
the complementary-prefix projection `projMatrix`), `∑_t A_t = Q` is the
Gram matrix of the parent bin, and `Q B = B Q = B` by nested Gram
products.  Summing the off-block entries of `K_t² = K_t` over `t` gives
`p (B²)_off = (p - 2) B`; under the divisibility criterion
`ChildDivisible` the entries of `B` are `p`-integral after clearing the
denominator `M = N / p ^ (v_p N)`, so for odd `p` the valuation lift
`offBlock_eq_zero_complex` forces `B = 0` off-block.  This supplies
`ChildSubtotalZero`, and with the prefix part, `RowZeroFamily`.
-/

namespace PaqBRC.CommonBlock

open Finset PaqBRC.ZeroFamilySupply PaqBRC.ReflectTrue PaqBRC.PrefixRankNorm

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]
variable {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}

/-! ## The matrices on a low rectangle -/

/-- Dephased child Gram matrix `K_t` on the low rectangle `lowBin X d L`. -/
noncomputable def Kmat (d : ℕ) (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (L v t : ℕ) :
    Matrix (lowBin X d L) (lowBin X d L) ℂ :=
  Matrix.of fun a b => dephasedGram (d := d) X Y v t a.1 b.1

/-- Block-diagonal part `A_t` of `K_t` (deleted digit preserved). -/
noncomputable def Amat (d : ℕ) (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (L v t : ℕ) :
    Matrix (lowBin X d L) (lowBin X d L) ℂ :=
  Matrix.of fun a b => if dig d a.1 = dig d b.1 then Kmat d X Y L v t a b else 0

/-- Common off-block part `B`: the off-block entries of `K_0`. -/
noncomputable def Bmat (d : ℕ) (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (L v : ℕ) :
    Matrix (lowBin X d L) (lowBin X d L) ℂ :=
  Matrix.of fun a b =>
    if dig d a.1 = dig d b.1 then 0
    else dephasedGram (d := d) X Y v 0 a.1 b.1

/-- Parent-bin Gram matrix `Q` on the low rectangle. -/
noncomputable def Qmat (d : ℕ) (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (L v : ℕ) :
    Matrix (lowBin X d L) (lowBin X d L) ℂ :=
  Matrix.of fun a b => gramBin X (lowBin Y (B - d) v) a.1 b.1

/-- Gram matrix of an arbitrary source set `S`, on the low rectangle. -/
noncomputable def Gmat (d : ℕ) (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (L : ℕ)
    (S : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) :
    Matrix (lowBin X d L) (lowBin X d L) ℂ :=
  Matrix.of fun a b => gramBin X S a.1 b.1

theorem mem_lowBin_X {L : ℕ} (a : lowBin X d L) :
    a.1 ∈ X ∧ low d a.1 = L :=
  mem_lowBin.mp a.2

theorem low_eq_of_mem {L : ℕ} (a b : lowBin X d L) :
    low d a.1 = low d b.1 := by
  rw [(mem_lowBin_X a).2, (mem_lowBin_X b).2]

/-! ## Gram entries as character sums; commonality of the off-block -/

theorem gramBin_eq_sum_char_sub
    (S : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (x₁ x₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    gramBin X S x₁ x₂
      = (X.card : ℂ)⁻¹ * ∑ y ∈ S, productChar (x₁ - x₂) y := by
  unfold gramBin
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [← star_char_mul_char (m := m) (n := k) (r := p) (B := B + 1) x₂ x₁ y]
  ring

/-- **Commonality**: for rows agreeing below digit `d` and differing in
digit `d`, the dephased child Gram entry is independent of `t`.  This is
`childMoment_common_of_axis` transported through `child_subtotal_eq`;
the dephasing congruence `s0 + dig_d x₂ ≡ dig_d x₁ [MOD p]` exactly
cancels the row/column phases. -/
theorem dephasedGram_common (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B) (hs : IsSpectralPair X Y)
    {x₁ x₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hlow : low d x₁ = low d x₂) (hdig : dig d x₁ ≠ dig d x₂)
    {v t : ℕ} (hv : v < p ^ (B - d)) (ht : t < p) :
    dephasedGram (d := d) X Y v t x₁ x₂
      = dephasedGram (d := d) X Y v 0 x₁ x₂ := by
  obtain ⟨s0, hs0, haxis, hcong⟩ :=
    exists_axis_form_of_same_low hp hd hlow hdig
  have hne : x₂ ≠ x₁ := fun h => hdig (by rw [h])
  have hsum : ∑ y ∈ Y, productChar (x₁ - x₂) y = 0 :=
    row_gram_zero (m := m) (n := k) (r := p) (B := B + 1) hs hx₂ hx₁ hne
  have hmoment := childMoment_common_of_axis hp hcop hd hsum hs0 haxis hv t ht
  have hsub_t : ∑ y ∈ child d Y v t, productChar (x₁ - x₂) y
      = zeta (p ^ (B - d + 1)) ^ (s0 * v) * zeta p ^ (s0 * t)
        * childMoment (d := d) (x₁ - x₂) Y v t :=
    child_subtotal_eq hd haxis hv ht
  have hsub_0 : ∑ y ∈ child d Y v 0, productChar (x₁ - x₂) y
      = zeta (p ^ (B - d + 1)) ^ (s0 * v) * zeta p ^ (s0 * 0)
        * childMoment (d := d) (x₁ - x₂) Y v 0 :=
    child_subtotal_eq hd haxis hv hp.pos
  have hgram_t : gramBin X (child d Y v t) x₁ x₂
      = (X.card : ℂ)⁻¹ * (zeta (p ^ (B - d + 1)) ^ (s0 * v)
          * zeta p ^ (s0 * t) * childMoment (d := d) (x₁ - x₂) Y v t) := by
    rw [gramBin_eq_sum_char_sub, hsub_t]
  have hgram_0 : gramBin X (child d Y v 0) x₁ x₂
      = (X.card : ℂ)⁻¹ * (zeta (p ^ (B - d + 1)) ^ (s0 * v)
          * childMoment (d := d) (x₁ - x₂) Y v t) := by
    rw [gramBin_eq_sum_char_sub, hsub_0, ← hmoment]
    simp
  have hz : zeta p ^ (s0 * t) * zeta p ^ (t * dig d x₂)
      = zeta p ^ (t * dig d x₁) := by
    rw [← pow_add]
    apply zeta_pow_modEq hp.ne_zero
    rw [show s0 * t + t * dig d x₂ = t * (s0 + dig d x₂) by ring]
    exact hcong.mul_left t
  have e1 : zeta p ^ (s0 * t) ≠ 0 := pow_ne_zero _ (zeta_ne_zero p)
  have e2 : zeta p ^ (t * dig d x₂) ≠ 0 := pow_ne_zero _ (zeta_ne_zero p)
  unfold dephasedGram
  rw [hgram_t, hgram_0]
  simp only [zero_mul, pow_zero, inv_one, one_mul, mul_one]
  rw [← hz]
  field_simp

/-- On the diagonal blocks the dephasing phases cancel. -/
theorem dephasedGram_eq_gramBin_of_dig_eq {v t : ℕ}
    {x₁ x₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (h : dig d x₁ = dig d x₂) :
    dephasedGram (d := d) X Y v t x₁ x₂
      = gramBin X (child d Y v t) x₁ x₂ := by
  unfold dephasedGram
  rw [h]
  have hne : zeta p ^ (t * dig d x₂) ≠ 0 := pow_ne_zero _ (zeta_ne_zero p)
  field_simp

theorem dephasedGram_zero_t {v : ℕ}
    (x₁ x₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    dephasedGram (d := d) X Y v 0 x₁ x₂
      = gramBin X (child d Y v 0) x₁ x₂ := by
  simp [dephasedGram]

/-- Child Gram entries vanish across different low parts
(complementary-prefix projection reduction at depth `d`). -/
theorem gramBin_child_eq_zero_of_low_ne (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B) (hs : IsSpectralPair X Y)
    {x x' : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (hx : x ∈ X) (hx' : x' ∈ X) (hlow : low d x ≠ low d x') (v t : ℕ) :
    gramBin X (child d Y v t) x x' = 0 := by
  by_cases hr : v < p ^ (B - d) ∧ t < p
  · obtain ⟨hv, ht⟩ := hr
    rw [gramBin_eq_sum_char_sub, child_eq_lowBin hp.pos hv ht]
    have h := partial_gram_zero (m := m) (n := k) (r := p) (B := B + 1)
      hp hcop hs (d := d) (by omega) hx' hx
      (fun hh => hlow hh.symm) (v + t * p ^ (B - d))
    rw [show B + 1 - d = B - d + 1 by omega] at h
    have hsum : ∑ y ∈ lowBin Y (B - d + 1) (v + t * p ^ (B - d)),
          productChar (x - x') y
        = ∑ y ∈ lowBin Y (B - d + 1) (v + t * p ^ (B - d)),
          star (productChar x' y) * productChar x y :=
      Finset.sum_congr rfl fun y _ =>
        (star_char_mul_char (m := m) (n := k) (r := p) (B := B + 1)
          x' x y).symm
    rw [hsum, h, mul_zero]
  · rw [child_eq_empty_of_not_lt hp.pos hr]
    simp [gramBin]

/-- Parent-bin Gram entries vanish across different deleted digits
(the bin filtering `bin_sum_eq_zero_of_axis_dvd`). -/
theorem gramBin_lowBin_eq_zero_of_dig_ne (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B) (hs : IsSpectralPair X Y)
    {x₁ x₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hlow : low d x₁ = low d x₂) (hdig : dig d x₁ ≠ dig d x₂) (v : ℕ) :
    gramBin X (lowBin Y (B - d) v) x₁ x₂ = 0 := by
  obtain ⟨s0, hs0, haxis, -⟩ := exists_axis_form_of_same_low hp hd hlow hdig
  have hne : x₂ ≠ x₁ := fun h => hdig (by rw [h])
  have hsum : ∑ y ∈ Y, productChar (x₁ - x₂) y = 0 :=
    row_gram_zero (m := m) (n := k) (r := p) (B := B + 1) hs hx₂ hx₁ hne
  obtain ⟨hval, hdig'⟩ := axis_val_conditions hp hd hs0
  have hbin : ∑ y ∈ lowBin Y (B - d) v, productChar (x₁ - x₂) y = 0 :=
    bin_sum_eq_zero_of_axis_dvd hp hcop hd hsum
      (by rw [haxis]; exact hval) (by rw [haxis]; exact hdig') v
  rw [gramBin_eq_sum_char_sub, hbin, mul_zero]

/-! ## 1. `K_t = A_t + B` -/

theorem kmat_eq_add (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y)
    {L v t : ℕ} (hv : v < p ^ (B - d)) (ht : t < p) :
    Kmat d X Y L v t = Amat d X Y L v t + Bmat d X Y L v := by
  ext a b
  simp only [Matrix.add_apply, Amat, Bmat, Kmat, Matrix.of_apply]
  by_cases hdig : dig d a.1 = dig d b.1
  · rw [if_pos hdig, if_pos hdig, add_zero]
  · rw [if_neg hdig, if_neg hdig, zero_add]
    exact dephasedGram_common hp hcop hd hs
      (mem_lowBin_X a).1 (mem_lowBin_X b).1 (low_eq_of_mem a b) hdig hv ht

/-! ## 2. `K_t` is idempotent -/

theorem kmat_mul_self (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y)
    {L v t : ℕ} (hv : v < p ^ (B - d)) (ht : t < p) :
    Kmat d X Y L v t * Kmat d X Y L v t = Kmat d X Y L v t := by
  have hG : ∀ a b : lowBin X d L,
      gramBin X (child d Y v t) a.1 b.1
        = projMatrix (m := m) (n := k) (r := p) (B := B + 1)
            X Y d L (v + t * p ^ (B - d)) a b := by
    intro a b
    unfold gramBin
    rw [projMatrix_apply, child_eq_lowBin hp.pos hv ht,
      show B + 1 - d = B - d + 1 by omega]
  have hP := projMatrix_mul_self (m := m) (n := k) (r := p) (B := B + 1)
    hp hcop hs (d := d) (by omega) L (v + t * p ^ (B - d))
  ext a b
  rw [Matrix.mul_apply]
  have hsum : ∑ c : lowBin X d L, Kmat d X Y L v t a c * Kmat d X Y L v t c b
      = (zeta p ^ (t * dig d a.1))⁻¹ * zeta p ^ (t * dig d b.1)
        * ∑ c : lowBin X d L,
            gramBin X (child d Y v t) a.1 c.1
              * gramBin X (child d Y v t) c.1 b.1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Kmat, Matrix.of_apply, dephasedGram]
    have hne : zeta p ^ (t * dig d c.1) ≠ 0 :=
      pow_ne_zero _ (zeta_ne_zero p)
    have hne' : zeta p ^ (t * dig d a.1) ≠ 0 :=
      pow_ne_zero _ (zeta_ne_zero p)
    field_simp
  rw [hsum]
  have hGG : ∑ c : lowBin X d L,
        gramBin X (child d Y v t) a.1 c.1
          * gramBin X (child d Y v t) c.1 b.1
      = gramBin X (child d Y v t) a.1 b.1 := by
    calc ∑ c : lowBin X d L,
            gramBin X (child d Y v t) a.1 c.1
              * gramBin X (child d Y v t) c.1 b.1
        = ∑ c : lowBin X d L,
            projMatrix (m := m) (n := k) (r := p) (B := B + 1)
                X Y d L (v + t * p ^ (B - d)) a c
              * projMatrix (m := m) (n := k) (r := p) (B := B + 1)
                X Y d L (v + t * p ^ (B - d)) c b :=
          Finset.sum_congr rfl fun c _ => by rw [hG a c, hG c b]
      _ = (projMatrix (m := m) (n := k) (r := p) (B := B + 1)
              X Y d L (v + t * p ^ (B - d))
            * projMatrix (m := m) (n := k) (r := p) (B := B + 1)
              X Y d L (v + t * p ^ (B - d))) a b :=
          Matrix.mul_apply.symm
      _ = projMatrix (m := m) (n := k) (r := p) (B := B + 1)
            X Y d L (v + t * p ^ (B - d)) a b := by rw [hP]
      _ = gramBin X (child d Y v t) a.1 b.1 := (hG a b).symm
  rw [hGG]
  simp only [Kmat, Matrix.of_apply, dephasedGram]
  ring

/-! ## 3. `∑_t A_t = Q` -/

theorem sum_amat_eq_qmat (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y) {L v : ℕ} :
    ∑ t ∈ Finset.range p, Amat d X Y L v t = Qmat d X Y L v := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hdig : dig d a.1 = dig d b.1
  · have hA : ∀ t : ℕ, Amat d X Y L v t a b
        = gramBin X (child d Y v t) a.1 b.1 := by
      intro t
      simp only [Amat, Matrix.of_apply, if_pos hdig, Kmat]
      exact dephasedGram_eq_gramBin_of_dig_eq hdig
    rw [Finset.sum_congr rfl (fun t _ => hA t)]
    simp only [Qmat, Matrix.of_apply]
    unfold gramBin
    rw [← Finset.mul_sum]
    congr 1
    symm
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
  · have hA : ∀ t : ℕ, Amat d X Y L v t a b = 0 := by
      intro t
      simp only [Amat, Matrix.of_apply, if_neg hdig]
    rw [Finset.sum_congr rfl (fun t _ => hA t), Finset.sum_const_zero]
    simp only [Qmat, Matrix.of_apply]
    exact (gramBin_lowBin_eq_zero_of_dig_ne hp hcop hd hs
      (mem_lowBin_X a).1 (mem_lowBin_X b).1 (low_eq_of_mem a b) hdig v).symm

/-! ## 4. Nested Gram products: `Q K_0 = K_0 Q = K_0`, `Q A_0 = A_0 Q = A_0`,
hence `Q B = B Q = B` -/

/-- Gram product over the full row set: column orthogonality gives the
intersection. -/
theorem gramBin_mul_sum (hs : IsSpectralPair X Y)
    {S₁ S₂ : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hS₁ : S₁ ⊆ Y) (hS₂ : S₂ ⊆ Y)
    {a b : ZMod m × ZMod k × ZMod (p ^ (B + 1))} (ha : a ∈ X) :
    ∑ c ∈ X, gramBin X S₁ a c * gramBin X S₂ c b
      = gramBin X (S₁ ∩ S₂) a b := by
  have hN : (X.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  have hexpand : ∀ c : ZMod m × ZMod k × ZMod (p ^ (B + 1)),
      gramBin X S₁ a c * gramBin X S₂ c b
        = ∑ y ∈ S₁, ∑ y' ∈ S₂, (X.card : ℂ)⁻¹ ^ 2
            * ((productChar a y * star (productChar b y'))
              * (star (productChar c y) * productChar c y')) := by
    intro c
    unfold gramBin
    calc (X.card : ℂ)⁻¹
            * (∑ y ∈ S₁, productChar a y * star (productChar c y))
          * ((X.card : ℂ)⁻¹
            * ∑ y' ∈ S₂, productChar c y' * star (productChar b y'))
        = (X.card : ℂ)⁻¹ ^ 2
            * ((∑ y ∈ S₁, productChar a y * star (productChar c y))
              * ∑ y' ∈ S₂, productChar c y' * star (productChar b y')) := by
          ring
      _ = ∑ y ∈ S₁, ∑ y' ∈ S₂, (X.card : ℂ)⁻¹ ^ 2
            * ((productChar a y * star (productChar b y'))
              * (star (productChar c y) * productChar c y')) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y' _
          ring
  calc ∑ c ∈ X, gramBin X S₁ a c * gramBin X S₂ c b
      = ∑ y ∈ S₁, ∑ y' ∈ S₂, ∑ c ∈ X, (X.card : ℂ)⁻¹ ^ 2
          * ((productChar a y * star (productChar b y'))
            * (star (productChar c y) * productChar c y')) := by
        rw [Finset.sum_congr rfl (fun c _ => hexpand c),
          Finset.sum_comm (s := X) (t := S₁)]
        apply Finset.sum_congr rfl
        intro y _
        exact Finset.sum_comm (s := X) (t := S₂)
    _ = ∑ y ∈ S₁, ∑ y' ∈ S₂, (X.card : ℂ)⁻¹ ^ 2
          * ((productChar a y * star (productChar b y'))
            * (if y = y' then (X.card : ℂ) else 0)) := by
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro y' hy'
        rw [← Finset.mul_sum]
        congr 1
        have hcol : ∑ c ∈ X, star (productChar c y) * productChar c y'
            = if y = y' then (X.card : ℂ) else 0 :=
          col_gram (m := m) (n := k) (r := p) (B := B + 1) hs
            (hS₁ hy) (hS₂ hy')
        rw [← Finset.mul_sum, hcol]
    _ = gramBin X (S₁ ∩ S₂) a b := by
        unfold gramBin
        rw [Finset.mul_sum, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy₂ : y ∈ S₂
        · rw [if_pos hy₂, Finset.sum_eq_single y]
          · field_simp
            simp
            ring
          · intro y' _ hy'ne
            rw [if_neg (fun h => hy'ne h.symm)]
            simp
          · intro h
            exact absurd hy₂ h
        · rw [if_neg hy₂]
          apply Finset.sum_eq_zero
          intro y' hy'
          rw [if_neg (fun h => hy₂ (h.symm.subst hy'))]
          simp

/-- Gram product on the low rectangle, given the extension terms
(`c ∈ X` outside the rectangle) vanish. -/
theorem gmat_mul (hs : IsSpectralPair X Y) {L : ℕ}
    {S₁ S₂ : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hS₁ : S₁ ⊆ Y) (hS₂ : S₂ ⊆ Y)
    (hext : ∀ a b : lowBin X d L,
      ∀ c ∈ X, c ∉ lowBin X d L →
        gramBin X S₁ a.1 c * gramBin X S₂ c b.1 = 0) :
    Gmat d X L S₁ * Gmat d X L S₂ = Gmat d X L (S₁ ∩ S₂) := by
  ext a b
  rw [Matrix.mul_apply]
  have hsum : ∑ c : lowBin X d L, Gmat d X L S₁ a c * Gmat d X L S₂ c b
      = ∑ c ∈ X, gramBin X S₁ a.1 c * gramBin X S₂ c b.1 := by
    simp only [Gmat, Matrix.of_apply]
    rw [Finset.sum_coe_sort (lowBin X d L)
      (fun c => gramBin X S₁ a.1 c * gramBin X S₂ c b.1)]
    exact Finset.sum_subset
      (fun c hc => (mem_lowBin.mp hc).1)
      (fun c hcX hcnot => hext a b c hcX hcnot)
  rw [hsum, gramBin_mul_sum hs hS₁ hS₂ (mem_lowBin_X a).1]
  rfl

theorem child_subset_lowBin (v : ℕ) :
    child d Y v 0 ⊆ lowBin Y (B - d) v := by
  intro y hy
  obtain ⟨hyY, hlow, -⟩ := Finset.mem_filter.mp hy
  exact mem_lowBin.mpr ⟨hyY, hlow⟩

theorem qmat_mul_kmat_zero (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y) {L v : ℕ} :
    Qmat d X Y L v * Kmat d X Y L v 0 = Kmat d X Y L v 0 := by
  have hQ : Qmat d X Y L v = Gmat d X L (lowBin Y (B - d) v) := rfl
  have hK : Kmat d X Y L v 0 = Gmat d X L (child d Y v 0) := by
    ext a b
    simp only [Kmat, Gmat, Matrix.of_apply]
    exact dephasedGram_zero_t a.1 b.1
  rw [hQ, hK, gmat_mul (S₁ := lowBin Y (B - d) v) (S₂ := child d Y v 0) hs
    (fun y hy => (mem_lowBin.mp hy).1)
    (fun y hy => (Finset.mem_filter.mp hy).1)
    (fun a b c hcX hcnot => by
      have hlowc : low d c ≠ L :=
        fun h => hcnot (mem_lowBin.mpr ⟨hcX, h⟩)
      have h0 : gramBin X (child d Y v 0) c b.1 = 0 :=
        gramBin_child_eq_zero_of_low_ne hp hcop hd hs hcX
          (mem_lowBin_X b).1 (by rw [(mem_lowBin_X b).2]; exact hlowc) v 0
      rw [h0, mul_zero]),
    Finset.inter_eq_right.mpr (child_subset_lowBin v)]

theorem kmat_zero_mul_qmat (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y) {L v : ℕ} :
    Kmat d X Y L v 0 * Qmat d X Y L v = Kmat d X Y L v 0 := by
  have hQ : Qmat d X Y L v = Gmat d X L (lowBin Y (B - d) v) := rfl
  have hK : Kmat d X Y L v 0 = Gmat d X L (child d Y v 0) := by
    ext a b
    simp only [Kmat, Gmat, Matrix.of_apply]
    exact dephasedGram_zero_t a.1 b.1
  rw [hQ, hK, gmat_mul (S₁ := child d Y v 0) (S₂ := lowBin Y (B - d) v) hs
    (fun y hy => (Finset.mem_filter.mp hy).1)
    (fun y hy => (mem_lowBin.mp hy).1)
    (fun a b c hcX hcnot => by
      have hlowc : low d c ≠ L :=
        fun h => hcnot (mem_lowBin.mpr ⟨hcX, h⟩)
      have h0 : gramBin X (child d Y v 0) a.1 c = 0 :=
        gramBin_child_eq_zero_of_low_ne hp hcop hd hs
          (mem_lowBin_X a).1 hcX
          (by rw [(mem_lowBin_X a).2]; exact fun h => hlowc h.symm) v 0
      rw [h0, zero_mul]),
    Finset.inter_eq_left.mpr (child_subset_lowBin v)]

theorem qmat_apply_eq_zero_of_dig_ne (hp : p.Prime)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B) (hs : IsSpectralPair X Y)
    {L v : ℕ} {a b : lowBin X d L} (hdig : dig d a.1 ≠ dig d b.1) :
    Qmat d X Y L v a b = 0 := by
  simp only [Qmat, Matrix.of_apply]
  exact gramBin_lowBin_eq_zero_of_dig_ne hp hcop hd hs
    (mem_lowBin_X a).1 (mem_lowBin_X b).1 (low_eq_of_mem a b) hdig v

theorem qmat_mul_amat_zero (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y) {L v : ℕ} :
    Qmat d X Y L v * Amat d X Y L v 0 = Amat d X Y L v 0 := by
  ext a b
  by_cases hdig : dig d a.1 = dig d b.1
  · have hsum_eq : (Qmat d X Y L v * Amat d X Y L v 0) a b
        = (Qmat d X Y L v * Kmat d X Y L v 0) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : dig d c.1 = dig d b.1
      · simp only [Amat, Matrix.of_apply, if_pos hc]
      · have hQ0 : Qmat d X Y L v a c = 0 :=
          qmat_apply_eq_zero_of_dig_ne hp hcop hd hs
            (fun h => hc (h.symm.trans hdig))
        simp only [Amat, Matrix.of_apply, if_neg hc]
        rw [hQ0, zero_mul, zero_mul]
    rw [hsum_eq, qmat_mul_kmat_zero hp hcop hd hs]
    simp only [Amat, Matrix.of_apply, if_pos hdig]
  · rw [Matrix.mul_apply]
    have hterm : ∀ c : lowBin X d L, Qmat d X Y L v a c * Amat d X Y L v 0 c b = 0 := by
      intro c
      by_cases hc : dig d c.1 = dig d b.1
      · exact mul_eq_zero_of_left
          (qmat_apply_eq_zero_of_dig_ne hp hcop hd hs
            (fun h => hdig (h.trans hc))) _
      · simp only [Amat, Matrix.of_apply, if_neg hc, mul_zero]
    rw [Finset.sum_eq_zero (fun c _ => hterm c)]
    simp only [Amat, Matrix.of_apply, if_neg hdig]

theorem amat_zero_mul_qmat (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y) {L v : ℕ} :
    Amat d X Y L v 0 * Qmat d X Y L v = Amat d X Y L v 0 := by
  ext a b
  by_cases hdig : dig d a.1 = dig d b.1
  · have hsum_eq : (Amat d X Y L v 0 * Qmat d X Y L v) a b
        = (Kmat d X Y L v 0 * Qmat d X Y L v) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : dig d a.1 = dig d c.1
      · simp only [Amat, Matrix.of_apply, if_pos hc]
      · have hQ0 : Qmat d X Y L v c b = 0 :=
          qmat_apply_eq_zero_of_dig_ne hp hcop hd hs
            (fun h => hc (hdig.trans h.symm))
        simp only [Amat, Matrix.of_apply, if_neg hc]
        rw [hQ0, mul_zero, mul_zero]
    rw [hsum_eq, kmat_zero_mul_qmat hp hcop hd hs]
    simp only [Amat, Matrix.of_apply, if_pos hdig]
  · rw [Matrix.mul_apply]
    have hterm : ∀ c : lowBin X d L, Amat d X Y L v 0 a c * Qmat d X Y L v c b = 0 := by
      intro c
      by_cases hc : dig d a.1 = dig d c.1
      · exact mul_eq_zero_of_right _
          (qmat_apply_eq_zero_of_dig_ne hp hcop hd hs
            (fun h => hdig (hc.trans h)))
      · simp only [Amat, Matrix.of_apply, if_neg hc, zero_mul]
    rw [Finset.sum_eq_zero (fun c _ => hterm c)]
    simp only [Amat, Matrix.of_apply, if_neg hdig]

theorem bmat_eq_kmat_sub_amat {L v : ℕ} :
    Bmat d X Y L v = Kmat d X Y L v 0 - Amat d X Y L v 0 := by
  ext a b
  simp only [Matrix.sub_apply, Amat, Bmat, Matrix.of_apply]
  by_cases hdig : dig d a.1 = dig d b.1
  · rw [if_pos hdig, if_pos hdig, sub_self]
  · rw [if_neg hdig, if_neg hdig]
    simp only [Kmat, Matrix.of_apply, sub_zero]

theorem qmat_mul_bmat (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y) {L v : ℕ} :
    Qmat d X Y L v * Bmat d X Y L v = Bmat d X Y L v := by
  rw [bmat_eq_kmat_sub_amat, Matrix.mul_sub,
    qmat_mul_kmat_zero hp hcop hd hs, qmat_mul_amat_zero hp hcop hd hs,
    ← bmat_eq_kmat_sub_amat]

theorem bmat_mul_qmat (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y) {L v : ℕ} :
    Bmat d X Y L v * Qmat d X Y L v = Bmat d X Y L v := by
  rw [bmat_eq_kmat_sub_amat, Matrix.sub_mul,
    kmat_zero_mul_qmat hp hcop hd hs, amat_zero_mul_qmat hp hcop hd hs,
    ← bmat_eq_kmat_sub_amat]

/-! ## 5. The off-block identity `p (B²)_off = (p - 2) B` -/

theorem bmat_identity (hp : p.Prime) (hcop : Nat.Coprime p (m * k))
    (hd : d ≤ B) (hs : IsSpectralPair X Y)
    {L v : ℕ} (hv : v < p ^ (B - d))
    {a b : lowBin X d L} (hdig : dig d a.1 ≠ dig d b.1) :
    (p : ℂ) * (Bmat d X Y L v * Bmat d X Y L v) a b
      = ((p : ℂ) - 2) * Bmat d X Y L v a b := by
  have hsumK : ∑ t ∈ Finset.range p, Kmat d X Y L v t * Kmat d X Y L v t
      = ∑ t ∈ Finset.range p, Kmat d X Y L v t :=
    Finset.sum_congr rfl fun t ht =>
      kmat_mul_self hp hcop hd hs hv (Finset.mem_range.mp ht)
  have hexpand : ∑ t ∈ Finset.range p, Kmat d X Y L v t * Kmat d X Y L v t
      = (∑ t ∈ Finset.range p, Amat d X Y L v t * Amat d X Y L v t)
        + Qmat d X Y L v * Bmat d X Y L v + Bmat d X Y L v * Qmat d X Y L v
        + (p : ℂ) • (Bmat d X Y L v * Bmat d X Y L v) := by
    calc ∑ t ∈ Finset.range p, Kmat d X Y L v t * Kmat d X Y L v t
        = ∑ t ∈ Finset.range p,
            (Amat d X Y L v t + Bmat d X Y L v) * (Amat d X Y L v t + Bmat d X Y L v) :=
          Finset.sum_congr rfl fun t ht => by
            rw [kmat_eq_add hp hcop hd hs hv (Finset.mem_range.mp ht)]
      _ = ∑ t ∈ Finset.range p,
            (Amat d X Y L v t * Amat d X Y L v t + Amat d X Y L v t * Bmat d X Y L v
              + Bmat d X Y L v * Amat d X Y L v t + Bmat d X Y L v * Bmat d X Y L v) :=
          Finset.sum_congr rfl fun t _ => by noncomm_ring
      _ = (∑ t ∈ Finset.range p, Amat d X Y L v t * Amat d X Y L v t)
            + (∑ t ∈ Finset.range p, Amat d X Y L v t * Bmat d X Y L v)
            + (∑ t ∈ Finset.range p, Bmat d X Y L v * Amat d X Y L v t)
            + ∑ t ∈ Finset.range p, Bmat d X Y L v * Bmat d X Y L v := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
      _ = (∑ t ∈ Finset.range p, Amat d X Y L v t * Amat d X Y L v t)
            + Qmat d X Y L v * Bmat d X Y L v + Bmat d X Y L v * Qmat d X Y L v
            + (p : ℂ) • (Bmat d X Y L v * Bmat d X Y L v) := by
          rw [← Finset.sum_mul, sum_amat_eq_qmat hp hcop hd hs,
            ← Finset.mul_sum, sum_amat_eq_qmat hp hcop hd hs,
            Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
  have hrhs : ∑ t ∈ Finset.range p, Kmat d X Y L v t
      = Qmat d X Y L v + (p : ℂ) • Bmat d X Y L v := by
    calc ∑ t ∈ Finset.range p, Kmat d X Y L v t
        = ∑ t ∈ Finset.range p, (Amat d X Y L v t + Bmat d X Y L v) :=
          Finset.sum_congr rfl fun t ht =>
            kmat_eq_add hp hcop hd hs hv (Finset.mem_range.mp ht)
      _ = (∑ t ∈ Finset.range p, Amat d X Y L v t)
            + ∑ t ∈ Finset.range p, Bmat d X Y L v :=
          Finset.sum_add_distrib
      _ = Qmat d X Y L v + (p : ℂ) • Bmat d X Y L v := by
          rw [sum_amat_eq_qmat hp hcop hd hs, Finset.sum_const,
            Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
  have hentry := congrArg
    (fun M : Matrix (lowBin X d L) (lowBin X d L) ℂ => M a b)
    (hexpand.symm.trans (hsumK.trans hrhs))
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  have hAA : (∑ t ∈ Finset.range p, Amat d X Y L v t * Amat d X Y L v t) a b = 0 := by
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : dig d a.1 = dig d c.1
    · have hc2 : dig d c.1 ≠ dig d b.1 := fun h => hdig (hc.trans h)
      simp only [Amat, Matrix.of_apply, if_neg hc2, mul_zero]
    · simp only [Amat, Matrix.of_apply, if_neg hc, zero_mul]
  rw [hAA, qmat_apply_eq_zero_of_dig_ne hp hcop hd hs hdig,
    qmat_mul_bmat hp hcop hd hs, bmat_mul_qmat hp hcop hd hs] at hentry
  linear_combination hentry

/-! ## 6. `B = 0` off-block, via `p`-integrality and the valuation lift -/

theorem bmat_apply_eq_zero_of_dig_ne (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B) (hs : IsSpectralPair X Y)
    (hcrit : ChildDivisible d X Y)
    {L v : ℕ} (hv : v < p ^ (B - d))
    {a b : lowBin X d L} (hdig : dig d a.1 ≠ dig d b.1) :
    Bmat d X Y L v a b = 0 := by
  have hXne : X.card ≠ 0 :=
    (Finset.card_pos.mpr ⟨a.1, (mem_lowBin_X a).1⟩).ne'
  set f := padicValNat p X.card with hf
  set M := X.card / p ^ f with hMdef
  have hcard : X.card = M * p ^ f :=
    (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hM : ¬ p ∣ M := by
    intro hdvd
    haveI : Fact p.Prime := ⟨hp⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hXne
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    show X.card = p ^ (f + 1) * c
    rw [hcard, hc, pow_succ]
    ring
  have hint : ∀ i j : lowBin X d L, IsIntegral ℤ ((M : ℂ) * Bmat d X Y L v i j) := by
    intro i j
    by_cases hdigij : dig d i.1 = dig d j.1
    · simp only [Bmat, Matrix.of_apply, if_pos hdigij, mul_zero]
      exact isIntegral_zero
    · obtain ⟨α, hα, hsumα⟩ := hcrit i.1 (mem_lowBin_X i).1
        j.1 (mem_lowBin_X j).1 (low_eq_of_mem i j) hdigij v hv
      have hMeq : (M : ℂ) * Bmat d X Y L v i j = α := by
        have hB : Bmat d X Y L v i j
            = (X.card : ℂ)⁻¹ * ((p : ℂ) ^ f * α) := by
          simp only [Bmat, Matrix.of_apply, if_neg hdigij]
          rw [dephasedGram_zero_t]
          unfold gramBin
          rw [hsumα]
        have hcardC : (X.card : ℂ) = (M : ℂ) * (p : ℂ) ^ f := by
          rw [hcard]
          push_cast
          ring
        have hM0 : (M : ℂ) ≠ 0 := by
          apply Nat.cast_ne_zero.mpr
          intro hM0
          rw [hM0, zero_mul] at hcard
          exact hXne hcard
        have hp0 : (p : ℂ) ^ f ≠ 0 :=
          pow_ne_zero f (Nat.cast_ne_zero.mpr hp.ne_zero)
        rw [hB, hcardC]
        field_simp
      rw [hMeq]
      exact hα
  have hid : ∀ i j : lowBin X d L, dig d i.1 ≠ dig d j.1 →
      (p : ℂ) * (Bmat d X Y L v * Bmat d X Y L v) i j
        = ((p : ℂ) - 2) * Bmat d X Y L v i j :=
    fun i j h => bmat_identity hp hcop hd hs hv h
  exact PaqBRC.offBlock_eq_zero_complex
    (fun a : lowBin X d L => dig d a.1) (Bmat d X Y L v) hp hp2 hM hint hid a b hdig

/-! ## 7. Main theorems -/

/-- **`ChildSubtotalZero` supplied** under the divisibility criterion:
the common off-block vanishes, hence every dangerous child subtotal
vanishes (commonality transports `t = 0` to general `t`). -/
theorem childSubtotalZero_of_criterion (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B) (hs : IsSpectralPair X Y)
    (hcrit : ChildDivisible d X Y) :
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
  have hB0 : Bmat d X Y L v ⟨x₂, ha_mem⟩ ⟨x₁, hb_mem⟩ = 0 :=
    bmat_apply_eq_zero_of_dig_ne hp hp2 hcop hd hs hcrit hv hdig'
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
  have hN : (X.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x₁, hx₁⟩).ne'
  have hsum : (∑ y ∈ child d Y v t,
      productChar x₂ y * star (productChar x₁ y)) = 0 :=
    (mul_eq_zero.mp hgram).resolve_left (inv_ne_zero hN)
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- **`RowZeroFamily` supplied**: prefix part plus the eliminated
common block. -/
theorem rowZeroFamily_of_criterion (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B) (hs : IsSpectralPair X Y)
    (hcrit : ChildDivisible d X Y) :
    RowZeroFamily d X Y :=
  rowZeroFamily_of_prefixZero_childSubtotalZero
    (prefixZero_of_spectralPair hp hcop hd hs)
    (childSubtotalZero_of_criterion hp hp2 hcop hd hs hcrit)

#check @kmat_eq_add
#check @kmat_mul_self
#check @sum_amat_eq_qmat
#check @qmat_mul_bmat
#check @bmat_mul_qmat
#check @bmat_identity
#check @bmat_apply_eq_zero_of_dig_ne
#check @childSubtotalZero_of_criterion
#check @rowZeroFamily_of_criterion
#print axioms kmat_eq_add
#print axioms kmat_mul_self
#print axioms sum_amat_eq_qmat
#print axioms qmat_mul_bmat
#print axioms bmat_mul_qmat
#print axioms bmat_identity
#print axioms bmat_apply_eq_zero_of_dig_ne
#print axioms childSubtotalZero_of_criterion
#print axioms rowZeroFamily_of_criterion

end PaqBRC.CommonBlock
