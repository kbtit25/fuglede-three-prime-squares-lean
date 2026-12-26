module

public import PaqBRC.FourierDuality
public import PaqBRC.SupportTiling
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Complementary-prefix rank and horizontal norm (note-172 §1)

For a spectral pair `X Y` in `ZMod m × ZMod n × ZMod (r^B)` with `r` prime
coprime to `m * n`, this file proves, from the spectral pair alone:

* (A) complementary-prefix divisibility: for nonempty bins
  `X_L = {x ∈ X | x.2.2.val % r^d = L}` and
  `Y_v = {y ∈ Y | y.2.2.val % r^(B-d) = v}`, `X.card ∣ X_L.card * Y_v.card`;
* (B) the horizontal norm bound
  `X.card ≤ (m * n) * r ^ (pureCount X d + pureCount Y (B - d))`.

The key algebraic step is relative cyclotomy in the following elementary
form: a vanishing character sum is a polynomial in `ζ_{mn r^B}` with integer
coefficients, hence divisible by the cyclotomic polynomial, hence vanishing
at every Galois conjugate `ζ^W`; choosing `W ≡ 1 [MOD m*n]`, `W ≡ w [MOD r^B]`
fixes the horizontal part and multiplies the `r`-axis by `w`.  Unit averaging
then isolates complementary prefix bins (partial Gram vanishing), and the
usual projection / dephasing / Parseval / alias argument gives (A) and (B).
-/

namespace PaqBRC.PrefixRankNorm

open Finset Polynomial

variable {m n r B : ℕ} [NeZero m] [NeZero n] [NeZero r]

/-- The ambient group `H × C_{r^B}` with `H = ZMod m × ZMod n`. -/
abbrev G (m n r B : ℕ) := ZMod m × ZMod n × ZMod (r ^ B)

/-- Pure `r`-mark at level `k`: vanishing of the pure character sum. -/
def PureMark (Z : Finset (G m n r B)) (k : ℕ) : Prop :=
  (∑ z ∈ Z, ZMod.stdAddChar ((z.2.2.val : ZMod (r ^ k)))) = 0

/-- The set of pure marks of `Z` in `[1, d]`. -/
noncomputable def pureMarks (Z : Finset (G m n r B)) (d : ℕ) : Finset ℕ :=
  letI := Classical.decPred (PureMark Z)
  (Finset.Icc 1 d).filter (PureMark Z)

/-- `b_Z(d)`: number of pure marks of `Z` in `[1, d]`. -/
noncomputable def pureCount (Z : Finset (G m n r B)) (d : ℕ) : ℕ :=
  (pureMarks Z d).card

/-- Low-prefix bin at depth `d`. -/
def lowBin (Z : Finset (G m n r B)) (d L : ℕ) : Finset (G m n r B) :=
  Z.filter fun z => z.2.2.val % r ^ d = L

theorem mem_lowBin {Z : Finset (G m n r B)} {d L : ℕ} {z : G m n r B} :
    z ∈ lowBin Z d L ↔ z ∈ Z ∧ z.2.2.val % r ^ d = L :=
  Finset.mem_filter

theorem mem_pureMarks {Z : Finset (G m n r B)} {d k : ℕ} :
    k ∈ pureMarks Z d ↔ (1 ≤ k ∧ k ≤ d) ∧ PureMark Z k := by
  classical
  simp [pureMarks, Finset.mem_Icc]

/-! ## Cyclotomic conjugation of a vanishing sum of root-of-unity powers -/

/-- If `∑ ζ^(e i) = 0` for a primitive `N`-th root `ζ`, then the same holds
at every Galois conjugate `ζ^W`, `W` coprime to `N`: the sum is the value of
an integer polynomial at `ζ`, which is therefore divisible by `Φ_N`. -/
theorem conj_zero {N : ℕ} (hN : 0 < N) {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (h : ∑ i ∈ s, ζ ^ (e i) = 0) {W : ℕ} (hW : Nat.Coprime W N) :
    ∑ i ∈ s, ζ ^ (W * e i) = 0 := by
  let P : ℚ[X] := ∑ i ∈ s, X ^ (e i)
  have hP : aeval ζ P = 0 := by
    simp [P, h]
  have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd_iff.mpr hP
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hN] at hdvd
  have hζW : IsPrimitiveRoot (ζ ^ W) N := hζ.pow_of_coprime W hW
  have hdvd2 : minpoly ℚ (ζ ^ W) ∣ P := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζW hN]; exact hdvd
  have h2 : aeval (ζ ^ W) P = 0 := minpoly.dvd_iff.mp hdvd2
  simp only [P, map_sum, map_pow, aeval_X, ← pow_mul] at h2
  exact h2

/-- A positive inverse modulo `N` of a number coprime to `N`. -/
theorem exists_inv_modEq {s N : ℕ} (h : Nat.Coprime s N) :
    ∃ u, 0 < u ∧ u * s ≡ 1 [MOD N] := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hs : s = 1 := by simpa using h
    exact ⟨1, one_pos, by simp [hs]⟩
  haveI : NeZero N := ⟨hN⟩
  let u := (ZMod.unitOfCoprime s h)⁻¹
  refine ⟨(u : ZMod N).val + N, by positivity, ?_⟩
  have hu : ((u : ZMod N).val : ZMod N) * (s : ZMod N) = 1 := by
    rw [ZMod.natCast_zmod_val]
    have := congrArg (fun t : (ZMod N)ˣ => (t : ZMod N)) (inv_mul_cancel u)
    simpa [u, ZMod.coe_unitOfCoprime] using this
  have hmod : (u : ZMod N).val * s ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hu
  calc ((u : ZMod N).val + N) * s = (u : ZMod N).val * s + N * s := by ring
    _ ≡ (u : ZMod N).val * s [MOD N] :=
        ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by
          rw [Nat.add_sub_cancel_left]; exact dvd_mul_right N s)).symm
    _ ≡ 1 [MOD N] := hmod

/-! ## Exponential form of the standard character -/

/-- `ζ_t = exp(2πi/t)`. -/
noncomputable def zeta (t : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / t)

theorem zeta_primitive {t : ℕ} (ht : t ≠ 0) : IsPrimitiveRoot (zeta t) t :=
  Complex.isPrimitiveRoot_exp t ht

theorem stdChar_natCast {t : ℕ} [NeZero t] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod t) = zeta t ^ k := by
  have hk : (k : ZMod t) = k • (1 : ZMod t) := by simp
  rw [hk, AddChar.map_nsmul_eq_pow]
  congr 1
  have h1 := ZMod.stdAddChar_coe (N := t) 1
  simp only [Int.cast_one, mul_one] at h1
  rw [h1]
  rfl

theorem stdChar_eq_zeta_pow {t : ℕ} [NeZero t] (a : ZMod t) :
    ZMod.stdAddChar a = zeta t ^ a.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact stdChar_natCast a.val

theorem zeta_pow_mul_div {s t k : ℕ} (hs : s ≠ 0) (ht : t ≠ 0) :
    zeta (s * t) ^ (k * t) = zeta s ^ k := by
  rw [zeta, zeta, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  field_simp
  push_cast
  ring

theorem zeta_ne_zero (t : ℕ) : zeta t ≠ 0 := Complex.exp_ne_zero _

theorem norm_zeta (t : ℕ) : ‖zeta t‖ = 1 := by
  rw [zeta, Complex.norm_exp]
  simp

/-! ## Character basics -/

variable [NeZero (r ^ B)]

theorem char_add (a b y : G m n r B) :
    productChar (a + b) y = productChar a y * productChar b y := by
  simp only [productChar, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

theorem char_symm (a y : G m n r B) : productChar a y = productChar y a := by
  simp only [productChar, mul_comm]

theorem star_mul_self_char (a y : G m n r B) :
    star (productChar a y) * productChar a y = 1 := by
  rw [Complex.star_def, Complex.conj_mul', productChar_norm]
  simp

theorem char_mul_star_self (a y : G m n r B) :
    productChar a y * star (productChar a y) = 1 := by
  rw [mul_comm]; exact star_mul_self_char a y

/-- `star χ(x,y) * χ(x',y) = χ(x'-x, y)`. -/
theorem star_char_mul_char (x x' y : G m n r B) :
    star (productChar x y) * productChar x' y = productChar (x' - x) y := by
  have h : productChar x' y = productChar x y * productChar (x' - x) y := by
    conv_lhs => rw [← add_sub_cancel x x']
    rw [char_add]
  rw [h, ← mul_assoc, star_mul_self_char, one_mul]

/-- Row orthogonality, in the form `∑ y ∈ Y, χ(x'-x, y) = 0`. -/
theorem row_gram_zero {X Y : Finset (G m n r B)} (h : IsSpectralPair X Y)
    {x x' : G m n r B} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x') :
    ∑ y ∈ Y, productChar (x' - x) y = 0 := by
  have hg := h.symm.orthogonal x hx x' hx' hne
  unfold Selector.gram at hg
  rw [← hg]
  apply Finset.sum_congr rfl
  intro y _
  rw [char_symm y x, char_symm y x', star_char_mul_char]

/-- Column orthogonality: `∑ x ∈ X, star χ(x,y) * χ(x,y') = N` if `y = y'`,
else `0`. -/
theorem col_gram {X Y : Finset (G m n r B)} (h : IsSpectralPair X Y)
    {y y' : G m n r B} (hy : y ∈ Y) (hy' : y' ∈ Y) :
    ∑ x ∈ X, star (productChar x y) * productChar x y' =
      if y = y' then (X.card : ℂ) else 0 := by
  by_cases he : y = y'
  · subst he
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun x _ => star_mul_self_char x y)]
    simp
  · rw [if_neg he]
    exact h.orthogonal y hy y' hy' he


/-! ## Relative cyclotomy: conjugating a vanishing character sum -/

theorem zeta_pow_modEq {t a b : ℕ} (ht : t ≠ 0) (h : a ≡ b [MOD t]) :
    zeta t ^ a = zeta t ^ b := by
  exact pow_eq_pow_of_modEq h (zeta_primitive ht).pow_eq_one

/-- Exponent of `productChar Δ y` as a power of `ζ_{mn r^B}`. -/
def charExp (Δ y : G m n r B) : ℕ :=
  (Δ.1 * y.1).val * (n * r ^ B) + (Δ.2.1 * y.2.1).val * (m * r ^ B)
    + (Δ.2.2 * y.2.2).val * (m * n)

theorem char_eq_zeta_pow (Δ y : G m n r B) :
    productChar Δ y = zeta (m * n * r ^ B) ^ charExp Δ y := by
  have hm : m ≠ 0 := NeZero.ne m
  have hn : n ≠ 0 := NeZero.ne n
  have hrB : r ^ B ≠ 0 := NeZero.ne _
  have e1 : zeta m ^ (Δ.1 * y.1).val
      = zeta (m * n * r ^ B) ^ ((Δ.1 * y.1).val * (n * r ^ B)) := by
    have := (zeta_pow_mul_div (s := m) (t := n * r ^ B)
      (k := (Δ.1 * y.1).val) hm (mul_ne_zero hn hrB)).symm
    rwa [show m * (n * r ^ B) = m * n * r ^ B by ring] at this
  have e2 : zeta n ^ (Δ.2.1 * y.2.1).val
      = zeta (m * n * r ^ B) ^ ((Δ.2.1 * y.2.1).val * (m * r ^ B)) := by
    have := (zeta_pow_mul_div (s := n) (t := m * r ^ B)
      (k := (Δ.2.1 * y.2.1).val) hn (mul_ne_zero hm hrB)).symm
    rwa [show n * (m * r ^ B) = m * n * r ^ B by ring] at this
  have e3 : zeta (r ^ B) ^ (Δ.2.2 * y.2.2).val
      = zeta (m * n * r ^ B) ^ ((Δ.2.2 * y.2.2).val * (m * n)) := by
    have := (zeta_pow_mul_div (s := r ^ B) (t := m * n)
      (k := (Δ.2.2 * y.2.2).val) hrB (mul_ne_zero hm hn)).symm
    rwa [show r ^ B * (m * n) = m * n * r ^ B by ring] at this
  simp only [productChar, stdChar_eq_zeta_pow, e1, e2, e3, charExp,
    ← pow_add]

/-- **Unit conjugation.**  If `∑ y ∈ Y, χ(Δ, y) = 0` and `w` is coprime to
`r` (which is coprime to `m * n`), then the conjugate sum with the `r`-axis
of `Δ` multiplied by `w` also vanishes. -/
theorem conj_gram (hcop : Nat.Coprime r (m * n)) {Y : Finset (G m n r B)}
    {Δ : G m n r B} (hsum : ∑ y ∈ Y, productChar Δ y = 0)
    {w : ℕ} (hw : Nat.Coprime w r) :
    ∑ y ∈ Y, productChar (Δ.1, Δ.2.1, (w : ZMod (r ^ B)) * Δ.2.2) y = 0 := by
  have hm : m ≠ 0 := NeZero.ne m
  have hn : n ≠ 0 := NeZero.ne n
  have hr0 : r ≠ 0 := NeZero.ne r
  have hrB : r ^ B ≠ 0 := NeZero.ne _
  -- CRT choice of `W ≡ 1 [MOD m*n]`, `W ≡ w [MOD r^B]`.
  have hcop' : Nat.Coprime (m * n) (r ^ B) := hcop.symm.pow_right B
  obtain ⟨W, hW1, hWw⟩ := Nat.chineseRemainder hcop' 1 w
  have hWm : W ≡ 1 [MOD m] := hW1.of_dvd (Dvd.intro n rfl)
  have hWn : W ≡ 1 [MOD n] := hW1.of_dvd ⟨m, by ring⟩
  -- `W` is coprime to `m * n * r^B`.
  have hWcop1 : Nat.Coprime W (m * n) :=
    Nat.coprime_of_mul_modEq_one 1 (by simpa using hW1)
  have hwB : Nat.Coprime w (r ^ B) := hw.pow_right B
  obtain ⟨u, -, hu⟩ := exists_inv_modEq hwB
  have hWcop2 : Nat.Coprime W (r ^ B) :=
    Nat.coprime_of_mul_modEq_one u ((hWw.mul_right u).trans (by
      rw [mul_comm w u]; exact hu))
  have hWcop : Nat.Coprime W (m * n * r ^ B) := hWcop1.mul_right hWcop2
  -- Apply cyclotomic conjugation.
  have hζ : IsPrimitiveRoot (zeta (m * n * r ^ B)) (m * n * r ^ B) :=
    zeta_primitive (by positivity)
  have h0 : ∑ y ∈ Y, zeta (m * n * r ^ B) ^ charExp Δ y = 0 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun y _ => (char_eq_zeta_pow Δ y).symm
  have hconj := conj_zero (by positivity) Y (charExp Δ) hζ h0 hWcop
  rw [← hconj]
  apply Finset.sum_congr rfl
  intro y _
  -- Identify `ζ^(W * charExp Δ y)` componentwise.
  have e1 : zeta (m * n * r ^ B) ^ (W * ((Δ.1 * y.1).val * (n * r ^ B)))
      = ZMod.stdAddChar (Δ.1 * y.1) := by
    have h1 : zeta (m * n * r ^ B) ^ (W * ((Δ.1 * y.1).val * (n * r ^ B)))
        = zeta m ^ (W * (Δ.1 * y.1).val) := by
      have := zeta_pow_mul_div (s := m) (t := n * r ^ B)
        (k := W * (Δ.1 * y.1).val) hm (mul_ne_zero hn hrB)
      rw [show m * (n * r ^ B) = m * n * r ^ B by ring] at this
      rw [← this]
      congr 1
      ring
    rw [h1, zeta_pow_modEq hm (by
      calc W * (Δ.1 * y.1).val ≡ 1 * (Δ.1 * y.1).val [MOD m] :=
            hWm.mul_right _
        _ = (Δ.1 * y.1).val := one_mul _), ← stdChar_eq_zeta_pow]
  have e2 : zeta (m * n * r ^ B) ^ (W * ((Δ.2.1 * y.2.1).val * (m * r ^ B)))
      = ZMod.stdAddChar (Δ.2.1 * y.2.1) := by
    have h1 : zeta (m * n * r ^ B) ^ (W * ((Δ.2.1 * y.2.1).val * (m * r ^ B)))
        = zeta n ^ (W * (Δ.2.1 * y.2.1).val) := by
      have := zeta_pow_mul_div (s := n) (t := m * r ^ B)
        (k := W * (Δ.2.1 * y.2.1).val) hn (mul_ne_zero hm hrB)
      rw [show n * (m * r ^ B) = m * n * r ^ B by ring] at this
      rw [← this]
      congr 1
      ring
    rw [h1, zeta_pow_modEq hn (by
      calc W * (Δ.2.1 * y.2.1).val ≡ 1 * (Δ.2.1 * y.2.1).val [MOD n] :=
            hWn.mul_right _
        _ = (Δ.2.1 * y.2.1).val := one_mul _), ← stdChar_eq_zeta_pow]
  have e3 : zeta (m * n * r ^ B) ^ (W * ((Δ.2.2 * y.2.2).val * (m * n)))
      = ZMod.stdAddChar (((w : ZMod (r ^ B)) * Δ.2.2) * y.2.2) := by
    have h1 : zeta (m * n * r ^ B) ^ (W * ((Δ.2.2 * y.2.2).val * (m * n)))
        = zeta (r ^ B) ^ (W * (Δ.2.2 * y.2.2).val) := by
      have := zeta_pow_mul_div (s := r ^ B) (t := m * n)
        (k := W * (Δ.2.2 * y.2.2).val) hrB (mul_ne_zero hm hn)
      rw [show r ^ B * (m * n) = m * n * r ^ B by ring] at this
      rw [← this]
      congr 1
      ring
    rw [h1, zeta_pow_modEq hrB (hWw.mul_right _), ← stdChar_natCast]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hexp : W * charExp Δ y
      = W * ((Δ.1 * y.1).val * (n * r ^ B))
        + W * ((Δ.2.1 * y.2.1).val * (m * r ^ B))
        + W * ((Δ.2.2 * y.2.2).val * (m * n)) := by
    simp only [charExp]; ring
  rw [hexp, pow_add, pow_add, e1, e2, e3]
  rfl


/-! ## Pure marks from same-`H` comparisons (lemma a) -/

/-- If two distinct rows of `X` share their `H` coordinates and their axis
difference has order `r^k` (`1 ≤ k ≤ B`), then `k` is a pure mark of `Y`. -/
theorem pureMark_of_same_H (hr : r.Prime) {X Y : Finset (G m n r B)}
    (h : IsSpectralPair X Y) {x x' : G m n r B} (hx : x ∈ X) (hx' : x' ∈ X)
    (hne : x ≠ x') (h1 : x.1 = x'.1) (h2 : x.2.1 = x'.2.1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B)
    (hord : addOrderOf (x.2.2 - x'.2.2) = r ^ k) : PureMark Y k := by
  have hrB : r ^ B ≠ 0 := pow_ne_zero B hr.ne_zero
  have hsum : ∑ y ∈ Y, productChar (x - x') y = 0 :=
    row_gram_zero h hx' hx (Ne.symm hne)
  -- Reduce to the axis character sum.
  have haxis : ∑ y ∈ Y, ZMod.stdAddChar ((x.2.2 - x'.2.2) * y.2.2) = 0 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro y _
    have e1 : x.1 - x'.1 = 0 := by simp [h1]
    have e2 : x.2.1 - x'.2.1 = 0 := by simp [h2]
    simp [productChar, e1, e2]
  -- Write the axis difference as `r^(B-k) * s0` with `s0` coprime to `r^k`.
  set δ := x.2.2 - x'.2.2 with hδ
  set a := δ.val with ha
  have hδa : δ = (a : ZMod (r ^ B)) := (ZMod.natCast_zmod_val δ).symm
  have hord' : r ^ B / (r ^ B).gcd a = r ^ k := by
    have := hord
    rw [hδa, ZMod.addOrderOf_coe a hrB] at this
    exact this
  obtain ⟨j, hjB, hj⟩ := (Nat.dvd_prime_pow hr).mp (Nat.gcd_dvd_left (r ^ B) a)
  have hjk : j = B - k := by
    rw [hj, Nat.pow_div hjB hr.pos] at hord'
    have : B - j = k := Nat.pow_right_injective hr.two_le hord'
    omega
  have hgcd : (r ^ B).gcd a = r ^ (B - k) := by rw [hj, hjk]
  obtain ⟨s0, hs0⟩ : r ^ (B - k) ∣ a := hgcd ▸ Nat.gcd_dvd_right (r ^ B) a
  have hcop_s0 : Nat.Coprime s0 (r ^ k) := by
    have h1 : (r ^ B).gcd a = r ^ (B - k) * (r ^ k).gcd s0 := by
      conv_lhs => rw [show r ^ B = r ^ (B - k) * r ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkB], hs0]
      rw [Nat.gcd_mul_left]
    rw [hgcd] at h1
    have h2 : (r ^ k).gcd s0 = 1 :=
      Nat.mul_left_cancel (pow_pos hr.pos _) (by rw [← h1, mul_one])
    exact Nat.coprime_comm.mp h2
  -- The axis sum is a polynomial in `ζ_{r^k}` vanishing at `s0`-multiples.
  have hterm : ∀ y : G m n r B,
      ZMod.stdAddChar (δ * y.2.2) = zeta (r ^ k) ^ (s0 * y.2.2.val) := by
    intro y
    have e : δ * y.2.2 = ((a * y.2.2.val : ℕ) : ZMod (r ^ B)) := by
      rw [hδa]
      conv_lhs => rw [← ZMod.natCast_zmod_val y.2.2]
      push_cast
      ring
    rw [e, stdChar_natCast, hs0]
    have h1 : zeta (r ^ B) ^ (r ^ (B - k) * s0 * y.2.2.val)
        = zeta (r ^ k) ^ (s0 * y.2.2.val) := by
      have := zeta_pow_mul_div (s := r ^ k) (t := r ^ (B - k))
        (k := s0 * y.2.2.val) (pow_ne_zero k hr.ne_zero)
        (pow_ne_zero _ hr.ne_zero)
      rw [show r ^ k * r ^ (B - k) = r ^ B by
        rw [← pow_add, Nat.add_sub_cancel' hkB]] at this
      rw [← this]
      congr 1
      ring
    exact h1
  have hsum2 : ∑ y ∈ Y, zeta (r ^ k) ^ (s0 * y.2.2.val) = 0 := by
    rw [← haxis]
    exact Finset.sum_congr rfl fun y _ => (hterm y).symm
  -- Conjugate by the inverse of `s0` modulo `r^k`.
  obtain ⟨u, -, hu⟩ := exists_inv_modEq hcop_s0
  have hucop : Nat.Coprime u (r ^ k) := Nat.coprime_of_mul_modEq_one s0 hu
  have hconj := conj_zero (pow_pos hr.pos k) Y (fun y => s0 * y.2.2.val)
    (zeta_primitive (pow_ne_zero k hr.ne_zero)) hsum2 hucop
  rw [PureMark, ← hconj]
  apply Finset.sum_congr rfl
  intro y _
  have hmod : u * (s0 * y.2.2.val) ≡ y.2.2.val [MOD r ^ k] := by
    have := hu.mul_right y.2.2.val
    rwa [one_mul, mul_assoc] at this
  rw [zeta_pow_modEq (pow_ne_zero k hr.ne_zero) hmod, ← stdChar_natCast]

/-! ## Trie bound and alias bounds -/

/-- **Trie bound.**  A set of axis elements whose pairwise differences have
orders `r^k` for `k` in a mark set `I ⊆ [1, B]` has at most `r^|I|`
elements: the digits at positions `B - k`, `k ∈ I`, separate points. -/
theorem trie_bound (hr : r.Prime) {I : Finset ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ B) {S : Finset (ZMod (r ^ B))}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ k ∈ I, addOrderOf (a - b) = r ^ k) :
    S.card ≤ r ^ I.card := by
  classical
  have hinj : Set.InjOn
      (fun a : ZMod (r ^ B) => fun k : I =>
        SupportTiling.digit a ⟨B - k.1, by
          have h1 := (hI k.1 k.2).1
          have h2 := (hI k.1 k.2).2
          omega⟩) S := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨k, hkI, hkord⟩ := hS a ha b hb hne
    have hdig := congrFun hab ⟨k, hkI⟩
    simp only [] at hdig
    exact SupportTiling.digit_ne_of_order hr.one_lt a b
      ⟨B - k, by
        have h1 := (hI k hkI).1
        have h2 := (hI k hkI).2
        omega⟩ (by
        have hkB := (hI k hkI).2
        have : B - (B - k) = k := by omega
        rw [this]; exact hkord) hdig
  calc S.card ≤ Fintype.card (I → Fin r) :=
        Finset.card_le_card_of_injOn _ (fun a _ => Finset.mem_univ _) hinj
    _ = r ^ I.card := by simp

/-- **Alias bound.**  Within one low-`d` bin and one exact `H` label, there
are at most `r^(b_Y(B-d))` rows of `X`. -/
theorem alias_bound (hr : r.Prime) {X Y : Finset (G m n r B)}
    (h : IsSpectralPair X Y) {d : ℕ} (hd : d ≤ B) (L : ℕ)
    (ξ : ZMod m × ZMod n) :
    ((lowBin X d L).filter (fun x => (x.1, x.2.1) = ξ)).card
      ≤ r ^ pureCount Y (B - d) := by
  classical
  set F := (lowBin X d L).filter (fun x => (x.1, x.2.1) = ξ) with hF
  have hcard : F.card = (F.image (fun x => x.2.2)).card := by
    rw [Finset.card_image_of_injOn]
    intro x hx x' hx' he
    rw [hF] at hx hx'
    obtain ⟨hx, hxξ⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxX, -⟩ := mem_lowBin.mp hx
    obtain ⟨hx', hx'ξ⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hx'X, -⟩ := mem_lowBin.mp hx'
    have e1 : x.1 = x'.1 := by
      have := congrArg Prod.fst (hxξ.trans hx'ξ.symm); simpa using this
    have e2 : x.2.1 = x'.2.1 := by
      have := congrArg Prod.snd (hxξ.trans hx'ξ.symm); simpa using this
    exact Prod.ext e1 (Prod.ext e2 he)
  rw [hcard, pureCount]
  apply trie_bound hr (I := pureMarks Y (B - d))
  · intro k hk
    have hk' := (mem_pureMarks.mp hk).1
    exact ⟨hk'.1, le_trans hk'.2 (Nat.sub_le B d)⟩
  · intro a ha b hb hab
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x', hx'F, rfl⟩ := Finset.mem_image.mp hb
    rw [hF] at hxF hx'F
    obtain ⟨hxF, hxξ⟩ := Finset.mem_filter.mp hxF
    obtain ⟨hxX, hxL⟩ := mem_lowBin.mp hxF
    obtain ⟨hx'F, hx'ξ⟩ := Finset.mem_filter.mp hx'F
    obtain ⟨hx'X, hx'L⟩ := mem_lowBin.mp hx'F
    have e1 : x.1 = x'.1 := by
      have := congrArg Prod.fst (hxξ.trans hx'ξ.symm); simpa using this
    have e2 : x.2.1 = x'.2.1 := by
      have := congrArg Prod.snd (hxξ.trans hx'ξ.symm); simpa using this
    have hne : x ≠ x' := fun he => hab (by rw [he])
    -- Axis difference order is `r^k` with `1 ≤ k ≤ B - d`.
    have hδne : x.2.2 - x'.2.2 ≠ 0 := by
      intro he
      apply hab
      exact sub_eq_zero.mp he
    have hdvd : addOrderOf (x.2.2 - x'.2.2) ∣ r ^ B := by
      have h1 : addOrderOf (x.2.2 - x'.2.2) ∣ Fintype.card (ZMod (r ^ B)) :=
        addOrderOf_dvd_card
      rwa [ZMod.card] at h1
    obtain ⟨k, hkB, hk⟩ := (Nat.dvd_prime_pow hr).mp hdvd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp only [pow_zero] at hk
        have h1 : (1 : ℕ) • (x.2.2 - x'.2.2) = 0 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
        simp at h1
        exact absurd h1 hδne
      · exact hpos
    have hkBd : k ≤ B - d := by
      have h2 : addOrderOf (x.2.2 - x'.2.2) ∣ r ^ (B - d) :=
        (SupportTiling.order_mod x.2.2 x'.2.2 hd).mpr (by rw [hxL, hx'L])
      rw [hk] at h2
      exact (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp h2
    refine ⟨k, ?_, hk⟩
    rw [mem_pureMarks]
    exact ⟨⟨hk1, hkBd⟩,
      pureMark_of_same_H hr h hxX hx'X hne e1 e2 hk1 (by omega) hk⟩


/-! ## Partial Gram vanishing (prefix projection reduction) -/

/-- **Partial Gram zero.**  If `x, x' ∈ X` have different low-`d` prefixes,
then their Gram sum over any complementary bin `Y_v` of depth `B - d`
vanishes.  Proof: unit conjugation plus averaging over
`w_t = 1 + t r^(d-e) u₀` (`e` the `r`-adic valuation of the axis difference)
filters out the bin `u_y ≡ v [MOD r^(B-d)]`. -/
theorem partial_gram_zero (hr : r.Prime) (hcop : Nat.Coprime r (m * n))
    {X Y : Finset (G m n r B)} (h : IsSpectralPair X Y)
    {d : ℕ} (hd : d ≤ B) {x x' : G m n r B} (hx : x ∈ X) (hx' : x' ∈ X)
    (hlow : x.2.2.val % r ^ d ≠ x'.2.2.val % r ^ d) (v : ℕ) :
    ∑ y ∈ lowBin Y (B - d) v, star (productChar x y) * productChar x' y = 0 := by
  classical
  set E := B - d with hE
  -- Bins with `v ≥ r^E` are empty.
  by_cases hv : v < r ^ E
  swap
  · have hempty : lowBin Y E v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_lowBin] at hy
      have hlt : y.2.2.val % r ^ E < r ^ E :=
        Nat.mod_lt _ (pow_pos hr.pos E)
      omega
    rw [hempty, Finset.sum_empty]
  have hne : x ≠ x' := fun he => hlow (by rw [he])
  set Δ := x' - x with hΔ
  have hsum : ∑ y ∈ Y, productChar Δ y = 0 := row_gram_zero h hx hx' hne
  -- The axis difference has nonzero low-`d` prefix.
  set a := Δ.2.2.val with ha
  have ha_mod : a % r ^ d ≠ 0 := by
    intro ha0
    apply hlow
    have e : x'.2.2 = ((x.2.2.val + a : ℕ) : ZMod (r ^ B)) := by
      have e1 : x'.2.2 = x.2.2 + Δ.2.2 := by simp [hΔ]
      rw [e1]
      conv_lhs => rw [← ZMod.natCast_zmod_val x.2.2,
        ← ZMod.natCast_zmod_val Δ.2.2]
      push_cast
      ring
    have eval : x'.2.2.val = (x.2.2.val + a) % r ^ B := by
      rw [e, ZMod.val_natCast]
    have hmod : x'.2.2.val % r ^ d = x.2.2.val % r ^ d := by
      rw [eval, Nat.mod_mod_of_dvd _ (pow_dvd_pow r hd)]
      simp [Nat.add_mod, ha0]
    exact hmod.symm
  have ha0 : a ≠ 0 := fun he => ha_mod (by rw [he]; simp)
  -- `r`-adic valuation `e < d` and unit part `s0`.
  haveI : Fact r.Prime := ⟨hr⟩
  set e := padicValNat r a with he_def
  have he : e < d := by
    by_contra hle
    push_neg at hle
    have hdvd : r ^ d ∣ a := (padicValNat_dvd_iff_le ha0).mpr hle
    exact ha_mod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  have hdvd_e : r ^ e ∣ a := (padicValNat_dvd_iff_le ha0).mpr le_rfl
  set s0 := a / r ^ e with hs0_def
  have ha_eq : a = r ^ e * s0 := (Nat.mul_div_cancel' hdvd_e).symm
  have hs0_ne : s0 ≠ 0 := by
    intro he0
    rw [he0, mul_zero] at ha_eq
    exact ha0 ha_eq
  have hr_not_dvd_s0 : ¬ r ∣ s0 := by
    rintro ⟨t, ht⟩
    have hdvd : r ^ (e + 1) ∣ a := ⟨t, by rw [ha_eq, ht]; ring⟩
    have := (padicValNat_dvd_iff_le ha0).mp hdvd
    omega
  have hcop_s0 : Nat.Coprime s0 (r ^ E) :=
    ((hr.coprime_iff_not_dvd).mpr hr_not_dvd_s0).symm.pow_right E
  obtain ⟨u0, hu0_pos, hu0⟩ := exists_inv_modEq hcop_s0
  obtain ⟨kk, hu0s0⟩ : ∃ kk, u0 * s0 = 1 + r ^ E * kk := by
    have h1 : 1 ≤ u0 * s0 :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hu0_pos.ne' hs0_ne)
    have hdvd : r ^ E ∣ u0 * s0 - 1 :=
      (Nat.modEq_iff_dvd' h1).mp hu0.symm
    obtain ⟨kk, hk⟩ := hdvd
    exact ⟨kk, by omega⟩
  -- Conjugate sums for `w_t = 1 + t * r^(d-e) * u0`.
  have hconj : ∀ t : ℕ,
      ∑ y ∈ Y, productChar (Δ.1, Δ.2.1,
        ((1 + t * r ^ (d - e) * u0 : ℕ) : ZMod (r ^ B)) * Δ.2.2) y = 0 := by
    intro t
    apply conj_gram hcop hsum
    have hmod : (1 + t * r ^ (d - e) * u0) ≡ 1 [MOD r] := by
      have hdvd : r ∣ t * r ^ (d - e) * u0 := by
        apply Dvd.dvd.mul_right
        apply Dvd.dvd.mul_left
        exact dvd_pow_self r (by omega : d - e ≠ 0)
      have := Nat.modEq_of_dvd' (a := 1) (b := 1 + t * r ^ (d - e) * u0)
        (by omega) (by simpa using hdvd)
      exact this.symm
    exact Nat.coprime_of_mul_modEq_one 1 (by simpa using hmod)
  -- Term factorisation under conjugation.
  have hfactor : ∀ (t : ℕ) (y : G m n r B),
      productChar (Δ.1, Δ.2.1,
          ((1 + t * r ^ (d - e) * u0 : ℕ) : ZMod (r ^ B)) * Δ.2.2) y
        = productChar Δ y * zeta (r ^ E) ^ (t * y.2.2.val) := by
    intro t y
    have haxis : ZMod.stdAddChar
          ((((1 + t * r ^ (d - e) * u0 : ℕ) : ZMod (r ^ B)) * Δ.2.2) * y.2.2)
        = ZMod.stdAddChar (Δ.2.2 * y.2.2) * zeta (r ^ E) ^ (t * y.2.2.val) := by
      have esplit : (((1 + t * r ^ (d - e) * u0 : ℕ) : ZMod (r ^ B)) * Δ.2.2)
            * y.2.2
          = Δ.2.2 * y.2.2
            + ((t * r ^ (d - e) * u0 * a * y.2.2.val : ℕ) : ZMod (r ^ B)) := by
        have e2 : ((t * r ^ (d - e) * u0 * a * y.2.2.val : ℕ) : ZMod (r ^ B))
            = ((t * r ^ (d - e) * u0 : ℕ) : ZMod (r ^ B)) * Δ.2.2 * y.2.2 := by
          conv_rhs => rw [← ZMod.natCast_zmod_val Δ.2.2,
            ← ZMod.natCast_zmod_val y.2.2]
          push_cast
          ring
        rw [e2]
        push_cast
        ring
      rw [esplit, AddChar.map_add_eq_mul, stdChar_natCast]
      congr 1
      -- Exponent arithmetic.
      have hexp : t * r ^ (d - e) * u0 * a * y.2.2.val
          = r ^ d * (t * u0 * s0 * y.2.2.val) := by
        rw [ha_eq]
        calc t * r ^ (d - e) * u0 * (r ^ e * s0) * y.2.2.val
            = (r ^ (d - e) * r ^ e) * (t * u0 * s0 * y.2.2.val) := by ring
          _ = r ^ d * (t * u0 * s0 * y.2.2.val) := by
              rw [← pow_add, Nat.sub_add_cancel he.le]
      rw [hexp]
      have h1 : zeta (r ^ B) ^ (r ^ d * (t * u0 * s0 * y.2.2.val))
          = zeta (r ^ E) ^ (t * u0 * s0 * y.2.2.val) := by
        have := zeta_pow_mul_div (s := r ^ E) (t := r ^ d)
          (k := t * u0 * s0 * y.2.2.val) (pow_ne_zero E hr.ne_zero)
          (pow_ne_zero d hr.ne_zero)
        rw [show r ^ E * r ^ d = r ^ B by
          rw [← pow_add, hE, Nat.sub_add_cancel hd]] at this
        rw [← this]
        congr 1
        ring
      rw [h1]
      have hexp2 : t * u0 * s0 * y.2.2.val
          = t * y.2.2.val + r ^ E * (t * kk * y.2.2.val) := by
        calc t * u0 * s0 * y.2.2.val = t * (u0 * s0) * y.2.2.val := by ring
          _ = t * y.2.2.val
              + r ^ E * (t * kk * y.2.2.val) := by
              rw [hu0s0]; ring
      rw [hexp2, pow_add, pow_mul (zeta (r ^ E)) (r ^ E) _,
        (zeta_primitive (pow_ne_zero E hr.ne_zero)).pow_eq_one, one_pow,
        mul_one]
    simp only [productChar]
    rw [haxis]
    ring
  -- Averaging filter isolating the bin.
  have hfilter : (r ^ E : ℂ) * ∑ y ∈ lowBin Y E v, productChar Δ y = 0 := by
    have hLHS : ∑ t ∈ Finset.range (r ^ E),
        ((zeta (r ^ E) ^ v)⁻¹) ^ t
          * ∑ y ∈ Y, productChar Δ y * zeta (r ^ E) ^ (t * y.2.2.val) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have h0 := hconj t
      rw [Finset.sum_congr rfl (fun y _ => hfactor t y)] at h0
      rw [h0, mul_zero]
    rw [← hLHS]
    -- Swap sums.
    have hswap : ∑ t ∈ Finset.range (r ^ E),
          ((zeta (r ^ E) ^ v)⁻¹) ^ t
            * ∑ y ∈ Y, productChar Δ y * zeta (r ^ E) ^ (t * y.2.2.val)
        = ∑ y ∈ Y, productChar Δ y
            * ∑ t ∈ Finset.range (r ^ E),
                ((zeta (r ^ E) ^ v)⁻¹) ^ t * zeta (r ^ E) ^ (t * y.2.2.val) := by
      calc ∑ t ∈ Finset.range (r ^ E),
              ((zeta (r ^ E) ^ v)⁻¹) ^ t
                * ∑ y ∈ Y, productChar Δ y * zeta (r ^ E) ^ (t * y.2.2.val)
          = ∑ t ∈ Finset.range (r ^ E), ∑ y ∈ Y,
              ((zeta (r ^ E) ^ v)⁻¹) ^ t
                * (productChar Δ y * zeta (r ^ E) ^ (t * y.2.2.val)) :=
            Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
        _ = ∑ y ∈ Y, ∑ t ∈ Finset.range (r ^ E),
              ((zeta (r ^ E) ^ v)⁻¹) ^ t
                * (productChar Δ y * zeta (r ^ E) ^ (t * y.2.2.val)) :=
            Finset.sum_comm
        _ = ∑ y ∈ Y, productChar Δ y
              * ∑ t ∈ Finset.range (r ^ E),
                  ((zeta (r ^ E) ^ v)⁻¹) ^ t
                    * zeta (r ^ E) ^ (t * y.2.2.val) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
    rw [hswap]
    -- Evaluate the geometric filter for each `y`.
    have hgeom : ∀ y : G m n r B,
        ∑ t ∈ Finset.range (r ^ E),
            ((zeta (r ^ E) ^ v)⁻¹) ^ t * zeta (r ^ E) ^ (t * y.2.2.val)
          = if y.2.2.val % r ^ E = v then (r ^ E : ℂ) else 0 := by
      intro y
      set q := zeta (r ^ E) ^ y.2.2.val * (zeta (r ^ E) ^ v)⁻¹ with hq_def
      have hterm : ∀ t : ℕ,
          ((zeta (r ^ E) ^ v)⁻¹) ^ t * zeta (r ^ E) ^ (t * y.2.2.val)
            = q ^ t := by
        intro t
        rw [hq_def, mul_pow, pow_mul']
        ring
      rw [Finset.sum_congr rfl (fun t _ => hterm t)]
      by_cases hcase : y.2.2.val % r ^ E = v
      · have hq : q = 1 := by
          have h1 : zeta (r ^ E) ^ y.2.2.val = zeta (r ^ E) ^ v :=
            zeta_pow_modEq (pow_ne_zero E hr.ne_zero) (by
              show y.2.2.val % r ^ E = v % r ^ E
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
          have h1 : zeta (r ^ E) ^ y.2.2.val = zeta (r ^ E) ^ v := by
            have h2 := congrArg (· * zeta (r ^ E) ^ v) hq1
            simp only [hq_def, mul_assoc, inv_mul_cancel₀
              (pow_ne_zero v (zeta_ne_zero _)), mul_one, one_mul] at h2
            exact h2
          have h3 : zeta (r ^ E) ^ (y.2.2.val % r ^ E)
              = zeta (r ^ E) ^ (v % r ^ E) := by
            rw [zeta_pow_modEq (pow_ne_zero E hr.ne_zero)
                  (Nat.mod_modEq y.2.2.val (r ^ E)),
              zeta_pow_modEq (pow_ne_zero E hr.ne_zero)
                  (Nat.mod_modEq v (r ^ E))]
            exact h1
          have h4 := (zeta_primitive (pow_ne_zero E hr.ne_zero)).pow_inj
            (Nat.mod_lt _ (pow_pos hr.pos E))
            (Nat.mod_lt _ (pow_pos hr.pos E)) h3
          rw [h4, Nat.mod_eq_of_lt hv]
        have hqpow : q ^ (r ^ E) = 1 := by
          have e1 : (zeta (r ^ E) ^ y.2.2.val) ^ (r ^ E) = 1 := by
            rw [← pow_mul, mul_comm y.2.2.val (r ^ E), pow_mul,
              (zeta_primitive (pow_ne_zero E hr.ne_zero)).pow_eq_one, one_pow]
          have e2 : (zeta (r ^ E) ^ v) ^ (r ^ E) = 1 := by
            rw [← pow_mul, mul_comm v (r ^ E), pow_mul,
              (zeta_primitive (pow_ne_zero E hr.ne_zero)).pow_eq_one, one_pow]
          rw [hq_def, mul_pow, inv_pow, e1, e2, inv_one, mul_one]
        rw [if_neg hcase]
        have hgs := geom_sum_mul q (r ^ E)
        rw [hqpow] at hgs
        simp only [sub_self] at hgs
        exact (mul_eq_zero.mp hgs).resolve_right
          (sub_ne_zero.mpr hq)
    have hgeom_sum : ∑ y ∈ Y, productChar Δ y
          * ∑ t ∈ Finset.range (r ^ E),
              ((zeta (r ^ E) ^ v)⁻¹) ^ t * zeta (r ^ E) ^ (t * y.2.2.val)
        = ∑ y ∈ Y, productChar Δ y
            * (if y.2.2.val % r ^ E = v then (r ^ E : ℂ) else 0) :=
      Finset.sum_congr rfl fun y _ => by rw [hgeom y]
    rw [hgeom_sum]
    rw [Finset.mul_sum, lowBin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hc : y.2.2.val % r ^ E = v <;> simp [hc] <;> ring
  have hbin : ∑ y ∈ lowBin Y E v, productChar Δ y = 0 :=
    (mul_eq_zero.mp hfilter).resolve_left
      (pow_ne_zero E (Nat.cast_ne_zero.mpr hr.ne_zero))
  rw [← hbin]
  exact Finset.sum_congr rfl fun y _ => star_char_mul_char x x' y


/-! ## The bin projection and complementary-prefix rank (A) -/

/-- The normalised Gram matrix of the bin rectangle `X_L × Y_v`:
`Q = (1/N) A A*` where `A` is the character submatrix. -/
noncomputable def projMatrix (X Y : Finset (G m n r B)) (d L v : ℕ) :
    Matrix (lowBin X d L) (lowBin X d L) ℂ :=
  Matrix.of fun x x' => (X.card : ℂ)⁻¹
    * ∑ y ∈ lowBin Y (B - d) v, productChar x.1 y * star (productChar x'.1 y)

theorem projMatrix_apply (X Y : Finset (G m n r B)) (d L v : ℕ)
    (x x' : lowBin X d L) :
    projMatrix X Y d L v x x' = (X.card : ℂ)⁻¹
      * ∑ y ∈ lowBin Y (B - d) v,
          productChar x.1 y * star (productChar x'.1 y) := rfl

/-- `Q` is idempotent: it is the `X_L`-block of the projection
`(1/N) A A*` on `X`, and partial Gram vanishing kills off-block entries. -/
theorem projMatrix_mul_self (hr : r.Prime) (hcop : Nat.Coprime r (m * n))
    {X Y : Finset (G m n r B)} (h : IsSpectralPair X Y)
    {d : ℕ} (hd : d ≤ B) (L v : ℕ) :
    projMatrix X Y d L v * projMatrix X Y d L v = projMatrix X Y d L v := by
  classical
  -- The full projection `P = (1/N) A A*` on rows `X`, columns `Y_v`.
  set Amat : Matrix X (lowBin Y (B - d) v) ℂ :=
    Matrix.of fun a y => productChar a.1 y.1 with hA
  set P : Matrix X X ℂ :=
    (X.card : ℂ)⁻¹ • (Amat * Amat.conjTranspose) with hP
  have hP_apply : ∀ a b : X, P a b = (X.card : ℂ)⁻¹
      * ∑ y ∈ lowBin Y (B - d) v,
          productChar a.1 y * star (productChar b.1 y) := by
    intro a b
    rw [hP]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hA, Matrix.of_apply]
    congr 1
    exact Finset.sum_coe_sort (lowBin Y (B - d) v)
      (fun y => productChar a.1 y * star (productChar b.1 y))
  ext x x'
  have hxX : x.1 ∈ X := (mem_lowBin.mp x.2).1
  have hxL : x.1.2.2.val % r ^ d = L := (mem_lowBin.mp x.2).2
  have hx'X : x'.1 ∈ X := (mem_lowBin.mp x'.2).1
  have hN : (X.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x.1, hxX⟩).ne'
  -- `A* A = N • 1` by column orthogonality.
  have hAA : Amat.conjTranspose * Amat = (X.card : ℂ) • (1 : Matrix _ _ ℂ) := by
    ext y y'
    have hyY : y.1 ∈ Y := (mem_lowBin.mp y.2).1
    have hy'Y : y'.1 ∈ Y := (mem_lowBin.mp y'.2).1
    have hsum : ∑ a : X, star (productChar a.1 y.1) * productChar a.1 y'.1
        = if y.1 = y'.1 then (X.card : ℂ) else 0 := by
      rw [Finset.sum_coe_sort X
        (fun b => star (productChar b y.1) * productChar b y'.1)]
      exact col_gram h hyY hy'Y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hsum]
    by_cases he : y = y'
    · subst he; simp
    · have he' : y.1 ≠ y'.1 := fun hh => he (Subtype.ext hh)
      simp [he, he']
  have hPP : P * P = P := by
    have hMM : (Amat * Amat.conjTranspose) * (Amat * Amat.conjTranspose)
        = (X.card : ℂ) • (Amat * Amat.conjTranspose) := by
      calc (Amat * Amat.conjTranspose) * (Amat * Amat.conjTranspose)
          = Amat * (Amat.conjTranspose * Amat) * Amat.conjTranspose := by
            simp only [Matrix.mul_assoc]
        _ = (X.card : ℂ) • (Amat * Amat.conjTranspose) := by
            rw [hAA]
            simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ hN, mul_one]
  -- Entrywise: extend the `X_L` sum to `X` using partial Gram vanishing.
  have hincl : ∀ z : lowBin X d L, (⟨z.1, (mem_lowBin.mp z.2).1⟩ : X).1 = z.1 :=
    fun z => rfl
  have hQ_eq_P : ∀ z z' : lowBin X d L,
      projMatrix X Y d L v z z'
        = P ⟨z.1, (mem_lowBin.mp z.2).1⟩ ⟨z'.1, (mem_lowBin.mp z'.2).1⟩ := by
    intro z z'
    rw [projMatrix_apply, hP_apply]
  rw [Matrix.mul_apply, hQ_eq_P x x', ← hPP, Matrix.mul_apply]
  -- Extend the `X_L` sum to `X` using partial Gram vanishing.
  set F : G m n r B → ℂ := fun b =>
    ((X.card : ℂ)⁻¹ * ∑ y ∈ lowBin Y (B - d) v,
        productChar x.1 y * star (productChar b y))
      * ((X.card : ℂ)⁻¹ * ∑ y ∈ lowBin Y (B - d) v,
        productChar b y * star (productChar x'.1 y)) with hF
  have e1 : ∑ z : lowBin X d L,
        projMatrix X Y d L v x z * projMatrix X Y d L v z x'
      = ∑ z ∈ lowBin X d L, F z := by
    have h1 : ∀ z : lowBin X d L,
        projMatrix X Y d L v x z * projMatrix X Y d L v z x' = F z.1 := by
      intro z
      rw [projMatrix_apply, projMatrix_apply]
    rw [Finset.sum_congr rfl (fun z _ => h1 z)]
    exact Finset.sum_coe_sort (lowBin X d L) F
  have e2 : ∑ b : X, P ⟨x.1, hxX⟩ b * P b ⟨x'.1, hx'X⟩
      = ∑ b ∈ X, F b := by
    have h1 : ∀ b : X, P ⟨x.1, hxX⟩ b * P b ⟨x'.1, hx'X⟩ = F b.1 := by
      intro b
      rw [hP_apply, hP_apply]
    rw [Finset.sum_congr rfl (fun b _ => h1 b)]
    exact Finset.sum_coe_sort X F
  rw [e1, e2]
  apply Finset.sum_subset
  · intro z hz
    exact (mem_lowBin.mp hz).1
  · intro b hbX hbXL
    have hlow : x.1.2.2.val % r ^ d ≠ b.2.2.val % r ^ d := by
      rw [hxL]
      intro he
      exact hbXL (mem_lowBin.mpr ⟨hbX, he.symm⟩)
    have h0 := partial_gram_zero hr hcop h hd hxX hbX hlow v
    have hfirst : ∑ y ∈ lowBin Y (B - d) v,
        productChar x.1 y * star (productChar b y) = 0 := by
      calc ∑ y ∈ lowBin Y (B - d) v,
            productChar x.1 y * star (productChar b y)
          = star (∑ y ∈ lowBin Y (B - d) v,
              star (productChar x.1 y) * productChar b y) := by
            rw [star_sum]
            apply Finset.sum_congr rfl
            intro y _
            simp [star_mul, mul_comm]
        _ = 0 := by rw [h0, star_zero]
    simp only [hF, hfirst, mul_zero, zero_mul]


theorem trace_projMatrix (X Y : Finset (G m n r B)) (d L v : ℕ) :
    Matrix.trace (projMatrix X Y d L v)
      = (lowBin X d L).card * (lowBin Y (B - d) v).card / X.card := by
  classical
  have hdiag : ∀ z : lowBin X d L,
      projMatrix X Y d L v z z
        = (X.card : ℂ)⁻¹ * (lowBin Y (B - d) v).card := by
    intro z
    rw [projMatrix_apply]
    congr 1
    rw [Finset.sum_congr rfl (fun y _ => char_mul_star_self z.1 y)]
    simp
  rw [Matrix.trace]
  simp only [Matrix.diag]
  rw [Finset.sum_congr rfl (fun z _ => hdiag z),
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [div_eq_mul_inv]
  push_cast
  ring

/-- **(A) Complementary-prefix rank / divisibility.**  For nonempty
complementary bins, `N ∣ |X_L| * |Y_v|`: the trace of the idempotent bin
projection `Q` is both `|X_L||Y_v|/N` and the rank of `Q`. -/
theorem card_dvd_card_mul_card (hr : r.Prime) (hcop : Nat.Coprime r (m * n))
    {X Y : Finset (G m n r B)} (h : IsSpectralPair X Y)
    {d : ℕ} (hd : d ≤ B) (L v : ℕ)
    (hXL : (lowBin X d L).Nonempty) (hYv : (lowBin Y (B - d) v).Nonempty) :
    X.card ∣ (lowBin X d L).card * (lowBin Y (B - d) v).card := by
  classical
  set Q := projMatrix X Y d L v with hQ
  have hQQ : Q * Q = Q := projMatrix_mul_self hr hcop h hd L v
  have hidem : IsIdempotentElem (Matrix.toLin' Q) := by
    show Matrix.toLin' Q * Matrix.toLin' Q = Matrix.toLin' Q
    rw [show Matrix.toLin' Q * Matrix.toLin' Q
        = Matrix.toLin' Q ∘ₗ Matrix.toLin' Q from rfl,
      ← Matrix.toLin'_mul, hQQ]
  have htrace : Matrix.trace Q
      = (Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)) : ℂ) := by
    rw [← Matrix.trace_toLin'_eq]
    exact LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hidem)
  obtain ⟨x0, hx0⟩ := hXL
  have hN : 0 < X.card :=
    Finset.card_pos.mpr ⟨x0, (mem_lowBin.mp hx0).1⟩
  rw [trace_projMatrix] at htrace
  -- Cross-multiply in `ℂ`, then descend to `ℕ`.
  have hmul : ((lowBin X d L).card * (lowBin Y (B - d) v).card : ℂ)
      = Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)) * X.card := by
    have hNc : (X.card : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp at htrace
    push_cast at htrace ⊢
    linear_combination htrace
  have hmul_nat : (lowBin X d L).card * (lowBin Y (B - d) v).card
      = Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)) * X.card := by
    exact_mod_cast hmul
  exact ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)), by
    rw [hmul_nat, mul_comm]⟩


/-! ## Horizontal Fourier analysis: dephasing, Parseval, alias bound -/

/-- The character of `H = ZMod m × ZMod n`. -/
noncomputable def hChar (ξ η : ZMod m × ZMod n) : ℂ :=
  ZMod.stdAddChar (ξ.1 * η.1) * ZMod.stdAddChar (ξ.2 * η.2)

theorem norm_hChar (ξ η : ZMod m × ZMod n) : ‖hChar ξ η‖ = 1 := by
  simp [hChar, ZMod.stdAddChar_apply]

theorem star_hChar_mul (ξ η η' : ZMod m × ZMod n) :
    star (hChar ξ η) * hChar ξ η' = hChar ξ (η' - η) := by
  have hdecomp : hChar ξ η' = hChar ξ η * hChar ξ (η' - η) := by
    have e1 : ξ.1 * η'.1 = ξ.1 * η.1 + ξ.1 * (η'.1 - η.1) := by ring
    have e2 : ξ.2 * η'.2 = ξ.2 * η.2 + ξ.2 * (η'.2 - η.2) := by ring
    simp only [hChar, Prod.fst_sub, Prod.snd_sub, e1, e2,
      AddChar.map_add_eq_mul]
    ring
  rw [hdecomp, ← mul_assoc]
  have h1 : star (hChar ξ η) * hChar ξ η = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_hChar]
    simp
  rw [h1, one_mul]

theorem hChar_orth (η η' : ZMod m × ZMod n) :
    ∑ ξ : ZMod m × ZMod n, star (hChar ξ η) * hChar ξ η'
      = if η = η' then (m * n : ℂ) else 0 := by
  classical
  have hsum : ∀ (t : ℕ) [NeZero t] (δ : ZMod t),
      ∑ a : ZMod t, ZMod.stdAddChar (a * δ)
        = if δ = 0 then (t : ℂ) else 0 := by
    intro t _ δ
    rw [AddChar.sum_mulShift δ (ZMod.isPrimitive_stdAddChar t)]
    by_cases hδ : δ = 0 <;> simp [hδ, ZMod.card t]
  have hfact : ∑ ξ : ZMod m × ZMod n, hChar ξ (η' - η)
      = (∑ a : ZMod m, ZMod.stdAddChar (a * (η' - η).1))
        * ∑ b : ZMod n, ZMod.stdAddChar (b * (η' - η).2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rfl
  rw [Finset.sum_congr rfl (fun ξ _ => star_hChar_mul ξ η η'), hfact,
    hsum m (η' - η).1, hsum n (η' - η).2]
  by_cases he : η = η'
  · subst he
    simp
  · have hδ : η' - η ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    by_cases h1 : (η' - η).1 = 0
    · have h2 : (η' - η).2 ≠ 0 := by
        intro h2
        apply hδ
        exact Prod.ext h1 h2
      rw [if_neg h2, mul_zero, if_neg he]
    · rw [if_neg h1, zero_mul, if_neg he]

theorem norm_sq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- Parseval for the full `H` Fourier matrix. -/
theorem hChar_parseval (U : ZMod m × ZMod n → ℂ) :
    ∑ ξ : ZMod m × ZMod n, ‖∑ η : ZMod m × ZMod n, hChar ξ η * U η‖ ^ 2
      = (m * n : ℝ) * ∑ η : ZMod m × ZMod n, ‖U η‖ ^ 2 := by
  classical
  have hC : ((∑ ξ : ZMod m × ZMod n,
        ‖∑ η : ZMod m × ZMod n, hChar ξ η * U η‖ ^ 2 : ℝ) : ℂ)
      = (m * n : ℂ) * ∑ η : ZMod m × ZMod n, ((‖U η‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [Complex.ofReal_sum]; simp only [norm_sq_cast]
    calc ∑ ξ : ZMod m × ZMod n,
          star (∑ η : ZMod m × ZMod n, hChar ξ η * U η)
            * ∑ η : ZMod m × ZMod n, hChar ξ η * U η
        = ∑ ξ : ZMod m × ZMod n, ∑ η : ZMod m × ZMod n,
            ∑ η' : ZMod m × ZMod n,
              star (hChar ξ η * U η) * (hChar ξ η' * U η') := by
          apply Finset.sum_congr rfl
          intro ξ _
          rw [star_sum, Finset.sum_mul_sum]
      _ = ∑ η : ZMod m × ZMod n, ∑ η' : ZMod m × ZMod n,
            star (U η) * U η'
              * ∑ ξ : ZMod m × ZMod n, star (hChar ξ η) * hChar ξ η' := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro η _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro η' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ξ _
          simp only [star_mul]
          ring
      _ = ∑ η : ZMod m × ZMod n, star (U η) * U η * (m * n : ℂ) := by
          apply Finset.sum_congr rfl
          intro η _
          rw [Finset.sum_eq_single η]
          · rw [hChar_orth η η]
            simp
          · intro η' _ hne
            rw [hChar_orth η η', if_neg (Ne.symm hne), mul_zero]
          · simp
      _ = (m * n : ℂ) * ∑ η : ZMod m × ZMod n, star (U η) * U η := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro η _
          ring
      _ = (m * n : ℂ) * ∑ η : ZMod m × ZMod n, ((‖U η‖ ^ 2 : ℝ) : ℂ) :=
          congrArg (HMul.hMul (m * n : ℂ))
            (Finset.sum_congr rfl fun η _ => (norm_sq_cast (U η)).symm)
  apply Complex.ofReal_injective
  push_cast
  push_cast at hC
  exact hC

/-- Row dephasing scalar. -/
noncomputable def rho (d L v : ℕ) (x : G m n r B) : ℂ :=
  zeta (r ^ B) ^ (L * v + v * r ^ d * (x.2.2.val / r ^ d))

/-- Column dephasing scalar. -/
noncomputable def sigma (d L : ℕ) (y : G m n r B) : ℂ :=
  zeta (r ^ B) ^ (L * r ^ (B - d) * (y.2.2.val / r ^ (B - d)))

theorem norm_rho (d L v : ℕ) (x : G m n r B) : ‖rho d L v x‖ = 1 := by
  simp [rho, norm_zeta]

theorem norm_sigma (d L : ℕ) (y : G m n r B) : ‖sigma d L y‖ = 1 := by
  simp [sigma, norm_zeta]

/-- **Dephasing** on a complementary bin rectangle: the `r`-phase splits
into a row scalar, a column scalar, and the `H` character. -/
theorem dephase {d : ℕ} (hd : d ≤ B) {X Y : Finset (G m n r B)} {L v : ℕ}
    {x y : G m n r B} (hx : x ∈ lowBin X d L)
    (hy : y ∈ lowBin Y (B - d) v) :
    productChar x y
      = rho d L v x * sigma d L y * hChar (x.1, x.2.1) (y.1, y.2.1) := by
  have hxval : x.2.2.val = L + r ^ d * (x.2.2.val / r ^ d) := by
    have h1 := Nat.mod_add_div x.2.2.val (r ^ d)
    rw [(mem_lowBin.mp hx).2] at h1
    exact h1.symm
  have hyval : y.2.2.val = v + r ^ (B - d) * (y.2.2.val / r ^ (B - d)) := by
    have h1 := Nat.mod_add_div y.2.2.val (r ^ (B - d))
    rw [(mem_lowBin.mp hy).2] at h1
    exact h1.symm
  have haxis : ZMod.stdAddChar (x.2.2 * y.2.2) = rho d L v x * sigma d L y := by
    have e : x.2.2 * y.2.2
        = ((x.2.2.val * y.2.2.val : ℕ) : ZMod (r ^ B)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x.2.2,
        ← ZMod.natCast_zmod_val y.2.2]
      push_cast
      ring
    rw [e, stdChar_natCast]
    have hexp : x.2.2.val * y.2.2.val
        = (L * v + v * r ^ d * (x.2.2.val / r ^ d))
          + (L * r ^ (B - d) * (y.2.2.val / r ^ (B - d)))
          + r ^ B * ((x.2.2.val / r ^ d) * (y.2.2.val / r ^ (B - d))) := by
      have hpow : r ^ d * r ^ (B - d) = r ^ B := by
        rw [← pow_add, Nat.add_sub_cancel' hd]
      calc x.2.2.val * y.2.2.val
          = (L + r ^ d * (x.2.2.val / r ^ d))
            * (v + r ^ (B - d) * (y.2.2.val / r ^ (B - d))) := by
            conv_lhs => rw [hxval, hyval]
        _ = (L * v + v * r ^ d * (x.2.2.val / r ^ d))
            + (L * r ^ (B - d) * (y.2.2.val / r ^ (B - d)))
            + (r ^ d * r ^ (B - d))
              * ((x.2.2.val / r ^ d) * (y.2.2.val / r ^ (B - d))) := by ring
        _ = _ := by rw [hpow]
    rw [hexp, pow_add, pow_add, pow_mul (zeta (r ^ B)) (r ^ B) _,
      (zeta_primitive (NeZero.ne (r ^ B))).pow_eq_one, one_pow, mul_one]
    rfl
  simp only [productChar, hChar]
  rw [haxis]
  ring


/-- **Bin norm upper bound.**  For any `u` on the column bin,
`‖A u‖² ≤ K r^(S(d)) ‖u‖²` where `A` is the bin character submatrix:
dephase, group rows by `H` label (alias bound `r^(b_Y(B-d))`), Parseval on
`H`, and Cauchy–Schwarz on column fibres (alias bound `r^(b_X(d))`). -/
theorem bin_norm_upper (hr : r.Prime) {X Y : Finset (G m n r B)}
    (h : IsSpectralPair X Y) {d : ℕ} (hd : d ≤ B) (L v : ℕ) (u : G m n r B → ℂ) :
    ∑ x ∈ lowBin X d L,
        ‖∑ y ∈ lowBin Y (B - d) v, productChar x y * u y‖ ^ 2
      ≤ ((m * n) * r ^ (pureCount X d + pureCount Y (B - d)) : ℕ)
          * ∑ y ∈ lowBin Y (B - d) v, ‖u y‖ ^ 2 := by
  classical
  set XL := lowBin X d L with hXL
  set Yv := lowBin Y (B - d) v with hYv
  set U : ZMod m × ZMod n → ℂ := fun η =>
    ∑ y ∈ Yv.filter (fun y => (y.1, y.2.1) = η), sigma d L y * u y with hU
  set F : ZMod m × ZMod n → ℂ := fun ξ =>
    ∑ η : ZMod m × ZMod n, hChar ξ η * U η with hF
  -- Step 1: dephasing identifies each row sum with `F` of its `H` label.
  have step1 : ∀ x ∈ XL,
      ‖∑ y ∈ Yv, productChar x y * u y‖ ^ 2 = ‖F (x.1, x.2.1)‖ ^ 2 := by
    intro x hx
    have hsum : ∑ y ∈ Yv, productChar x y * u y
        = rho d L v x * F (x.1, x.2.1) := by
      have hF_expand : F (x.1, x.2.1)
          = ∑ y ∈ Yv, hChar (x.1, x.2.1) (y.1, y.2.1) * (sigma d L y * u y) := by
        rw [hF]
        simp only []
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun y : G m n r B => (y.1, y.2.1))
          (t := (Finset.univ : Finset (ZMod m × ZMod n)))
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
      rw [dephase hd hx hy]
      ring
    rw [hsum, norm_mul, norm_rho, one_mul]
  -- Step 2: row alias bound.
  have step2 : ∑ x ∈ XL, ‖F (x.1, x.2.1)‖ ^ 2
      ≤ (r : ℝ) ^ pureCount Y (B - d)
        * ∑ ξ : ZMod m × ZMod n, ‖F ξ‖ ^ 2 := by
    have hfiber : ∑ x ∈ XL, ‖F (x.1, x.2.1)‖ ^ 2
        = ∑ ξ : ZMod m × ZMod n,
            ((XL.filter (fun x => (x.1, x.2.1) = ξ)).card : ℝ) * ‖F ξ‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : G m n r B => (x.1, x.2.1))
        (t := (Finset.univ : Finset (ZMod m × ZMod n)))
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
        ≤ (r : ℝ) ^ pureCount Y (B - d) := by
      have := alias_bound hr h hd L ξ
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right halias (sq_nonneg _)
  -- Step 4: column fibre Cauchy–Schwarz with alias bound.
  have step4 : ∑ η : ZMod m × ZMod n, ‖U η‖ ^ 2
      ≤ (r : ℝ) ^ pureCount X d * ∑ y ∈ Yv, ‖u y‖ ^ 2 := by
    have hfiber : ∑ y ∈ Yv, ‖u y‖ ^ 2
        = ∑ η : ZMod m × ZMod n,
            ∑ y ∈ Yv.filter (fun y => (y.1, y.2.1) = η), ‖u y‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to
        (g := fun y : G m n r B => (y.1, y.2.1))
        (t := (Finset.univ : Finset (ZMod m × ZMod n)))
        (fun y _ => Finset.mem_univ _) (fun y => ‖u y‖ ^ 2)).symm
    rw [hfiber, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro η _
    set s := Yv.filter (fun y => (y.1, y.2.1) = η) with hs
    have hUη : U η = ∑ y ∈ s, sigma d L y * u y := rfl
    have hCS : ‖U η‖ ^ 2 ≤ (s.card : ℝ) * ∑ y ∈ s, ‖u y‖ ^ 2 := by
      have hnorm : ‖U η‖ ≤ ∑ y ∈ s, ‖u y‖ := by
        rw [hUη]
        refine le_trans (norm_sum_le s _) ?_
        apply Finset.sum_le_sum
        intro y _
        rw [norm_mul, norm_sigma, one_mul]
      have hsq : ‖U η‖ ^ 2 ≤ (∑ y ∈ s, ‖u y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      refine le_trans hsq ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
        (fun y => ‖u y‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one] at hcs
      exact hcs
    refine le_trans hCS ?_
    have halias : (s.card : ℝ) ≤ (r : ℝ) ^ pureCount X d := by
      have h1 := alias_bound hr h.symm (d := B - d)
        (Nat.sub_le B d) v η
      rw [Nat.sub_sub_self hd] at h1
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right halias
      (Finset.sum_nonneg fun y _ => sq_nonneg _)
  -- Combine.
  calc ∑ x ∈ XL, ‖∑ y ∈ Yv, productChar x y * u y‖ ^ 2
      = ∑ x ∈ XL, ‖F (x.1, x.2.1)‖ ^ 2 :=
        Finset.sum_congr rfl step1
    _ ≤ (r : ℝ) ^ pureCount Y (B - d)
          * ∑ ξ : ZMod m × ZMod n, ‖F ξ‖ ^ 2 := step2
    _ = (r : ℝ) ^ pureCount Y (B - d)
          * ((m * n : ℝ) * ∑ η : ZMod m × ZMod n, ‖U η‖ ^ 2) := by
        rw [hF]
        simp only []
        rw [hChar_parseval U]
    _ ≤ (r : ℝ) ^ pureCount Y (B - d)
          * ((m * n : ℝ)
            * ((r : ℝ) ^ pureCount X d * ∑ y ∈ Yv, ‖u y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left step4 (by positivity))
          (by positivity)
    _ = ((m * n) * r ^ (pureCount X d + pureCount Y (B - d)) : ℕ)
          * ∑ y ∈ Yv, ‖u y‖ ^ 2 := by
        push_cast
        rw [pow_add]
        ring


/-! ## Horizontal norm bound (B) -/

/-- **(B) Horizontal norm bound.**  For every depth `d ≤ B`,
`N ≤ K * r^(S(d))` where `K = m * n` and
`S(d) = b_X(d) + b_Y(B - d)`.  The bin projection `Q` is a nonzero
idempotent, hence has a nonzero fixed vector `ξ`; with `u = A* ξ` one gets
`‖A u‖² = N ‖u‖²`, and the bin norm upper bound gives the result. -/
theorem card_le (hr : r.Prime) (hcop : Nat.Coprime r (m * n))
    {X Y : Finset (G m n r B)} (h : IsSpectralPair X Y)
    {d : ℕ} (hd : d ≤ B) :
    X.card ≤ (m * n) * r ^ (pureCount X d + pureCount Y (B - d)) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  set L := x0.2.2.val % r ^ d with hL
  set XL := lowBin X d L with hXL
  have hx0XL : x0 ∈ XL := mem_lowBin.mpr ⟨hx0, rfl⟩
  have hN : 0 < X.card := Finset.card_pos.mpr ⟨x0, hx0⟩
  have hNc : (X.card : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨y0, hy0⟩ : Y.Nonempty := by
    rw [← Finset.card_pos, ← h.card_eq]
    exact hN
  set v := y0.2.2.val % r ^ (B - d) with hv
  set Yv := lowBin Y (B - d) v with hYv
  have hy0Yv : y0 ∈ Yv := mem_lowBin.mpr ⟨hy0, rfl⟩
  -- Fixed vector `ξ`: a nonzero column of `Q`.
  set ξ : G m n r B → ℂ := fun x =>
    if x ∈ XL then (X.card : ℂ)⁻¹
      * ∑ y ∈ Yv, productChar x y * star (productChar x0 y) else 0 with hξdef
  have hξ_apply : ∀ x ∈ XL, ξ x = (X.card : ℂ)⁻¹
      * ∑ y ∈ Yv, productChar x y * star (productChar x0 y) := by
    intro x hx
    rw [hξdef]
    simp only []
    rw [if_pos hx]
  have hξx0 : ξ x0 ≠ 0 := by
    rw [hξ_apply x0 hx0XL]
    have hsum : ∑ y ∈ Yv, productChar x0 y * star (productChar x0 y)
        = (Yv.card : ℂ) := by
      rw [Finset.sum_congr rfl (fun y _ => char_mul_star_self x0 y)]
      simp
    rw [hsum]
    exact mul_ne_zero (inv_ne_zero hNc)
      (by exact_mod_cast (Finset.card_pos.mpr ⟨y0, hy0Yv⟩).ne')
  -- `Q ξ = ξ` on `XL`, from idempotence of `Q`.
  have hQξ : ∀ x ∈ XL,
      ∑ z ∈ XL, ((X.card : ℂ)⁻¹
          * ∑ y ∈ Yv, productChar x y * star (productChar z y)) * ξ z
        = ξ x := by
    intro x hx
    have h1 : ∑ z ∈ XL, ((X.card : ℂ)⁻¹
          * ∑ y ∈ Yv, productChar x y * star (productChar z y)) * ξ z
        = ∑ z : XL, projMatrix X Y d L v ⟨x, hx⟩ z
            * projMatrix X Y d L v z ⟨x0, hx0XL⟩ := by
      rw [← Finset.sum_coe_sort XL (fun z => ((X.card : ℂ)⁻¹
          * ∑ y ∈ Yv, productChar x y * star (productChar z y)) * ξ z)]
      apply Finset.sum_congr rfl
      intro z _
      rw [projMatrix_apply, projMatrix_apply, hξ_apply z.1 z.2]
    rw [h1, ← Matrix.mul_apply, projMatrix_mul_self hr hcop h hd L v,
      projMatrix_apply, hξ_apply x hx]
  -- `u = A* ξ`, so `A u = N ξ` on `XL`.
  set u : G m n r B → ℂ := fun y =>
    ∑ z ∈ XL, star (productChar z y) * ξ z with hu
  have hAu : ∀ x ∈ XL, ∑ y ∈ Yv, productChar x y * u y
      = (X.card : ℂ) * ξ x := by
    intro x hx
    calc ∑ y ∈ Yv, productChar x y * u y
        = ∑ y ∈ Yv, ∑ z ∈ XL,
            productChar x y * (star (productChar z y) * ξ z) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hu]
          simp only []
          rw [Finset.mul_sum]
      _ = ∑ z ∈ XL, ∑ y ∈ Yv,
            productChar x y * (star (productChar z y) * ξ z) :=
          Finset.sum_comm
      _ = ∑ z ∈ XL, (∑ y ∈ Yv, productChar x y * star (productChar z y))
            * ξ z := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = (X.card : ℂ) * ξ x := by
          rw [← hQξ x hx, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          field_simp
  -- Norm identity `‖u‖² = N ‖ξ‖²` on the bins.
  have hnorm_u : ∑ y ∈ Yv, ‖u y‖ ^ 2
      = (X.card : ℝ) * ∑ z ∈ XL, ‖ξ z‖ ^ 2 := by
    have hC : ((∑ y ∈ Yv, ‖u y‖ ^ 2 : ℝ) : ℂ)
        = (X.card : ℂ) * ∑ z ∈ XL, ((‖ξ z‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [Complex.ofReal_sum]; simp only [norm_sq_cast]
      calc ∑ y ∈ Yv, star (u y) * u y
          = ∑ z ∈ XL, star (ξ z) * ((X.card : ℂ) * ξ z) := by
            have hexpand : ∀ y : G m n r B, star (u y) * u y
                = ∑ z ∈ XL, ∑ z' ∈ XL,
                    (productChar z y * star (ξ z))
                      * (star (productChar z' y) * ξ z') := by
              intro y
              rw [hu]
              simp only [star_sum, star_mul, star_star, Finset.sum_mul_sum]
              apply Finset.sum_congr rfl
              intro z _
              apply Finset.sum_congr rfl
              intro z' _
              ring
            rw [Finset.sum_congr rfl (fun y _ => hexpand y), Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro z hz
            rw [Finset.sum_comm]
            calc ∑ z' ∈ XL, ∑ y ∈ Yv,
                  (productChar z y * star (ξ z))
                    * (star (productChar z' y) * ξ z')
                = star (ξ z) * ((X.card : ℂ)
                    * ∑ z' ∈ XL, ((X.card : ℂ)⁻¹
                        * ∑ y ∈ Yv, productChar z y
                            * star (productChar z' y)) * ξ z') := by
                  rw [Finset.mul_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro z' _
                  rw [show (X.card : ℂ)
                        * (((X.card : ℂ)⁻¹
                            * ∑ y ∈ Yv, productChar z y
                                * star (productChar z' y)) * ξ z')
                      = (∑ y ∈ Yv, productChar z y
                            * star (productChar z' y)) * ξ z' by
                        field_simp,
                    Finset.sum_mul, Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro y _
                  ring
              _ = star (ξ z) * ((X.card : ℂ) * ξ z) := by
                  rw [hQξ z hz]
        _ = (X.card : ℂ) * ∑ z ∈ XL, ((‖ξ z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z _
            rw [norm_sq_cast]
            ring
    apply Complex.ofReal_injective
    push_cast
    push_cast at hC
    exact hC
  have hξnorm_pos : 0 < ∑ z ∈ XL, ‖ξ z‖ ^ 2 :=
    Finset.sum_pos' (fun z _ => sq_nonneg _)
      ⟨x0, hx0XL, pow_pos (norm_pos_iff.mpr hξx0) 2⟩
  -- Combine upper bound with the norm identities.
  have hupper := bin_norm_upper hr h hd L v u
  have hLHS : ∑ x ∈ XL, ‖∑ y ∈ Yv, productChar x y * u y‖ ^ 2
      = (X.card : ℝ) ^ 2 * ∑ z ∈ XL, ‖ξ z‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [hAu x hx, norm_mul, Complex.norm_natCast, mul_pow]),
      ← Finset.mul_sum]
  rw [hLHS, hnorm_u] at hupper
  have hineq : (X.card : ℝ)
        * ((X.card : ℝ) * ∑ z ∈ XL, ‖ξ z‖ ^ 2)
      ≤ ((m * n) * r ^ (pureCount X d + pureCount Y (B - d)) : ℕ)
        * ((X.card : ℝ) * ∑ z ∈ XL, ‖ξ z‖ ^ 2) := by
    convert hupper using 1 <;> ring
  have hpos : 0 < (X.card : ℝ) * ∑ z ∈ XL, ‖ξ z‖ ^ 2 :=
    mul_pos (by exact_mod_cast hN) hξnorm_pos
  have hle : (X.card : ℝ)
      ≤ ((m * n) * r ^ (pureCount X d + pureCount Y (B - d)) : ℕ) :=
    le_of_mul_le_mul_right hineq hpos
  exact_mod_cast hle

#check card_dvd_card_mul_card
#check card_le
#print axioms card_dvd_card_mul_card
#print axioms card_le

end PaqBRC.PrefixRankNorm
