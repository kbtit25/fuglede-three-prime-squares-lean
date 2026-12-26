module

public import PaqBRC.SquareBatch66C1
public import PaqBRC.SquareBatch75B4

@[expose] public section

/-!
# 三平方 batch76 线 A5：note-220 §5 二元例外 N=D²F 本体

方向：`Sq F 2 D`（F<D 奇素数；核心 `BinaryComparator22011`
中 q=2、p=F<r=D 时字面对应，p/r 互换形需轴置换搬运，
见文末残余登记）。

本文件真证 §5 本体（无新 supply Prop）：
1. 模二入射：真实 Y 比较对（F¹D²、F¹D¹、纯 F¹ 三对同
   二元顶因子 `2t`、同 F 顶步 `a`；纯 D²、纯 D 顶两对）
   ⇒ 相对分圆分离（`HeightSeparation.equal_top_digit_
   coefficients` / `coeff_eq_of_prime_sum`，即相对
   Galois 系数分离）⇒ 每 exact D 坐标恰 F 点、F-low
   带符号计数与 f 无关 ⇒ 计数两两 ≡ mod 2 ⇒ 每
   (F-low, exact D) 恰一点（图）。
2. 图 X 显式补集铺砌（全二元移位 × F 顶移位）。
3. Y shear 补集 ψ(f)∈{f, Df, 0} 三案（按 g(f,d) 变异）：
   补集非零差 Fourier 和 ≠0（相对分离 missing-digit /
   equal-top + 奇数个四次根和非零，含纯二元差因 N 奇），
   基数乘积填满 ⇒ Y 铺砌。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76A5

open Finset
open PaqBRC.SquareBranches

variable {F D : ℕ} [NeZero F] [NeZero D]


/-! ## 0. 可复用小引理：二元相位、奇和、域成员、Gram 差形 -/

/-- `ζ₄² = -1`。 -/
theorem zeta_four_sq :
    (ZMod.stdAddChar (1 : ZMod 4)) ^ 2 = -1 := by
  have h : (ZMod.stdAddChar (1 : ZMod 4)) ^ 2 =
      ZMod.stdAddChar (2 : ZMod 4) := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
  rw [h]
  have h2 := stdAddChar_top_mul 2 1 (1 : ZMod (2 ^ 2))
  rw [SquareBatch66C1.stdAddChar_one_zmod_two] at h2
  have hv : (1 : ZMod (2^2)).val % 2 = 1 := by decide
  rw [hv] at h2
  simpa using h2

/-- `ζ₄ = i ∨ ζ₄ = -i`。 -/
theorem zeta_four_eq_I_or_neg :
    ZMod.stdAddChar (1 : ZMod 4) = Complex.I ∨
      ZMod.stdAddChar (1 : ZMod 4) = -Complex.I := by
  have h : (ZMod.stdAddChar (1 : ZMod 4)) ^ 2 = Complex.I ^ 2 := by
    rw [zeta_four_sq, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- 二元相位实部加虚部为 `±1`。 -/
theorem re_add_im_stdAddChar_zmod_four (w : ZMod 4) :
    (ZMod.stdAddChar w).re + (ZMod.stdAddChar w).im = 1 ∨
      (ZMod.stdAddChar w).re + (ZMod.stdAddChar w).im = -1 := by
  have hw : w = ((w.val : ℕ) : ZMod 4) := (ZMod.natCast_zmod_val w).symm
  have hlt : w.val < 4 := ZMod.val_lt w
  rw [hw, stdAddChar_natCast_pow]
  interval_cases h : w.val
  · simp
  · rcases zeta_four_eq_I_or_neg with hI | hI <;> rw [hI] <;> simp
  · rw [zeta_four_sq]; simp
  · have : (ZMod.stdAddChar (1 : ZMod 4)) ^ 3 =
        -ZMod.stdAddChar (1 : ZMod 4) := by
      rw [pow_succ, zeta_four_sq]; ring
    rw [this]
    rcases zeta_four_eq_I_or_neg with hI | hI <;> rw [hI] <;> simp

/-- **奇数个二元相位和非零**（220 §5 纯二元差 / 奇纤维
二元和）：每项 `re+im = ±1`，奇数项和 `re+im` 为奇数。 -/
theorem sum_stdAddChar_zmod_four_ne_zero {ι : Type*}
    (s : Finset ι) (e : ι → ZMod 4) (hodd : Odd s.card) :
    ∑ i ∈ s, ZMod.stdAddChar (e i) ≠ 0 := by
  intro hzero
  let φ : ℂ →+ ℝ :=
    { toFun := fun z => z.re + z.im
      map_zero' := by simp
      map_add' := fun a b => by simp; ring }
  have hsum : ∑ i ∈ s, ((ZMod.stdAddChar (e i)).re +
      (ZMod.stdAddChar (e i)).im) = 0 := by
    have h := congrArg φ hzero
    rw [map_sum] at h
    simpa [φ] using h
  -- 每项为 ±1（整数），和与项数同奇偶
  have hmod : ∀ i, ∃ n : ℤ,
      (ZMod.stdAddChar (e i)).re + (ZMod.stdAddChar (e i)).im =
        (n : ℝ) ∧ n % 2 = 1 := by
    intro i
    rcases re_add_im_stdAddChar_zmod_four (e i) with h | h
    · exact ⟨1, by rw [h]; norm_num, by norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num, by norm_num⟩
  choose n hn hnmod using hmod
  have hInt : ∑ i ∈ s, n i = 0 := by
    have h2 : ((∑ i ∈ s, n i : ℤ) : ℝ) = 0 := by
      push_cast
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => (hn i).symm
    exact_mod_cast h2
  have hpar : (∑ i ∈ s, n i) % 2 = (s.card : ℤ) % 2 := by
    rw [Finset.sum_int_mod]
    have : ∑ i ∈ s, (n i % 2) = ∑ _i ∈ s, 1 :=
      Finset.sum_congr rfl fun i _ => hnmod i
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hInt] at hpar
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at hpar
  norm_num at hpar

/-- `stdAddChar w`（`w : ZMod n`，`n ∣ H`）在
`adjoin ℚ {ζ_H}` 中。 -/
theorem stdAddChar_mem_adjoin {n H : ℕ} [NeZero n] [NeZero H]
    (hd : n ∣ H) (w : ZMod n) :
    ZMod.stdAddChar w ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have hw : w = ((w.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val w).symm
  rw [hw, stdAddChar_natCast_pow]
  exact zeta_pow_mem_adjoin hd w.val

/-- Gram 零点差形：`gram X y y' = ∑_{x∈X} productChar x (y'-y)`。 -/
theorem gram_eq_sum_diff {X : Finset (Sq F 2 D)}
    (y y' : Sq F 2 D) :
    Selector.gram productChar X y y' =
      ∑ x ∈ X, productChar x (y' - y) := by
  unfold Selector.gram
  apply Finset.sum_congr rfl
  intro x _
  have hsymm : ∀ u v : Sq F 2 D, productChar u v = productChar v u := by
    intro u v
    simp only [productChar, mul_comm]
  rw [hsymm x y, hsymm x y', star_productChar_mul, hsymm]

/-! ## 1. 相对分圆分离包装器（可复用，平方无关） -/

/-- **equal-top 包装器**：`∑ c_i ω^{h_i}=0`（ω 本原
`r²` 阶，`c_i ∈ ℚ(ζ_H)`，`gcd r H=1`）⇒ 每低位
`a` 处顶位 `b` 的系数和与 `b` 无关。相对 Galois
系数分离的 `ℂ` 形（`HeightSeparation` 本体）。 -/
theorem eq_top_sum_of_fourier_zero {ι : Type*} [Fintype ι]
    {r H : ℕ} [NeZero r] [NeZero H] (hr : r.Prime)
    (hcop : Nat.Coprime r H) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (r ^ 2)) {h : ι → ℕ}
    (hh : ∀ i, h i < r ^ 2) {c : ι → ℂ}
    (hc : ∀ i, c i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (hz : ∑ i, c i * ω ^ h i = 0)
    {a b b' : ℕ} (ha : a < r) (hb : b < r) (hb' : b' < r) :
    (∑ i, if h i = a + r * b then c i else 0) =
      ∑ i, if h i = a + r * b' then c i else 0 := by
  classical
  let K := IntermediateField.adjoin ℚ
    ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ)
  let c' : ι → K := fun i => ⟨c i, hc i⟩
  let h' : ι → Fin (r ^ (1 + 1)) :=
    fun i => ⟨h i, by simpa [pow_two] using hh i⟩
  have hω' : IsPrimitiveRoot ω (r ^ (1 + 1)) := by
    simpa [pow_two] using hω
  have hz' : ∑ i, (c' i : ℂ) * ω ^ (h' i).val = 0 := hz
  have heq := HeightSeparation.equal_top_digit_coefficients
    r 1 H hr hcop ω (ZMod.stdAddChar (1 : ZMod H)) hω'
    (CoarseChar.prim H) h' c' hz' a b b' (by simpa using ha) hb hb'
  have hval := congrArg Subtype.val heq
  have e1 : (∑ i, if h i = a + r * b then c i else 0) =
      ((∑ i, if (h' i).val = a + r ^ 1 * b then c' i else 0 : K) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : h i = a + r * b <;> simp [c', h', hi, pow_one]
  have e2 : (∑ i, if h i = a + r * b' then c i else 0) =
      ((∑ i, if (h' i).val = a + r ^ 1 * b' then c' i else 0 : K) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : h i = a + r * b' <;> simp [c', h', hi, pow_one]
  rw [e1, e2, hval]

/-- **missing-digit 包装器**：同上 + 每低位缺一顶位
⇒ 每 exact 位系数和为零。 -/
theorem eq_zero_sum_of_fourier_zero_missing {ι : Type*}
    [Fintype ι] {r H : ℕ} [NeZero r] [NeZero H] (hr : r.Prime)
    (hcop : Nat.Coprime r H) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (r ^ 2)) {h : ι → ℕ}
    (hh : ∀ i, h i < r ^ 2) {c : ι → ℂ}
    (hc : ∀ i, c i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (hmiss : ∀ a < r, ∃ b < r, ∀ i, h i ≠ a + r * b)
    (hz : ∑ i, c i * ω ^ h i = 0) (n : ℕ) :
    (∑ i, if h i = n then c i else 0) = 0 := by
  classical
  let K := IntermediateField.adjoin ℚ
    ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ)
  let c' : ι → K := fun i => ⟨c i, hc i⟩
  let h' : ι → Fin (r ^ (1 + 1)) :=
    fun i => ⟨h i, by simpa [pow_two] using hh i⟩
  have hω' : IsPrimitiveRoot ω (r ^ (1 + 1)) := by
    simpa [pow_two] using hω
  have hz' : ∑ i, (c' i : ℂ) * ω ^ (h' i).val = 0 := hz
  have hmiss' : ∀ a < r ^ 1, ∃ b < r, ∀ i,
      (h' i).val ≠ a + r ^ 1 * b := by
    intro a ha
    obtain ⟨b, hb, hbm⟩ := hmiss a (by simpa using ha)
    exact ⟨b, hb, fun i => by simpa [h'] using hbm i⟩
  have heq := HeightSeparation.missing_digit_separation
    r 1 H hr hcop ω (ZMod.stdAddChar (1 : ZMod H)) hω'
    (CoarseChar.prim H) h' c' hmiss' hz' n
  have hval := congrArg Subtype.val heq
  have e1 : (∑ i, if h i = n then c i else 0) =
      ((∑ i, if (h' i).val = n then c' i else 0 : K) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : h i = n <;> simp [c', h', hi]
  rw [e1, hval]
  simp

/-! ## 2. 相位分解（Sq F 2 D） -/

/-- F 顶步相位：`χ(((F*a) : ZMod F²) * x_P) = ζ_F^{a·lowP x}`。 -/
theorem phase_topP (a : ℕ) (x : Sq F 2 D) :
    ZMod.stdAddChar (((F * a : ℕ) : ZMod (F ^ 2)) * x.1) =
      (ZMod.stdAddChar (1 : ZMod F)) ^ (a * lowP x) := by
  rw [stdAddChar_top_mul]
  rfl

/-- 二元顶步相位：`χ(((2*t) : ZMod 4) * x_Q) = (-1)^{t·lowQ x}`。 -/
theorem phase_topQ (t : ℕ) (x : Sq F 2 D) :
    ZMod.stdAddChar (((2 * t : ℕ) : ZMod (2 ^ 2)) * x.2.1) =
      (-1 : ℂ) ^ (t * lowQ x) := by
  rw [stdAddChar_top_mul, SquareBatch66C1.stdAddChar_one_zmod_two]
  rfl

/-- D exact 相位：`χ(((v:ℕ):ZMod D²) * x_R) = (ζ_{D²}^v)^{val x_R}`。 -/
theorem phase_exactR (v : ℕ) (x : Sq F 2 D) :
    ZMod.stdAddChar (((v : ℕ) : ZMod (D ^ 2)) * x.2.2) =
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val := by
  have h1 : ((v : ℕ) : ZMod (D ^ 2)) * x.2.2 =
      ((x.2.2.val * v : ℕ) : ZMod (D ^ 2)) := by
    rw [← ZMod.natCast_zmod_val x.2.2, ← Nat.cast_mul]
    congr 1
    rw [ZMod.val_natCast_of_lt (ZMod.val_lt x.2.2)]
    ring
  rw [h1, stdAddChar_natCast_pow, ← pow_mul, mul_comm v x.2.2.val]

/-- D 顶步相位：`χ(((D*b) : ZMod D²) * x_R) = ζ_D^{b·lowR x}`。 -/
theorem phase_topR (b : ℕ) (x : Sq F 2 D) :
    ZMod.stdAddChar (((D * b : ℕ) : ZMod (D ^ 2)) * x.2.2) =
      (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x) := by
  rw [stdAddChar_top_mul]
  rfl

/-- `productChar x Δ` 三轴分解（Δ 三坐标显式）。 -/
theorem productChar_triple (x : Sq F 2 D)
    (u : ZMod (F ^ 2)) (w : ZMod (2 ^ 2)) (z : ZMod (D ^ 2)) :
    productChar x (u, w, z) =
      ZMod.stdAddChar (x.1 * u) * ZMod.stdAddChar (x.2.1 * w) *
        ZMod.stdAddChar (x.2.2 * z) := rfl

/-- 交换乘积序的相位：`χ(x*u) = χ(u*x)`。 -/
theorem stdAddChar_mul_comm {n : ℕ} [NeZero n] (a b : ZMod n) :
    ZMod.stdAddChar (a * b) = ZMod.stdAddChar (b * a) := by
  rw [mul_comm]


/-! ## 3. 二元入射：纤维计数与带符号计数 -/

/-- F-low / exact-D 纤维计数 `c_{f,d}`。 -/
def fibreCount (X : Finset (Sq F 2 D)) (f : ℕ)
    (d : ZMod (D ^ 2)) : ℕ :=
  (X.filter fun x => lowP x = f ∧ x.2.2 = d).card

/-- 带符号纤维计数 `s_{f,d} = ∑ (-1)^{t·lowQ}`。
`s ≡ c (mod 2)` 是模二入射的复数形。 -/
def signedCount (X : Finset (Sq F 2 D)) (t f : ℕ)
    (d : ZMod (D ^ 2)) : ℤ :=
  ∑ x ∈ X.filter (fun x => lowP x = f ∧ x.2.2 = d),
    (-1 : ℤ) ^ (t * lowQ x)

/-- F¹ 相位 × 二元顶符号。 -/
noncomputable def phaseFS (a t : ℕ) (x : Sq F 2 D) : ℂ :=
  (ZMod.stdAddChar (1 : ZMod F)) ^ (a * lowP x) *
    (-1 : ℂ) ^ (t * lowQ x)

/-- 整数计数在任意 `adjoin ℚ {ζ_H}` 中。 -/
theorem intCast_mem_adjoin {H : ℕ} [NeZero H] (n : ℤ) :
    (n : ℂ) ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have h := IntermediateField.algebraMap_mem
    (IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ)) (n : ℚ)
  simpa using h

/-- `phaseFS` 在 `adjoin ℚ {ζ_{2F}}` 中。 -/
theorem phaseFS_mem_adjoin (a t : ℕ) (x : Sq F 2 D) :
    phaseFS a t x ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (2 * F))} : Set ℂ) :=
  mul_mem (zeta_pow_mem_adjoin (dvd_mul_left F 2) _)
    (pow_mem (neg_mem (one_mem _)) _)

/-- 真实 Y 比较对 ⇒ Fourier 和零（差形）。 -/
theorem fourier_sum_eq_zero_of_pair {X Y : Finset (Sq F 2 D)}
    (hs : IsSpectralPair X Y) {y y' : Sq F 2 D}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y') :
    ∑ x ∈ X, productChar x (y' - y) = 0 := by
  rw [← gram_eq_sum_diff (X := X) y y']
  exact hs.orthogonal y hy y' hy' hne

/-- 差为 `(F·a, 2t, v)` 的比较对 ⇒
`∑_x phaseFS · (ζ_{D²}^v)^{val x_R} = 0`。 -/
theorem sum_phaseFS_exactR_eq_zero {X Y : Finset (Sq F 2 D)}
    (hs : IsSpectralPair X Y) {a t v : ℕ}
    {y y' : Sq F 2 D} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hdiff : y' - y = (((F * a : ℕ) : ZMod (F ^ 2)),
      ((2 * t : ℕ) : ZMod (2 ^ 2)), ((v : ℕ) : ZMod (D ^ 2)))) :
    ∑ x ∈ X, phaseFS a t x *
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0 := by
  have h := fourier_sum_eq_zero_of_pair hs hy hy' hne
  rw [hdiff] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [productChar_triple, stdAddChar_mul_comm x.1,
    stdAddChar_mul_comm x.2.1, stdAddChar_mul_comm x.2.2,
    phase_topP, phase_topQ, phase_exactR]
  unfold phaseFS
  ring

/-- 差为 `(F·a, 2t, D·b)` 的比较对 ⇒
`∑_x phaseFS · ζ_D^{b·lowR x} = 0`。 -/
theorem sum_phaseFS_topR_eq_zero {X Y : Finset (Sq F 2 D)}
    (hs : IsSpectralPair X Y) {a t b : ℕ}
    {y y' : Sq F 2 D} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hdiff : y' - y = (((F * a : ℕ) : ZMod (F ^ 2)),
      ((2 * t : ℕ) : ZMod (2 ^ 2)), ((D * b : ℕ) : ZMod (D ^ 2)))) :
    ∑ x ∈ X, phaseFS a t x *
      (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x) = 0 := by
  have h := fourier_sum_eq_zero_of_pair hs hy hy' hne
  rw [hdiff] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [productChar_triple, stdAddChar_mul_comm x.1,
    stdAddChar_mul_comm x.2.1, stdAddChar_mul_comm x.2.2,
    phase_topP, phase_topQ, phase_topR]
  unfold phaseFS
  ring

/-- 差为 `(F·a, 2t, 0)` 的比较对 ⇒ `∑_x phaseFS = 0`。 -/
theorem sum_phaseFS_eq_zero {X Y : Finset (Sq F 2 D)}
    (hs : IsSpectralPair X Y) {a t : ℕ}
    {y y' : Sq F 2 D} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hdiff : y' - y = (((F * a : ℕ) : ZMod (F ^ 2)),
      ((2 * t : ℕ) : ZMod (2 ^ 2)), (0 : ZMod (D ^ 2)))) :
    ∑ x ∈ X, phaseFS a t x = 0 := by
  have h := fourier_sum_eq_zero_of_pair hs hy hy' hne
  rw [hdiff] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [productChar_triple, stdAddChar_mul_comm x.1,
    stdAddChar_mul_comm x.2.1, phase_topP, phase_topQ]
  simp [phaseFS]


/-- exact-D 位 `n` 的 F¹ 带符号矩 `T_a(n)`。 -/
noncomputable def Tsum (X : Finset (Sq F 2 D)) (a t n : ℕ) : ℂ :=
  ∑ x ∈ X, if x.2.2.val = n then phaseFS a t x else 0

/-- **入射三步分离**（220 §5）：F¹D² 零 ⇒ `T_a(δ+Db)`
与 `b` 无关（equal-top）；F¹D¹ 零 ⇒ low-D 和与 `δ`
无关（prime 系数）⇒ `T_a` 恒定；纯 F¹ 零 ⇒ `T_a ≡ 0`。
二元因子 `(-1)^{t·lowQ}` 全程同一 `t`（带符号计数形，
等价于原稿 mod-2 约化：`s ≡ c (mod 2)`）。 -/
theorem Tsum_eq_zero_of_zeros (hF : F.Prime) (hD : D.Prime)
    (hFodd : Odd F) (hDodd : Odd D) (hFD : F ≠ D)
    {X : Finset (Sq F 2 D)} {a t v b : ℕ}
    (hv : ¬ D ∣ v) (hb : ¬ D ∣ b)
    (hz1 : ∑ x ∈ X, phaseFS a t x *
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0)
    (hz2 : ∑ x ∈ X, phaseFS a t x *
      (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x) = 0)
    (hz3 : ∑ x ∈ X, phaseFS a t x = 0) :
    ∀ n < D ^ 2, Tsum X a t n = 0 := by
  classical
  have hDpos : 0 < D := hD.pos
  have hcopD2F : Nat.Coprime D (2 * F) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes hD (by norm_num)).mpr
        (fun h => by rw [h] at hDodd; exact absurd hDodd (by decide))
    · exact (Nat.coprime_primes hD hF).mpr (Ne.symm hFD)
  -- 步 1：equal-top，T(δ+Db) 与 b 无关
  have hstep1 : ∀ δ < D, ∀ b₁ < D, ∀ b₂ < D,
      Tsum X a t (δ + D * b₁) = Tsum X a t (δ + D * b₂) := by
    intro δ hδ b₁ hb₁ b₂ hb₂
    have hω : IsPrimitiveRoot
        ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) (D ^ 2) :=
      (CoarseChar.prim (D ^ 2)).pow_of_coprime v
        ((hD.coprime_iff_not_dvd.mpr hv).symm.pow_right 2)
    have hz1' : ∑ x : Sq F 2 D,
        (if x ∈ X then phaseFS a t x else 0) *
          ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0 := by
      have hterm : ∀ x : Sq F 2 D,
          (if x ∈ X then phaseFS a t x else 0) *
            ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val =
            if x ∈ X then phaseFS a t x *
              ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val
            else 0 := by
        intro x
        by_cases hx : x ∈ X <;> simp [hx]
      rw [Finset.sum_congr rfl (fun x _ => hterm x),
        Finset.sum_ite_mem, Finset.univ_inter]
      exact hz1
    have heq := eq_top_sum_of_fourier_zero (ι := Sq F 2 D)
      hD hcopD2F hω (fun x => ZMod.val_lt x.2.2)
      (c := fun x => if x ∈ X then phaseFS a t x else 0)
      (fun x => by
        by_cases hx : x ∈ X
        · rw [if_pos hx]; exact phaseFS_mem_adjoin a t x
        · rw [if_neg hx]; exact zero_mem _)
      hz1' hδ hb₁ hb₂
    have e : ∀ n : ℕ, Tsum X a t n =
        ∑ x : Sq F 2 D, if x.2.2.val = n then
          (if x ∈ X then phaseFS a t x else 0) else 0 := by
      intro n
      unfold Tsum
      have hswap : (∑ x : Sq F 2 D, if x.2.2.val = n then
            (if x ∈ X then phaseFS a t x else 0) else 0) =
          ∑ x : Sq F 2 D, if x ∈ X then
            (if x.2.2.val = n then phaseFS a t x else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ X <;> by_cases hv2 : x.2.2.val = n <;>
          simp [hx, hv2]
      rw [hswap, Finset.sum_ite_mem, Finset.univ_inter]
    rw [e, e, heq]
  -- 步 2：F¹D¹ 零 ⇒ C δ := ∑_{lowR=δ} phaseFS 与 δ 无关
  have hCeq : ∀ δ < D, ∀ δ' < D,
      (∑ x ∈ X.filter (fun x => lowR x = δ), phaseFS a t x) =
        ∑ x ∈ X.filter (fun x => lowR x = δ'), phaseFS a t x := by
    intro δ hδ δ' hδ'
    have hgroup : ∑ δ₀ ∈ range D,
        (ZMod.stdAddChar (1 : ZMod D) ^ b) ^ δ₀ *
          (∑ x ∈ X.filter (fun x => lowR x = δ₀), phaseFS a t x) = 0 := by
      rw [← hz2,
        ← sum_fiberwise_of_maps_to (s := X) (t := range D)
          (g := lowR)
          (f := fun x => phaseFS a t x *
            (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x))
          (fun x _ => mem_range.mpr (lowR_lt hDpos x))]
      apply Finset.sum_congr rfl
      intro δ₀ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2, ← pow_mul, mul_comm b δ₀]
      ring
    exact coeff_eq_of_prime_sum hD hcopD2F
      (fun δ₀ => ∑ x ∈ X.filter (fun x => lowR x = δ₀), phaseFS a t x)
      (fun δ₀ _ => sum_mem fun x _ => phaseFS_mem_adjoin a t x)
      b hb hgroup hδ hδ'
  -- C δ = D • T(δ)
  have hCeqT : ∀ δ < D,
      (∑ x ∈ X.filter (fun x => lowR x = δ), phaseFS a t x) =
        (D : ℂ) * Tsum X a t δ := by
    intro δ hδ
    have hpart : (∑ x ∈ X.filter (fun x => lowR x = δ), phaseFS a t x) =
        ∑ b₁ ∈ range D, Tsum X a t (δ + D * b₁) := by
      rw [← sum_fiberwise_of_maps_to
        (s := X.filter (fun x => lowR x = δ)) (t := range D)
        (g := topR) (f := fun x => phaseFS a t x)
        (fun x _ => mem_range.mpr (topR_lt hDpos x))]
      apply Finset.sum_congr rfl
      intro b₁ hb₁
      have hb₁' : b₁ < D := mem_range.mp hb₁
      unfold Tsum
      rw [Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hlow : lowR x = δ
      · rw [if_pos hlow]
        by_cases htop : topR x = b₁
        · have hval : x.2.2.val = δ + D * b₁ := by
            have hdecomp : x.2.2.val = lowR x + D * topR x := by
              unfold lowR topR
              rw [Nat.mod_add_div]
            rw [hdecomp, hlow, htop]
          rw [if_pos htop, if_pos hval]
        · have hval : x.2.2.val ≠ δ + D * b₁ := by
            intro hval
            apply htop
            have hdecomp : x.2.2.val = lowR x + D * topR x := by
              unfold lowR topR
              rw [Nat.mod_add_div]
            rw [hlow] at hdecomp
            have hmul : D * topR x = D * b₁ := by omega
            exact Nat.eq_of_mul_eq_mul_left hDpos hmul
          rw [if_neg htop, if_neg hval]
      · rw [if_neg hlow]
        have hval : x.2.2.val ≠ δ + D * b₁ := by
          intro hval
          apply hlow
          have hdecomp : x.2.2.val = lowR x + D * topR x := by
            unfold lowR topR
            rw [Nat.mod_add_div]
          have hlow_lt : lowR x < D := lowR_lt hDpos x
          have hmod := congrArg (· % D) hval
          rw [hdecomp, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hlow_lt, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hδ] at hmod
          exact hmod
        rw [if_neg hval]
    rw [hpart]
    have hTconst : ∀ b₁ ∈ range D, Tsum X a t (δ + D * b₁) =
        Tsum X a t δ := by
      intro b₁ hb₁
      have h := hstep1 δ hδ b₁ (mem_range.mp hb₁) 0 hDpos
      simpa using h
    rw [Finset.sum_congr rfl hTconst, Finset.sum_const, card_range,
      nsmul_eq_mul]
  -- T 在 low 位恒定，进而处处恒定
  have hTlow : ∀ δ < D, ∀ δ' < D, Tsum X a t δ = Tsum X a t δ' := by
    intro δ hδ δ' hδ'
    have h := hCeq δ hδ δ' hδ'
    rw [hCeqT δ hδ, hCeqT δ' hδ'] at h
    have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    exact mul_left_cancel₀ hDne h
  have hTconst : ∀ n < D ^ 2, Tsum X a t n = Tsum X a t 0 := by
    intro n hn
    have hdecomp : n = n % D + D * (n / D) := (Nat.mod_add_div n D).symm
    have h1 : Tsum X a t n = Tsum X a t (n % D) := by
      conv_lhs => rw [hdecomp]
      have h := hstep1 (n % D) (Nat.mod_lt n hDpos) (n / D)
        (by
          rw [Nat.div_lt_iff_lt_mul hDpos]
          calc n < D ^ 2 := hn
            _ = D * D := by ring)
        0 hDpos
      simpa using h
    rw [h1]
    exact hTlow (n % D) (Nat.mod_lt n hDpos) 0 hDpos
  -- 步 3：纯 F¹ 零 ⇒ D² • T(0) = 0
  have hsumT : ∑ n ∈ range (D ^ 2), Tsum X a t n = 0 := by
    rw [← hz3,
      ← sum_fiberwise_of_maps_to (s := X) (t := range (D ^ 2))
        (g := fun x => x.2.2.val) (f := fun x => phaseFS a t x)
        (fun x _ => mem_range.mpr (ZMod.val_lt x.2.2))]
    apply Finset.sum_congr rfl
    intro n _
    unfold Tsum
    rw [Finset.sum_filter]
  have hT0 : Tsum X a t 0 = 0 := by
    have hconst : ∑ n ∈ range (D ^ 2), Tsum X a t n =
        (D ^ 2 : ℂ) * Tsum X a t 0 := by
      rw [Finset.sum_congr rfl (fun n hn =>
        hTconst n (mem_range.mp hn)), Finset.sum_const, card_range,
        nsmul_eq_mul]
      push_cast
      ring
    rw [hconst] at hsumT
    have hne : (D ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos hDpos 2).ne'
    exact (mul_eq_zero.mp hsumT).resolve_left hne
  intro n hn
  rw [hTconst n hn, hT0]


/-- `T_a(n)` 按 F-low 分组：`∑_f ζ_F^{af} s_{f,n}`。 -/
theorem Tsum_eq_sum_signed {X : Finset (Sq F 2 D)} {a t n : ℕ}
    (hFpos : 0 < F) (hn : n < D ^ 2) :
    Tsum X a t n = ∑ f ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f *
        (signedCount X t f ((n : ℕ) : ZMod (D ^ 2)) : ℂ) := by
  classical
  unfold Tsum
  rw [← Finset.sum_filter,
    ← sum_fiberwise_of_maps_to (s := X.filter (fun x => x.2.2.val = n))
      (t := range F) (g := lowP) (f := fun x => phaseFS a t x)
      (fun x _ => mem_range.mpr (lowP_lt hFpos x))]
  apply Finset.sum_congr rfl
  intro f _
  have hfilter : (X.filter (fun x => x.2.2.val = n)).filter
        (fun x => lowP x = f) =
      X.filter (fun x => lowP x = f ∧
        x.2.2 = ((n : ℕ) : ZMod (D ^ 2))) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, hval⟩, hlow⟩
      refine ⟨hx, hlow, ?_⟩
      rw [← ZMod.natCast_zmod_val x.2.2, hval]
    · rintro ⟨hx, hlow, hcoord⟩
      refine ⟨⟨hx, ?_⟩, hlow⟩
      have h := congrArg ZMod.val hcoord
      rwa [ZMod.val_natCast_of_lt hn] at h
  rw [hfilter]
  unfold signedCount phaseFS
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2.1, ← pow_mul, mul_comm a f]

/-- **带符号计数与 f 无关**：`T_a ≡ 0` + prime 系数分离
（`a` 与 F 互素）⇒ `s_{f,d}` 对 f 恒定。 -/
theorem signedCount_eq_of_Tsum_zero (hF : F.Prime) {a t : ℕ}
    (ha : ¬ F ∣ a) {X : Finset (Sq F 2 D)}
    (hT : ∀ n < D ^ 2, Tsum X a t n = 0) :
    ∀ f < F, ∀ f' < F, ∀ d : ZMod (D ^ 2),
      signedCount X t f d = signedCount X t f' d := by
  intro f hf f' hf' d
  have hn : d.val < D ^ 2 := ZMod.val_lt d
  have hz : ∑ f₀ ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f₀ *
        (signedCount X t f₀ d : ℂ) = 0 := by
    have h := hT d.val hn
    rw [Tsum_eq_sum_signed hF.pos hn, ZMod.natCast_zmod_val] at h
    exact h
  have heq := coeff_eq_of_prime_sum hF (Nat.coprime_one_right F)
    (fun f₀ => (signedCount X t f₀ d : ℂ))
    (fun f₀ _ => intCast_mem_adjoin _) a ha hz hf hf'
  exact_mod_cast heq

/-- 纯 D² / 纯 D 顶零 ⇒ 每 exact D 纤维恰 F 点
（`N = D²F`，exact D 纤维计数恒定）。 -/
theorem fibre_total_eq_F_of_pure_zeros (hD : D.Prime)
    {X : Finset (Sq F 2 D)} {v b : ℕ}
    (hv : ¬ D ∣ v) (hb : ¬ D ∣ b)
    (hcard : X.card = D ^ 2 * F)
    (hz4 : ∑ x ∈ X,
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0)
    (hz5 : ∑ x ∈ X,
      (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x) = 0) :
    ∀ d : ZMod (D ^ 2),
      ∑ f ∈ range F, fibreCount X f d = F := by
  classical
  have hDpos : 0 < D := hD.pos
  -- U n := exact 位 n 的点数（复数形）
  set U : ℕ → ℂ := fun n =>
    ((X.filter (fun x => x.2.2.val = n)).card : ℂ) with hUdef
  have hUeq : ∀ n : ℕ, U n =
      ∑ x : Sq F 2 D, if x.2.2.val = n then
        (if x ∈ X then (1 : ℂ) else 0) else 0 := by
    intro n
    rw [hUdef]
    simp only
    rw [← Finset.sum_boole, ← Finset.sum_filter]
    have hswap : (∑ x : Sq F 2 D, if x.2.2.val = n then
          (if x ∈ X then (1 : ℂ) else 0) else 0) =
        ∑ x : Sq F 2 D, if x ∈ X then
          (if x.2.2.val = n then (1 : ℂ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ X <;> by_cases hv2 : x.2.2.val = n <;>
        simp [hx, hv2]
    rw [hswap, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_filter]
  -- 步 1：U(δ+Db) 与 b 无关
  have hstep1 : ∀ δ < D, ∀ b₁ < D, ∀ b₂ < D,
      U (δ + D * b₁) = U (δ + D * b₂) := by
    intro δ hδ b₁ hb₁ b₂ hb₂
    have hω : IsPrimitiveRoot
        ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) (D ^ 2) :=
      (CoarseChar.prim (D ^ 2)).pow_of_coprime v
        ((hD.coprime_iff_not_dvd.mpr hv).symm.pow_right 2)
    have hz4' : ∑ x : Sq F 2 D,
        (if x ∈ X then (1 : ℂ) else 0) *
          ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0 := by
      have hterm : ∀ x : Sq F 2 D,
          (if x ∈ X then (1 : ℂ) else 0) *
            ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val =
            if x ∈ X then
              ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val
            else 0 := by
        intro x
        by_cases hx : x ∈ X <;> simp [hx]
      rw [Finset.sum_congr rfl (fun x _ => hterm x),
        Finset.sum_ite_mem, Finset.univ_inter]
      exact hz4
    have heq := eq_top_sum_of_fourier_zero (ι := Sq F 2 D)
      hD (Nat.coprime_one_right D) hω (fun x => ZMod.val_lt x.2.2)
      (c := fun x => if x ∈ X then (1 : ℂ) else 0)
      (fun x => by
        by_cases hx : x ∈ X
        · rw [if_pos hx]; exact one_mem _
        · rw [if_neg hx]; exact zero_mem _)
      hz4' hδ hb₁ hb₂
    rw [hUeq, hUeq, heq]
  -- 步 2：low-D 计数与 δ 无关
  have hCeq : ∀ δ < D, ∀ δ' < D,
      ((X.filter (fun x => lowR x = δ)).card : ℂ) =
        ((X.filter (fun x => lowR x = δ')).card : ℂ) := by
    intro δ hδ δ' hδ'
    have hgroup : ∑ δ₀ ∈ range D,
        (ZMod.stdAddChar (1 : ZMod D) ^ b) ^ δ₀ *
          ((X.filter (fun x => lowR x = δ₀)).card : ℂ) = 0 := by
      rw [← hz5,
        ← sum_fiberwise_of_maps_to (s := X) (t := range D)
          (g := lowR)
          (f := fun x => (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x))
          (fun x _ => mem_range.mpr (lowR_lt hDpos x))]
      apply Finset.sum_congr rfl
      intro δ₀ _
      have hcard1 : ((X.filter (fun x => lowR x = δ₀)).card : ℂ) =
          ∑ _x ∈ X.filter (fun x => lowR x = δ₀), (1 : ℂ) := by
        simp
      rw [hcard1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2, ← pow_mul, mul_comm b δ₀]
      simp
    exact coeff_eq_of_prime_sum hD (Nat.coprime_one_right D)
      (fun δ₀ => ((X.filter (fun x => lowR x = δ₀)).card : ℂ))
      (fun δ₀ _ => natCast_mem_adjoin _) b hb hgroup hδ hδ'
  -- low-D 计数 = D • U δ
  have hCeqU : ∀ δ < D,
      ((X.filter (fun x => lowR x = δ)).card : ℂ) =
        (D : ℂ) * U δ := by
    intro δ hδ
    have hpart : (X.filter (fun x => lowR x = δ)).card =
        ∑ b₁ ∈ range D, (X.filter (fun x => x.2.2.val = δ + D * b₁)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (s := X.filter (fun x => lowR x = δ)) (t := range D)
        (f := topR)
        (fun x _ => mem_range.mpr (topR_lt hDpos x))]
      apply Finset.sum_congr rfl
      intro b₁ _
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hx, hlow⟩, htop⟩
        refine ⟨hx, ?_⟩
        have hdecomp : x.2.2.val = lowR x + D * topR x := by
          unfold lowR topR
          rw [Nat.mod_add_div]
        rw [hdecomp, hlow, htop]
      · rintro ⟨hx, hval⟩
        have hdecomp : x.2.2.val = lowR x + D * topR x := by
          unfold lowR topR
          rw [Nat.mod_add_div]
        have hlow_lt : lowR x < D := lowR_lt hDpos x
        have htop_lt : topR x < D := topR_lt hDpos x
        have hlow : lowR x = δ := by
          have hmod := congrArg (· % D) hval
          rw [hdecomp, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hlow_lt, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hδ] at hmod
          exact hmod
        refine ⟨⟨hx, hlow⟩, ?_⟩
        rw [hlow] at hdecomp
        have hmul : D * topR x = D * b₁ := by omega
        exact Nat.eq_of_mul_eq_mul_left hDpos hmul
    have hsum : ((X.filter (fun x => lowR x = δ)).card : ℂ) =
        ∑ b₁ ∈ range D, U (δ + D * b₁) := by
      rw [hpart, Nat.cast_sum]
    rw [hsum, Finset.sum_congr rfl (fun b₁ hb₁ => by
      have h := hstep1 δ hδ b₁ (mem_range.mp hb₁) 0 hDpos
      simpa using h), Finset.sum_const, card_range, nsmul_eq_mul]
  have hUlow : ∀ δ < D, ∀ δ' < D, U δ = U δ' := by
    intro δ hδ δ' hδ'
    have h := hCeq δ hδ δ' hδ'
    rw [hCeqU δ hδ, hCeqU δ' hδ'] at h
    exact mul_left_cancel₀ (by exact_mod_cast hDpos.ne') h
  have hUconst : ∀ n < D ^ 2, U n = U 0 := by
    intro n hn
    have hdecomp : n = n % D + D * (n / D) := (Nat.mod_add_div n D).symm
    have h1 : U n = U (n % D) := by
      conv_lhs => rw [hdecomp]
      have h := hstep1 (n % D) (Nat.mod_lt n hDpos) (n / D)
        (by
          rw [Nat.div_lt_iff_lt_mul hDpos]
          calc n < D ^ 2 := hn
            _ = D * D := by ring)
        0 hDpos
      simpa using h
    rw [h1]
    exact hUlow (n % D) (Nat.mod_lt n hDpos) 0 hDpos
  have hU0 : U 0 = (F : ℂ) := by
    have hsumU : ∑ n ∈ range (D ^ 2), U n = (X.card : ℂ) := by
      rw [hUdef]
      simp only
      rw [← Nat.cast_sum,
        Finset.card_eq_sum_card_fiberwise
          (s := X) (t := range (D ^ 2)) (f := fun x => x.2.2.val)
          (fun x _ => mem_range.mpr (ZMod.val_lt x.2.2))]
    have hconst : ∑ n ∈ range (D ^ 2), U n = (D ^ 2 : ℂ) * U 0 := by
      rw [Finset.sum_congr rfl (fun n hn =>
        hUconst n (mem_range.mp hn)), Finset.sum_const, card_range,
        nsmul_eq_mul]
      push_cast
      ring
    rw [hconst, hcard] at hsumU
    have hne : (D ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos hDpos 2).ne'
    have h2 : (D ^ 2 : ℂ) * U 0 = (D ^ 2 : ℂ) * (F : ℂ) := by
      rw [hsumU]
      push_cast
      ring
    exact mul_left_cancel₀ hne h2
  intro d
  have htotal : ∑ f ∈ range F, fibreCount X f d =
      (X.filter (fun x => x.2.2 = d)).card := by
    unfold fibreCount
    rw [Finset.card_eq_sum_card_fiberwise
      (s := X.filter (fun x => x.2.2 = d)) (t := range F)
      (f := lowP)
      (fun x _ => mem_range.mpr (lowP_lt (NeZero.pos F) x))]
    apply Finset.sum_congr rfl
    intro f _
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  rw [htotal]
  have hfilter_eq : X.filter (fun x => x.2.2 = d) =
      X.filter (fun x => x.2.2.val = d.val) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, by rw [h]⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rw [← ZMod.natCast_zmod_val x.2.2, h, ZMod.natCast_zmod_val]
  have hUval : U d.val = (F : ℂ) := by
    rw [hUconst d.val (ZMod.val_lt d), hU0]
  rw [hUdef] at hUval
  simp only at hUval
  rw [hfilter_eq]
  exact_mod_cast hUval


/-- **模二入射结论**：带符号计数恒定 + exact 纤维总数
`F` 奇 ⇒ 每 `(f,d)` 纤维计数两两 ≡ mod 2 且和为 `F`
⇒ 每纤维恰一点（`X` 为图）。 -/
theorem fibreCount_eq_one_of_signed_total (hFodd : Odd F)
    {X : Finset (Sq F 2 D)} {t : ℕ}
    (hsigned : ∀ f < F, ∀ f' < F, ∀ d : ZMod (D ^ 2),
      signedCount X t f d = signedCount X t f' d)
    (htotal : ∀ d : ZMod (D ^ 2),
      ∑ f ∈ range F, fibreCount X f d = F) :
    ∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1 := by
  intro f hf d
  have hmod : ∀ f₀ : ℕ, signedCount X t f₀ d % 2 =
      (fibreCount X f₀ d : ℤ) % 2 := by
    intro f₀
    unfold signedCount fibreCount
    rw [Finset.sum_int_mod]
    have hterm : ∀ x ∈ X.filter (fun x => lowP x = f₀ ∧ x.2.2 = d),
        (-1 : ℤ) ^ (t * lowQ x) % 2 = 1 := by
      intro x _
      rcases Nat.even_or_odd (t * lowQ x) with he | ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hcong : ∀ i j : Fin F,
      fibreCount X i.val d ≡ fibreCount X j.val d [MOD 2] := by
    intro i j
    have h1 := hmod i.val
    have h2 := hmod j.val
    have h3 := hsigned i.val i.isLt j.val j.isLt d
    unfold Nat.ModEq
    omega
  have hsum : ∑ i : Fin F, fibreCount X i.val d = F := by
    rw [Fin.sum_univ_eq_sum_range (fun f => fibreCount X f d) F]
    exact htotal d
  exact SquareBatch62B3.eq_one_of_congr_two hFodd hcong hsum ⟨f, hf⟩

/-- 图纤维唯一点：每 `(f,d)` 恰一 `x ∈ X`。 -/
theorem existsUnique_mem_of_fibreCount_one {X : Finset (Sq F 2 D)}
    (hone : ∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1)
    (f : Fin F) (d : ZMod (D ^ 2)) :
    ∃! x, x ∈ X ∧ lowP x = f.val ∧ x.2.2 = d := by
  have hcard := hone f.val f.isLt d
  unfold fibreCount at hcard
  obtain ⟨x, hx⟩ := card_eq_one.mp hcard
  have hxmem : x ∈ X.filter (fun x => lowP x = f.val ∧ x.2.2 = d) := by
    rw [hx]; exact mem_singleton_self x
  obtain ⟨hxX, hlow, hR⟩ := mem_filter.mp hxmem
  refine ⟨x, ⟨hxX, hlow, hR⟩, ?_⟩
  rintro x' ⟨hx'X, hlow', hR'⟩
  have hmem' : x' ∈ X.filter (fun x => lowP x = f.val ∧ x.2.2 = d) :=
    mem_filter.mpr ⟨hx'X, hlow', hR'⟩
  rw [hx] at hmem'
  exact mem_singleton.mp hmem'

/-- **图 X 铺砌**（220 §5）：补集 = 全二元移位 × F 顶
移位；补集差 R 坐标零、P 坐标为 F 倍数 ⇒ 两端同
`(lowP, exact D)` 纤维 ⇒ 相等。 -/
theorem tilesG_X_of_fibreCount_one {X : Finset (Sq F 2 D)}
    (hone : ∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1)
    (hcard : X.card = D ^ 2 * F) :
    SquareMissing.TilesG X := by
  classical
  set φc : ZMod (2 ^ 2) × Fin F → Sq F 2 D := fun i =>
    (((F * i.2.val : ℕ) : ZMod (F ^ 2)), i.1, 0) with hφcdef
  have hφinj : Function.Injective φc := by
    intro i i' h
    have hQ : i.1 = i'.1 := congrArg (fun z : Sq F 2 D => z.2.1) h
    have hP : F * i.2.val = F * i'.2.val := by
      have hc := congrArg Prod.fst h
      simp only [hφcdef] at hc
      have hlt : F * i.2.val < F ^ 2 := by
        have := i.2.isLt
        nlinarith [NeZero.pos F]
      have hlt' : F * i'.2.val < F ^ 2 := by
        have := i'.2.isLt
        nlinarith [NeZero.pos F]
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at hv
    exact Prod.ext hQ (Fin.ext
      (Nat.eq_of_mul_eq_mul_left (NeZero.pos F) hP))
  refine ⟨Set.range φc,
    SquareBatch63B3.tilesWith_shear_of_diff_avoid hφinj ?_ ?_⟩
  · rw [hcard, SquareBatch75B4.card_Sq]
    simp [Fintype.card_prod, ZMod.card]
    ring
  · intro y hy y' hy' hne i i' hEq
    apply hne
    have hR : y.2.2 = y'.2.2 := by
      have hc := congrArg (fun z : Sq F 2 D => z.2.2) hEq
      simp only [hφcdef, Prod.snd_sub] at hc
      have : y.2.2 - y'.2.2 = 0 := by simpa using hc
      exact sub_eq_zero.mp this
    have hlow : lowP y = lowP y' := by
      have h1 : y.1 - y'.1 = (F : ZMod (F ^ 2)) *
          (((i'.2.val : ℕ) : ZMod (F ^ 2)) -
            ((i.2.val : ℕ) : ZMod (F ^ 2))) := by
        have hc := congrArg Prod.fst hEq
        simp only [hφcdef, Prod.fst_sub] at hc
        rw [hc]
        push_cast
        ring
      exact SquareBatch75B4.low_eq_of_sub_eq_mul h1
    have huniq := (existsUnique_mem_of_fibreCount_one hone
      ⟨lowP y, lowP_lt (NeZero.pos F) y⟩ y.2.2).unique
      ⟨hy, rfl, rfl⟩ ⟨hy', hlow.symm, hR.symm⟩
    exact huniq


/-! ## 4. Shear 避零：missing-digit 图引理（可复用） -/

/-- 缺失顶位存在：`F ≥ 3` 时两值之外有顶位。 -/
theorem exists_top_ne_ne {F : ℕ} (hF : 3 ≤ F) (x y : ℕ) :
    ∃ b < F, b ≠ x ∧ b ≠ y := by
  have hcard : ({x, y} : Finset ℕ).card < (Finset.range F).card := by
    rw [card_range]
    have h2 : ({x, y} : Finset ℕ).card ≤ 2 :=
      le_trans (Finset.card_insert_le x {y}) (by simp)
    omega
  obtain ⟨b, hb, hbnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [mem_range] at hb
  refine ⟨b, hb, ?_, ?_⟩ <;> intro hEq <;> apply hbnot <;> simp [hEq]

/-- **two-side missing-digit**（220 §5 shear 核心）：
`∑_f c₁(f) ω^{f+Fg₁(f)} = ∑_f c₂(f) ω^{f+Fg₂(f)}`
（ω 本原 F² 阶，`cᵢ ∈ ℚ(i)`，F 奇素数 ≥3）且
`g₁(f*) ≠ g₂(f*)` ⇒ `c₁(f*) = 0`。相对 F² 分离：
每低位缺一顶位（两图值之外）⇒ exact 位系数和零，
`f*` 处只剩 `c₁(f*)`。 -/
theorem eq_zero_of_two_side_missing (hF : F.Prime) (hFodd : Odd F)
    {u : ℕ} (hu : ¬ F ∣ u)
    {g₁ g₂ : Fin F → ℕ} (hg₁ : ∀ f, g₁ f < F) (hg₂ : ∀ f, g₂ f < F)
    {c₁ c₂ : Fin F → ℂ}
    (hc₁ : ∀ f, c₁ f ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod 4)} : Set ℂ))
    (hc₂ : ∀ f, c₂ f ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod 4)} : Set ℂ))
    (hz : (∑ f : Fin F, c₁ f *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^ (f.val + F * g₁ f)) =
      ∑ f : Fin F, c₂ f *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^ (f.val + F * g₂ f))
    {fstar : Fin F} (hvar : g₁ fstar ≠ g₂ fstar) :
    c₁ fstar = 0 := by
  classical
  have hF3 : 3 ≤ F := by
    rcases hFodd with ⟨k, hk⟩
    have := hF.two_le
    omega
  set ω : ℂ := (ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u with hωdef
  have hω : IsPrimitiveRoot ω (F ^ 2) :=
    (CoarseChar.prim (F ^ 2)).pow_of_coprime u
      ((hF.coprime_iff_not_dvd.mpr hu).symm.pow_right 2)
  have hcop : Nat.Coprime F 4 := by
    have h2 : Nat.Coprime F (2 ^ 2) :=
      ((Nat.coprime_primes hF (by norm_num)).mpr
        (fun h => absurd (h ▸ hFodd) (by decide))).pow_right 2
    norm_num at h2
    exact h2
  -- 索引 Fin F × Bool，true = side1，false = side2（负号）
  set h : Fin F × Bool → ℕ := fun i =>
    i.1.val + F * (if i.2 then g₁ i.1 else g₂ i.1) with hhdef
  set c : Fin F × Bool → ℂ := fun i =>
    if i.2 then c₁ i.1 else -c₂ i.1 with hcdef
  have hh : ∀ i, h i < F ^ 2 := by
    intro i
    rw [hhdef]
    simp only
    have h1 : i.1.val < F := i.1.isLt
    have h2 : (if i.2 then g₁ i.1 else g₂ i.1) < F := by
      by_cases hb : i.2 <;> simp [hb, hg₁, hg₂]
    nlinarith [hF.pos]
  have hcmem : ∀ i, c i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod 4)} : Set ℂ) := by
    intro i
    rw [hcdef]
    simp only
    by_cases hb : i.2
    · rw [if_pos hb]; exact hc₁ i.1
    · rw [if_neg hb]; exact neg_mem (hc₂ i.1)
  have hz' : ∑ i : Fin F × Bool, c i * ω ^ h i = 0 := by
    rw [Fintype.sum_prod_type]
    have hbool : ∀ f : Fin F,
        (∑ b : Bool, c (f, b) * ω ^ h (f, b)) =
          c₁ f * ω ^ (f.val + F * g₁ f) -
            c₂ f * ω ^ (f.val + F * g₂ f) := by
      intro f
      rw [Fintype.sum_bool]
      simp [hcdef, hhdef]
      ring
    rw [Finset.sum_congr rfl (fun f _ => hbool f),
      Finset.sum_sub_distrib, hz, sub_self]
  have hmiss : ∀ a < F, ∃ b < F, ∀ i : Fin F × Bool,
      h i ≠ a + F * b := by
    intro a ha
    obtain ⟨b, hb, hbx, hby⟩ :=
      exists_top_ne_ne hF3 (g₁ ⟨a, ha⟩) (g₂ ⟨a, ha⟩)
    refine ⟨b, hb, ?_⟩
    intro i hi
    rw [hhdef] at hi
    simp only at hi
    have hmod : i.1.val % F = a % F := by
      have h2 := congrArg (· % F) hi
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h2
    rw [Nat.mod_eq_of_lt i.1.isLt, Nat.mod_eq_of_lt ha] at hmod
    have hfi : i.1 = ⟨a, ha⟩ := Fin.ext hmod
    have hg_eq : (if i.2 then g₁ i.1 else g₂ i.1) = b := by
      have h3 : F * (if i.2 then g₁ i.1 else g₂ i.1) = F * b := by
        omega
      exact Nat.eq_of_mul_eq_mul_left hF.pos h3
    by_cases hb2 : i.2
    · rw [if_pos hb2, hfi] at hg_eq
      exact hbx hg_eq.symm
    · rw [if_neg hb2, hfi] at hg_eq
      exact hby hg_eq.symm
  have hzero := eq_zero_sum_of_fourier_zero_missing hF hcop hω hh
    hcmem hmiss hz' (fstar.val + F * g₁ fstar)
  rw [Finset.sum_eq_single (fstar, true)] at hzero
  · have hterm : (if h (fstar, true) = fstar.val + F * g₁ fstar then
        c (fstar, true) else 0) = c₁ fstar := by
      simp [hhdef, hcdef]
    rw [hterm] at hzero
    exact hzero
  · intro i _ hi
    by_cases hhi : h i = fstar.val + F * g₁ fstar
    · exfalso
      apply hi
      rw [hhdef] at hhi
      simp only at hhi
      have hmod : i.1.val % F = fstar.val % F := by
        have h2 := congrArg (· % F) hhi
        rwa [Nat.add_mul_mod_self_left,
          Nat.add_mul_mod_self_left] at h2
      rw [Nat.mod_eq_of_lt i.1.isLt,
        Nat.mod_eq_of_lt fstar.isLt] at hmod
      have hfi : i.1 = fstar := Fin.ext hmod
      have hg_eq : (if i.2 then g₁ i.1 else g₂ i.1) = g₁ fstar := by
        have h3 : F * (if i.2 then g₁ i.1 else g₂ i.1) =
            F * g₁ fstar := by omega
        exact Nat.eq_of_mul_eq_mul_left hF.pos h3
      by_cases hb2 : i.2
      · exact Prod.ext hfi hb2
      · rw [if_neg hb2, hfi] at hg_eq
        exact absurd hg_eq.symm hvar
    · rw [if_neg hhi]
  · simp

/-- **one-side missing-digit**：`∑_f c(f) ω^{f+Fg(f)} = 0`
⇒ 每 `c(f) = 0`（同上，单图）。 -/
theorem eq_zero_of_one_side_missing (hF : F.Prime) (hFodd : Odd F)
    {u : ℕ} (hu : ¬ F ∣ u)
    {g : Fin F → ℕ} (hg : ∀ f, g f < F)
    {c : Fin F → ℂ}
    (hc : ∀ f, c f ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod 4)} : Set ℂ))
    (hz : ∑ f : Fin F, c f *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^ (f.val + F * g f) = 0)
    (fstar : Fin F) :
    c fstar = 0 := by
  classical
  have hF3 : 3 ≤ F := by
    rcases hFodd with ⟨k, hk⟩
    have := hF.two_le
    omega
  set ω : ℂ := (ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u with hωdef
  have hω : IsPrimitiveRoot ω (F ^ 2) :=
    (CoarseChar.prim (F ^ 2)).pow_of_coprime u
      ((hF.coprime_iff_not_dvd.mpr hu).symm.pow_right 2)
  have hcop : Nat.Coprime F 4 := by
    have h2 : Nat.Coprime F (2 ^ 2) :=
      ((Nat.coprime_primes hF (by norm_num)).mpr
        (fun h => absurd (h ▸ hFodd) (by decide))).pow_right 2
    norm_num at h2
    exact h2
  set h : Fin F → ℕ := fun f => f.val + F * g f with hhdef
  have hh : ∀ f, h f < F ^ 2 := by
    intro f
    rw [hhdef]
    simp only
    nlinarith [hF.pos, f.isLt, hg f]
  have hmiss : ∀ a < F, ∃ b < F, ∀ f : Fin F, h f ≠ a + F * b := by
    intro a ha
    obtain ⟨b, hb, hbx, -⟩ := exists_top_ne_ne hF3 (g ⟨a, ha⟩) (g ⟨a, ha⟩)
    refine ⟨b, hb, ?_⟩
    intro f hf
    rw [hhdef] at hf
    simp only at hf
    have hmod : f.val % F = a % F := by
      have h2 := congrArg (· % F) hf
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h2
    rw [Nat.mod_eq_of_lt f.isLt, Nat.mod_eq_of_lt ha] at hmod
    have hfi : f = ⟨a, ha⟩ := Fin.ext hmod
    have hg_eq : g f = b := by
      have h3 : F * g f = F * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hF.pos h3
    rw [hfi] at hg_eq
    exact hbx hg_eq.symm
  have hz' : ∑ f : Fin F, c f * ω ^ h f = 0 := hz
  have hzero := eq_zero_sum_of_fourier_zero_missing hF hcop hω hh
    hc hmiss hz' (fstar.val + F * g fstar)
  rw [Finset.sum_eq_single fstar] at hzero
  · have hterm : (if h fstar = fstar.val + F * g fstar then
        c fstar else 0) = c fstar := by
      simp [hhdef]
    rw [hterm] at hzero
    exact hzero
  · intro f _ hf
    by_cases hhf : h f = fstar.val + F * g fstar
    · exfalso
      apply hf
      rw [hhdef] at hhf
      simp only at hhf
      have hmod : f.val % F = fstar.val % F := by
        have h2 := congrArg (· % F) hhf
        rwa [Nat.add_mul_mod_self_left,
          Nat.add_mul_mod_self_left] at h2
      rw [Nat.mod_eq_of_lt f.isLt,
        Nat.mod_eq_of_lt fstar.isLt] at hmod
      exact Fin.ext hmod
    · rw [if_neg hhf]
  · simp


/-- `ω_F^k ∈ adjoin ℚ {ζ_{4F²}}`。 -/
theorem omegaF_pow_mem_adjoin (u k : ℕ) :
    ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^ k ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (4 * F ^ 2))} : Set ℂ) := by
  rw [← pow_mul]
  exact zeta_pow_mem_adjoin (dvd_mul_left (F ^ 2) 4) _

/-- 二元相位在 `adjoin ℚ {ζ_{4F²}}` 中。 -/
theorem binPhase_mem_adjoin (w : ZMod (2 ^ 2)) :
    ZMod.stdAddChar w ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (4 * F ^ 2))} : Set ℂ) :=
  stdAddChar_mem_adjoin (by norm_num) w

/-- **shear 案 A 避零**（ψ(f)=f，g 在某 D-top 纤维变异）：
补集差 Fourier 和 ≠0。D² equal-top 隔离 `(f,δ)` 系数，
two-side missing-digit 与变异矛盾（二元相位非零）。 -/
theorem shearA_sum_ne_zero (hF : F.Prime) (hD : D.Prime)
    (hFodd : Odd F) (hDodd : Odd D) (hFD : F ≠ D)
    {g : Fin F → ZMod (D ^ 2) → ℕ} (hg : ∀ f d, g f d < F)
    {β : Fin F → ZMod (D ^ 2) → ZMod (2 ^ 2)} {e : ZMod (2 ^ 2)}
    {u uD : ℕ} (hu : ¬ F ∣ u) (huD : ¬ D ∣ uD)
    (hvar : ∃ fstar : Fin F, ∃ δ b b' : ℕ, δ < D ∧ b < D ∧ b' < D ∧
      g fstar (((δ + D * b : ℕ)) : ZMod (D ^ 2)) ≠
        g fstar (((δ + D * b' : ℕ)) : ZMod (D ^ 2))) :
    (∑ f : Fin F, ∑ d : ZMod (D ^ 2),
      ZMod.stdAddChar (β f d * e) *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^ (f.val + F * g f d) *
        ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ uD) ^ d.val) ≠ 0 := by
  classical
  intro hz
  obtain ⟨fstar, δ, b, b', hδ, hb, hb', hvar⟩ := hvar
  have hcop : Nat.Coprime D (4 * F ^ 2) := by
    apply Nat.Coprime.mul_right
    · have h2 : Nat.Coprime D (2 ^ 2) :=
        ((Nat.coprime_primes hD (by norm_num)).mpr
          (fun h => absurd (h ▸ hDodd) (by decide))).pow_right 2
      norm_num at h2
      exact h2
    · exact ((Nat.coprime_primes hD hF).mpr (Ne.symm hFD)).pow_right 2
  have hωD : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ uD) (D ^ 2) :=
    (CoarseChar.prim (D ^ 2)).pow_of_coprime uD
      ((hD.coprime_iff_not_dvd.mpr huD).symm.pow_right 2)
  -- equal-top 隔离 δ 纤维
  have hz' : ∑ i : Fin F × ZMod (D ^ 2),
      (ZMod.stdAddChar (β i.1 i.2 * e) *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
          (i.1.val + F * g i.1 i.2)) *
        ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ uD) ^ i.2.val = 0 := by
    rw [Fintype.sum_prod_type, ← hz]
  have heq := eq_top_sum_of_fourier_zero (ι := Fin F × ZMod (D ^ 2))
    hD hcop hωD (fun i => ZMod.val_lt i.2)
    (c := fun i => ZMod.stdAddChar (β i.1 i.2 * e) *
      ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
        (i.1.val + F * g i.1 i.2))
    (fun i => mul_mem (binPhase_mem_adjoin _)
      (omegaF_pow_mem_adjoin u _))
    hz' hδ hb hb'
  -- 识别两边为 f 和
  have hident : ∀ b₀ : ℕ, b₀ < D →
      (∑ i : Fin F × ZMod (D ^ 2),
        if i.2.val = δ + D * b₀ then
          ZMod.stdAddChar (β i.1 i.2 * e) *
            ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
              (i.1.val + F * g i.1 i.2)
        else 0) =
      ∑ f : Fin F, ZMod.stdAddChar
          (β f (((δ + D * b₀ : ℕ)) : ZMod (D ^ 2)) * e) *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
          (f.val + F * g f (((δ + D * b₀ : ℕ)) : ZMod (D ^ 2))) := by
    intro b₀ hb₀
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro f _
    have hn : δ + D * b₀ < D ^ 2 := by
      nlinarith [hD.pos, hδ, hb₀]
    rw [Finset.sum_eq_single (((δ + D * b₀ : ℕ)) : ZMod (D ^ 2))]
    · rw [if_pos (ZMod.val_natCast_of_lt hn)]
    · intro d _ hd
      by_cases hval : d.val = δ + D * b₀
      · exfalso
        apply hd
        rw [← ZMod.natCast_zmod_val d, hval]
      · rw [if_neg hval]
    · simp
  rw [hident b hb, hident b' hb'] at heq
  have hzero := eq_zero_of_two_side_missing hF hFodd hu
    (g₁ := fun f => g f (((δ + D * b : ℕ)) : ZMod (D ^ 2)))
    (g₂ := fun f => g f (((δ + D * b' : ℕ)) : ZMod (D ^ 2)))
    (fun f => hg f _) (fun f => hg f _)
    (c₁ := fun f => ZMod.stdAddChar
      (β f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) * e))
    (c₂ := fun f => ZMod.stdAddChar
      (β f (((δ + D * b' : ℕ)) : ZMod (D ^ 2)) * e))
    (fun f => stdAddChar_mem_adjoin (dvd_refl 4) _)
    (fun f => stdAddChar_mem_adjoin (dvd_refl 4) _)
    heq hvar
  exact stdAddChar_ne_zero _ hzero


/-- `ZMod (D²)` 和按低位/顶位分拆。 -/
theorem sum_zmod_sq_eq_sum_low_top (hDpos : 0 < D)
    (G : ZMod (D ^ 2) → ℂ) :
    (∑ d : ZMod (D ^ 2), G d) =
      ∑ δ ∈ range D, ∑ b ∈ range D,
        G (((δ + D * b : ℕ)) : ZMod (D ^ 2)) := by
  classical
  let e : Fin D × Fin D ≃ ZMod (D ^ 2) :=
    { toFun := fun p => (((p.1.val + D * p.2.val : ℕ)) : ZMod (D ^ 2))
      invFun := fun d => (⟨d.val % D, Nat.mod_lt _ hDpos⟩,
        ⟨d.val / D, by
          rw [Nat.div_lt_iff_lt_mul hDpos]
          calc d.val < D ^ 2 := ZMod.val_lt d
            _ = D * D := by ring⟩)
      left_inv := by
        intro p
        have hn : p.1.val + D * p.2.val < D ^ 2 := by
          nlinarith [hDpos, p.1.isLt, p.2.isLt]
        apply Prod.ext <;> apply Fin.ext <;>
          simp only [ZMod.val_natCast_of_lt hn]
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
        · rw [Nat.add_mul_div_left _ _ hDpos,
            Nat.div_eq_of_lt p.1.isLt, zero_add]
      right_inv := by
        intro d
        simp only
        rw [Nat.mod_add_div, ZMod.natCast_zmod_val] }
  have h := Fintype.sum_equiv e (fun p => G (e p)) G (fun p => rfl)
  rw [← h, Fintype.sum_prod_type]
  change (∑ x : Fin D, ∑ y : Fin D,
      G (((x.val + D * y.val : ℕ)) : ZMod (D ^ 2))) = _
  rw [Fin.sum_univ_eq_sum_range
      (fun δ => ∑ b : Fin D,
        G (((δ + D * b.val : ℕ)) : ZMod (D ^ 2))) D]
  apply Finset.sum_congr rfl
  intro δ _
  rw [Fin.sum_univ_eq_sum_range
    (fun b => G (((δ + D * b : ℕ)) : ZMod (D ^ 2))) D]

/-- **shear 案 B 避零**（ψ(f)=Df，g 沿 D-top 恒定、
沿 D-low 变异）：D¹ prime 系数隔离 low 纤维，
two-side missing-digit + 奇数个二元相位和非零。 -/
theorem shearB_sum_ne_zero (hF : F.Prime) (hD : D.Prime)
    (hFodd : Odd F) (hDodd : Odd D) (hFD : F ≠ D)
    {g : Fin F → ZMod (D ^ 2) → ℕ} (hg : ∀ f d, g f d < F)
    (hgconst : ∀ f : Fin F, ∀ δ b b' : ℕ, δ < D → b < D → b' < D →
      g f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) =
        g f (((δ + D * b' : ℕ)) : ZMod (D ^ 2)))
    {β : Fin F → ZMod (D ^ 2) → ZMod (2 ^ 2)} {e : ZMod (2 ^ 2)}
    {u bD : ℕ} (hu : ¬ F ∣ u) (hbD : ¬ D ∣ bD)
    (hvar : ∃ fstar : Fin F, ∃ δ₁ δ₂ : ℕ, δ₁ < D ∧ δ₂ < D ∧
      g fstar ((δ₁ : ℕ) : ZMod (D ^ 2)) ≠
        g fstar ((δ₂ : ℕ) : ZMod (D ^ 2))) :
    (∑ f : Fin F, ∑ d : ZMod (D ^ 2),
      ZMod.stdAddChar (β f d * e) *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^ (f.val + F * g f d) *
        (ZMod.stdAddChar (1 : ZMod D)) ^ (bD * (d.val % D))) ≠ 0 := by
  classical
  intro hz
  obtain ⟨fstar, δ₁, δ₂, hδ₁, hδ₂, hvar⟩ := hvar
  have hcop : Nat.Coprime D (4 * F ^ 2) := by
    apply Nat.Coprime.mul_right
    · have h2 : Nat.Coprime D (2 ^ 2) :=
        ((Nat.coprime_primes hD (by norm_num)).mpr
          (fun h => absurd (h ▸ hDodd) (by decide))).pow_right 2
      norm_num at h2
      exact h2
    · exact ((Nat.coprime_primes hD hF).mpr (Ne.symm hFD)).pow_right 2
  -- C δ：low 纤维系数
  set C : ℕ → ℂ := fun δ => ∑ f : Fin F,
    (∑ b ∈ range D, ZMod.stdAddChar
      (β f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) * e)) *
    ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
      (f.val + F * g f ((δ : ℕ) : ZMod (D ^ 2))) with hCdef
  have hgroup : ∑ δ ∈ range D,
      (ZMod.stdAddChar (1 : ZMod D) ^ bD) ^ δ * C δ = 0 := by
    -- 先对 d 分拆低/顶，再交换求和序
    have hsplit : ∀ f : Fin F,
        (∑ d : ZMod (D ^ 2), ZMod.stdAddChar (β f d * e) *
          ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
            (f.val + F * g f d) *
          (ZMod.stdAddChar (1 : ZMod D)) ^ (bD * (d.val % D))) =
        ∑ δ ∈ range D, (ZMod.stdAddChar (1 : ZMod D) ^ bD) ^ δ *
          ((∑ b ∈ range D, ZMod.stdAddChar
            (β f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) * e)) *
          ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
            (f.val + F * g f ((δ : ℕ) : ZMod (D ^ 2)))) := by
      intro f
      rw [sum_zmod_sq_eq_sum_low_top hD.pos]
      apply Finset.sum_congr rfl
      intro δ hδ
      have hδ' : δ < D := mem_range.mp hδ
      have hRHS : (ZMod.stdAddChar (1 : ZMod D) ^ bD) ^ δ *
            ((∑ b ∈ range D, ZMod.stdAddChar
              (β f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) * e)) *
            ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
              (f.val + F * g f ((δ : ℕ) : ZMod (D ^ 2)))) =
          ∑ b ∈ range D, ZMod.stdAddChar
              (β f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) * e) *
            ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
              (f.val + F * g f ((δ : ℕ) : ZMod (D ^ 2))) *
            (ZMod.stdAddChar (1 : ZMod D)) ^ (bD * δ) := by
        rw [← pow_mul, mul_comm bD δ, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hRHS]
      apply Finset.sum_congr rfl
      intro b hb
      have hb' : b < D := mem_range.mp hb
      have hn : δ + D * b < D ^ 2 := by nlinarith [hD.pos, hδ', hb']
      have hvalmod : (((δ + D * b : ℕ)) : ZMod (D ^ 2)).val % D = δ := by
        rw [ZMod.val_natCast_of_lt hn, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hδ']
      have hg_eq : g f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) =
          g f ((δ : ℕ) : ZMod (D ^ 2)) := by
        have h := hgconst f δ b 0 hδ' hb' hD.pos
        simpa using h
      rw [hvalmod, hg_eq]
    calc ∑ δ ∈ range D, (ZMod.stdAddChar (1 : ZMod D) ^ bD) ^ δ * C δ
        = ∑ δ ∈ range D, ∑ f : Fin F,
            (ZMod.stdAddChar (1 : ZMod D) ^ bD) ^ δ *
              ((∑ b ∈ range D, ZMod.stdAddChar
                (β f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) * e)) *
              ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
                (f.val + F * g f ((δ : ℕ) : ZMod (D ^ 2)))) := by
          apply Finset.sum_congr rfl
          intro δ _
          rw [hCdef]
          simp only
          rw [Finset.mul_sum]
      _ = ∑ f : Fin F, ∑ δ ∈ range D,
            (ZMod.stdAddChar (1 : ZMod D) ^ bD) ^ δ *
              ((∑ b ∈ range D, ZMod.stdAddChar
                (β f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) * e)) *
              ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
                (f.val + F * g f ((δ : ℕ) : ZMod (D ^ 2)))) :=
          Finset.sum_comm
      _ = ∑ f : Fin F, ∑ d : ZMod (D ^ 2),
            ZMod.stdAddChar (β f d * e) *
              ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
                (f.val + F * g f d) *
              (ZMod.stdAddChar (1 : ZMod D)) ^ (bD * (d.val % D)) :=
          Finset.sum_congr rfl (fun f _ => (hsplit f).symm)
      _ = 0 := hz
  have hCeq : C δ₁ = C δ₂ :=
    coeff_eq_of_prime_sum hD hcop C
      (fun δ _ => sum_mem fun f _ => mul_mem
        (sum_mem fun b _ => binPhase_mem_adjoin _)
        (omegaF_pow_mem_adjoin u _))
      bD hbD hgroup hδ₁ hδ₂
  rw [hCdef] at hCeq
  simp only at hCeq
  have hzero := eq_zero_of_two_side_missing hF hFodd hu
    (g₁ := fun f => g f ((δ₁ : ℕ) : ZMod (D ^ 2)))
    (g₂ := fun f => g f ((δ₂ : ℕ) : ZMod (D ^ 2)))
    (fun f => hg f _) (fun f => hg f _)
    (c₁ := fun f => ∑ b ∈ range D, ZMod.stdAddChar
      (β f (((δ₁ + D * b : ℕ)) : ZMod (D ^ 2)) * e))
    (c₂ := fun f => ∑ b ∈ range D, ZMod.stdAddChar
      (β f (((δ₂ + D * b : ℕ)) : ZMod (D ^ 2)) * e))
    (fun f => sum_mem fun b _ =>
      stdAddChar_mem_adjoin (dvd_refl 4) _)
    (fun f => sum_mem fun b _ =>
      stdAddChar_mem_adjoin (dvd_refl 4) _)
    hCeq hvar
  exact sum_stdAddChar_zmod_four_ne_zero (range D)
    (fun b => β fstar (((δ₁ + D * b : ℕ)) : ZMod (D ^ 2)) * e)
    (by rw [card_range]; exact hDodd) hzero

/-- **shear 案 C 避零**（ψ=0，g 只依赖 f）：
one-side missing-digit + D² 奇数个二元相位和非零。 -/
theorem shearC_sum_ne_zero (hF : F.Prime) (hD : D.Prime)
    (hFodd : Odd F) (hDodd : Odd D)
    {g : Fin F → ZMod (D ^ 2) → ℕ} (hg : ∀ f d, g f d < F)
    (hgonly : ∀ f : Fin F, ∀ d d' : ZMod (D ^ 2), g f d = g f d')
    {β : Fin F → ZMod (D ^ 2) → ZMod (2 ^ 2)} {e : ZMod (2 ^ 2)}
    {u : ℕ} (hu : ¬ F ∣ u) :
    (∑ f : Fin F, ∑ d : ZMod (D ^ 2),
      ZMod.stdAddChar (β f d * e) *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
          (f.val + F * g f d)) ≠ 0 := by
  classical
  intro hz
  have hgroup : (∑ f : Fin F,
      (∑ d : ZMod (D ^ 2), ZMod.stdAddChar (β f d * e)) *
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^ u) ^
          (f.val + F * g f 0)) = 0 := by
    rw [← hz]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [hgonly f d 0]
  have hzero := eq_zero_of_one_side_missing hF hFodd hu
    (g := fun f => g f 0) (fun f => hg f 0)
    (c := fun f => ∑ d : ZMod (D ^ 2), ZMod.stdAddChar (β f d * e))
    (fun f => sum_mem fun d _ =>
      stdAddChar_mem_adjoin (dvd_refl 4) _)
    hgroup ⟨0, hF.pos⟩
  exact sum_stdAddChar_zmod_four_ne_zero Finset.univ
    (fun d => β ⟨0, hF.pos⟩ d * e)
    (by simp [ZMod.card, hDodd.pow]) hzero


/-! ## 5. Y shear 补集三案组装 -/

/-- `¬ P ∣ f' + P² - f`（`f ≠ f' < P`）：补集差指数
与素数互素。 -/
theorem not_dvd_add_sq_sub {P f f' : ℕ} (hP : 0 < P)
    (hf : f < P) (hf' : f' < P) (hne : f ≠ f') :
    ¬ P ∣ f' + P ^ 2 - f := by
  intro hdvd
  have hu0 : (f' + P ^ 2 - f) % P = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hdvd
  have h1 : f' + P ^ 2 - f + f = f' + P ^ 2 := by
    have : f ≤ f' + P ^ 2 := by nlinarith [hP, hf]
    omega
  have h2 : (f' + P ^ 2) % P = f % P := by
    rw [← h1, Nat.add_mod, hu0, zero_add, Nat.mod_mod]
  have h3 : (f' + P ^ 2) % P = f' % P := by
    rw [Nat.add_mod, Nat.pow_mod, Nat.mod_self]
    simp
  rw [h3, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at h2
  exact hne h2.symm

/-- `¬ P ∣ f' + P - f`（`f ≠ f' < P`）。 -/
theorem not_dvd_add_sub {P f f' : ℕ} (hP : 0 < P)
    (hf : f < P) (hf' : f' < P) (hne : f ≠ f') :
    ¬ P ∣ f' + P - f := by
  intro hdvd
  have hu0 : (f' + P - f) % P = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hdvd
  have h1 : f' + P - f + f = f' + P := by omega
  have h2 : (f' + P) % P = f % P := by
    rw [← h1, Nat.add_mod, hu0, zero_add, Nat.mod_mod]
  have h3 : (f' + P) % P = f' % P := by
    rw [Nat.add_mod, Nat.mod_self]
    simp
  rw [h3, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at h2
  exact hne h2.symm

/-- **Y shear 铺砌**（220 §5）：图 X（每 `(f,d)` 一点）、
`|X|=D²F`、谱对 ⇒ Y 以 shear 补集
`(f, e, ψ(f))`（e 全二元、f 全 F-low）铺砌，
ψ 按 g 变异三案取 `f / Df / 0`；补集差避零由
shearA/B/C + 纯二元奇和。 -/
theorem tilesG_Y_of_fibreCount_one (hF : F.Prime) (hD : D.Prime)
    (hFodd : Odd F) (hDodd : Odd D) (hFDlt : F < D)
    {X Y : Finset (Sq F 2 D)} (hs : IsSpectralPair X Y)
    (hone : ∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1)
    (hcard : X.card = D ^ 2 * F) :
    SquareMissing.TilesG Y := by
  classical
  have hFD : F ≠ D := ne_of_lt hFDlt
  -- 图参数化 φ / g / β
  choose φ hφ huniq using
    (fun f d => existsUnique_mem_of_fibreCount_one hone f d)
  set g : Fin F → ZMod (D ^ 2) → ℕ := fun f d => topP (φ f d) with hgdef
  set β : Fin F → ZMod (D ^ 2) → ZMod (2 ^ 2) :=
    fun f d => (φ f d).2.1 with hβdef
  have hg : ∀ f d, g f d < F := fun f d => topP_lt hF.pos _
  have hsum_graph : ∀ G : Sq F 2 D → ℂ,
      (∑ x ∈ X, G x) = ∑ f : Fin F, ∑ d : ZMod (D ^ 2), G (φ f d) := by
    intro G
    have hinj : Function.Injective
        (fun p : Fin F × ZMod (D ^ 2) => φ p.1 p.2) := by
      intro p p' h
      have hlow : p.1.val = p'.1.val := by
        have h1 := congrArg lowP h
        rwa [(hφ p.1 p.2).2.1, (hφ p'.1 p'.2).2.1] at h1
      have hR : p.2 = p'.2 := by
        have h1 := congrArg (fun z : Sq F 2 D => z.2.2) h
        rwa [(hφ p.1 p.2).2.2, (hφ p'.1 p'.2).2.2] at h1
      exact Prod.ext (Fin.ext hlow) hR
    have himage : Finset.univ.image
        (fun p : Fin F × ZMod (D ^ 2) => φ p.1 p.2) = X := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨p, -, rfl⟩ := mem_image.mp hx
        exact (hφ p.1 p.2).1
      · rw [card_image_of_injective _ hinj, hcard]
        simp [Fintype.card_prod, ZMod.card]
        ring_nf
        exact le_refl _
    rw [← himage, Finset.sum_image
      (fun p _ p' _ h => hinj h), Fintype.sum_prod_type]
  -- 通用 shear 补集：给定 ψ 与异 f 差避零
  have key : ∀ ψ : Fin F → ZMod (D ^ 2),
      (∀ f f' : Fin F, ∀ e e' : ZMod (2 ^ 2), f ≠ f' →
        (∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
          productChar (φ f₀ d)
            (((f'.val : ℕ) : ZMod (F ^ 2)) - ((f.val : ℕ) : ZMod (F ^ 2)),
             e' - e, ψ f' - ψ f)) ≠ 0) →
      SquareMissing.TilesG Y := by
    intro ψ hnonzero
    set φs : ZMod (2 ^ 2) × Fin F → Sq F 2 D := fun i =>
      (((i.2.val : ℕ) : ZMod (F ^ 2)), i.1, ψ i.2) with hφsdef
    have hφsinj : Function.Injective φs := by
      intro i i' h
      have hQ : i.1 = i'.1 := congrArg (fun z : Sq F 2 D => z.2.1) h
      have hP : i.2.val = i'.2.val := by
        have hc := congrArg Prod.fst h
        simp only [hφsdef] at hc
        have hlt : i.2.val < F ^ 2 := by
          nlinarith [hF.pos, i.2.isLt]
        have hlt' : i'.2.val < F ^ 2 := by
          nlinarith [hF.pos, i'.2.isLt]
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast_of_lt hlt,
          ZMod.val_natCast_of_lt hlt'] at hv
      exact Prod.ext hQ (Fin.ext hP)
    refine ⟨Set.range φs,
      SquareBatch63B3.tilesWith_shear_of_diff_avoid hφsinj ?_ ?_⟩
    · have hYcard : Y.card = D ^ 2 * F := by
        rw [← hs.card_eq, hcard]
      rw [hYcard, SquareBatch75B4.card_Sq]
      simp [Fintype.card_prod, ZMod.card]
      ring
    · intro y hy y' hy' hne i i' hEq
      -- Δ := y' - y = φs i - φs i'，f := i'.2，f' := i.2
      have hΔ : y' - y =
          (((i.2.val : ℕ) : ZMod (F ^ 2)) -
            ((i'.2.val : ℕ) : ZMod (F ^ 2)),
           i.1 - i'.1, ψ i.2 - ψ i'.2) := by
        have h2 : y' - y = φs i - φs i' := by
          calc y' - y = -(y - y') := by abel
            _ = -(φs i' - φs i) := by rw [hEq]
            _ = φs i - φs i' := by abel
        rw [h2]
        rfl
      have hzero : (∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
          productChar (φ f₀ d) (y' - y)) = 0 := by
        rw [← hsum_graph (fun x => productChar x (y' - y))]
        exact fourier_sum_eq_zero_of_pair hs hy hy' hne
      rw [hΔ] at hzero
      by_cases hff : i'.2 = i.2
      · -- 纯二元差：奇数个二元相位和非零（N = D²F 奇）
        have hee : i'.1 ≠ i.1 := by
          intro he
          apply hne
          have hii : i = i' := Prod.ext he.symm hff.symm
          rw [hii] at hEq
          simp at hEq
          exact sub_eq_zero.mp hEq
        have hsum_eq : (∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
            productChar (φ f₀ d)
              (((i.2.val : ℕ) : ZMod (F ^ 2)) -
                ((i'.2.val : ℕ) : ZMod (F ^ 2)),
               i.1 - i'.1, ψ i.2 - ψ i'.2)) =
            ∑ p : Fin F × ZMod (D ^ 2),
              ZMod.stdAddChar (β p.1 p.2 * (i.1 - i'.1)) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro f₀ _
          apply Finset.sum_congr rfl
          intro d _
          rw [hff]
          simp [productChar, hβdef]
        rw [hsum_eq] at hzero
        exact sum_stdAddChar_zmod_four_ne_zero Finset.univ
          (fun p : Fin F × ZMod (D ^ 2) => β p.1 p.2 * (i.1 - i'.1))
          (by simp [Fintype.card_prod, ZMod.card, hFodd.mul hDodd.pow])
          hzero
      · exact hnonzero i'.2 i.2 i'.1 i.1 hff hzero
  -- 相位识别：productChar (φ f₀ d) Δ 的 F/Q 分量
  have hphase : ∀ (f f' f₀ : Fin F) (d : ZMod (D ^ 2))
      (e e' : ZMod (2 ^ 2)) (z : ZMod (D ^ 2)),
      productChar (φ f₀ d)
          (((f'.val : ℕ) : ZMod (F ^ 2)) - ((f.val : ℕ) : ZMod (F ^ 2)),
           e' - e, z) =
        ZMod.stdAddChar (β f₀ d * (e' - e)) *
          ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^
            (f'.val + F ^ 2 - f.val)) ^ (f₀.val + F * g f₀ d) *
          ZMod.stdAddChar (d * z) := by
    intro f f' f₀ d e e' z
    have hcoordP : (φ f₀ d).1 =
        (((f₀.val + F * g f₀ d : ℕ)) : ZMod (F ^ 2)) := by
      rw [coordP_eq_cast, (hφ f₀ d).2.1]
    have hΔP : (((f'.val : ℕ) : ZMod (F ^ 2)) -
        ((f.val : ℕ) : ZMod (F ^ 2))) =
        (((f'.val + F ^ 2 - f.val : ℕ)) : ZMod (F ^ 2)) := by
      have hle : f.val ≤ f'.val + F ^ 2 := by
        nlinarith [hF.pos, f.isLt]
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
        add_zero]
    unfold productChar
    rw [hcoordP, hΔP, (hφ f₀ d).2.2]
    have e1 : ZMod.stdAddChar
        ((((f₀.val + F * g f₀ d : ℕ)) : ZMod (F ^ 2)) *
          (((f'.val + F ^ 2 - f.val : ℕ)) : ZMod (F ^ 2))) =
        ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^
          (f'.val + F ^ 2 - f.val)) ^ (f₀.val + F * g f₀ d) := by
      rw [← Nat.cast_mul, stdAddChar_natCast_pow, ← pow_mul,
        mul_comm]
    rw [e1]
    ring
  -- 三案分派
  by_cases hA : ∃ fstar : Fin F, ∃ δ b b' : ℕ,
      δ < D ∧ b < D ∧ b' < D ∧
      g fstar (((δ + D * b : ℕ)) : ZMod (D ^ 2)) ≠
        g fstar (((δ + D * b' : ℕ)) : ZMod (D ^ 2))
  · -- 案 A：ψ(f) = f
    apply key (fun f => ((f.val : ℕ) : ZMod (D ^ 2)))
    intro f f' e e' hff
    have hsum_eq : (∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
        productChar (φ f₀ d)
          (((f'.val : ℕ) : ZMod (F ^ 2)) - ((f.val : ℕ) : ZMod (F ^ 2)),
           e' - e,
           ((f'.val : ℕ) : ZMod (D ^ 2)) - ((f.val : ℕ) : ZMod (D ^ 2)))) =
        ∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
          ZMod.stdAddChar (β f₀ d * (e' - e)) *
            ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^
              (f'.val + F ^ 2 - f.val)) ^ (f₀.val + F * g f₀ d) *
            ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^
              (f'.val + D ^ 2 - f.val)) ^ d.val := by
      apply Finset.sum_congr rfl
      intro f₀ _
      apply Finset.sum_congr rfl
      intro d _
      rw [hphase f f' f₀ d e e']
      have hΔR : (((f'.val : ℕ) : ZMod (D ^ 2)) -
          ((f.val : ℕ) : ZMod (D ^ 2))) =
          (((f'.val + D ^ 2 - f.val : ℕ)) : ZMod (D ^ 2)) := by
        have hle : f.val ≤ f'.val + D ^ 2 := by
          nlinarith [hD.pos, f.isLt, hFDlt]
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
          add_zero]
      have hR : ZMod.stdAddChar
          (d * (((f'.val : ℕ) : ZMod (D ^ 2)) -
            ((f.val : ℕ) : ZMod (D ^ 2)))) =
          ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^
            (f'.val + D ^ 2 - f.val)) ^ d.val := by
        rw [hΔR]
        nth_rewrite 1 [← ZMod.natCast_zmod_val d]
        rw [← Nat.cast_mul,
          mul_comm d.val (f'.val + D ^ 2 - f.val),
          stdAddChar_natCast_pow, ← pow_mul]
      rw [hR]
    rw [hsum_eq]
    exact shearA_sum_ne_zero hF hD hFodd hDodd hFD hg
      (not_dvd_add_sq_sub hF.pos f.isLt f'.isLt (fun h => hff (Fin.ext h)))
      (not_dvd_add_sq_sub hD.pos
        (lt_trans f.isLt hFDlt) (lt_trans f'.isLt hFDlt)
        (fun h => hff (Fin.ext h)))
      hA
  · -- g 沿 D-top 恒定
    have hgconst : ∀ f : Fin F, ∀ δ b b' : ℕ,
        δ < D → b < D → b' < D →
        g f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) =
          g f (((δ + D * b' : ℕ)) : ZMod (D ^ 2)) := by
      intro f δ b b' hδ hb hb'
      by_contra hne
      exact hA ⟨f, δ, b, b', hδ, hb, hb', hne⟩
    by_cases hB : ∃ fstar : Fin F, ∃ δ₁ δ₂ : ℕ,
        δ₁ < D ∧ δ₂ < D ∧
        g fstar ((δ₁ : ℕ) : ZMod (D ^ 2)) ≠
          g fstar ((δ₂ : ℕ) : ZMod (D ^ 2))
    · -- 案 B：ψ(f) = Df
      apply key (fun f => ((D * f.val : ℕ) : ZMod (D ^ 2)))
      intro f f' e e' hff
      have hsum_eq : (∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
          productChar (φ f₀ d)
            (((f'.val : ℕ) : ZMod (F ^ 2)) - ((f.val : ℕ) : ZMod (F ^ 2)),
             e' - e,
             ((D * f'.val : ℕ) : ZMod (D ^ 2)) -
               ((D * f.val : ℕ) : ZMod (D ^ 2)))) =
          ∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
            ZMod.stdAddChar (β f₀ d * (e' - e)) *
              ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^
                (f'.val + F ^ 2 - f.val)) ^ (f₀.val + F * g f₀ d) *
              (ZMod.stdAddChar (1 : ZMod D)) ^
                ((f'.val + D - f.val) * (d.val % D)) := by
        apply Finset.sum_congr rfl
        intro f₀ _
        apply Finset.sum_congr rfl
        intro d _
        rw [hphase f f' f₀ d e e']
        have hΔR : (((D * f'.val : ℕ) : ZMod (D ^ 2)) -
            ((D * f.val : ℕ) : ZMod (D ^ 2))) =
            ((D * (f'.val + D - f.val) : ℕ) : ZMod (D ^ 2)) := by
          have hle : f.val ≤ f'.val + D := by
            have := f.isLt
            omega
          have h1 : D * (f'.val + D - f.val) =
              D * f'.val + D ^ 2 - D * f.val := by
            rw [Nat.mul_sub, Nat.mul_add]
            ring_nf
          rw [h1, Nat.cast_sub (by nlinarith [hD.pos, f.isLt, hFDlt]),
            Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hΔR, mul_comm d]
        have htop := phase_topR (f'.val + D - f.val) (φ f₀ d)
        rw [(hφ f₀ d).2.2] at htop
        rw [htop]
        congr 2
        unfold lowR
        rw [(hφ f₀ d).2.2]
      rw [hsum_eq]
      exact shearB_sum_ne_zero hF hD hFodd hDodd hFD hg hgconst
        (not_dvd_add_sq_sub hF.pos f.isLt f'.isLt (fun h => hff (Fin.ext h)))
        (not_dvd_add_sub hD.pos
          (lt_trans f.isLt hFDlt) (lt_trans f'.isLt hFDlt)
        (fun h => hff (Fin.ext h)))
        hB
    · -- 案 C：ψ = 0，g 只依赖 f
      have hgonly : ∀ f : Fin F, ∀ d d' : ZMod (D ^ 2),
          g f d = g f d' := by
        intro f d d'
        have hrep : ∀ z : ZMod (D ^ 2),
            g f z = g f ((z.val % D : ℕ) : ZMod (D ^ 2)) := by
          intro z
          have hz_eq : z =
              (((z.val % D + D * (z.val / D) : ℕ)) : ZMod (D ^ 2)) := by
            rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
          have h := hgconst f (z.val % D) (z.val / D) 0
            (Nat.mod_lt _ hD.pos)
            (by
              rw [Nat.div_lt_iff_lt_mul hD.pos]
              calc z.val < D ^ 2 := ZMod.val_lt z
                _ = D * D := by ring)
            hD.pos
          have h2 : (((z.val % D + D * 0 : ℕ)) : ZMod (D ^ 2)) =
              ((z.val % D : ℕ) : ZMod (D ^ 2)) := by simp
          rw [h2] at h
          conv_lhs => rw [hz_eq]
          exact h
        rw [hrep d, hrep d']
        by_contra hne
        exact hB ⟨f, d.val % D, d'.val % D,
          Nat.mod_lt _ hD.pos, Nat.mod_lt _ hD.pos, hne⟩
      apply key (fun _ => 0)
      intro f f' e e' hff
      have hsum_eq : (∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
          productChar (φ f₀ d)
            (((f'.val : ℕ) : ZMod (F ^ 2)) - ((f.val : ℕ) : ZMod (F ^ 2)),
             e' - e, (0 : ZMod (D ^ 2)) - 0)) =
          ∑ f₀ : Fin F, ∑ d : ZMod (D ^ 2),
            ZMod.stdAddChar (β f₀ d * (e' - e)) *
              ((ZMod.stdAddChar (1 : ZMod (F ^ 2))) ^
                (f'.val + F ^ 2 - f.val)) ^ (f₀.val + F * g f₀ d) := by
        apply Finset.sum_congr rfl
        intro f₀ _
        apply Finset.sum_congr rfl
        intro d _
        rw [hphase f f' f₀ d e e']
        simp
      rw [hsum_eq]
      exact shearC_sum_ne_zero hF hD hFodd hDodd hg hgonly
        (not_dvd_add_sq_sub hF.pos f.isLt f'.isLt (fun h => hff (Fin.ext h)))


/-! ## 6. 主定理：binary exceptional 分支（220 §5） -/

/-- 纯 D² 比较对 ⇒ 纯 exact-D Fourier 零。 -/
theorem sum_exactR_eq_zero_of_pure_pair {X Y : Finset (Sq F 2 D)}
    (hs : IsSpectralPair X Y) {v : ℕ}
    {y y' : Sq F 2 D} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hdiff : y' - y = ((0 : ZMod (F ^ 2)),
      (0 : ZMod (2 ^ 2)), ((v : ℕ) : ZMod (D ^ 2)))) :
    ∑ x ∈ X,
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0 := by
  have h := fourier_sum_eq_zero_of_pair hs hy hy' hne
  rw [hdiff] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [productChar_triple, stdAddChar_mul_comm x.2.2, phase_exactR]
  simp

/-- 纯 D 顶比较对 ⇒ 纯 low-D Fourier 零。 -/
theorem sum_topR_eq_zero_of_pure_pair {X Y : Finset (Sq F 2 D)}
    (hs : IsSpectralPair X Y) {b : ℕ}
    {y y' : Sq F 2 D} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y ≠ y')
    (hdiff : y' - y = ((0 : ZMod (F ^ 2)),
      (0 : ZMod (2 ^ 2)), ((D * b : ℕ) : ZMod (D ^ 2)))) :
    ∑ x ∈ X,
      (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x) = 0 := by
  have h := fourier_sum_eq_zero_of_pair hs hy hy' hne
  rw [hdiff] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [productChar_triple, stdAddChar_mul_comm x.2.2, phase_topR]
  simp

/-- **Binary exceptional 分支**（note-220 §5，`N = D²F`，
`Sq F 2 D`，`F < D` 奇素数）：谱对 + `|X| = D²F` +
五组真实 Y 比较对（F¹D² / F¹D¹ / 纯 F¹ 三组共用同一
二元因子 `2t` 与同一 F 步 `a`；纯 D²、纯 D 顶两组）
⇒ X 图纤维恰一、X 与 Y 双铺砌。

证明链：比较对 ⇒ 五 Fourier 零 ⇒ 入射三步分离
`T_a ≡ 0` ⇒ 带符号计数与 f 无关（mod-2 入射的带符号
形）+ 纯 D 零给 exact 纤维总数 F ⇒ 每 `(f,d)` 纤维
恰一 ⇒ X 补集（二元 × F 顶）与 Y shear 补集
（ψ = f / Df / 0 三案）铺砌，基数乘积填满群。 -/
theorem binary_exceptional_tiles (hF : F.Prime) (hD : D.Prime)
    (hFodd : Odd F) (hDodd : Odd D) (hFDlt : F < D)
    {X Y : Finset (Sq F 2 D)} (hs : IsSpectralPair X Y)
    (hcard : X.card = D ^ 2 * F)
    {a t v b : ℕ} (ha : ¬ F ∣ a) (hv : ¬ D ∣ v) (hb : ¬ D ∣ b)
    (hpair1 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((F * a : ℕ) : ZMod (F ^ 2)),
        ((2 * t : ℕ) : ZMod (2 ^ 2)), ((v : ℕ) : ZMod (D ^ 2))))
    (hpair2 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((F * a : ℕ) : ZMod (F ^ 2)),
        ((2 * t : ℕ) : ZMod (2 ^ 2)), ((D * b : ℕ) : ZMod (D ^ 2))))
    (hpair3 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((F * a : ℕ) : ZMod (F ^ 2)),
        ((2 * t : ℕ) : ZMod (2 ^ 2)), (0 : ZMod (D ^ 2))))
    (hpair4 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (F ^ 2)),
        (0 : ZMod (2 ^ 2)), ((v : ℕ) : ZMod (D ^ 2))))
    (hpair5 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (F ^ 2)),
        (0 : ZMod (2 ^ 2)), ((D * b : ℕ) : ZMod (D ^ 2)))) :
    (∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1) ∧
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨y₁, y₁', hy₁, hy₁', hne₁, hd₁⟩ := hpair1
  obtain ⟨y₂, y₂', hy₂, hy₂', hne₂, hd₂⟩ := hpair2
  obtain ⟨y₃, y₃', hy₃, hy₃', hne₃, hd₃⟩ := hpair3
  obtain ⟨y₄, y₄', hy₄, hy₄', hne₄, hd₄⟩ := hpair4
  obtain ⟨y₅, y₅', hy₅, hy₅', hne₅, hd₅⟩ := hpair5
  have hz1 := sum_phaseFS_exactR_eq_zero hs hy₁ hy₁' hne₁ hd₁
  have hz2 := sum_phaseFS_topR_eq_zero hs hy₂ hy₂' hne₂ hd₂
  have hz3 := sum_phaseFS_eq_zero hs hy₃ hy₃' hne₃ hd₃
  have hz4 := sum_exactR_eq_zero_of_pure_pair hs hy₄ hy₄' hne₄ hd₄
  have hz5 := sum_topR_eq_zero_of_pure_pair hs hy₅ hy₅' hne₅ hd₅
  have hT := Tsum_eq_zero_of_zeros hF hD hFodd hDodd
    (ne_of_lt hFDlt) hv hb hz1 hz2 hz3
  have hsigned := signedCount_eq_of_Tsum_zero hF ha hT
  have htotal := fibre_total_eq_F_of_pure_zeros hD hv hb hcard hz4 hz5
  have hone := fibreCount_eq_one_of_signed_total hFodd hsigned htotal
  exact ⟨hone, tilesG_X_of_fibreCount_one hone hcard,
    tilesG_Y_of_fibreCount_one hF hD hFodd hDodd hFDlt hs hone hcard⟩

/-! ## 7. 回归（真调用）与残余登记

回归：`F = 3, D = 5` 实例真调用主定理。 -/
example {X Y : Finset (Sq 3 2 5)} (hs : IsSpectralPair X Y)
    (hcard : X.card = 5 ^ 2 * 3)
    {a t v b : ℕ} (ha : ¬ 3 ∣ a) (hv : ¬ 5 ∣ v) (hb : ¬ 5 ∣ b)
    (hpair1 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((3 * a : ℕ) : ZMod (3 ^ 2)),
        ((2 * t : ℕ) : ZMod (2 ^ 2)), ((v : ℕ) : ZMod (5 ^ 2))))
    (hpair2 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((3 * a : ℕ) : ZMod (3 ^ 2)),
        ((2 * t : ℕ) : ZMod (2 ^ 2)), ((5 * b : ℕ) : ZMod (5 ^ 2))))
    (hpair3 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((3 * a : ℕ) : ZMod (3 ^ 2)),
        ((2 * t : ℕ) : ZMod (2 ^ 2)), (0 : ZMod (5 ^ 2))))
    (hpair4 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (3 ^ 2)),
        (0 : ZMod (2 ^ 2)), ((v : ℕ) : ZMod (5 ^ 2))))
    (hpair5 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (3 ^ 2)),
        (0 : ZMod (2 ^ 2)), ((5 * b : ℕ) : ZMod (5 ^ 2)))) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  (binary_exceptional_tiles (F := 3) (D := 5) (by norm_num)
    (by norm_num) (by decide) (by decide) (by norm_num)
    hs hcard ha hv hb hpair1 hpair2 hpair3 hpair4 hpair5).2

/-- 回归：shear 三案与入射链真调用（签名级）。 -/
example (hF : F.Prime) (hD : D.Prime) (hFodd : Odd F)
    (hDodd : Odd D) (hFDlt : F < D)
    {X Y : Finset (Sq F 2 D)} (hs : IsSpectralPair X Y)
    (hone : ∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1)
    (hcard : X.card = D ^ 2 * F) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  ⟨tilesG_X_of_fibreCount_one hone hcard,
    tilesG_Y_of_fibreCount_one hF hD hFodd hDodd hFDlt hs hone hcard⟩

#check @binary_exceptional_tiles
#check @tilesG_Y_of_fibreCount_one
#check @tilesG_X_of_fibreCount_one
#check @fibreCount_eq_one_of_signed_total
#check @Tsum_eq_zero_of_zeros
#check @shearA_sum_ne_zero
#check @shearB_sum_ne_zero
#check @shearC_sum_ne_zero
#check @sum_stdAddChar_zmod_four_ne_zero
#print axioms binary_exceptional_tiles
#print axioms tilesG_Y_of_fibreCount_one
#print axioms Tsum_eq_zero_of_zeros
#print axioms shearA_sum_ne_zero
#print axioms shearB_sum_ne_zero
#print axioms shearC_sum_ne_zero

/-!
### 残余登记（最小卡点，不硬上）

本文件闭合 note-220 §5 exceptional 分支的**后段**：
自五组真实比较对（统一 `2t`、同一 `a`）起，mod-2
入射（带符号计数形 + 相对 Galois 系数分离
`HeightSeparation.equal_top_digit_coefficients` /
`missing_digit_separation` / `coeff_eq_of_prime_sum`，
非新 supply）⇒ 图纤维恰一 ⇒ X/Y 双铺砌（含 shear
三案与纯二元奇和）。

未闭合、勿标 `BinaryComparator22011` 已闭：

1. **比较对的来源**：由核心假设（谱对、full primitive
   pair、full low star、无纯顶、centre 分解 L/R、
   q = 2、四分枝、Y 纯顶 P/R、整除条件、
   `BinaryComparator220Extra11`）经 §1 centre/arm 结构
   推出 `N = D²F` 与五组比较对，尤其三组 F¹ 比较对
   的二元因子统一为同一 `2t`、F 步统一为同一 `a`。
   若二元因子不同，原稿靠 2 上素理想约化统一；
   带符号计数形本身不处理不同 `t`——该统一化是
   精确残余，不是本文件已证内容。
2. **轴序**：本文件为 `Sq F 2 D`（核心 `p = F < r = D`、
   `q = 2`）。交换奇轴 `r = F < p = D` 需 p/r 置换
   运输（谱对、纤维计数、TilesG），未做。
-/


end PaqBRC.SquareBatch76A5
