module

public import PaqBRC.CoarseChar
public import PaqBRC.FourierDuality
public import PaqBRC.CRTBox

@[expose] public section

/-!
# 三平方支线 C：双方 / 恰一侧有满阶差分支的实质块

纸稿：`~/workspace/fuglede_square/纸稿/note-222.md` §§2–3（分支图）、
note-214/215/216（双方有满阶差）、note-217–221（恰一侧有）。
环境恒为三平方 `ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，`p q r` 两两不同素数
（允许 2）；不添大小门槛、点数假设或预设纯零点。复用现有
`IsSpectralPair` / `Selector.gram` / `CoarseChar.restricted_gram`（相对基）/
`HeightSeparation.equal_top_digit_coefficients` / `CRTBox.PureZero`。

本文件真证的块（无 `sorry`、无占位、无加假设冒充闭合）：

1. 满阶差（低位三坐标全不同）⇒ 对面每个保留立方（固定低位三元组）的
   顶位 `pqr` 原始矩为零（note-222 §0/§2、note-214 开头）。证明经三轴
   相对基限制 Gram，再逐轴用互素分圆系数相等把见证缩放的矩去缩放。
2. 纯顶比较（只差一轴顶位）⇒ 对面该轴低位边际均匀、`CRTBox.PureZero`
   层 1、素数整除点数（note-215 §1 / note-216 §1 的 `J` 集输入侧）。
3. 字面顶线矩为零、贪心线剥离存在性：任意集可分拆为不交顶线并与
   无线残余，残余矩不变（note-214 §1 / note-216 §1 / note-218 §1 /
   note-220–221 的剥离基础）。结合 1 得每个对面立方（尤其星形中心立方）
   的「全剥离 / 非空无线残余」二分，残余矩仍零。
4. 整顶周期商真谱对（note-222 §2 周期折叠、note-216 §3 入口）：
   `X` 沿 p 轴整顶周期 ⇒ 商 `X'`（保留低位）与每个真实低位片
   `Y_s` 的重置像（保留顶位）构成普通真谱对，原点与缩小点映射显式。
   只做 p 轴；q/r 轴经置换搬运未做（见缺失清单）。
5. 恰一侧局部结论（note-222 §3）：低位星形一侧无满阶差；星形对面有
   纯顶比较时低位均匀、臂/中心计数方程、中心立方剥离二分。
   条件组装显式标输入：周期结论（note-217/218 本体）作为显式假设
   输入时接 4 的周期折叠，不冒充已证。

未证 / 缺失（精确分支节与最小缺失式，勿当已闭合）：

* note-214 §§1–2：无线残余立方 ⇒ 循环划分，且原岸在两个较大素数轴
  有纯顶比较。最小缺失式：残余 `R` 非空、无字面顶线、矩零
  ⇒ `PureTop`（两较大轴）。
* note-215 §§2–6 交叉线楔与 note-216 §2 二元开关：未做。
* note-216 §1：共同纯顶轴 ⇒ `p^2 ∣ N`（本文件只有 `p ∣ N`）及
  _207 §A 共指标铺砌入口：未接。
* note-216 §3 / note-222 §2：周期折叠的公共补集（同一补集服务所有
  `Y_s`）与原岸提回：未做；本文件只给每个 `s` 的真谱对。
* note-217（无中心星形 + 纯顶 ⇒ 整周期）、218（正中心）、219
  （纯顶-free 无中心不可能）、220（残余正则网格）、221（全剥离中心）：
  本体未做，只给其输入侧的均匀/计数/剥离/矩零。
* 周期商与纯顶均匀的 q/r 轴版：纯顶均匀已用置换搬运补齐三轴；
  周期商只有 p 轴。
* 铺砌结论、CRT 桥到字面循环群、反向：不在本文件。
-/

namespace PaqBRC.SquareBranches

open Finset

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- 三平方环境。 -/
abbrev Sq (p q r : ℕ) := ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)

/-- p 轴低位标签（平方环境中保留坐标即低位）。 -/
def lowP (x : Sq p q r) : ℕ := x.1.val % p

/-- p 轴顶位数字。 -/
def topP (x : Sq p q r) : ℕ := x.1.val / p

def lowQ (x : Sq p q r) : ℕ := x.2.1.val % q

def topQ (x : Sq p q r) : ℕ := x.2.1.val / q

def lowR (x : Sq p q r) : ℕ := x.2.2.val % r

def topR (x : Sq p q r) : ℕ := x.2.2.val / r

/-- 满阶差比较：同一对真实点低位三坐标全不同（等价三坐标差皆满平方阶）。 -/
def FullPrimPair (S : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ S, ∃ x' ∈ S, lowP x ≠ lowP x' ∧ lowQ x ≠ lowQ x' ∧ lowR x ≠ lowR x'

/-- p 轴纯顶比较：其余坐标全同、低位同、顶位不同。 -/
def PureTopP (S : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ S, ∃ x' ∈ S, x.2 = x'.2 ∧ lowP x = lowP x' ∧ topP x ≠ topP x'

def PureTopQ (S : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ S, ∃ x' ∈ S, x.1 = x'.1 ∧ x.2.2 = x'.2.2 ∧ lowQ x = lowQ x' ∧
    topQ x ≠ topQ x'

def PureTopR (S : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ S, ∃ x' ∈ S, x.1 = x'.1 ∧ x.2.1 = x'.2.1 ∧ lowR x = lowR x' ∧
    topR x ≠ topR x'

/-- 保留立方：固定低位三元组的真实点集。 -/
def cube (S : Finset (Sq p q r)) (a b c : ℕ) : Finset (Sq p q r) :=
  S.filter fun y => lowP y = a ∧ lowQ y = b ∧ lowR y = c

/-- 顶位原始矩 `∑ ζ_p^{topP} ζ_q^{topQ} ζ_r^{topR}`。 -/
noncomputable def topMoment (S : Finset (Sq p q r)) : ℂ :=
  ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
    (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
    (ZMod.stdAddChar (1 : ZMod r)) ^ topR y

/-! ## digit 基础 -/

theorem lowP_lt (hp : 0 < p) (x : Sq p q r) : lowP x < p :=
  Nat.mod_lt _ hp

theorem lowQ_lt (hq : 0 < q) (x : Sq p q r) : lowQ x < q :=
  Nat.mod_lt _ hq

theorem lowR_lt (hr : 0 < r) (x : Sq p q r) : lowR x < r :=
  Nat.mod_lt _ hr

theorem topP_lt (hp : 0 < p) (x : Sq p q r) : topP x < p := by
  unfold topP
  rw [Nat.div_lt_iff_lt_mul hp]
  have h : x.1.val < p * p := by simpa [pow_two] using ZMod.val_lt x.1
  exact h

theorem topQ_lt (hq : 0 < q) (x : Sq p q r) : topQ x < q := by
  unfold topQ
  rw [Nat.div_lt_iff_lt_mul hq]
  have h : x.2.1.val < q * q := by simpa [pow_two] using ZMod.val_lt x.2.1
  exact h

theorem topR_lt (hr : 0 < r) (x : Sq p q r) : topR x < r := by
  unfold topR
  rw [Nat.div_lt_iff_lt_mul hr]
  have h : x.2.2.val < r * r := by simpa [pow_two] using ZMod.val_lt x.2.2
  exact h

/-- 由低位与顶位恢复 p 坐标：`x.1 = ↑(lowP x + p * topP x)`。 -/
theorem coordP_eq_cast (x : Sq p q r) :
    x.1 = ((lowP x + p * topP x : ℕ) : ZMod (p ^ 2)) := by
  unfold lowP topP
  rw [Nat.mod_add_div]
  exact (ZMod.natCast_zmod_val x.1).symm

theorem coordQ_eq_cast (x : Sq p q r) :
    x.2.1 = ((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)) := by
  unfold lowQ topQ
  rw [Nat.mod_add_div]
  exact (ZMod.natCast_zmod_val x.2.1).symm

theorem coordR_eq_cast (x : Sq p q r) :
    x.2.2 = ((lowR x + r * topR x : ℕ) : ZMod (r ^ 2)) := by
  unfold lowR topR
  rw [Nat.mod_add_div]
  exact (ZMod.natCast_zmod_val x.2.2).symm

/-- 显式原点恢复：原点由低位三元组、顶位三元组与其余坐标决定。 -/
theorem eq_of_low_top {x y : Sq p q r}
    (h1 : lowP x = lowP y) (h2 : topP x = topP y)
    (h3 : lowQ x = lowQ y) (h4 : topQ x = topQ y)
    (h5 : lowR x = lowR y) (h6 : topR x = topR y) : x = y := by
  apply Prod.ext
  · rw [coordP_eq_cast x, coordP_eq_cast y, h1, h2]
  · apply Prod.ext
    · rw [coordQ_eq_cast x, coordQ_eq_cast y, h3, h4]
    · rw [coordR_eq_cast x, coordR_eq_cast y, h5, h6]

/-- 坐标构造元 `↑(a + p*i)` 的 val（`a,i < p`）。 -/
theorem val_mkCoord {a i : ℕ} (ha : a < p) (hi : i < p) :
    (((a + p * i : ℕ) : ZMod (p ^ 2))).val = a + p * i := by
  apply ZMod.val_natCast_of_lt
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  nlinarith [Nat.mul_lt_mul_of_lt_of_le hi (le_of_lt ha) hp]

/-! ## 字符基础 -/

theorem stdAddChar_natCast_pow (n t : ℕ) [NeZero n] :
    ZMod.stdAddChar ((t : ℕ) : ZMod n) = (ZMod.stdAddChar (1 : ZMod n)) ^ t := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp

/-- `ζ_{p^2}^p = ζ_p`。 -/
theorem zeta_sq_pow (p : ℕ) [NeZero p] :
    (ZMod.stdAddChar (1 : ZMod (p ^ 2))) ^ p = ZMod.stdAddChar (1 : ZMod p) := by
  rw [← AddChar.map_nsmul_eq_pow]
  have e1 : p • (1 : ZMod (p ^ 2)) = (((p : ℕ) : ℤ) : ZMod (p ^ 2)) := by simp
  have e2 : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by simp
  rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  push_cast
  field_simp

/-- 顶位子群相位只依赖对方低位：`χ(↑(p*t) * y) = ζ_p^{t * (y.val % p)}`。 -/
theorem stdAddChar_top_mul (p t : ℕ) [NeZero p] (y : ZMod (p ^ 2)) :
    ZMod.stdAddChar (((p * t : ℕ) : ZMod (p ^ 2)) * y)
      = (ZMod.stdAddChar (1 : ZMod p)) ^ (t * (y.val % p)) := by
  have hy : y = ((y.val % p : ℕ) : ZMod (p ^ 2)) +
      ((p * (y.val / p) : ℕ) : ZMod (p ^ 2)) := by
    rw [← Nat.cast_add, Nat.mod_add_div]
    exact (ZMod.natCast_zmod_val y).symm
  have h1 : ((p * t : ℕ) : ZMod (p ^ 2)) * y =
      ((p * (t * (y.val % p)) : ℕ) : ZMod (p ^ 2)) := by
    conv_lhs => rw [hy]
    rw [mul_add]
    have hz : ((p * t : ℕ) : ZMod (p ^ 2)) *
        ((p * (y.val / p) : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [← Nat.cast_mul]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      use t * (y.val / p)
      ring
    rw [hz, add_zero, ← Nat.cast_mul,
      show p * t * (y.val % p) = p * (t * (y.val % p)) by ring]
  rw [h1, stdAddChar_natCast_pow, pow_mul, zeta_sq_pow]

theorem stdAddChar_ne_zero {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar x ≠ 0 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.coe_ne_zero _

theorem star_stdAddChar_mul_self {n : ℕ} [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]
  simp [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem star_stdAddChar_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar b = ZMod.stdAddChar (b - a) := by
  rw [AddChar.map_sub_eq_div,
    eq_inv_of_mul_eq_one_left (star_stdAddChar_mul_self a), div_eq_mul_inv,
    mul_comm]

/-- `star χ(x,y) * χ(x',y) = χ(x'-x, y)`（原坐标）。 -/
theorem star_productChar_mul (x x' y : Sq p q r) :
    star (productChar x y) * productChar x' y = productChar (x' - x) y := by
  have hgen : ∀ A B C D E F : ℂ,
      star (A * B * C) * (D * E * F) = (star A * D) * (star B * E) * (star C * F) := by
    intro A B C D E F
    simp only [star_mul]
    ring
  unfold productChar
  rw [hgen, star_stdAddChar_mul, star_stdAddChar_mul, star_stdAddChar_mul]
  congr 1
  · congr 1
    · congr 1; simp [sub_mul]
    · congr 1; simp [sub_mul]
  · congr 1; simp [sub_mul]

/-! ## 相对分圆系数相等与去缩放 -/

/-- 素数分圆系数相等（相对版）：`C i` 在与 `p` 互素的根的域中，
`∑ (ζ_p^s)^i C i = 0`（`p ∤ s`）⇒ 所有 `C i` 相等。
经 `HeightSeparation.equal_top_digit_coefficients`（`D = 0`）。 -/
theorem coeff_eq_of_prime_sum {p H : ℕ} [NeZero p] [NeZero H]
    (hp : p.Prime) (hcop : Nat.Coprime p H) (C : ℕ → ℂ)
    (hC : ∀ i < p, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (s : ℕ) (hs : ¬ p ∣ s)
    (hz : ∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i * C i = 0)
    {a b : ℕ} (ha : a < p) (hb : b < p) : C a = C b := by
  classical
  let K := IntermediateField.adjoin ℚ ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ)
  let c : Fin p → K := fun i => ⟨C i.val, hC i.val i.isLt⟩
  let h : Fin p → Fin (p ^ (0 + 1)) := fun i => ⟨i.val, by simpa using i.isLt⟩
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) ^ s) (p ^ (0 + 1)) := by
    rw [pow_one]
    exact (CoarseChar.prim p).pow_of_coprime s
      ((hp.coprime_iff_not_dvd.mpr hs).symm)
  have hz' : ∑ i : Fin p, (c i : ℂ) *
      (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ (h i).val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C i *
      (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i) p]
    rw [← hz]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have heq := HeightSeparation.equal_top_digit_coefficients p 0 H hp hcop
    (ZMod.stdAddChar (1 : ZMod p) ^ s) (ZMod.stdAddChar (1 : ZMod H))
    hprim (CoarseChar.prim H) h c hz' 0 a b (by simp [hp.pos]) ha hb
  have hsum : ∀ (d : ℕ) (hd : d < p),
      (∑ i : Fin p, if (h i).val = 0 + p ^ 0 * d then c i else 0) = c ⟨d, hd⟩ := by
    intro d hd
    rw [sum_eq_single ⟨d, hd⟩]
    · simp [h]
    · intro i _ hi
      apply ite_eq_right
      simp only [h, pow_zero, one_mul, zero_add]
      exact fun he => hi (Fin.ext he)
    · simp
  rw [hsum a ha, hsum b hb] at heq
  exact congrArg Subtype.val heq

/-- 去缩放：`∑_{y∈S} (ζ_p^s)^{f y} g y = 0`（`p∤s`，`g` 值在互素域中）
⇒ `∑ ζ_p^{f y} g y = 0`。按 `f` 值分组后系数全等，几何和为零。 -/
theorem unscale_prime {ι : Type*} {p H : ℕ} [NeZero p] [NeZero H]
    (hp : p.Prime) (hcop : Nat.Coprime p H)
    (S : Finset ι) (f : ι → ℕ) (g : ι → ℂ)
    (hf : ∀ y ∈ S, f y < p)
    (hg : ∀ y ∈ S, g y ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (s : ℕ) (hs : ¬ p ∣ s)
    (hz : ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ f y * g y = 0) :
    ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p)) ^ f y * g y = 0 := by
  classical
  set C : ℕ → ℂ := fun i => ∑ y ∈ S.filter (fun y => f y = i), g y with hCdef
  have hgroup : ∀ ω : ℂ, ∑ y ∈ S, ω ^ f y * g y =
      ∑ i ∈ range p, ω ^ i * C i := by
    intro ω
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range p) (g := f)
      (f := fun y => ω ^ f y * g y)
      (fun y hy => mem_range.mpr (hf y hy))]
    apply sum_congr rfl
    intro i _
    rw [hCdef]
    simp only
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  have hCmem : ∀ i < p, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
    intro i _
    rw [hCdef]
    simp only
    exact sum_mem fun y hy => hg y (mem_filter.mp hy).1
  have hCeq : ∀ a < p, ∀ b < p, C a = C b := by
    intro a ha b hb
    apply coeff_eq_of_prime_sum hp hcop C hCmem s hs _ ha hb
    rw [← hgroup]
    exact hz
  rw [hgroup]
  have hC0 : ∀ i ∈ range p, C i = C 0 :=
    fun i hi => hCeq i (mem_range.mp hi) 0 hp.pos
  rw [sum_congr rfl (fun i hi => by rw [hC0 i hi] :
    ∀ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p)) ^ i * C i =
      (ZMod.stdAddChar (1 : ZMod p)) ^ i * C 0), ← Finset.sum_mul]
  rw [(CoarseChar.prim p).geom_sum_eq_zero hp.one_lt, zero_mul]

/-- 有理数（含自然数计数）在任意 `adjoin ℚ {η}` 中。 -/
theorem natCast_mem_adjoin {H : ℕ} [NeZero H] (n : ℕ) :
    (n : ℂ) ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have h := IntermediateField.algebraMap_mem
    (IntermediateField.adjoin ℚ ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ)) (n : ℚ)
  simpa using h

/-- `ζ_q^t` 在 `adjoin ℚ {ζ_H}` 中（`q ∣ H`）。 -/
theorem zeta_pow_mem_adjoin {q H : ℕ} [NeZero q] [NeZero H] (hd : q ∣ H)
    (t : ℕ) :
    (ZMod.stdAddChar (1 : ZMod q)) ^ t ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  rw [← stdAddChar_natCast_pow]
  exact CoarseChar.memField hd _

/-! ## 三轴相对基限制 Gram -/

/-- 交换第二、三轴（把 q 轴搬到第三轴位置用相对基）。 -/
def swap23 (x : Sq p q r) : Sq p r q := (x.1, x.2.2, x.2.1)

/-- 轮换三轴（把 p 轴搬到第三轴位置）。 -/
def rotate (x : Sq p q r) : Sq q r p := (x.2.1, x.2.2, x.1)

theorem swap23_injective : Function.Injective (swap23 (p := p) (q := q) (r := r)) := by
  intro x y h
  simp only [swap23, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)

theorem rotate_injective : Function.Injective (rotate (p := p) (q := q) (r := r)) := by
  intro x y h
  simp only [rotate, Prod.mk.injEq] at h
  exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)

theorem productChar_swap23 (x y : Sq p q r) :
    productChar (swap23 x) (swap23 y) = productChar x y := by
  simp only [swap23, productChar]
  ring

theorem productChar_rotate (x y : Sq p q r) :
    productChar (rotate x) (rotate y) = productChar x y := by
  simp only [rotate, productChar]
  ring

theorem gram_image_swap23 (S : Finset (Sq p q r)) (u v : Sq p q r) :
    Selector.gram productChar (S.image swap23) (swap23 u) (swap23 v) =
      Selector.gram productChar S u v := by
  unfold Selector.gram
  rw [sum_image (fun x _ y _ h => swap23_injective h)]
  exact sum_congr rfl fun x _ => by rw [productChar_swap23, productChar_swap23]

theorem gram_image_rotate (S : Finset (Sq p q r)) (u v : Sq p q r) :
    Selector.gram productChar (S.image rotate) (rotate u) (rotate v) =
      Selector.gram productChar S u v := by
  unfold Selector.gram
  rw [sum_image (fun x _ y _ h => rotate_injective h)]
  exact sum_congr rfl fun x _ => by rw [productChar_rotate, productChar_rotate]

/-- 谱对沿轴置换搬运。 -/
theorem spectralPair_swap23 {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image swap23) (Y.image swap23) :=
  hs.image _ _ swap23_injective.injOn swap23_injective.injOn
    fun x _ y _ => productChar_swap23 x y

theorem spectralPair_rotate {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image rotate) (Y.image rotate) :=
  hs.image _ _ rotate_injective.injOn rotate_injective.injOn
    fun x _ y _ => productChar_rotate x y

theorem coprime_prime_sq_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) :
    Nat.Coprime a (b ^ 2 * c ^ 2) :=
  Nat.Coprime.mul_right
    (((Nat.coprime_primes ha hb).mpr hab).pow_right 2)
    (((Nat.coprime_primes ha hc).mpr hac).pow_right 2)

/-- r 轴限制：列低位 r 不同 ⇒ Gram 在每个 r 低位片上为零（相对基）。 -/
theorem gram_filter_lowR {S : Finset (Sq p q r)} {u v : Sq p q r}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hz : Selector.gram productChar S u v = 0)
    (hne : lowR u ≠ lowR v) {c : ℕ} (hc : c < r) :
    Selector.gram productChar (S.filter fun y => lowR y = c) u v = 0 := by
  have h := CoarseChar.restricted_gram (m := p ^ 2) (n := q ^ 2) (D := 1)
    hr (coprime_prime_sq_mul hr hp hq (Ne.symm hpr) (Ne.symm hqr)) S u v
    hne hz c (by simpa using hc)
  have hfilter : (S.filter fun y => lowR y = c) =
      S.filter (fun x => x.2.2.val % r ^ 1 = c) := by
    ext y
    simp only [lowR, pow_one]
    exact Iff.rfl
  rw [hfilter]
  exact h

/-- q 轴限制（经 swap23 搬到第三轴）。 -/
theorem gram_filter_lowQ {S : Finset (Sq p q r)} {u v : Sq p q r}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r)
    (hz : Selector.gram productChar S u v = 0)
    (hne : lowQ u ≠ lowQ v) {b : ℕ} (hb : b < q) :
    Selector.gram productChar (S.filter fun y => lowQ y = b) u v = 0 := by
  have h := CoarseChar.restricted_gram (m := p ^ 2) (n := r ^ 2) (D := 1)
    hq (coprime_prime_sq_mul hq hp hr (Ne.symm hpq) hqr)
    (S.image swap23) (swap23 u) (swap23 v) hne
    (by rw [gram_image_swap23]; exact hz) b (by simpa using hb)
  have hfilter : (S.image swap23).filter (fun y => y.2.2.val % q ^ 1 = b) =
      (S.filter fun y => lowQ y = b).image swap23 := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyS, hyb⟩ := mem_filter.mp hy
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp hyS
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hxS, by simpa [swap23, lowQ] using hyb⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxS, hxb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS, rfl⟩, by simpa [swap23, lowQ] using hxb⟩
  rw [hfilter, gram_image_swap23] at h
  exact h

/-- p 轴限制（经 rotate 搬到第三轴）。 -/
theorem gram_filter_lowP {S : Finset (Sq p q r)} {u v : Sq p q r}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hz : Selector.gram productChar S u v = 0)
    (hne : lowP u ≠ lowP v) {a : ℕ} (ha : a < p) :
    Selector.gram productChar (S.filter fun y => lowP y = a) u v = 0 := by
  have h := CoarseChar.restricted_gram (m := q ^ 2) (n := r ^ 2) (D := 1)
    hp (coprime_prime_sq_mul hp hq hr hpq hpr)
    (S.image rotate) (rotate u) (rotate v) hne
    (by rw [gram_image_rotate]; exact hz) a (by simpa using ha)
  have hfilter : (S.image rotate).filter (fun y => y.2.2.val % p ^ 1 = a) =
      (S.filter fun y => lowP y = a).image rotate := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyS, hya⟩ := mem_filter.mp hy
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp hyS
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hxS, by simpa [rotate, lowP] using hya⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxS, hxa⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS, rfl⟩, by simpa [rotate, lowP] using hxa⟩
  rw [hfilter, gram_image_rotate] at h
  exact h

/-- 立方是逐轴低位过滤的复合。 -/
theorem cube_eq_filters (S : Finset (Sq p q r)) (a b c : ℕ) :
    cube S a b c =
      ((S.filter fun y => lowR y = c).filter fun y => lowQ y = b).filter
        fun y => lowP y = a := by
  ext y
  simp only [cube, mem_filter]
  tauto

/-- 满阶差列对在对面每个保留立方上的 Gram 为零。 -/
theorem gram_cube_eq_zero {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (h1 : lowP x ≠ lowP x') (h2 : lowQ x ≠ lowQ x') (h3 : lowR x ≠ lowR x')
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    Selector.gram productChar (cube Y a b c) x x' = 0 := by
  have hne : x ≠ x' := fun e => h1 (by rw [e])
  have hz : Selector.gram productChar Y x x' = 0 :=
    hs.symm.orthogonal x hx x' hx' hne
  rw [cube_eq_filters]
  exact gram_filter_lowP hp hq hr hpq hpr
    (gram_filter_lowQ hp hq hr hpq hqr
      (gram_filter_lowR hp hq hr hpr hqr hz h3 hc) h2 hb) h1 ha

/-! ## 满阶差 ⇒ 对面保留立方顶矩零 -/

/-- 立方内坐标相位分解：常数因子（只依赖低位）× 缩放顶位相位。 -/
theorem stdAddChar_mul_cube {p : ℕ} [NeZero p] (Δ y : ZMod (p ^ 2))
    {a : ℕ} (ha : y.val % p = a) :
    ZMod.stdAddChar (Δ * y) =
      ZMod.stdAddChar (Δ * ((a : ℕ) : ZMod (p ^ 2))) *
        (ZMod.stdAddChar (1 : ZMod p) ^ (Δ.val % p)) ^ (y.val / p) := by
  have hy : y = ((a : ℕ) : ZMod (p ^ 2)) +
      ((p * (y.val / p) : ℕ) : ZMod (p ^ 2)) := by
    rw [← Nat.cast_add, ← ha, Nat.mod_add_div]
    exact (ZMod.natCast_zmod_val y).symm
  conv_lhs => rw [hy]
  rw [mul_add, AddChar.map_add_eq_mul, mul_comm Δ ((p * (y.val / p) : ℕ) : ZMod (p ^ 2)),
    stdAddChar_top_mul, ← pow_mul, mul_comm (y.val / p) (Δ.val % p), pow_mul]

/-- 低位不同 ⇒ 差的低位非零。 -/
theorem sub_val_mod_ne_zero {p : ℕ} [NeZero p] {u v : ZMod (p ^ 2)}
    (h : u.val % p ≠ v.val % p) : (v - u).val % p ≠ 0 := by
  intro h0
  apply h
  have hadd := ZMod.val_add (v - u) u
  rw [sub_add_cancel] at hadd
  have heq : v.val % p = u.val % p := by
    rw [hadd, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : (2:ℕ) ≠ 0)),
      Nat.add_mod, h0, zero_add, Nat.mod_mod]
  exact heq.symm

theorem not_dvd_of_mod_ne_zero {p n : ℕ} (hp : 0 < p) (h : n % p ≠ 0) :
    ¬ p ∣ n % p := by
  intro hd
  have hlt : n % p < p := Nat.mod_lt _ hp
  have hpos : 0 < n % p := Nat.pos_of_ne_zero h
  exact absurd (Nat.le_of_dvd hpos hd) (not_le.mpr hlt)

/-- **满阶差 ⇒ 对面每个保留立方顶位 `pqr` 原始矩为零**
（note-222 §0/§2、note-214 开头）。 -/
theorem topMoment_cube_eq_zero_of_fullPrim {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    topMoment (cube Y a b c) = 0 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  have hgram := gram_cube_eq_zero hp hq hr hpq hpr hqr hs hx hx' h1 h2 h3 ha hb hc
  -- 缩放矩为零
  set dp := (x'.1 - x.1).val % p with hdpdef
  set dq := (x'.2.1 - x.2.1).val % q with hdqdef
  set dr := (x'.2.2 - x.2.2).val % r with hdrdef
  set K : ℂ := ZMod.stdAddChar ((x'.1 - x.1) * ((a : ℕ) : ZMod (p ^ 2))) *
    ZMod.stdAddChar ((x'.2.1 - x.2.1) * ((b : ℕ) : ZMod (q ^ 2))) *
    ZMod.stdAddChar ((x'.2.2 - x.2.2) * ((c : ℕ) : ZMod (r ^ 2))) with hKdef
  have hK : K ≠ 0 := by
    rw [hKdef]
    exact mul_ne_zero (mul_ne_zero (stdAddChar_ne_zero _) (stdAddChar_ne_zero _))
      (stdAddChar_ne_zero _)
  have hscaled : ∑ y ∈ cube Y a b c,
      (ZMod.stdAddChar (1 : ZMod p) ^ dp) ^ topP y *
        ((ZMod.stdAddChar (1 : ZMod q) ^ dq) ^ topQ y *
          (ZMod.stdAddChar (1 : ZMod r) ^ dr) ^ topR y) = 0 := by
    have hsum : K * ∑ y ∈ cube Y a b c,
        (ZMod.stdAddChar (1 : ZMod p) ^ dp) ^ topP y *
          ((ZMod.stdAddChar (1 : ZMod q) ^ dq) ^ topQ y *
            (ZMod.stdAddChar (1 : ZMod r) ^ dr) ^ topR y) = 0 := by
      rw [Finset.mul_sum, ← hgram]
      unfold Selector.gram
      apply sum_congr rfl
      intro y hy
      obtain ⟨-, hya, hyb, hyc⟩ := mem_filter.mp hy
      have hsymm : ∀ u v : Sq p q r, productChar u v = productChar v u := by
        intro u v
        simp only [productChar, mul_comm]
      rw [hsymm y x, hsymm y x', star_productChar_mul]
      simp only [productChar, Prod.fst_sub, Prod.snd_sub]
      rw [stdAddChar_mul_cube _ _ hya, stdAddChar_mul_cube _ _ hyb,
        stdAddChar_mul_cube _ _ hyc]
      rw [hKdef]
      simp only [hdpdef, hdqdef, hdrdef, topP, topQ, topR]
      ring
    exact (mul_eq_zero.mp hsum).resolve_left hK
  have hdp : ¬ p ∣ dp :=
    not_dvd_of_mod_ne_zero hp.pos (sub_val_mod_ne_zero h1)
  have hdq : ¬ q ∣ dq :=
    not_dvd_of_mod_ne_zero hq.pos (sub_val_mod_ne_zero h2)
  have hdr : ¬ r ∣ dr :=
    not_dvd_of_mod_ne_zero hr.pos (sub_val_mod_ne_zero h3)
  -- 逐轴去缩放
  have step1 : ∑ y ∈ cube Y a b c,
      (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
        ((ZMod.stdAddChar (1 : ZMod q) ^ dq) ^ topQ y *
          (ZMod.stdAddChar (1 : ZMod r) ^ dr) ^ topR y) = 0 := by
    apply unscale_prime (H := q * r) hp
      (Nat.Coprime.mul_right ((Nat.coprime_primes hp hq).mpr hpq)
        ((Nat.coprime_primes hp hr).mpr hpr))
      _ topP _ (fun y _ => topP_lt hp.pos y) _ dp hdp hscaled
    intro y _
    exact mul_mem (pow_mem (zeta_pow_mem_adjoin (dvd_mul_right q r) dq) _)
      (pow_mem (zeta_pow_mem_adjoin (dvd_mul_left r q) dr) _)
  have step2 : ∑ y ∈ cube Y a b c,
      (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
        ((ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
          (ZMod.stdAddChar (1 : ZMod r) ^ dr) ^ topR y) = 0 := by
    have h := unscale_prime (H := p * r) hq
      (Nat.Coprime.mul_right ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
        ((Nat.coprime_primes hq hr).mpr hqr))
      (cube Y a b c) topQ
      (fun y => (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
        (ZMod.stdAddChar (1 : ZMod r) ^ dr) ^ topR y)
      (fun y _ => topQ_lt hq.pos y)
      (fun y _ => mul_mem (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
        (pow_mem (zeta_pow_mem_adjoin (dvd_mul_left r p) dr) _))
      dq hdq (by
        rw [← step1]
        exact sum_congr rfl fun y _ => by ring)
    rw [← h]
    exact sum_congr rfl fun y _ => by ring
  have step3 : ∑ y ∈ cube Y a b c,
      (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
        ((ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
          (ZMod.stdAddChar (1 : ZMod r)) ^ topR y) = 0 := by
    have h := unscale_prime (H := p * q) hr
      (Nat.Coprime.mul_right ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
        ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)))
      (cube Y a b c) topR
      (fun y => (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
        (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y)
      (fun y _ => topR_lt hr.pos y)
      (fun y _ => mul_mem (zeta_pow_mem_adjoin (dvd_mul_right p q) _)
        (zeta_pow_mem_adjoin (dvd_mul_left q p) _))
      dr hdr (by
        rw [← step2]
        exact sum_congr rfl fun y _ => by ring)
    rw [← h]
    exact sum_congr rfl fun y _ => by ring
  unfold topMoment
  rw [← step3]
  exact sum_congr rfl fun y _ => by ring

/-- 双方都有满阶差时，两岸每个保留立方矩都为零（note-216 §1 输入）。 -/
theorem topMoment_cubes_eq_zero_of_both_fullPrim {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X) (hY : FullPrimPair Y)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    topMoment (cube Y a b c) = 0 ∧ topMoment (cube X a b c) = 0 :=
  ⟨topMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr hs hX ha hb hc,
   topMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr hs.symm hY ha hb hc⟩

/-! ## 纯顶比较 ⇒ 对面低位均匀、PureZero、整除 -/

/-- 按低位标签分组的计数和。 -/
theorem card_eq_sum_lowP (hp : 0 < p) (Y : Finset (Sq p q r)) :
    Y.card = ∑ i ∈ range p, (Y.filter fun y => lowP y = i).card :=
  card_eq_sum_card_fiberwise (fun y _ => mem_range.mpr (lowP_lt hp y))

theorem dvd_card_of_uniform {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : 0 < p) (hf : ∀ y ∈ S, f y < p)
    (huni : ∀ a < p, ∀ b < p, (S.filter fun y => f y = a).card =
      (S.filter fun y => f y = b).card) : p ∣ S.card := by
  refine ⟨(S.filter fun y => f y = 0).card, ?_⟩
  rw [card_eq_sum_card_fiberwise (fun y _ => mem_range.mpr (hf y ‹_›))]
  rw [sum_congr rfl (fun i hi => huni i (mem_range.mp hi) 0 hp), sum_const,
    card_range, smul_eq_mul]

/-- 纯顶 p 比较（有序版 `topP x < topP x'`）⇒ 对面低位 p 边际均匀。 -/
theorem lowP_card_eq_of_pureTopP_aux {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hother : x.2 = x'.2) (hlow : lowP x = lowP x')
    (htop : topP x < topP x') {a b : ℕ} (ha : a < p) (hb : b < p) :
    (Y.filter fun y => lowP y = a).card =
      (Y.filter fun y => lowP y = b).card := by
  classical
  set s := topP x' - topP x with hsdef
  have hspos : 0 < s := Nat.sub_pos_of_lt htop
  have hslt : s < p := lt_of_le_of_lt (Nat.sub_le _ _) (topP_lt hp.pos x')
  have hsdvd : ¬ p ∣ s := fun hd =>
    absurd (Nat.le_of_dvd hspos hd) (not_le.mpr hslt)
  have hne : x ≠ x' := fun e => absurd (congrArg topP e) (ne_of_lt htop)
  have hz : Selector.gram productChar Y x x' = 0 :=
    hs.symm.orthogonal x hx x' hx' hne
  have hΔ1 : x'.1 - x.1 = ((p * s : ℕ) : ZMod (p ^ 2)) := by
    rw [coordP_eq_cast x', coordP_eq_cast x, ← hlow, ← Nat.cast_sub (by
      have hle : p * topP x ≤ p * topP x' :=
        Nat.mul_le_mul_left p (le_of_lt htop)
      omega)]
    rw [show lowP x + p * topP x' - (lowP x + p * topP x) = p * s by
      rw [hsdef, Nat.mul_sub]
      have hle : p * topP x ≤ p * topP x' :=
        Nat.mul_le_mul_left p (le_of_lt htop)
      omega]
  have hsum : ∑ y ∈ Y, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ lowP y = 0 := by
    rw [← hz]
    unfold Selector.gram
    apply sum_congr rfl
    intro y _
    have hsymm : ∀ u v : Sq p q r, productChar u v = productChar v u := by
      intro u v
      simp only [productChar, mul_comm]
    rw [hsymm y x, hsymm y x', star_productChar_mul]
    simp only [productChar, Prod.fst_sub, Prod.snd_sub, hΔ1]
    have h2 : x'.2.1 - x.2.1 = 0 := by rw [← hother]; simp
    have h3 : x'.2.2 - x.2.2 = 0 := by rw [← hother]; simp
    rw [h2, h3]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [stdAddChar_top_mul, pow_mul]
    rfl
  have hgroup : ∑ y ∈ Y, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ lowP y =
      ∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i *
        ((Y.filter fun y => lowP y = i).card : ℂ) := by
    rw [← sum_fiberwise_of_maps_to (s := Y) (t := range p) (g := lowP)
      (f := fun y => (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ lowP y)
      (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (g := fun _ => (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i)
      (fun y hy => by rw [(mem_filter.mp hy).2]),
      sum_const, nsmul_eq_mul, mul_comm]
  have hCeq := coeff_eq_of_prime_sum (H := 1) hp (Nat.coprime_one_right p)
    (fun i => ((Y.filter fun y => lowP y = i).card : ℂ))
    (fun i _ => natCast_mem_adjoin _) s hsdvd (by rw [← hgroup]; exact hsum)
    ha hb
  exact_mod_cast hCeq

/-- **纯顶 p 比较 ⇒ 对面低位 p 边际均匀**（note-215 §1 的 `J` 输入）。 -/
theorem lowP_card_eq_of_pureTopP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y) (h : PureTopP X)
    {a b : ℕ} (ha : a < p) (hb : b < p) :
    (Y.filter fun y => lowP y = a).card =
      (Y.filter fun y => lowP y = b).card := by
  obtain ⟨x, hx, x', hx', hother, hlow, htop⟩ := h
  rcases lt_or_gt_of_ne htop with hlt | hlt
  · exact lowP_card_eq_of_pureTopP_aux hp hs hx hx' hother hlow hlt ha hb
  · exact lowP_card_eq_of_pureTopP_aux hp hs hx' hx hother.symm hlow.symm hlt ha hb

/-- 第二次轮换（把 r 轴搬到第一轴）。 -/
def rotate2 (x : Sq p q r) : Sq r p q := (x.2.2, x.1, x.2.1)

theorem rotate2_injective :
    Function.Injective (rotate2 (p := p) (q := q) (r := r)) := by
  intro x y h
  simp only [rotate2, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)

theorem productChar_rotate2 (x y : Sq p q r) :
    productChar (rotate2 x) (rotate2 y) = productChar x y := by
  simp only [rotate2, productChar]
  ring

theorem spectralPair_rotate2 {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image rotate2) (Y.image rotate2) :=
  hs.image _ _ rotate2_injective.injOn rotate2_injective.injOn
    fun x _ y _ => productChar_rotate2 x y

/-- 纯顶 q 比较 ⇒ 对面低位 q 边际均匀（经 rotate 搬运）。 -/
theorem lowQ_card_eq_of_pureTopQ {X Y : Finset (Sq p q r)}
    (hq : q.Prime) (hs : IsSpectralPair X Y) (h : PureTopQ X)
    {a b : ℕ} (ha : a < q) (hb : b < q) :
    (Y.filter fun y => lowQ y = a).card =
      (Y.filter fun y => lowQ y = b).card := by
  obtain ⟨x, hx, x', hx', h1, h3, hlow, htop⟩ := h
  have h' : PureTopP (X.image rotate) :=
    ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩, rotate x',
      mem_image.mpr ⟨x', hx', rfl⟩,
      by simp only [rotate, Prod.mk.injEq]; exact ⟨h3, h1⟩, hlow, htop⟩
  have huni := lowP_card_eq_of_pureTopP hq (spectralPair_rotate hs) h' ha hb
  have hfilter : ∀ d : ℕ, ((Y.image rotate).filter fun y => lowP y = d) =
      (Y.filter fun y => lowQ y = d).image rotate := by
    intro d
    ext y
    constructor
    · intro hy
      obtain ⟨hyY, hyd⟩ := mem_filter.mp hy
      obtain ⟨z, hzY, rfl⟩ := mem_image.mp hyY
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzY, hyd⟩, rfl⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨hzY, hzd⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image.mpr ⟨z, hzY, rfl⟩, hzd⟩
  rw [hfilter a, hfilter b, card_image_of_injective _ rotate_injective,
    card_image_of_injective _ rotate_injective] at huni
  exact huni

/-- 纯顶 r 比较 ⇒ 对面低位 r 边际均匀（经 rotate2 搬运）。 -/
theorem lowR_card_eq_of_pureTopR {X Y : Finset (Sq p q r)}
    (hr : r.Prime) (hs : IsSpectralPair X Y) (h : PureTopR X)
    {a b : ℕ} (ha : a < r) (hb : b < r) :
    (Y.filter fun y => lowR y = a).card =
      (Y.filter fun y => lowR y = b).card := by
  obtain ⟨x, hx, x', hx', h1, h2, hlow, htop⟩ := h
  have h' : PureTopP (X.image rotate2) :=
    ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩, rotate2 x',
      mem_image.mpr ⟨x', hx', rfl⟩,
      by simp only [rotate2, Prod.mk.injEq]; exact ⟨h1, h2⟩, hlow, htop⟩
  have huni := lowP_card_eq_of_pureTopP hr (spectralPair_rotate2 hs) h' ha hb
  have hfilter : ∀ d : ℕ, ((Y.image rotate2).filter fun y => lowP y = d) =
      (Y.filter fun y => lowR y = d).image rotate2 := by
    intro d
    ext y
    constructor
    · intro hy
      obtain ⟨hyY, hyd⟩ := mem_filter.mp hy
      obtain ⟨z, hzY, rfl⟩ := mem_image.mp hyY
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzY, hyd⟩, rfl⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨hzY, hzd⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image.mpr ⟨z, hzY, rfl⟩, hzd⟩
  rw [hfilter a, hfilter b, card_image_of_injective _ rotate2_injective,
    card_image_of_injective _ rotate2_injective] at huni
  exact huni

/-- 纯顶比较 ⇒ 素数整除点数（三轴）。 -/
theorem dvd_card_of_pureTopP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y) (h : PureTopP X) :
    p ∣ X.card := by
  rw [hs.card_eq]
  exact dvd_card_of_uniform Y lowP hp.pos (fun y _ => lowP_lt hp.pos y)
    (fun a ha b hb => lowP_card_eq_of_pureTopP hp hs h ha hb)

theorem dvd_card_of_pureTopQ {X Y : Finset (Sq p q r)}
    (hq : q.Prime) (hs : IsSpectralPair X Y) (h : PureTopQ X) :
    q ∣ X.card := by
  rw [hs.card_eq]
  exact dvd_card_of_uniform Y lowQ hq.pos (fun y _ => lowQ_lt hq.pos y)
    (fun a ha b hb => lowQ_card_eq_of_pureTopQ hq hs h ha hb)

theorem dvd_card_of_pureTopR {X Y : Finset (Sq p q r)}
    (hr : r.Prime) (hs : IsSpectralPair X Y) (h : PureTopR X) :
    r ∣ X.card := by
  rw [hs.card_eq]
  exact dvd_card_of_uniform Y lowR hr.pos (fun y _ => lowR_lt hr.pos y)
    (fun a ha b hb => lowR_card_eq_of_pureTopR hr hs h ha hb)

/-- 均匀低位边际 ⇒ 一次纯矩为零。 -/
theorem sum_zeta_low_eq_zero_of_uniform {ι : Type*} (S : Finset ι)
    (f : ι → ℕ) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hf : ∀ y ∈ S, f y < p)
    (huni : ∀ a < p, ∀ b < p, (S.filter fun y => f y = a).card =
      (S.filter fun y => f y = b).card) :
    ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p)) ^ f y = 0 := by
  classical
  have hgroup : ∑ y ∈ S, (ZMod.stdAddChar (1 : ZMod p)) ^ f y =
      ∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p)) ^ i *
        ((S.filter fun y => f y = i).card : ℂ) := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range p) (g := f)
      (f := fun y => (ZMod.stdAddChar (1 : ZMod p)) ^ f y)
      (fun y hy => mem_range.mpr (hf y hy))]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (g := fun _ => (ZMod.stdAddChar (1 : ZMod p)) ^ i)
        (fun y hy => by rw [(mem_filter.mp hy).2]),
      sum_const, nsmul_eq_mul, mul_comm]
  rw [hgroup, sum_congr rfl (fun i hi => by
    rw [huni i (mem_range.mp hi) 0 hp.pos] :
    ∀ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p)) ^ i *
        ((S.filter fun y => f y = i).card : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p)) ^ i *
        ((S.filter fun y => f y = 0).card : ℂ)), ← Finset.sum_mul,
    (CoarseChar.prim p).geom_sum_eq_zero hp.one_lt, zero_mul]

theorem zeta_pow_val_eq_lowP (y : Sq p q r) :
    (ZMod.stdAddChar (1 : ZMod p)) ^ y.1.val =
      (ZMod.stdAddChar (1 : ZMod p)) ^ lowP y := by
  conv_lhs => rw [← Nat.mod_add_div y.1.val p]
  rw [pow_add, pow_mul, (CoarseChar.prim p).pow_eq_one, one_pow, mul_one]
  rfl

theorem zeta_pow_val_eq_lowQ (y : Sq p q r) :
    (ZMod.stdAddChar (1 : ZMod q)) ^ y.2.1.val =
      (ZMod.stdAddChar (1 : ZMod q)) ^ lowQ y := by
  conv_lhs => rw [← Nat.mod_add_div y.2.1.val q]
  rw [pow_add, pow_mul, (CoarseChar.prim q).pow_eq_one, one_pow, mul_one]
  rfl

theorem zeta_pow_val_eq_lowR (y : Sq p q r) :
    (ZMod.stdAddChar (1 : ZMod r)) ^ y.2.2.val =
      (ZMod.stdAddChar (1 : ZMod r)) ^ lowR y := by
  conv_lhs => rw [← Nat.mod_add_div y.2.2.val r]
  rw [pow_add, pow_mul, (CoarseChar.prim r).pow_eq_one, one_pow, mul_one]
  rfl

/-- 纯顶 p 比较 ⇒ 对面 `CRTBox.PureZero` p 轴层 1。 -/
theorem pureZeroP_of_pureTopP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y) (h : PureTopP X) :
    CRTBox.PureZero (p := p) (q := q) (r := r) (A := 2) (B := 2) (C := 2)
      Y 0 1 := by
  rw [CRTBox.pureZero_iff]
  have hsum := sum_zeta_low_eq_zero_of_uniform Y lowP hp
    (fun y _ => lowP_lt hp.pos y)
    (fun a ha b hb => lowP_card_eq_of_pureTopP hp hs h ha hb)
  rw [← hsum]
  apply sum_congr rfl
  intro y _
  have key : ∀ n : ℕ, n = p → ∀ [NeZero n],
      ZMod.stdAddChar ((y.1.val : ℕ) : ZMod n) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ lowP y := by
    intro n hn _
    subst hn
    rw [stdAddChar_natCast_pow, zeta_pow_val_eq_lowP]
  exact key _ (by simp [CRTBox.axes])

theorem pureZeroQ_of_pureTopQ {X Y : Finset (Sq p q r)}
    (hq : q.Prime) (hs : IsSpectralPair X Y) (h : PureTopQ X) :
    CRTBox.PureZero (p := p) (q := q) (r := r) (A := 2) (B := 2) (C := 2)
      Y 1 1 := by
  rw [CRTBox.pureZero_iff]
  have hsum := sum_zeta_low_eq_zero_of_uniform Y lowQ hq
    (fun y _ => lowQ_lt hq.pos y)
    (fun a ha b hb => lowQ_card_eq_of_pureTopQ hq hs h ha hb)
  rw [← hsum]
  apply sum_congr rfl
  intro y _
  have key : ∀ n : ℕ, n = q → ∀ [NeZero n],
      ZMod.stdAddChar ((y.2.1.val : ℕ) : ZMod n) =
        (ZMod.stdAddChar (1 : ZMod q)) ^ lowQ y := by
    intro n hn _
    subst hn
    rw [stdAddChar_natCast_pow, zeta_pow_val_eq_lowQ]
  exact key _ (by simp [CRTBox.axes])

theorem pureZeroR_of_pureTopR {X Y : Finset (Sq p q r)}
    (hr : r.Prime) (hs : IsSpectralPair X Y) (h : PureTopR X) :
    CRTBox.PureZero (p := p) (q := q) (r := r) (A := 2) (B := 2) (C := 2)
      Y 2 1 := by
  rw [CRTBox.pureZero_iff]
  have hsum := sum_zeta_low_eq_zero_of_uniform Y lowR hr
    (fun y _ => lowR_lt hr.pos y)
    (fun a ha b hb => lowR_card_eq_of_pureTopR hr hs h ha hb)
  rw [← hsum]
  apply sum_congr rfl
  intro y _
  have key : ∀ n : ℕ, n = r → ∀ [NeZero n],
      ZMod.stdAddChar ((y.2.2.val : ℕ) : ZMod n) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ lowR y := by
    intro n hn _
    subst hn
    rw [stdAddChar_natCast_pow, zeta_pow_val_eq_lowR]
  exact key _ (by simp [CRTBox.axes])

/-! ## 字面顶线与贪心剥离 -/

/-- 把 p 顶位换成 `i`（低位与其余坐标不变）：原点显式映射。 -/
def shiftTopP (x : Sq p q r) (i : ℕ) : Sq p q r :=
  (((lowP x + p * i : ℕ) : ZMod (p ^ 2)), x.2.1, x.2.2)

def shiftTopQ (x : Sq p q r) (j : ℕ) : Sq p q r :=
  (x.1, ((lowQ x + q * j : ℕ) : ZMod (q ^ 2)), x.2.2)

def shiftTopR (x : Sq p q r) (k : ℕ) : Sq p q r :=
  (x.1, x.2.1, ((lowR x + r * k : ℕ) : ZMod (r ^ 2)))

theorem lowP_shiftTopP (hp : 0 < p) (x : Sq p q r) {i : ℕ} (hi : i < p) :
    lowP (shiftTopP x i) = lowP x := by
  unfold lowP shiftTopP
  simp only
  rw [val_mkCoord (lowP_lt hp x) hi, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lowP_lt hp x)]
  rfl

theorem topP_shiftTopP (hp : 0 < p) (x : Sq p q r) {i : ℕ} (hi : i < p) :
    topP (shiftTopP x i) = i := by
  unfold topP shiftTopP
  simp only
  rw [val_mkCoord (lowP_lt hp x) hi, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (lowP_lt hp x), zero_add]

theorem lowQ_shiftTopQ (hq : 0 < q) (x : Sq p q r) {j : ℕ} (hj : j < q) :
    lowQ (shiftTopQ x j) = lowQ x := by
  unfold lowQ shiftTopQ
  simp only
  rw [val_mkCoord (lowQ_lt hq x) hj, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lowQ_lt hq x)]
  rfl

theorem topQ_shiftTopQ (hq : 0 < q) (x : Sq p q r) {j : ℕ} (hj : j < q) :
    topQ (shiftTopQ x j) = j := by
  unfold topQ shiftTopQ
  simp only
  rw [val_mkCoord (lowQ_lt hq x) hj, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt (lowQ_lt hq x), zero_add]

theorem lowR_shiftTopR (hr : 0 < r) (x : Sq p q r) {k : ℕ} (hk : k < r) :
    lowR (shiftTopR x k) = lowR x := by
  unfold lowR shiftTopR
  simp only
  rw [val_mkCoord (lowR_lt hr x) hk, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lowR_lt hr x)]
  rfl

theorem topR_shiftTopR (hr : 0 < r) (x : Sq p q r) {k : ℕ} (hk : k < r) :
    topR (shiftTopR x k) = k := by
  unfold topR shiftTopR
  simp only
  rw [val_mkCoord (lowR_lt hr x) hk, Nat.add_mul_div_left _ _ hr,
    Nat.div_eq_of_lt (lowR_lt hr x), zero_add]

theorem shiftTopP_self (x : Sq p q r) : shiftTopP x (topP x) = x := by
  unfold shiftTopP
  rw [← coordP_eq_cast x]

theorem shiftTopQ_self (x : Sq p q r) : shiftTopQ x (topQ x) = x := by
  unfold shiftTopQ
  rw [← coordQ_eq_cast x]

theorem shiftTopR_self (x : Sq p q r) : shiftTopR x (topR x) = x := by
  unfold shiftTopR
  rw [← coordR_eq_cast x]

/-- 过 `x` 的字面整顶 p 线。 -/
def lineP (x : Sq p q r) : Finset (Sq p q r) := (range p).image (shiftTopP x)

def lineQ (x : Sq p q r) : Finset (Sq p q r) := (range q).image (shiftTopQ x)

def lineR (x : Sq p q r) : Finset (Sq p q r) := (range r).image (shiftTopR x)

/-- 字面整顶线（任一轴）。 -/
def IsTopLine (ℓ : Finset (Sq p q r)) : Prop :=
  (∃ x, ℓ = lineP x) ∨ (∃ x, ℓ = lineQ x) ∨ (∃ x, ℓ = lineR x)

theorem card_lineP (hp : 0 < p) (x : Sq p q r) : (lineP x).card = p := by
  unfold lineP
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [Finset.mem_coe, mem_range] at hi hj
  have := congrArg topP h
  rwa [topP_shiftTopP hp x hi, topP_shiftTopP hp x hj] at this

theorem card_lineQ (hq : 0 < q) (x : Sq p q r) : (lineQ x).card = q := by
  unfold lineQ
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [Finset.mem_coe, mem_range] at hi hj
  have := congrArg topQ h
  rwa [topQ_shiftTopQ hq x hi, topQ_shiftTopQ hq x hj] at this

theorem card_lineR (hr : 0 < r) (x : Sq p q r) : (lineR x).card = r := by
  unfold lineR
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [Finset.mem_coe, mem_range] at hi hj
  have := congrArg topR h
  rwa [topR_shiftTopR hr x hi, topR_shiftTopR hr x hj] at this

theorem nonempty_of_isTopLine (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {ℓ : Finset (Sq p q r)} (h : IsTopLine ℓ) : ℓ.Nonempty := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨shiftTopP x 0, mem_image.mpr ⟨0, mem_range.mpr hp, rfl⟩⟩
  · exact ⟨shiftTopQ x 0, mem_image.mpr ⟨0, mem_range.mpr hq, rfl⟩⟩
  · exact ⟨shiftTopR x 0, mem_image.mpr ⟨0, mem_range.mpr hr, rfl⟩⟩

/-- 整顶线矩为零（几何和）。 -/
theorem topMoment_lineP (hp : p.Prime) (x : Sq p q r) :
    topMoment (lineP x) = 0 := by
  unfold topMoment lineP
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have := congrArg topP h
    rwa [topP_shiftTopP hp.pos x hi, topP_shiftTopP hp.pos x hj] at this)]
  rw [sum_congr rfl (g := fun i =>
      ((ZMod.stdAddChar (1 : ZMod q)) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r)) ^ topR x) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ i)
    (fun i hi => by
      simp only [Finset.mem_coe, mem_range] at hi
      rw [topP_shiftTopP hp.pos x hi]
      show (ZMod.stdAddChar (1 : ZMod p)) ^ i *
          (ZMod.stdAddChar (1 : ZMod q)) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r)) ^ topR x = _
      ring),
    ← Finset.mul_sum, (CoarseChar.prim p).geom_sum_eq_zero hp.one_lt, mul_zero]

theorem topMoment_lineQ (hq : q.Prime) (x : Sq p q r) :
    topMoment (lineQ x) = 0 := by
  unfold topMoment lineQ
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have := congrArg topQ h
    rwa [topQ_shiftTopQ hq.pos x hi, topQ_shiftTopQ hq.pos x hj] at this)]
  rw [sum_congr rfl (g := fun j =>
      ((ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod r)) ^ topR x) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ j)
    (fun j hj => by
      simp only [Finset.mem_coe, mem_range] at hj
      rw [topQ_shiftTopQ hq.pos x hj]
      show (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod q)) ^ j *
          (ZMod.stdAddChar (1 : ZMod r)) ^ topR x = _
      ring),
    ← Finset.mul_sum, (CoarseChar.prim q).geom_sum_eq_zero hq.one_lt, mul_zero]

theorem topMoment_lineR (hr : r.Prime) (x : Sq p q r) :
    topMoment (lineR x) = 0 := by
  unfold topMoment lineR
  rw [sum_image (fun i hi j hj h => by
    simp only [Finset.mem_coe, mem_range] at hi hj
    have := congrArg topR h
    rwa [topR_shiftTopR hr.pos x hi, topR_shiftTopR hr.pos x hj] at this)]
  rw [sum_congr rfl (g := fun k =>
      ((ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod q)) ^ topQ x) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ k)
    (fun k hk => by
      simp only [Finset.mem_coe, mem_range] at hk
      rw [topR_shiftTopR hr.pos x hk]
      show (ZMod.stdAddChar (1 : ZMod p)) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod q)) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r)) ^ k = _
      ring),
    ← Finset.mul_sum, (CoarseChar.prim r).geom_sum_eq_zero hr.one_lt, mul_zero]

theorem topMoment_isTopLine (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {ℓ : Finset (Sq p q r)} (h : IsTopLine ℓ) : topMoment ℓ = 0 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact topMoment_lineP hp x
  · exact topMoment_lineQ hq x
  · exact topMoment_lineR hr x

/-- 不交顶线并。 -/
def LineUnion (S : Finset (Sq p q r)) : Prop :=
  ∃ lines : Finset (Finset (Sq p q r)),
    (∀ ℓ ∈ lines, IsTopLine ℓ) ∧
    ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
    S = lines.biUnion id

theorem topMoment_lineUnion (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {S : Finset (Sq p q r)} (h : LineUnion S) : topMoment S = 0 := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := h
  unfold topMoment
  rw [sum_biUnion hdisj]
  apply sum_eq_zero
  intro ℓ hℓ
  exact topMoment_isTopLine hp hq hr (hline ℓ hℓ)

theorem lineUnion_empty : LineUnion (∅ : Finset (Sq p q r)) :=
  ⟨∅, by simp, by simp, by simp⟩

/-- **贪心线剥离**：任意集分拆为不交顶线并 `L` 与无线残余 `R`，
残余矩与原矩相等（note-214 §1 / note-216 §1 / note-218 §1 基础）。 -/
theorem exists_peeling (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (S : Finset (Sq p q r)) :
    ∃ L R : Finset (Sq p q r), L ⊆ S ∧ R ⊆ S ∧ Disjoint L R ∧ L ∪ R = S ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = topMoment S := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hex : ∃ ℓ : Finset (Sq p q r), IsTopLine ℓ ∧ ℓ ⊆ S
    · obtain ⟨ℓ, hℓ, hℓS⟩ := hex
      have hℓne := nonempty_of_isTopLine hp.pos hq.pos hr.pos hℓ
      have hlt : (S \ ℓ).card < n := by
        rw [← hcard, card_sdiff_of_subset hℓS]
        have h1 : 0 < ℓ.card := card_pos.mpr hℓne
        have h2 : ℓ.card ≤ S.card := card_le_card hℓS
        omega
      obtain ⟨L, R, hLS, hRS, hdisj, hunion, hLU, hRfree, hmoment⟩ :=
        ih (S \ ℓ).card hlt (S \ ℓ) rfl
      have hℓR : Disjoint ℓ R := by
        rw [Finset.disjoint_left]
        intro y hyℓ hyR
        exact (mem_sdiff.mp (hRS hyR)).2 hyℓ
      have hℓL : Disjoint ℓ L := by
        rw [Finset.disjoint_left]
        intro y hyℓ hyL
        exact (mem_sdiff.mp (hLS hyL)).2 hyℓ
      refine ⟨L ∪ ℓ, R, union_subset (subset_trans hLS sdiff_subset) hℓS,
        subset_trans hRS sdiff_subset, ?_, ?_, ?_, hRfree, ?_⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨hdisj, hℓR⟩
      · ext y
        simp only [mem_union]
        constructor
        · rintro ((hy | hy) | hy)
          · exact (mem_sdiff.mp (hLS hy)).1
          · exact hℓS hy
          · exact (mem_sdiff.mp (hRS hy)).1
        · intro hy
          by_cases hyℓ : y ∈ ℓ
          · exact Or.inl (Or.inr hyℓ)
          · have hySℓ : y ∈ S \ ℓ := mem_sdiff.mpr ⟨hy, hyℓ⟩
            rw [← hunion] at hySℓ
            rcases mem_union.mp hySℓ with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
      · obtain ⟨lines, hline, hdisjlines, hLeq⟩ := hLU
        refine ⟨insert ℓ lines, ?_, ?_, ?_⟩
        · intro m hm
          rcases mem_insert.mp hm with rfl | hm
          · exact hℓ
          · exact hline m hm
        · intro m hm m' hm' hne
          simp only [coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hm hm'
          simp only [Function.onFun, id]
          rcases hm with rfl | hm <;> rcases hm' with rfl | hm'
          · exact absurd rfl hne
          · have hmL : m' ⊆ L := by
              rw [hLeq]
              exact subset_biUnion_of_mem id hm'
            exact Disjoint.mono_right hmL hℓL
          · have hmL : m ⊆ L := by
              rw [hLeq]
              exact subset_biUnion_of_mem id hm
            exact (Disjoint.mono_right hmL hℓL).symm
          · exact hdisjlines hm hm' hne
        · simp [biUnion_insert, hLeq, union_comm]
      · rw [hmoment]
        unfold topMoment
        have h := sum_sdiff (f := fun y => (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
          (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
          (ZMod.stdAddChar (1 : ZMod r)) ^ topR y) hℓS
        have hℓ0 : (∑ y ∈ ℓ, (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
            (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
            (ZMod.stdAddChar (1 : ZMod r)) ^ topR y) = 0 :=
          topMoment_isTopLine hp hq hr hℓ
        rw [hℓ0, add_zero] at h
        exact h
    · refine ⟨∅, S, empty_subset S, subset_rfl, by simp, by simp,
        lineUnion_empty, ?_, rfl⟩
      intro ℓ hℓ hℓS
      exact hex ⟨ℓ, hℓ, hℓS⟩

/-- 对面立方剥离二分：满阶差 ⇒ 立方分拆为顶线并与无线残余，残余矩零。
残余空 = 全剥离（note-221 入口），非空 = 循环残余（note-214/220 入口）。 -/
theorem cube_peeling_of_fullPrim {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    ∃ L R : Finset (Sq p q r), L ⊆ cube Y a b c ∧ R ⊆ cube Y a b c ∧
      Disjoint L R ∧ L ∪ R = cube Y a b c ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧ topMoment R = 0 := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hLU, hfree, hmoment⟩ :=
    exists_peeling hp hq hr (cube Y a b c)
  exact ⟨L, R, hL, hR, hdisj, hunion, hLU, hfree,
    hmoment.trans (topMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr
      hs hX ha hb hc)⟩

/-- 整顶 p 线含于 `S` ⇒ `S` 有纯顶 p 比较。 -/
theorem pureTopP_of_lineP_subset {S : Finset (Sq p q r)} (hp : p.Prime)
    {x : Sq p q r} (h : lineP x ⊆ S) : PureTopP S := by
  refine ⟨shiftTopP x 0, h (mem_image.mpr ⟨0, mem_range.mpr hp.pos, rfl⟩),
    shiftTopP x 1, h (mem_image.mpr ⟨1, mem_range.mpr hp.one_lt, rfl⟩),
    rfl, ?_, ?_⟩
  · rw [lowP_shiftTopP hp.pos x hp.pos, lowP_shiftTopP hp.pos x hp.one_lt]
  · rw [topP_shiftTopP hp.pos x hp.pos, topP_shiftTopP hp.pos x hp.one_lt]
    norm_num

theorem pureTopQ_of_lineQ_subset {S : Finset (Sq p q r)} (hq : q.Prime)
    {x : Sq p q r} (h : lineQ x ⊆ S) : PureTopQ S := by
  refine ⟨shiftTopQ x 0, h (mem_image.mpr ⟨0, mem_range.mpr hq.pos, rfl⟩),
    shiftTopQ x 1, h (mem_image.mpr ⟨1, mem_range.mpr hq.one_lt, rfl⟩),
    rfl, rfl, ?_, ?_⟩
  · rw [lowQ_shiftTopQ hq.pos x hq.pos, lowQ_shiftTopQ hq.pos x hq.one_lt]
  · rw [topQ_shiftTopQ hq.pos x hq.pos, topQ_shiftTopQ hq.pos x hq.one_lt]
    norm_num

theorem pureTopR_of_lineR_subset {S : Finset (Sq p q r)} (hr : r.Prime)
    {x : Sq p q r} (h : lineR x ⊆ S) : PureTopR S := by
  refine ⟨shiftTopR x 0, h (mem_image.mpr ⟨0, mem_range.mpr hr.pos, rfl⟩),
    shiftTopR x 1, h (mem_image.mpr ⟨1, mem_range.mpr hr.one_lt, rfl⟩),
    rfl, rfl, ?_, ?_⟩
  · rw [lowR_shiftTopR hr.pos x hr.pos, lowR_shiftTopR hr.pos x hr.one_lt]
  · rw [topR_shiftTopR hr.pos x hr.pos, topR_shiftTopR hr.pos x hr.one_lt]
    norm_num

/-! ## 整顶周期商真谱对（p 轴） -/

/-- 沿 p 轴整顶周期：每个真实点的整条顶线都在集内。 -/
def PeriodP (X : Finset (Sq p q r)) : Prop :=
  ∀ x ∈ X, ∀ i < p, shiftTopP x i ∈ X

/-- 商映射：保留 p 低位与其余坐标（缩小点）。 -/
def quotP (x : Sq p q r) : ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2) :=
  (((lowP x : ℕ) : ZMod p), x.2.1, x.2.2)

/-- 重置映射：保留 p 顶位与其余坐标（缩小点）。 -/
def resetP (y : Sq p q r) : ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2) :=
  (((topP y : ℕ) : ZMod p), y.2.1, y.2.2)

/-- 真实低位片 `Y_s`。 -/
def lowSliceP (Y : Finset (Sq p q r)) (s : ℕ) : Finset (Sq p q r) :=
  Y.filter fun y => lowP y = s

theorem quotP_shiftTopP (hp : 0 < p) (x : Sq p q r) {i : ℕ} (hi : i < p) :
    quotP (shiftTopP x i) = quotP x := by
  unfold quotP
  rw [lowP_shiftTopP hp x hi]
  rfl

theorem lineP_subset_of_periodP {X : Finset (Sq p q r)} (hper : PeriodP X)
    {x : Sq p q r} (hx : x ∈ X) : lineP x ⊆ X := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  exact hper x hx i (mem_range.mp hi)

theorem pureTopP_of_periodP {X : Finset (Sq p q r)} (hp : p.Prime)
    (hX : X.Nonempty) (hper : PeriodP X) : PureTopP X := by
  obtain ⟨x, hx⟩ := hX
  exact pureTopP_of_lineP_subset hp (lineP_subset_of_periodP hper hx)

/-- 周期集的商纤维恰是整条顶线（原点 ↔ 缩小点显式）。 -/
theorem filter_quotP_eq_lineP {X : Finset (Sq p q r)} (hp : 0 < p)
    (hper : PeriodP X) {x : Sq p q r} (hx : x ∈ X) :
    X.filter (fun y => quotP y = quotP x) = lineP x := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyX, hquot⟩ := mem_filter.mp hy
    have hlow : lowP y = lowP x := by
      have h1 := congrArg Prod.fst hquot
      simp only [quotP] at h1
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (lowP_lt hp y),
        ZMod.val_natCast_of_lt (lowP_lt hp x)] at h2
    have hother : y.2 = x.2 := congrArg (Prod.snd : ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (q ^ 2) × ZMod (r ^ 2)) hquot
    refine mem_image.mpr ⟨topP y, mem_range.mpr (topP_lt hp y), ?_⟩
    unfold shiftTopP
    rw [← hlow, ← coordP_eq_cast y]
    exact Prod.ext rfl hother.symm
  · intro hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨hper x hx i hi, quotP_shiftTopP hp x hi⟩

theorem card_eq_card_image_quotP_mul {X : Finset (Sq p q r)} (hp : 0 < p)
    (hper : PeriodP X) : X.card = (X.image quotP).card * p := by
  rw [card_eq_sum_card_fiberwise (s := X) (t := X.image quotP) (f := quotP)
    (fun y hy => mem_image.mpr ⟨y, hy, rfl⟩)]
  rw [sum_congr rfl (g := fun _ => p) (fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    rw [filter_quotP_eq_lineP hp hper hx, card_lineP hp x]),
    sum_const, smul_eq_mul]

/-- 低位片原点恢复：`y = (↑(s + p * topP y), y.2.1, y.2.2)`。 -/
theorem eq_of_mem_lowSliceP {Y : Finset (Sq p q r)} {s : ℕ}
    {y : Sq p q r} (hy : y ∈ lowSliceP Y s) :
    y = (((s + p * topP y : ℕ) : ZMod (p ^ 2)), y.2.1, y.2.2) := by
  obtain ⟨-, hlow⟩ := mem_filter.mp hy
  conv_lhs => rw [← shiftTopP_self y]
  unfold shiftTopP
  rw [hlow]

theorem resetP_injOn_lowSliceP (hp : 0 < p) (Y : Finset (Sq p q r)) (s : ℕ) :
    Set.InjOn resetP (lowSliceP Y s : Set (Sq p q r)) := by
  intro y hy z hz h
  simp only [Finset.mem_coe, lowSliceP, mem_filter] at hy hz
  have htop : topP y = topP z := by
    have h1 := congrArg Prod.fst h
    simp only [resetP] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (topP_lt hp y),
      ZMod.val_natCast_of_lt (topP_lt hp z)] at h2
  have hother : y.2 = z.2 := congrArg (Prod.snd : ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (q ^ 2) × ZMod (r ^ 2)) h
  exact eq_of_low_top (by rw [hy.2, hz.2]) htop
    (by rw [show lowQ y = y.2.1.val % q from rfl, hother]; rfl)
    (by rw [show topQ y = y.2.1.val / q from rfl, hother]; rfl)
    (by rw [show lowR y = y.2.2.val % r from rfl, hother]; rfl)
    (by rw [show topR y = y.2.2.val / r from rfl, hother]; rfl)

/-- Gram 项在商/重置映射下逐项相等（同低位片内）。 -/
theorem gram_term_quotP_resetP {s : ℕ} {y z : Sq p q r}
    (hy : lowP y = s) (hz : lowP z = s) (x : Sq p q r) :
    star (productChar x y) * productChar x z =
      star (productChar (quotP x) (resetP y)) *
        productChar (quotP x) (resetP z) := by
  have hfirst : star (ZMod.stdAddChar (x.1 * y.1)) *
        ZMod.stdAddChar (x.1 * z.1) =
      star (ZMod.stdAddChar (((lowP x : ℕ) : ZMod p) *
          ((topP y : ℕ) : ZMod p))) *
        ZMod.stdAddChar (((lowP x : ℕ) : ZMod p) *
          ((topP z : ℕ) : ZMod p)) := by
    rw [star_stdAddChar_mul]
    have hsub : x.1 * z.1 - x.1 * y.1 =
        x.1 * (((p * topP z : ℕ) : ZMod (p ^ 2))) -
          x.1 * (((p * topP y : ℕ) : ZMod (p ^ 2))) := by
      rw [coordP_eq_cast z, coordP_eq_cast y, hz, hy]
      push_cast
      ring
    rw [hsub, AddChar.map_sub_eq_div,
      mul_comm x.1 (((p * topP z : ℕ) : ZMod (p ^ 2))),
      mul_comm x.1 (((p * topP y : ℕ) : ZMod (p ^ 2))),
      stdAddChar_top_mul, stdAddChar_top_mul]
    rw [← Nat.cast_mul, ← Nat.cast_mul, stdAddChar_natCast_pow,
      stdAddChar_natCast_pow]
    have hstar : star ((ZMod.stdAddChar (1 : ZMod p)) ^ (lowP x * topP y)) =
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (lowP x * topP y))⁻¹ := by
      rw [← stdAddChar_natCast_pow]
      exact eq_inv_of_mul_eq_one_left (star_stdAddChar_mul_self _)
    show (ZMod.stdAddChar (1 : ZMod p)) ^ (topP z * lowP x) /
          (ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * lowP x) =
        star ((ZMod.stdAddChar (1 : ZMod p)) ^ (lowP x * topP y)) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (lowP x * topP z)
    rw [mul_comm (topP z) (lowP x), mul_comm (topP y) (lowP x),
      div_eq_mul_inv, hstar, mul_comm]
  have hgen : ∀ A B C D E F : ℂ,
      star (A * B * C) * (D * E * F) =
        (star A * D) * (star B * E) * (star C * F) := by
    intro A B C D E F
    simp only [star_mul]
    ring
  unfold productChar quotP resetP
  simp only []
  rw [hgen, hgen, hfirst]

/-- **整顶周期商真谱对**（note-222 §2 周期折叠入口）：`X` 沿 p 整顶周期
⇒ 商 `X'` 与每个真实低位片 `Y_s` 的重置像构成普通真谱对；
原点与缩小点由 `quotP` / `resetP` / `eq_of_mem_lowSliceP` 显式对应。
公共补集与提回不在此（见文件头缺失清单）。 -/
theorem spectralPair_quotP_of_periodP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hper : PeriodP X) {s : ℕ} (hslt : s < p) :
    IsSpectralPair (X.image quotP) ((lowSliceP Y s).image resetP) ∧
      X.card = (X.image quotP).card * p ∧
      Y.card = p * (lowSliceP Y s).card ∧
      (lowSliceP Y s).card = (X.image quotP).card := by
  classical
  have hcardX := card_eq_card_image_quotP_mul hp.pos hper
  have huni : ∀ a < p, ∀ b < p, (Y.filter fun y => lowP y = a).card =
      (Y.filter fun y => lowP y = b).card :=
    fun a ha b hb => lowP_card_eq_of_pureTopP hp hs
      (pureTopP_of_periodP hp hX hper) ha hb
  have hcardY : Y.card = p * (lowSliceP Y s).card := by
    rw [card_eq_sum_lowP hp.pos Y,
      sum_congr rfl (g := fun _ => (lowSliceP Y s).card)
        (fun i hi => huni i (mem_range.mp hi) s hslt),
      sum_const, card_range, smul_eq_mul]
  have hslice : (lowSliceP Y s).card = (X.image quotP).card := by
    apply Nat.mul_right_cancel (m := p) hp.pos
    rw [mul_comm _ p, ← hcardY, ← hs.card_eq, hcardX]
  refine ⟨⟨?_, ?_⟩, hcardX, hcardY, hslice⟩
  · rw [card_image_of_injOn (resetP_injOn_lowSliceP hp.pos Y s), hslice]
  · intro u hu v hv hne
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    obtain ⟨hyY, hylow⟩ := mem_filter.mp hy
    obtain ⟨hzY, hzlow⟩ := mem_filter.mp hz
    have hyz : y ≠ z := fun e => hne (by rw [e])
    have hgram0 : Selector.gram productChar X y z = 0 :=
      hs.orthogonal y hyY z hzY hyz
    have hfiber : ∀ x' ∈ X.image quotP,
        (X.filter fun x => quotP x = x').card = p := by
      intro x' hx'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
      rw [filter_quotP_eq_lineP hp.pos hper hx, card_lineP hp.pos x]
    have hsum : (p : ℂ) * Selector.gram productChar (X.image quotP)
        (resetP y) (resetP z) = 0 := by
      rw [← hgram0]
      unfold Selector.gram
      rw [Finset.mul_sum,
        ← sum_fiberwise_of_maps_to (s := X) (t := X.image quotP) (g := quotP)
          (f := fun x => star (productChar x y) * productChar x z)
          (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩)]
      apply sum_congr rfl
      intro x' hx'
      rw [sum_congr rfl (g := fun _ =>
          star (productChar x' (resetP y)) * productChar x' (resetP z))
        (fun x hx => by
          have hterm := gram_term_quotP_resetP hylow hzlow x
          rw [(mem_filter.mp hx).2] at hterm
          exact hterm),
        sum_const, hfiber x' hx', nsmul_eq_mul]
    exact (mul_eq_zero.mp hsum).resolve_left
      (by exact_mod_cast hp.pos.ne')

/-! ## 恰一侧：低位星形对面的局部结论 -/

/-- 低位星形（中心已平移到 0）：每点至少两低位为中心标签。 -/
def LowStar (Y : Finset (Sq p q r)) : Prop :=
  ∀ y ∈ Y, (lowP y = 0 ∧ lowQ y = 0) ∨ (lowP y = 0 ∧ lowR y = 0) ∨
    (lowQ y = 0 ∧ lowR y = 0)

/-- 完整低位星形：三臂每个非中心标签都真实出现。 -/
def FullLowStar (Y : Finset (Sq p q r)) : Prop :=
  LowStar Y ∧
    (∀ a < p, a ≠ 0 → ∃ y ∈ Y, lowP y = a ∧ lowQ y = 0 ∧ lowR y = 0) ∧
    (∀ b < q, b ≠ 0 → ∃ y ∈ Y, lowP y = 0 ∧ lowQ y = b ∧ lowR y = 0) ∧
    (∀ c < r, c ≠ 0 → ∃ y ∈ Y, lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = c)

def armP (Y : Finset (Sq p q r)) : Finset (Sq p q r) :=
  Y.filter fun y => lowQ y = 0 ∧ lowR y = 0 ∧ lowP y ≠ 0

def armQ (Y : Finset (Sq p q r)) : Finset (Sq p q r) :=
  Y.filter fun y => lowP y = 0 ∧ lowR y = 0 ∧ lowQ y ≠ 0

def armR (Y : Finset (Sq p q r)) : Finset (Sq p q r) :=
  Y.filter fun y => lowP y = 0 ∧ lowQ y = 0 ∧ lowR y ≠ 0

/-- 中心立方（低位全中心标签的真实点）。 -/
def centerCube (Y : Finset (Sq p q r)) : Finset (Sq p q r) := cube Y 0 0 0

/-- 星形一侧无满阶差（任意两低位三元组必共享一坐标）。 -/
theorem not_fullPrim_of_lowStar {Y : Finset (Sq p q r)} (hY : LowStar Y) :
    ¬ FullPrimPair Y := by
  rintro ⟨x, hx, x', hx', h1, h2, h3⟩
  rcases hY x hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases hY x' hx' with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;> simp_all

/-- 中心立方剥离二分（note-218 §1 / 220 / 221 入口）：对面满阶差 ⇒
中心立方分拆为顶线并与无线残余，残余矩零。 -/
theorem centerCube_peeling_of_fullPrim {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X) :
    ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧ R ⊆ centerCube Y ∧
      Disjoint L R ∧ L ∪ R = centerCube Y ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 :=
  cube_peeling_of_fullPrim hp hq hr hpq hpr hqr hs hX hp.pos hq.pos hr.pos

/-- 星形低位 p 中心片计数 = 中心立方 + q 臂 + r 臂（不交分解）。 -/
theorem lowP_zero_card_eq_of_lowStar {Y : Finset (Sq p q r)}
    (hY : LowStar Y) :
    (Y.filter fun y => lowP y = 0).card =
      (centerCube Y).card + (armQ Y).card + (armR Y).card := by
  classical
  have heq : (Y.filter fun y => lowP y = 0) =
      centerCube Y ∪ armQ Y ∪ armR Y := by
    ext y
    simp only [mem_filter, mem_union, centerCube, cube, armQ, armR]
    constructor
    · rintro ⟨hyY, hlowP⟩
      rcases hY y hyY with ⟨-, hQ⟩ | ⟨-, hR⟩ | ⟨hQ, hR⟩
      · by_cases hR : lowR y = 0
        · exact Or.inl (Or.inl ⟨hyY, hlowP, hQ, hR⟩)
        · exact Or.inr ⟨hyY, hlowP, hQ, hR⟩
      · by_cases hQ : lowQ y = 0
        · exact Or.inl (Or.inl ⟨hyY, hlowP, hQ, hR⟩)
        · exact Or.inl (Or.inr ⟨hyY, hlowP, hR, hQ⟩)
      · exact Or.inl (Or.inl ⟨hyY, hlowP, hQ, hR⟩)
    · rintro ((⟨hyY, hlowP, -, -⟩ | ⟨hyY, hlowP, -, -⟩) | ⟨hyY, hlowP, -, -⟩)
      · exact ⟨hyY, hlowP⟩
      · exact ⟨hyY, hlowP⟩
      · exact ⟨hyY, hlowP⟩
  have hd1 : Disjoint (centerCube Y) (armQ Y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨-, -, hQ, -⟩ := mem_filter.mp hy
    obtain ⟨-, -, -, hQ'⟩ := mem_filter.mp hy'
    exact hQ' hQ
  have hd2 : Disjoint (centerCube Y ∪ armQ Y) (armR Y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨-, -, -, hR'⟩ := mem_filter.mp hy'
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨-, -, -, hR⟩ := mem_filter.mp hy
      exact hR' hR
    · obtain ⟨-, -, hR, -⟩ := mem_filter.mp hy
      exact hR' hR
  rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]

/-- 星形 + 纯顶 p 比较 ⇒ p 臂计数 = (p-1) × 中心片计数
（每非中心低位片与中心片等大且恰是臂的一部分）。 -/
theorem armP_card_eq_of_lowStar_pureTopP {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hPure : PureTopP X) :
    (armP Y).card = (p - 1) * (Y.filter fun y => lowP y = 0).card := by
  classical
  have hslice : ∀ a : ℕ, a < p → a ≠ 0 →
      (armP Y).filter (fun y => lowP y = a) = Y.filter (fun y => lowP y = a) := by
    intro a _ ha0
    ext y
    simp only [armP, mem_filter]
    constructor
    · rintro ⟨⟨hyY, -, -, -⟩, hlow⟩
      exact ⟨hyY, hlow⟩
    · rintro ⟨hyY, hlow⟩
      refine ⟨⟨hyY, ?_, ?_, by rw [hlow]; exact ha0⟩, hlow⟩
      · rcases hY y hyY with ⟨hP, -⟩ | ⟨hP, -⟩ | ⟨hQ, -⟩
        · exact absurd (hlow ▸ hP) ha0
        · exact absurd (hlow ▸ hP) ha0
        · exact hQ
      · rcases hY y hyY with ⟨hP, -⟩ | ⟨hP, -⟩ | ⟨-, hR⟩
        · exact absurd (hlow ▸ hP) ha0
        · exact absurd (hlow ▸ hP) ha0
        · exact hR
  have hcard : (armP Y).card =
      ∑ i ∈ range p, ((armP Y).filter fun y => lowP y = i).card :=
    card_eq_sum_card_fiberwise (fun y _ => mem_range.mpr (lowP_lt hp.pos y))
  rw [hcard, ← sum_erase_add _ _ (mem_range.mpr hp.pos)]
  have h0 : ((armP Y).filter fun y => lowP y = 0).card = 0 := by
    rw [card_eq_zero]
    ext y
    simp only [armP, mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨-, -, -, hne⟩, hlow⟩
    exact hne hlow
  rw [h0, add_zero,
    sum_congr rfl (g := fun _ => (Y.filter fun y => lowP y = 0).card)
      (fun i hi => by
        rw [mem_erase, mem_range] at hi
        rw [hslice i hi.2 hi.1]
        exact lowP_card_eq_of_pureTopP hp hs hPure hi.2 hp.pos),
    sum_const, card_erase_of_mem (mem_range.mpr hp.pos), card_range,
    smul_eq_mul]

/-- **恰一侧局部结论组装**（note-222 §3 输入侧）：`X` 有满阶差与纯顶 p
比较、`Y` 为完整低位星形时，`Y` 无满阶差、低位 p 均匀、PureZero、
`p ∣ N`、中心立方剥离二分、臂/中心计数方程。周期结论本体
（note-217/218）不在此，见 `exactlyOne_period_fold` 的显式输入。 -/
theorem exactlyOne_local {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hPure : PureTopP X) :
    ¬ FullPrimPair Y ∧
    (∀ a < p, ∀ b < p, (Y.filter fun y => lowP y = a).card =
      (Y.filter fun y => lowP y = b).card) ∧
    CRTBox.PureZero (p := p) (q := q) (r := r) (A := 2) (B := 2) (C := 2)
      Y 0 1 ∧
    p ∣ X.card ∧
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧ R ⊆ centerCube Y ∧
      Disjoint L R ∧ L ∪ R = centerCube Y ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0) ∧
    (Y.filter fun y => lowP y = 0).card =
      (centerCube Y).card + (armQ Y).card + (armR Y).card ∧
    (armP Y).card = (p - 1) * (Y.filter fun y => lowP y = 0).card :=
  ⟨not_fullPrim_of_lowStar hY.1,
   fun a ha b hb => lowP_card_eq_of_pureTopP hp hs hPure ha hb,
   pureZeroP_of_pureTopP hp hs hPure,
   dvd_card_of_pureTopP hp hs hPure,
   centerCube_peeling_of_fullPrim hp hq hr hpq hpr hqr hs hX,
   lowP_zero_card_eq_of_lowStar hY.1,
   armP_card_eq_of_lowStar_pureTopP hp hs hY.1 hPure⟩

/-- **恰一侧条件组装**：周期结论 `PeriodP X` 作为显式输入
（note-217 无中心 / note-218 正中心本体的输出，本文件未证）时，
接周期商真谱对。输入未证部分不冒充闭合。 -/
theorem exactlyOne_period_fold {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hper : PeriodP X) {s : ℕ} (hslt : s < p) :
    IsSpectralPair (X.image quotP) ((lowSliceP Y s).image resetP) ∧
      X.card = (X.image quotP).card * p ∧
      Y.card = p * (lowSliceP Y s).card ∧
      (lowSliceP Y s).card = (X.image quotP).card := by
  obtain ⟨x, hx, -⟩ := hX
  exact spectralPair_quotP_of_periodP hp hs ⟨x, hx⟩ hper hslt

/-! ## 双方有满阶差：局部结论组装 -/

/-- **双方局部结论**（note-216 §1 输入侧）：两岸每立方矩零且可剥离为
顶线并 + 无线残余（残余矩零）。`J` 集交叠的共指标 `p^2 ∣ N`、
交叉线楔（note-215）与二元开关（note-216 §2）未在此，见文件头。 -/
theorem bothFull_local {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X) (hY : FullPrimPair Y) :
    (∀ a < p, ∀ b < q, ∀ c < r,
      topMoment (cube Y a b c) = 0 ∧ topMoment (cube X a b c) = 0) ∧
    (∀ a < p, ∀ b < q, ∀ c < r,
      ∃ L R : Finset (Sq p q r), L ⊆ cube Y a b c ∧ R ⊆ cube Y a b c ∧
        Disjoint L R ∧ L ∪ R = cube Y a b c ∧ LineUnion L ∧
        (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
        topMoment R = 0) ∧
    (∀ a < p, ∀ b < q, ∀ c < r,
      ∃ L R : Finset (Sq p q r), L ⊆ cube X a b c ∧ R ⊆ cube X a b c ∧
        Disjoint L R ∧ L ∪ R = cube X a b c ∧ LineUnion L ∧
        (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
        topMoment R = 0) :=
  ⟨fun a ha b hb c hc =>
     topMoment_cubes_eq_zero_of_both_fullPrim hp hq hr hpq hpr hqr hs hX hY
       ha hb hc,
   fun a ha b hb c hc =>
     cube_peeling_of_fullPrim hp hq hr hpq hpr hqr hs hX ha hb hc,
   fun a ha b hb c hc =>
     cube_peeling_of_fullPrim hp hq hr hpq hpr hqr hs.symm hY ha hb hc⟩

/-- 共同纯顶轴 ⇒ 该素数整除点数（`p^2 ∣ N` 的共指标加强未证，见文件头）。 -/
theorem dvd_card_of_common_pureTop {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hQY : PureTopQ Y)
    (hRX : PureTopR X) (hRY : PureTopR Y) :
    p ∣ X.card ∧ q ∣ X.card ∧ r ∣ X.card ∧
      p ∣ Y.card ∧ q ∣ Y.card ∧ r ∣ Y.card :=
  ⟨dvd_card_of_pureTopP hp hs hPX, dvd_card_of_pureTopQ hq hs hQX,
   dvd_card_of_pureTopR hr hs hRX, dvd_card_of_pureTopP hp hs.symm hPY,
   dvd_card_of_pureTopQ hq hs.symm hQY, dvd_card_of_pureTopR hr hs.symm hRY⟩

/-! ## 正例（含 2）：一维顶线/低位谱对与乘积 -/

/-- 一维平方谱对：顶线 `{0,p,2p,…}` 对低位 `{0,1,…,p-1}`。 -/
theorem spectralTable_topLine_low {p : ℕ} [NeZero p] (hp : p.Prime) :
    IsSpectralTable (fun x y : ZMod (p ^ 2) => ZMod.stdAddChar (x * y))
      ((range p).image fun i => ((p * i : ℕ) : ZMod (p ^ 2)))
      ((range p).image fun j => ((j : ℕ) : ZMod (p ^ 2))) := by
  classical
  have hinj1 : Set.InjOn (fun i => ((p * i : ℕ) : ZMod (p ^ 2))) (range p) := by
    intro i hi j hj h
    simp only [Finset.mem_coe, mem_range] at hi hj
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by nlinarith [hp.pos]),
      ZMod.val_natCast_of_lt (by nlinarith [hp.pos])] at hval
    exact Nat.mul_left_cancel hp.pos hval
  have hinj2 : Set.InjOn (fun j => ((j : ℕ) : ZMod (p ^ 2))) (range p) := by
    intro i hi j hj h
    simp only [Finset.mem_coe, mem_range] at hi hj
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by nlinarith [hp.pos]),
      ZMod.val_natCast_of_lt (by nlinarith [hp.pos])] at hval
  refine ⟨by rw [card_image_of_injOn hinj1, card_image_of_injOn hinj2], ?_⟩
  intro u hu v hv hne
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
  obtain ⟨j', hj', rfl⟩ := mem_image.mp hv
  rw [mem_range] at hj hj'
  have hjj : j ≠ j' := fun e => hne (by rw [e])
  have hterm : ∀ i : ℕ, star (ZMod.stdAddChar
        (((p * i : ℕ) : ZMod (p ^ 2)) * ((j : ℕ) : ZMod (p ^ 2)))) *
        ZMod.stdAddChar (((p * i : ℕ) : ZMod (p ^ 2)) *
          ((j' : ℕ) : ZMod (p ^ 2))) =
      ((ZMod.stdAddChar (1 : ZMod p)) ^ j' *
        ((ZMod.stdAddChar (1 : ZMod p)) ^ j)⁻¹) ^ i := by
    intro i
    have hchar : ∀ t : ℕ, ZMod.stdAddChar
        (((p * i : ℕ) : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2))) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (i * t) := by
      intro t
      rw [← Nat.cast_mul, show p * i * t = p * (i * t) by ring,
        stdAddChar_natCast_pow, pow_mul, zeta_sq_pow]
    rw [hchar j, hchar j', ← stdAddChar_natCast_pow,
      eq_inv_of_mul_eq_one_left (star_stdAddChar_mul_self _),
      stdAddChar_natCast_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul,
      mul_comm j' i, mul_comm j i, mul_comm]
  unfold Selector.gram
  rw [sum_image (fun i hi k hk h => hinj1 (by simpa using hi) (by simpa using hk) h),
    sum_congr rfl (fun i _ => hterm i)]
  set ω := (ZMod.stdAddChar (1 : ZMod p)) ^ j' *
    ((ZMod.stdAddChar (1 : ZMod p)) ^ j)⁻¹ with hωdef
  have hωp : ω ^ p = 1 := by
    rw [hωdef, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j' p,
      mul_comm j p, pow_mul, pow_mul, (CoarseChar.prim p).pow_eq_one,
      one_pow, one_pow, inv_one, mul_one]
  have hω1 : ω ≠ 1 := by
    intro hω
    apply hjj
    have heq : (ZMod.stdAddChar (1 : ZMod p)) ^ j' =
        (ZMod.stdAddChar (1 : ZMod p)) ^ j := by
      have := congrArg (· * (ZMod.stdAddChar (1 : ZMod p)) ^ j) hω
      simpa [hωdef, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero j (stdAddChar_ne_zero (1 : ZMod p)))]
        using this
    exact ((CoarseChar.prim p).pow_inj hj' hj heq).symm
  have hgeom := geom_sum_mul ω p
  rw [hωp] at hgeom
  have : (∑ i ∈ range p, ω ^ i) * (ω - 1) = 0 := by
    rw [hgeom]; simp
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hω1)

theorem spectralTable_singleton {n : ℕ} [NeZero n] (a : ZMod n) :
    IsSpectralTable (fun x y : ZMod n => ZMod.stdAddChar (x * y)) {a} {a} :=
  ⟨rfl, by
    intro y hy z hz hne
    rw [mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hne⟩

/-- 三轴乘积谱对（Gram 因子分解）。 -/
theorem spectralPair_product {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {X1 Y1 : Finset (ZMod m)} {X2 Y2 : Finset (ZMod n)}
    {X3 Y3 : Finset (ZMod k)}
    (h1 : IsSpectralTable (fun x y => ZMod.stdAddChar (x * y)) X1 Y1)
    (h2 : IsSpectralTable (fun x y => ZMod.stdAddChar (x * y)) X2 Y2)
    (h3 : IsSpectralTable (fun x y => ZMod.stdAddChar (x * y)) X3 Y3) :
    IsSpectralPair (X1.product (X2.product X3))
      (Y1.product (Y2.product Y3)) := by
  classical
  refine ⟨by
    show #(X1 ×ˢ (X2 ×ˢ X3)) = #(Y1 ×ˢ (Y2 ×ˢ Y3))
    rw [card_product, card_product, card_product, card_product,
      h1.card_eq, h2.card_eq, h3.card_eq], ?_⟩
  intro u hu v hv hne
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨hu1, hu23⟩ := mem_product.mp hu
  obtain ⟨hu2, hu3⟩ := mem_product.mp hu23
  obtain ⟨hv1, hv23⟩ := mem_product.mp hv
  obtain ⟨hv2, hv3⟩ := mem_product.mp hv23
  have hgen : ∀ A B C D E F : ℂ,
      star (A * B * C) * (D * E * F) =
        (star A * D) * ((star B * E) * (star C * F)) := by
    intro A B C D E F
    simp only [star_mul]
    ring
  have hgram : Selector.gram productChar (X1.product (X2.product X3)) (u1, u2, u3) (v1, v2, v3) =
      (Selector.gram (fun x y => ZMod.stdAddChar (x * y)) X1 u1 v1) *
        ((Selector.gram (fun x y => ZMod.stdAddChar (x * y)) X2 u2 v2) *
          (Selector.gram (fun x y => ZMod.stdAddChar (x * y)) X3 u3 v3)) := by
    unfold Selector.gram productChar
    simp only [Finset.product_eq_sprod]
    rw [sum_product]
    rw [sum_congr rfl (g := fun x1 =>
        (star (ZMod.stdAddChar (x1 * u1)) * ZMod.stdAddChar (x1 * v1)) *
          ((∑ x2 ∈ X2, star (ZMod.stdAddChar (x2 * u2)) *
              ZMod.stdAddChar (x2 * v2)) *
            (∑ x3 ∈ X3, star (ZMod.stdAddChar (x3 * u3)) *
              ZMod.stdAddChar (x3 * v3))))
      (fun x1 _ => by
        have hfactor : ∀ (A : ℂ) (B : ZMod n → ℂ) (C : ZMod k → ℂ),
            (∑ x2 ∈ X2, ∑ x3 ∈ X3, A * (B x2 * C x3)) =
              A * ((∑ x2 ∈ X2, B x2) * (∑ x3 ∈ X3, C x3)) := by
          intro A B C
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply sum_congr rfl
          intro x2 _
          rw [Finset.mul_sum]
        simp only [Finset.product_eq_sprod]
        rw [sum_product]
        trans (∑ x2 ∈ X2, ∑ x3 ∈ X3,
          (star (ZMod.stdAddChar (x1 * u1)) * ZMod.stdAddChar (x1 * v1)) *
            ((star (ZMod.stdAddChar (x2 * u2)) * ZMod.stdAddChar (x2 * v2)) *
              (star (ZMod.stdAddChar (x3 * u3)) *
                ZMod.stdAddChar (x3 * v3))))
        · apply sum_congr rfl
          intro x2 _
          apply sum_congr rfl
          intro x3 _
          exact hgen _ _ _ _ _ _
        · exact hfactor _ _ _)]
    rw [← Finset.sum_mul]
  rw [hgram]
  by_cases h1' : u1 = v1
  · by_cases h2' : u2 = v2
    · have h3' : u3 ≠ v3 := by
        intro e
        apply hne
        exact Prod.ext h1' (Prod.ext h2' e)
      rw [h3.orthogonal u3 hu3 v3 hv3 h3', mul_zero, mul_zero]
    · rw [h2.orthogonal u2 hu2 v2 hv2 h2', zero_mul, mul_zero]
  · rw [h1.orthogonal u1 hu1 v1 hv1 h1', zero_mul]

/-! ## 例一（含 2）：整顶周期折叠真经新入口 -/

/-- 例一数据岸：p=2 顶线 × 单点 × 单点（`Sq 2 3 5`）。 -/
def exPerX : Finset (Sq 2 3 5) :=
  ((range 2).image fun i => ((2 * i : ℕ) : ZMod (2 ^ 2))).product
    (({0} : Finset (ZMod (3 ^ 2))).product ({0} : Finset (ZMod (5 ^ 2))))

/-- 例一频率岸：p=2 低位 × 单点 × 单点。 -/
def exPerY : Finset (Sq 2 3 5) :=
  ((range 2).image fun j => ((j : ℕ) : ZMod (2 ^ 2))).product
    (({0} : Finset (ZMod (3 ^ 2))).product ({0} : Finset (ZMod (5 ^ 2))))

theorem exPer_spectral : IsSpectralPair exPerX exPerY :=
  spectralPair_product (spectralTable_topLine_low (by decide))
    (spectralTable_singleton 0) (spectralTable_singleton 0)

theorem exPer_period : PeriodP exPerX := by
  intro x hx i hi
  obtain ⟨hx1, hx23⟩ := mem_product.mp hx
  obtain ⟨j, hj, hjx⟩ := mem_image.mp hx1
  rw [mem_range] at hj
  have hlow : lowP x = 0 := by
    unfold lowP
    rw [← hjx, ZMod.val_natCast_of_lt (by omega)]
    omega
  refine mem_product.mpr ⟨mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩, hx23⟩
  unfold shiftTopP
  simp only
  rw [hlow]
  simp

theorem exPer_nonempty : exPerX.Nonempty := by
  refine ⟨(((2 * 0 : ℕ) : ZMod (2 ^ 2)), 0, 0), ?_⟩
  exact mem_product.mpr ⟨mem_image.mpr ⟨0, mem_range.mpr (by decide), rfl⟩,
    mem_product.mpr ⟨mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩⟩

/-- 例一真经周期商入口（两个低位片 s=0,1）+ 纯顶均匀/PureZero。 -/
theorem example_period_fold :
    (IsSpectralPair (exPerX.image quotP) ((lowSliceP exPerY 0).image resetP) ∧
      exPerX.card = (exPerX.image quotP).card * 2 ∧
      exPerY.card = 2 * (lowSliceP exPerY 0).card ∧
      (lowSliceP exPerY 0).card = (exPerX.image quotP).card) ∧
    (IsSpectralPair (exPerX.image quotP) ((lowSliceP exPerY 1).image resetP) ∧
      exPerX.card = (exPerX.image quotP).card * 2 ∧
      exPerY.card = 2 * (lowSliceP exPerY 1).card ∧
      (lowSliceP exPerY 1).card = (exPerX.image quotP).card) ∧
    PureTopP exPerX ∧
    CRTBox.PureZero (p := 2) (q := 3) (r := 5) (A := 2) (B := 2) (C := 2)
      exPerY 0 1 := by
  have hPure : PureTopP exPerX :=
    pureTopP_of_periodP (by decide) exPer_nonempty exPer_period
  exact ⟨spectralPair_quotP_of_periodP (by decide) exPer_spectral
      exPer_nonempty exPer_period (by decide),
    spectralPair_quotP_of_periodP (by decide) exPer_spectral
      exPer_nonempty exPer_period (by decide),
    hPure, pureZeroP_of_pureTopP (by decide) exPer_spectral hPure⟩

/-! ## 例二（含 2）：满阶差立方矩真经新入口 -/

/-- 例二数据岸：三轴低位乘积（`Sq 2 3 5`，30 点）。 -/
def exFullX : Finset (Sq 2 3 5) :=
  ((range 2).image fun j => ((j : ℕ) : ZMod (2 ^ 2))).product
    (((range 3).image fun j => ((j : ℕ) : ZMod (3 ^ 2))).product
      ((range 5).image fun j => ((j : ℕ) : ZMod (5 ^ 2))))

/-- 例二频率岸：三轴顶线乘积。 -/
def exFullY : Finset (Sq 2 3 5) :=
  ((range 2).image fun i => ((2 * i : ℕ) : ZMod (2 ^ 2))).product
    (((range 3).image fun i => ((3 * i : ℕ) : ZMod (3 ^ 2))).product
      ((range 5).image fun i => ((5 * i : ℕ) : ZMod (5 ^ 2))))

theorem exFull_spectral : IsSpectralPair exFullX exFullY :=
  (spectralPair_product (spectralTable_topLine_low (by decide))
    (spectralTable_topLine_low (by decide))
    (spectralTable_topLine_low (by decide))).symm

theorem exFull_fullPrim : FullPrimPair exFullX := by
  refine ⟨(0, 0, 0), ?_, (1, 1, 1), ?_, by decide, by decide, by decide⟩
  · exact mem_product.mpr
      ⟨mem_image.mpr ⟨0, mem_range.mpr (by decide), by simp⟩,
       mem_product.mpr
        ⟨mem_image.mpr ⟨0, mem_range.mpr (by decide), by simp⟩,
         mem_image.mpr ⟨0, mem_range.mpr (by decide), by simp⟩⟩⟩
  · exact mem_product.mpr
      ⟨mem_image.mpr ⟨1, mem_range.mpr (by decide), by simp⟩,
       mem_product.mpr
        ⟨mem_image.mpr ⟨1, mem_range.mpr (by decide), by simp⟩,
         mem_image.mpr ⟨1, mem_range.mpr (by decide), by simp⟩⟩⟩

/-- 例二真经满阶差立方矩 + 剥离入口（中心立方与一般立方）。 -/
theorem example_fullPrim_cube :
    topMoment (cube exFullY 0 0 0) = 0 ∧
    (∀ a < 2, ∀ b < 3, ∀ c < 5, topMoment (cube exFullY a b c) = 0) ∧
    (∃ L R : Finset (Sq 2 3 5), L ⊆ cube exFullY 0 0 0 ∧
      R ⊆ cube exFullY 0 0 0 ∧ Disjoint L R ∧ L ∪ R = cube exFullY 0 0 0 ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0) := by
  refine ⟨topMoment_cube_eq_zero_of_fullPrim (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      exFull_spectral exFull_fullPrim (by decide) (by decide)
      (by decide),
    fun a ha b hb c hc =>
      topMoment_cube_eq_zero_of_fullPrim (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        exFull_spectral exFull_fullPrim ha hb hc,
    cube_peeling_of_fullPrim (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      exFull_spectral exFull_fullPrim (by decide) (by decide)
      (by decide)⟩

/-! ## 验收：签名与公理 -/

#check @topMoment_cube_eq_zero_of_fullPrim
#check @topMoment_cubes_eq_zero_of_both_fullPrim
#check @lowP_card_eq_of_pureTopP
#check @lowQ_card_eq_of_pureTopQ
#check @lowR_card_eq_of_pureTopR
#check @pureZeroP_of_pureTopP
#check @exists_peeling
#check @cube_peeling_of_fullPrim
#check @spectralPair_quotP_of_periodP
#check @exactlyOne_local
#check @exactlyOne_period_fold
#check @bothFull_local
#check @example_period_fold
#check @example_fullPrim_cube

#print axioms topMoment_cube_eq_zero_of_fullPrim
#print axioms lowP_card_eq_of_pureTopP
#print axioms pureZeroP_of_pureTopP
#print axioms exists_peeling
#print axioms cube_peeling_of_fullPrim
#print axioms spectralPair_quotP_of_periodP
#print axioms exactlyOne_local
#print axioms exactlyOne_period_fold
#print axioms bothFull_local
#print axioms example_period_fold
#print axioms example_fullPrim_cube

end PaqBRC.SquareBranches
