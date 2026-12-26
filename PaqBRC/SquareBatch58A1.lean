module

public import PaqBRC.SquareBatch57A

@[expose] public section

/-!
# 三平方 batch58 项 58A 子路1：exotic 模式的指数排除

派单：batch58 58A 子路1。本文件只新增模块，不改根 import、
不改仓库/其他文件。消费 57A 六元分类
（`SquareBatch57A.six_classification` / `shore_six_pattern` /
`IsExoticPattern`）、56A 循环谱对接口
（`IsCyclicSpectralPair` / `cycChar` / `example36_both_periods`）、
55A `shoreChar` 与 `star_mul_productChar55` 正交用法。

## 已真证

1. **指数排除本体**（`not_exotic_of_pow_eq_one`）：六元多重集
   `S` 的每个元素满足 `z ^ M = 1` 且 `5 ∤ M` 时，`S` 不是
   exotic。论证取 exotic 中的相邻两元 `aθ, aθ²`：比值即 `θ`
   本身（`(aθ²) = (aθ) * θ`），故 `θ ^ M = 1`；又 `θ⁵ = 1`、
   `θ ≠ 1` 迫使 `θ` 的阶为 5，于是 `5 ∣ M`，矛盾。
   同法排除五边形（`not_pentagon_of_pow_eq_one`，取 `a, aθ`）。
   合并 57A 分类得可用形 `six_classification_no_exotic`：
   六元消失 + 元素阶整除 `M` + `5 ∤ M` ⇒ 三对对径 / 两三角形。
2. **循环谱对**（`shore_six_pattern_no_exotic`）：`5 ∤ N` 时
   六点岸在伙伴非零差处的字符值模式只有对径对 / 两三角形
   （消费 57A `shore_six_pattern`，字符值 `^N = 1`）。
3. **乘积群 / Red**（`product_six_pattern_no_exotic`、
   `shoreChar_six_pattern_no_exotic` 及 Red 特化
   `red23_six_pattern_no_exotic`、
   `red23_shoreChar_six_pattern_no_exotic`）：`Red 2 3 p`
   （`= ZMod 4 × ZMod 9 × ZMod p`）六点岸、真实谱伙伴，
   `p` 素数且 `p ≠ 5` 时，伙伴差字符值（`productChar` 形与
   55A `shoreChar` 形）模式只有对径对 / 两三角形。指数取
   `M = 4 * 9 * p = 36p`，`5 ∤ 36p` 由 `p` 素、`p ≠ 5` 得。
4. **真例**：N=36 双周期谱对消费
   （`example36_pattern_no_exotic`，`5 ∤ 36`）；
   exotic 真例元素阶整除 30（`example_exotic_pow_thirty`），
   说明 `5 ∤ M` 假设不可去掉（`5 ∣ 30` 时 exotic 真出现）。

## 残余登记（未证，不冒充）

* `p = 5`（及一般 `5 ∣ N` / `5 ∣ M`）时 exotic **未排除**：
  本文件的比值论证在 `5 ∣ M` 时无矛盾，exotic 真例存在。
* Bell 周期二分（Thm 10.11：伙伴有周期 N/2 或 N/3）、
  一致纯阶标记（Thm 10.13）、补集 `B(α,β)` 证书存在性
  （Thm 10.14）均未证；本文件只把 exotic 一支从模式分类中
  删去，不推出周期性/标记/证书。
* 故 primitive 六点共补集本体与 Odd23 基数 6 无条件替换
  仍未闭合，残余 `{6, 3p, 6p}` 不变；顶层双向仍条件，
  不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch58A1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch57A

/-! ## §1 指数排除本体 -/

/-- 无 exotic 的六元模式：三对对径 / 两三角形
（57A `six_classification` 的前两支）。 -/
abbrev SixPatternNoExotic (S : Multiset ℂ) : Prop :=
  (∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
    ∧ S = {a, -a, b, -b, c, -c})
  ∨ (∃ a b θ1 θ2 : ℂ, a ≠ 0 ∧ b ≠ 0
    ∧ θ1 ^ 2 + θ1 + 1 = 0 ∧ θ2 ^ 2 + θ2 + 1 = 0
    ∧ S = {a, a * θ1, a * θ1 ^ 2, b, b * θ2, b * θ2 ^ 2})

/-- 本原五次根的阶为 5：`θ⁵ = 1`、`θ ≠ 1`、`θ ^ M = 1`
⇒ `5 ∣ M`。 -/
theorem five_dvd_of_pow_eq_one {θ : ℂ} {M : ℕ}
    (h5 : θ ^ 5 = 1) (hθ : θ ≠ 1) (hM : θ ^ M = 1) :
    5 ∣ M := by
  have hdvd5 : orderOf θ ∣ 5 :=
    orderOf_dvd_iff_pow_eq_one.mpr h5
  have hord : orderOf θ = 5 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd5
      with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hθ
    · exact h
  rw [← hord]
  exact orderOf_dvd_iff_pow_eq_one.mpr hM

/-- **exotic 指数排除**：元素皆满足 `z ^ M = 1` 且 `5 ∤ M`
⇒ 非 exotic。取相邻两元 `aθ, aθ²`，比值为 `θ`。 -/
theorem not_exotic_of_pow_eq_one {S : Multiset ℂ} {M : ℕ}
    (hpow : ∀ z ∈ S, z ^ M = 1) (h5 : ¬ 5 ∣ M) :
    ¬ IsExoticPattern S := by
  rintro ⟨a, θ, _ha, hθ5, hθ1, hSeq⟩
  have h1 : (a * θ) ^ M = 1 := hpow _ (by rw [hSeq]; simp)
  have h2 : (a * θ ^ 2) ^ M = 1 := hpow _ (by rw [hSeq]; simp)
  have hfact : a * θ ^ 2 = (a * θ) * θ := by ring
  rw [hfact, mul_pow, h1, one_mul] at h2
  exact h5 (five_dvd_of_pow_eq_one hθ5 hθ1 h2)

/-- 五边形同法排除：取 `a, aθ`，比值为 `θ`。 -/
theorem not_pentagon_of_pow_eq_one {S : Multiset ℂ} {M : ℕ}
    (hpow : ∀ z ∈ S, z ^ M = 1) (h5 : ¬ 5 ∣ M) :
    ¬ IsPentagonPattern S := by
  rintro ⟨a, θ, _ha, hθ5, hθ1, hSeq⟩
  have h1 : a ^ M = 1 := hpow _ (by rw [hSeq]; simp)
  have h2 : (a * θ) ^ M = 1 := hpow _ (by rw [hSeq]; simp)
  rw [mul_pow, h1, one_mul] at h2
  exact h5 (five_dvd_of_pow_eq_one hθ5 hθ1 h2)

/-- **六元分类无 exotic 形**：57A 分类 + 指数排除。
六元消失、元素皆为单位根且阶整除 `M`、`5 ∤ M`
⇒ 三对对径 / 两三角形。 -/
theorem six_classification_no_exotic {S : Multiset ℂ} {M : ℕ}
    (hcard : S.card = 6) (hsum : S.sum = 0)
    (hroot : AllRootsOfUnity S)
    (hpow : ∀ z ∈ S, z ^ M = 1) (h5 : ¬ 5 ∣ M) :
    SixPatternNoExotic S := by
  rcases six_classification hcard hsum hroot with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (not_exotic_of_pow_eq_one hpow h5)

/-- Finset 形：六点集 `T` 上函数值 `f` 和为零、值皆满足
`(f i) ^ M = 1`、`5 ∤ M` ⇒ 值多重集为对径对 / 两三角形。 -/
theorem six_pattern_no_exotic_of_finset {ι : Type*}
    {T : Finset ι} {f : ι → ℂ} {M : ℕ}
    (hcard : T.card = 6) (hsum : ∑ i ∈ T, f i = 0)
    (hpow : ∀ i, (f i) ^ M = 1) (h5 : ¬ 5 ∣ M) :
    SixPatternNoExotic (T.val.map f) := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact h5 (dvd_zero 5)
  apply six_classification_no_exotic _ _ _ _ h5
  · rw [Multiset.card_map]
    exact hcard
  · have h := hsum
    rw [Finset.sum] at h
    exact h
  · intro z hz
    rw [Multiset.mem_map] at hz
    obtain ⟨i, -, rfl⟩ := hz
    exact ⟨M, hM0, hpow i⟩
  · intro z hz
    rw [Multiset.mem_map] at hz
    obtain ⟨i, -, rfl⟩ := hz
    exact hpow i

/-! ## §2 循环谱对：`5 ∤ N` 时无 exotic -/

/-- 循环字符值阶整除 `N`。 -/
theorem cycChar_pow {N : ℕ} [NeZero N] (x y : ZMod N) :
    (SquareBatch56A.cycChar x y) ^ N = 1 := by
  unfold SquareBatch56A.cycChar
  rw [← AddChar.map_nsmul_eq_pow]
  have h0 : N • (x * y) = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [h0]
  simp

/-- **循环六点岸模式（无 exotic）**：`5 ∤ N` 时消费 57A
`shore_six_pattern` 并删去 exotic 支。 -/
theorem shore_six_pattern_no_exotic {N : ℕ} [NeZero N]
    (h5 : ¬ 5 ∣ N)
    {S A : Finset (ZMod N)} (hS : S.card = 6)
    (hspec : SquareBatch56A.IsCyclicSpectralPair S A)
    {a a' : ZMod N} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    SixPatternNoExotic
      (S.val.map (SquareBatch56A.cycChar (a' - a))) := by
  rcases shore_six_pattern hS hspec ha ha' hne with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · refine absurd h (not_exotic_of_pow_eq_one (M := N) ?_ h5)
    intro z hz
    rw [Multiset.mem_map] at hz
    obtain ⟨s, -, rfl⟩ := hz
    exact cycChar_pow (a' - a) s

/-! ## §3 乘积群与 Red 2 3 p -/

/-- 标准加性字符值阶整除模数。 -/
theorem stdAddChar_pow_self {m : ℕ} [NeZero m] (t : ZMod m) :
    (ZMod.stdAddChar t) ^ m = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have h0 : m • t = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [h0]
  simp

/-- 乘积字符值阶整除 `m * n * k`。 -/
theorem productChar_pow {m n k : ℕ} [NeZero m] [NeZero n]
    [NeZero k] (x y : ZMod m × ZMod n × ZMod k) :
    (productChar x y) ^ (m * n * k) = 1 := by
  have hu : (ZMod.stdAddChar (x.1 * y.1)) ^ (m * n * k) = 1 := by
    rw [show m * n * k = m * (n * k) by ring, pow_mul,
      stdAddChar_pow_self, one_pow]
  have hv : (ZMod.stdAddChar (x.2.1 * y.2.1)) ^ (m * n * k)
      = 1 := by
    rw [show m * n * k = n * (m * k) by ring, pow_mul,
      stdAddChar_pow_self, one_pow]
  have hw : (ZMod.stdAddChar (x.2.2 * y.2.2)) ^ (m * n * k)
      = 1 := by
    rw [show m * n * k = k * (m * n) by ring, pow_mul,
      stdAddChar_pow_self, one_pow]
  unfold productChar
  rw [mul_pow, mul_pow, hu, hv, hw, mul_one, mul_one]

/-- **乘积群六点岸模式（无 exotic）**：固定岸 `S` 基数 6、
真实谱伙伴 `Y`、伙伴两不同点差 `a' - a` 处 `S` 上字符值
多重集；`5 ∤ m * n * k` 时只有对径对 / 两三角形。
行消失由列正交（`hs.orthogonal`）经 55A
`star_mul_productChar55` 化为字符和。 -/
theorem product_six_pattern_no_exotic {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {S Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    (h5 : ¬ 5 ∣ m * n * k)
    {a a' : ZMod m × ZMod n × ZMod k}
    (ha : a ∈ Y) (ha' : a' ∈ Y) (hne : a ≠ a') :
    SixPatternNoExotic
      (S.val.map (fun s => productChar s (a' - a))) := by
  have horth := hs.orthogonal a ha a' ha' hne
  have hsum : (∑ s ∈ S, productChar s (a' - a)) = 0 := by
    have h2 : Selector.gram productChar S a a'
        = ∑ s ∈ S, productChar s (a' - a) := by
      unfold Selector.gram
      exact Finset.sum_congr rfl
        (fun s _ => SquareBatch55A.star_mul_productChar55 s a a')
    rw [h2] at horth
    exact horth
  exact six_pattern_no_exotic_of_finset hS hsum
    (fun s => productChar_pow s (a' - a)) h5

/-- **55A `shoreChar` 形**：固定岸 `S` 基数 6、两不同点
`a ≠ b ∈ S`，真实谱伙伴 `Y` 上 `shoreChar a b` 值多重集；
`5 ∤ m * n * k` 时只有对径对 / 两三角形。伙伴和消失由
谱对对称侧正交（同 55A `mate_rigidity_card_three` 用法）。 -/
theorem shoreChar_six_pattern_no_exotic {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {S Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    (h5 : ¬ 5 ∣ m * n * k)
    {a b : ZMod m × ZMod n × ZMod k}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    SixPatternNoExotic
      (Y.val.map (SquareBatch55A.shoreChar a b)) := by
  have hYcard : Y.card = 6 := by rw [← hs.card_eq, hS]
  have horth := hs.symm.orthogonal a ha b hb hab
  have hsum : (∑ y ∈ Y, SquareBatch55A.shoreChar a b y) = 0 := by
    have h2 : Selector.gram productChar Y a b
        = ∑ y ∈ Y, SquareBatch55A.shoreChar a b y := by
      unfold Selector.gram SquareBatch55A.shoreChar
      exact Finset.sum_congr rfl
        (fun y _ => SquareBatch55A.star_mul_productChar55 y a b)
    rw [h2] at horth
    exact horth
  exact six_pattern_no_exotic_of_finset hYcard hsum
    (fun y => productChar_pow y (b - a)) h5

/-- `p` 素数、`p ≠ 5` ⇒ `5 ∤ 2^2 * 3^2 * p`（即 `5 ∤ 36p`）。 -/
theorem not_five_dvd_red23 {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    ¬ 5 ∣ 2 ^ 2 * 3 ^ 2 * p := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h
    with h | h
  · norm_num at h
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq
      (by norm_num : Nat.Prime 5) hp).mp h).symm

/-- **Red 2 3 p 六点岸模式（无 exotic，`productChar` 形）**：
`p` 素数、`p ≠ 5`，六点固定岸 `S ⊆ Red 2 3 p`、真实谱
伙伴 `Y`，伙伴差处字符值模式只有对径对 / 两三角形。
`p = 5` 不在此列（exotic 未排除，见文件头残余）。 -/
theorem red23_six_pattern_no_exotic {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : p ≠ 5)
    {S Y : Finset (Red 2 3 p)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    {a a' : Red 2 3 p}
    (ha : a ∈ Y) (ha' : a' ∈ Y) (hne : a ≠ a') :
    SixPatternNoExotic
      (S.val.map (fun s => productChar s (a' - a))) := by
  exact product_six_pattern_no_exotic hS hs
    (not_five_dvd_red23 hp hp5) ha ha' hne

/-- **Red 2 3 p 六点岸模式（无 exotic，`shoreChar` 形）**：
同上，伙伴 `Y` 上 55A `shoreChar a b` 值模式。 -/
theorem red23_shoreChar_six_pattern_no_exotic {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : p ≠ 5)
    {S Y : Finset (Red 2 3 p)}
    (hS : S.card = 6) (hs : IsSpectralPair S Y)
    {a b : Red 2 3 p}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    SixPatternNoExotic
      (Y.val.map (SquareBatch55A.shoreChar a b)) := by
  exact shoreChar_six_pattern_no_exotic hS hs
    (not_five_dvd_red23 hp hp5) ha hb hab

/-! ## §4 真例 -/

/-- **N=36 真例消费**：56A 双周期谱对
（`example36_both_periods`），`5 ∤ 36`，两伙伴岸
`A36₁`、`A36₂` 在伙伴 `S36` 两不同点差 `1 - 0` 处的
字符值模式皆为对径对 / 两三角形（无 exotic）。 -/
theorem example36_pattern_no_exotic :
    SixPatternNoExotic
      (SquareBatch56A.A36₁.val.map
        (SquareBatch56A.cycChar ((1 : ZMod 36) - 0)))
    ∧ SixPatternNoExotic
      (SquareBatch56A.A36₂.val.map
        (SquareBatch56A.cycChar ((1 : ZMod 36) - 0))) := by
  obtain ⟨_hcard, _hprim, hspec₁, hspec₂, _hper₁, _hper₂,
    _htile₁, _htile₂⟩ := SquareBatch56A.example36_both_periods
  have h5 : ¬ 5 ∣ 36 := by norm_num
  have h0 : (0 : ZMod 36) ∈ SquareBatch56A.S36 := by decide
  have h1 : (1 : ZMod 36) ∈ SquareBatch56A.S36 := by decide
  have hne : (0 : ZMod 36) ≠ 1 := by decide
  exact ⟨shore_six_pattern_no_exotic h5
      SquareBatch56A.card_A36₁ hspec₁ h0 h1 hne,
    shore_six_pattern_no_exotic h5
      SquareBatch56A.card_A36₂ hspec₂ h0 h1 hne⟩

/-- **exotic 真例的指数**：57A exotic 真例元素皆满足
`z ^ 30 = 1`，而 `5 ∣ 30`——`5 ∤ M` 假设不可去掉，
`5 ∣ M` 时 exotic 确实出现。 -/
theorem example_exotic_pow_thirty :
    IsExoticPattern ({ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4,
        -ω3 ^ 2, -ω3} : Multiset ℂ)
    ∧ ∀ z ∈ ({ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4,
        -ω3 ^ 2, -ω3} : Multiset ℂ), z ^ 30 = 1 := by
  refine ⟨example_exotic.1, ?_⟩
  have hζ : ∀ i : ℕ, (ζ5 ^ i) ^ 30 = 1 := by
    intro i
    rw [← pow_mul, show i * 30 = 5 * (i * 6) by ring, pow_mul,
      ζ5_pow_five, one_pow]
  have hω : ∀ i : ℕ, (ω3 ^ i) ^ 30 = 1 := by
    intro i
    rw [← pow_mul, show i * 30 = 3 * (i * 10) by ring, pow_mul,
      ω3_pow_three, one_pow]
  intro z hz
  have hz' : z = ζ5 ∨ z = ζ5 ^ 2 ∨ z = ζ5 ^ 3 ∨ z = ζ5 ^ 4
      ∨ z = -ω3 ^ 2 ∨ z = -ω3 := by simpa using hz
  rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hζ 1
  · exact hζ 2
  · exact hζ 3
  · exact hζ 4
  · rw [show (-ω3 ^ 2) ^ 30 = (ω3 ^ 2) ^ 30 by
      rw [Even.neg_pow (by decide : Even 30)]]
    exact hω 2
  · rw [Even.neg_pow (by decide : Even 30)]
    simpa using hω 1

/-! ## 验收登记

* 已真证：exotic/五边形指数排除（`5 ∤ M`）、六元分类
  无 exotic 形、循环谱对 `5 ∤ N` 模式、乘积群与
  Red 2 3 p（`p` 素、`p ≠ 5`）伙伴差字符值模式
  （`productChar`/`shoreChar` 两形）、N=36 真例消费、
  exotic 真例指数 30（假设 sharpness）。
* 未证（精确残余）：`p = 5` / `5 ∣ M` 时 exotic 未排除；
  Bell 周期二分（Thm 10.11）、一致纯阶标记（Thm 10.13）、
  补集证书存在性（Thm 10.14）未证；primitive 六点共补集
  本体与 Odd23 基数 6 无条件替换仍未闭合，残余
  `{6, 3p, 6p}` 不变。顶层双向仍条件，不标过 Lean。
-/

#check @five_dvd_of_pow_eq_one
#check @not_exotic_of_pow_eq_one
#check @not_pentagon_of_pow_eq_one
#check @six_classification_no_exotic
#check @six_pattern_no_exotic_of_finset
#check @shore_six_pattern_no_exotic
#check @product_six_pattern_no_exotic
#check @shoreChar_six_pattern_no_exotic
#check @red23_six_pattern_no_exotic
#check @red23_shoreChar_six_pattern_no_exotic
#check @example36_pattern_no_exotic
#check @example_exotic_pow_thirty
#print axioms five_dvd_of_pow_eq_one
#print axioms not_exotic_of_pow_eq_one
#print axioms not_pentagon_of_pow_eq_one
#print axioms six_classification_no_exotic
#print axioms six_pattern_no_exotic_of_finset
#print axioms shore_six_pattern_no_exotic
#print axioms product_six_pattern_no_exotic
#print axioms shoreChar_six_pattern_no_exotic
#print axioms red23_six_pattern_no_exotic
#print axioms red23_shoreChar_six_pattern_no_exotic
#print axioms example36_pattern_no_exotic
#print axioms example_exotic_pow_thirty

end PaqBRC.SquareBatch58A1
