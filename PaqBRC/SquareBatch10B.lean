module

public import PaqBRC.SquareBatch9B

@[expose] public section

/-!
# 三平方支线第十批 B 路：例外支闭合 + 形状/非形状/Odd/Binary 缩减

纸稿：`note-207.md` §B（两素数 reflection / 混合零覆盖）、
`note-202.md`（r-once 结构）。分支图第九批 B 路剩余：单型坏对
排除、非形状 primed 不存在性、`Odd/BinaryRemainingCore9` 本体。
已有文件不改，只新建本文件。

## 本批真证（无 sorry / 占位 / 改命题 / 加假设绕过）

1. **非形状例外支无条件闭合**：`SupportCore22NoShapeExc'`
   （及原 `SupportCore22NoShapeExc`）本体证毕。机制是三项零和：
   `N=3` 时伙伴差给出固定岸三项字符和为零，三项模 1 故两两
   比值满足 `w²+w+1=0`；伙伴三点在 `ZMod 4` 坐标单射迫使一对
   差阶为 4，该差在 `ZMod 9` 坐标阶为 3 或 9。阶 9 时比值立方
   给出固定岸三点首坐标全同、次坐标同余 mod 3 且互异，即次
   坐标为完整 mod 3 陪集，层级 2 纯零点；阶 3 时比值非 1 给出
   次坐标 mod 3 两两不同，层级 1 纯零点。两者都与固定岸
   r 标记数 0 矛盾。镜像 `(3,2)` 经坐标交换归约到 `(2,3)`。
   于是 canonical 七支缩为六支（形状三支 + 非形状三支）。
2. **形状三支伙伴数据核心（等价）**：pinpoint 核心多带伙伴
   标记界、伙伴标记型式、二元支双岸坐标单射；多带数据皆由
   原假设导出，与第九批 pinpoint 核心等价。
3. **非形状三支 case 分裂核心（等价）**：`(1,1)` 支按乘子
   `m=q / m=r / ¬q∣m∧¬r∣m` 分三核，`(1,0)/(0,1)` 支按
   双奇 / 二元乘子 `m=2,3,4` 分核，各带伙伴型式限制
   （全满表或标记型式）；合取与 primed 核心等价。
4. **奇 Core10（等价）**：`OddRemainingCore9` 多带双岸标记
   三元组取值与乘子整除；与 Core9 等价。
5. **二元 Core10 五案（等价）**：五案多带标记三元组界与
   精确赋值；合取与 Core8 等价。

未证本体（不冒充）：形状单型坏对排除（207 §B 混合零覆盖）、
非形状三支 case 核不存在性（Song–Wang 核心）、
`OddRemainingCore10`（note-202 结构 + 207 §C/D carry）、
二元 Core10 五案本体。

含 2 真调用例：canonical `(2,5)` 六支 ⇒ 完整供给（例外支
已闭合，不再是假设）；奇 `(2,5,3)` Core10 ⇒ 供给；二元
`(3,5)`（第三轴 2）Core10 五案 ⇒ 供给。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch10B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch5B
open PaqBRC.SquareBatch6B
open PaqBRC.SquareBatch7B
open PaqBRC.SquareBatch8B
open PaqBRC.SquareBatch9B
open PaqBRC.PrefixRankNorm

variable {q r t s : ℕ} [NeZero q] [NeZero r] [NeZero t] [NeZero s]

/-! ## 0. 两轴字符工具与三项零和 -/

/-- 两轴字符模 1。 -/
theorem norm_productChar₂ {m n : ℕ} [NeZero m] [NeZero n]
    (x y : ZMod m × ZMod n) : ‖CRTBridge.productChar₂ x y‖ = 1 := by
  simp [CRTBridge.productChar₂, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- 模 1 复数的 `z * star z = 1`。 -/
theorem mul_star_self_of_norm_one {z : ℂ} (h : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- 模 1 复数的 `star z * z = 1`。 -/
theorem star_mul_self_of_norm_one' {z : ℂ} (h : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [mul_comm]; exact mul_star_self_of_norm_one h

/-- `star χ(x,y) * χ(x,z) = χ(x, z-y)`。 -/
theorem star_productChar₂_mul {m n : ℕ} [NeZero m] [NeZero n]
    (x y z : ZMod m × ZMod n) :
    star (CRTBridge.productChar₂ x y) * CRTBridge.productChar₂ x z
      = CRTBridge.productChar₂ x (z - y) := by
  have hfact : CRTBridge.productChar₂ x z
      = CRTBridge.productChar₂ x y * CRTBridge.productChar₂ x (z - y) := by
    have e1 : x.1 * z.1 = x.1 * y.1 + x.1 * (z.1 - y.1) := by ring
    have e2 : x.2 * z.2 = x.2 * y.2 + x.2 * (z.2 - y.2) := by ring
    simp only [CRTBridge.productChar₂, Prod.fst_sub, Prod.snd_sub, e1, e2,
      AddChar.map_add_eq_mul]
    ring
  rw [hfact, ← mul_assoc,
    star_mul_self_of_norm_one' (norm_productChar₂ x y), one_mul]

/-- `χ(x'-x, d) = star χ(x,d) * χ(x',d)`。 -/
theorem productChar₂_sub_left {m n : ℕ} [NeZero m] [NeZero n]
    (x x' d : ZMod m × ZMod n) :
    CRTBridge.productChar₂ (x' - x) d
      = star (CRTBridge.productChar₂ x d)
        * CRTBridge.productChar₂ x' d := by
  have hfact : CRTBridge.productChar₂ x' d
      = CRTBridge.productChar₂ x d
        * CRTBridge.productChar₂ (x' - x) d := by
    have e1 : x'.1 * d.1 = x.1 * d.1 + (x'.1 - x.1) * d.1 := by ring
    have e2 : x'.2 * d.2 = x.2 * d.2 + (x'.2 - x.2) * d.2 := by ring
    simp only [CRTBridge.productChar₂, Prod.fst_sub, Prod.snd_sub, e1, e2,
      AddChar.map_add_eq_mul]
    ring
  rw [hfact, ← mul_assoc,
    star_mul_self_of_norm_one' (norm_productChar₂ x d), one_mul]

/-- **伙伴差 Fourier 零**：`y ≠ z` 皆在伙伴岸时
`∑ x ∈ X₀, χ(x, z-y) = 0`。 -/
theorem fourier_zero_of_pair
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀)
    {y z : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hy : y ∈ Y₀) (hz : z ∈ Y₀) (hne : y ≠ z) :
    ∑ x ∈ X₀, CRTBridge.productChar₂ x (z - y) = 0 := by
  have hg := hpair.orthogonal y hy z hz hne
  unfold Selector.gram at hg
  rw [← hg]
  exact Finset.sum_congr rfl fun x _ => (star_productChar₂_mul x y z).symm

/-- **三项零和比值**：模 1 三项和为零时两项比值满足
`w² + w + 1 = 0`（等边三角形）。 -/
theorem ratio_cube {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (h : a + b + c = 0) :
    (star a * b) ^ 2 + (star a * b) + 1 = 0 := by
  set w := star a * b with hw
  have hw_norm : ‖w‖ = 1 := by
    rw [hw, norm_mul, norm_star, ha, hb, mul_one]
  have hprod : w * star w = 1 := mul_star_self_of_norm_one hw_norm
  have hab : a + b = -c := by linear_combination h
  have hnorm : (a + b) * star (a + b) = 1 := by
    rw [hab, star_neg, mul_neg, neg_mul, neg_neg]
    exact mul_star_self_of_norm_one hc
  rw [star_add, add_mul, mul_add, mul_add,
    mul_star_self_of_norm_one ha, mul_star_self_of_norm_one hb] at hnorm
  -- hnorm : 1 + a * star b + (b * star a + 1) = 1
  have hstarw : star w = a * star b := by
    rw [hw, star_mul, star_star, mul_comm]
  have hw_eq : b * star a = w := by rw [hw, mul_comm]
  rw [← hstarw, hw_eq] at hnorm
  have hsum : w + star w = -1 := by
    have h2 : (1 : ℂ) + star w + (w + 1) = 1 := hnorm
    linear_combination h2
  have : w ^ 2 + w + 1 = w * (w + star w + 1) + (1 - w * star w) := by
    ring
  rw [this, hsum, hprod]
  norm_num

/-- 比值立方为 1。 -/
theorem cube_eq_one_of_ratio {w : ℂ} (h : w ^ 2 + w + 1 = 0) :
    w ^ 3 = 1 := by
  have : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
  rw [h, mul_zero] at this
  exact eq_of_sub_eq_zero this

/-- 比值不为 1。 -/
theorem ne_one_of_ratio {w : ℂ} (h : w ^ 2 + w + 1 = 0) : w ≠ 1 := by
  intro hw
  rw [hw] at h
  norm_num at h

/-! ## 1. 非形状例外支闭合 -/

/-- `n • a = ((n * a.val : ℕ) : ZMod m)`。 -/
theorem nsmul_eq_natCast_mul_val {m : ℕ} [NeZero m] (n : ℕ) (a : ZMod m) :
    n • a = ((n * a.val : ℕ) : ZMod m) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- `ZMod 4` 中阶 4 元的 val 为奇数。 -/
theorem val_odd_of_addOrderOf_four {a : ZMod (2 ^ 2)}
    (h : addOrderOf a = 4) : a.val = 1 ∨ a.val = 3 := by
  haveI : NeZero (2 ^ 2) := ⟨by norm_num⟩
  have hlt : a.val < 4 := by
    have := ZMod.val_lt a
    omega
  by_contra hcon
  push_neg at hcon
  have hval : a.val = 0 ∨ a.val = 2 := by omega
  have h2a : 2 • a = 0 := by
    rw [nsmul_eq_natCast_mul_val, ZMod.natCast_eq_zero_iff]
    rcases hval with hv | hv <;> omega
  have hdvd : addOrderOf a ∣ 2 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2a
  rw [h] at hdvd
  norm_num at hdvd

/-- `ZMod 4` 中 val 奇数元的二倍非零。 -/
theorem two_nsmul_ne_zero_of_val_odd {a : ZMod (2 ^ 2)}
    (h : a.val = 1 ∨ a.val = 3) : 2 • a ≠ 0 := by
  haveI : NeZero (2 ^ 2) := ⟨by norm_num⟩
  intro h2
  have hcast : ((2 * a.val : ℕ) : ZMod (2 ^ 2)) = 0 := by
    rw [nsmul_eq_natCast_mul_val] at h2
    exact h2
  rw [ZMod.natCast_eq_zero_iff] at hcast
  rcases h with hv | hv <;> omega

/-- `ZMod 4` 中不同元差阶非 4 时差为 2。 -/
theorem sub_eq_two_of_order_ne_four {a b : ZMod (2 ^ 2)}
    (hne : a ≠ b) (hord : addOrderOf (b - a) ≠ 4) : b = a + 2 := by
  have hdvd : addOrderOf (b - a) ∣ 4 := by
    have h : addOrderOf (b - a) ∣ Fintype.card (ZMod (2 ^ 2)) :=
      addOrderOf_dvd_card
    rwa [ZMod.card] at h
  have hpos : 0 < addOrderOf (b - a) :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite _)
  have hle : addOrderOf (b - a) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : addOrderOf (b - a) ≠ 1 := by
    intro h1
    rw [AddMonoid.addOrderOf_eq_one_iff] at h1
    exact sub_ne_zero.mpr (Ne.symm hne) h1
  have hord2 : addOrderOf (b - a) = 2 := by
    interval_cases h : addOrderOf (b - a) <;> omega
  have h2 : 2 • (b - a) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord2])
  have hval : (b - a).val = 2 := by
    haveI : NeZero (2 ^ 2) := ⟨by norm_num⟩
    have hlt : (b - a).val < 4 := by
      have := ZMod.val_lt (b - a)
      omega
    by_contra hcon
    have hval' : (b - a).val = 0 ∨ (b - a).val = 1
        ∨ (b - a).val = 3 := by omega
    rcases hval' with hv | hv | hv
    · have h0 : b - a = 0 := by
        rw [← ZMod.natCast_zmod_val (b - a), hv]
        simp
      exact sub_ne_zero.mpr (Ne.symm hne) h0
    · exact two_nsmul_ne_zero_of_val_odd (Or.inl hv) h2
    · exact two_nsmul_ne_zero_of_val_odd (Or.inr hv) h2
  have hba : b - a = 2 := by
    rw [← ZMod.natCast_zmod_val (b - a), hval]
    norm_num
  exact (eq_add_of_sub_eq hba).trans (add_comm 2 a)

/-- 伙伴三点首坐标单射 ⇒ 一对首坐标差阶 4。 -/
theorem exists_pair_order_four
    {Y₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hcard : Y₀.card = 3)
    (hinjF : Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2))))
    (hinjS : Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)))) :
    ∃ y ∈ Y₀, ∃ z ∈ Y₀, y ≠ z ∧ addOrderOf (z.1 - y.1) = 4
      ∧ z.2 ≠ y.2 := by
  obtain ⟨y0, y1, y2, h01, h02, h12, hYeq⟩ := Finset.card_eq_three.mp hcard
  have hm0 : y0 ∈ Y₀ := by rw [hYeq]; simp
  have hm1 : y1 ∈ Y₀ := by rw [hYeq]; simp
  have hm2 : y2 ∈ Y₀ := by rw [hYeq]; simp
  have hf01 : y0.1 ≠ y1.1 := fun h =>
    h01 (hinjF (Finset.mem_coe.mpr hm0) (Finset.mem_coe.mpr hm1) h)
  have hf02 : y0.1 ≠ y2.1 := fun h =>
    h02 (hinjF (Finset.mem_coe.mpr hm0) (Finset.mem_coe.mpr hm2) h)
  have hf12 : y1.1 ≠ y2.1 := fun h =>
    h12 (hinjF (Finset.mem_coe.mpr hm1) (Finset.mem_coe.mpr hm2) h)
  have hsnd : ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z → z.2 ≠ y.2 := by
    intro y hy z hz hne h2
    exact hne (hinjS (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz)
      h2.symm)
  by_cases h1 : addOrderOf (y1.1 - y0.1) = 4
  · exact ⟨y0, hm0, y1, hm1, h01, h1, hsnd y0 hm0 y1 hm1 h01⟩
  by_cases h2 : addOrderOf (y2.1 - y0.1) = 4
  · exact ⟨y0, hm0, y2, hm2, h02, h2, hsnd y0 hm0 y2 hm2 h02⟩
  by_cases h3 : addOrderOf (y2.1 - y1.1) = 4
  · exact ⟨y1, hm1, y2, hm2, h12, h3, hsnd y1 hm1 y2 hm2 h12⟩
  exfalso
  have e1 : y1.1 = y0.1 + 2 := sub_eq_two_of_order_ne_four hf01 h1
  have e2 : y2.1 = y0.1 + 2 := sub_eq_two_of_order_ne_four hf02 h2
  exact hf12 (e1.trans e2.symm)

/-- `χ(x, n•d) = χ(x,d)^n`。 -/
theorem productChar₂_nsmul_right {m n : ℕ} [NeZero m] [NeZero n]
    (x d : ZMod m × ZMod n) (k : ℕ) :
    CRTBridge.productChar₂ x (k • d)
      = (CRTBridge.productChar₂ x d) ^ k := by
  have e1 : x.1 * (k • d).1 = k • (x.1 * d.1) := by
    show x.1 * (k • d.1) = k • (x.1 * d.1)
    rw [nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have e2 : x.2 * (k • d).2 = k • (x.2 * d.2) := by
    show x.2 * (k • d.2) = k • (x.2 * d.2)
    rw [nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  simp only [CRTBridge.productChar₂, e1, e2,
    AddChar.map_nsmul_eq_pow, mul_pow]

/-- 首坐标提取：阶 4 差的 `stdChar(Δ₁*(3•d₁))=1` ⇒ `Δ₁=0`。 -/
theorem fst_eq_zero_of_stdChar_three_nsmul
    {d1 Δ1 : ZMod (2 ^ 2)} (hd1 : addOrderOf d1 = 4)
    (h : ZMod.stdAddChar (Δ1 * (3 • d1)) = 1) : Δ1 = 0 := by
  have heq0 : Δ1 * (3 • d1) = 0 := by
    apply ZMod.injective_stdAddChar (a₁ := Δ1 * (3 • d1)) (a₂ := 0)
    rw [h]
    exact (AddChar.map_zero_eq_one _).symm
  have hd1sq : d1 * d1 = 1 := by
    rcases val_odd_of_addOrderOf_four hd1 with hv | hv <;>
      · conv_lhs => rw [← ZMod.natCast_zmod_val d1, hv]
        decide
  have h9 : (9 : ZMod (2 ^ 2)) = 1 := by decide
  have h3d1sq : (3 • d1) * (3 • d1) = 1 := by
    rw [nsmul_eq_mul]
    push_cast
    calc (3 : ZMod (2 ^ 2)) * d1 * (3 * d1)
        = 9 * (d1 * d1) := by ring
      _ = 1 := by rw [hd1sq, h9, mul_one]
  have hself : Δ1 = Δ1 * (3 • d1) * (3 • d1) := by
    calc Δ1 = Δ1 * ((3 • d1) * (3 • d1)) := by
          rw [h3d1sq, mul_one]
      _ = Δ1 * (3 • d1) * (3 • d1) := by ring
  rw [hself, heq0, zero_mul]

/-- 次坐标提取（阶 9）：`stdChar(Δ₂*(3•d₂))=1` ⇒ `3 ∣ Δ₂.val`。 -/
theorem three_dvd_val_of_stdChar_three_nsmul
    {d2 Δ2 : ZMod (3 ^ 2)} (hd2 : addOrderOf d2 = 9)
    (h : ZMod.stdAddChar (Δ2 * (3 • d2)) = 1) : 3 ∣ Δ2.val := by
  haveI : NeZero (3 ^ 2) := ⟨by norm_num⟩
  have heq0 : Δ2 * (3 • d2) = 0 := by
    apply ZMod.injective_stdAddChar (a₁ := Δ2 * (3 • d2)) (a₂ := 0)
    rw [h]
    exact (AddChar.map_zero_eq_one _).symm
  have hcast : ((Δ2.val * (3 * d2.val) : ℕ) : ZMod (3 ^ 2)) = 0 := by
    have e : Δ2 * (3 • d2)
        = ((Δ2.val * (3 * d2.val) : ℕ) : ZMod (3 ^ 2)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val Δ2,
        nsmul_eq_natCast_mul_val]
      rw [← Nat.cast_mul]
    rw [e] at heq0
    exact heq0
  rw [ZMod.natCast_eq_zero_iff] at hcast
  have hdvd : 3 ∣ Δ2.val * d2.val := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by norm_num)
    have h9 : (3 : ℕ) * 3 = 3 ^ 2 := by norm_num
    rw [h9]
    convert hcast using 1
    ring
  have hnot : ¬ 3 ∣ d2.val := by
    intro hdvd3
    have h3d2 : 3 • d2 = 0 := by
      rw [nsmul_eq_natCast_mul_val, ZMod.natCast_eq_zero_iff]
      obtain ⟨k, hk⟩ := hdvd3
      use k
      rw [hk]
      ring
    have hdvdord : addOrderOf d2 ∣ 3 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3d2
    rw [hd2] at hdvdord
    norm_num at hdvdord
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp hdvd with
    h1 | h1
  · exact h1
  · exact absurd h1 hnot

/-- 次坐标提取（阶 3）：`Δ₂*d₂ ≠ 0` ⇒ `¬ 3 ∣ Δ₂.val`。 -/
theorem not_three_dvd_val_of_mul_ne_zero
    {d2 Δ2 : ZMod (3 ^ 2)} (hd2 : addOrderOf d2 = 3)
    (h : Δ2 * d2 ≠ 0) : ¬ 3 ∣ Δ2.val := by
  intro hdvd
  apply h
  obtain ⟨k, hk⟩ := hdvd
  have hΔ : Δ2 = (3 : ZMod (3 ^ 2)) * ((k : ℕ) : ZMod (3 ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val Δ2, hk]
    push_cast
    ring
  have h3d2 : (3 : ZMod (3 ^ 2)) * d2 = 0 := by
    have h3 : 3 • d2 = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hd2])
    rw [nsmul_eq_mul] at h3
    simpa using h3
  rw [hΔ]
  calc (3 : ZMod (3 ^ 2)) * ((k : ℕ) : ZMod (3 ^ 2)) * d2
      = ((k : ℕ) : ZMod (3 ^ 2)) * ((3 : ZMod (3 ^ 2)) * d2) := by ring
    _ = 0 := by rw [h3d2, mul_zero]

/-- 比值提取（次坐标阶 9）：固定岸两点差首坐标 0、
次坐标 val 被 3 整除。 -/
theorem pair_cond_of_ratio_nine
    {x x' d : ZMod (2 ^ 2) × ZMod (3 ^ 2)}
    (hratio : (CRTBridge.productChar₂ (x' - x) d) ^ 2
      + CRTBridge.productChar₂ (x' - x) d + 1 = 0)
    (hd1 : addOrderOf d.1 = 4) (hd2 : addOrderOf d.2 = 9) :
    (x' - x).1 = 0 ∧ 3 ∣ ((x' - x).2).val := by
  have hw3 : (CRTBridge.productChar₂ (x' - x) d) ^ 3 = 1 :=
    cube_eq_one_of_ratio hratio
  have hχ3 : CRTBridge.productChar₂ (x' - x) (3 • d) = 1 := by
    rw [productChar₂_nsmul_right]
    exact hw3
  -- 分离两坐标字符
  set A : ZMod (2 ^ 2) := (x' - x).1 * (3 • d.1) with hA
  set B : ZMod (3 ^ 2) := (x' - x).2 * (3 • d.2) with hB
  have hAB : ZMod.stdAddChar A * ZMod.stdAddChar B = 1 := by
    have e : CRTBridge.productChar₂ (x' - x) (3 • d)
        = ZMod.stdAddChar A * ZMod.stdAddChar B := by
      simp only [CRTBridge.productChar₂, hA, hB]
      congr 1 <;> congr 1 <;> rfl
    rw [e] at hχ3
    exact hχ3
  have hA4 : (ZMod.stdAddChar A) ^ 4 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have : 4 • A = 0 := by
      rw [nsmul_eq_mul]
      have h4 : ((4 : ℕ) : ZMod (2 ^ 2)) = 0 := by decide
      rw [h4, zero_mul]
    rw [this]
    exact AddChar.map_zero_eq_one _
  have hB3 : (ZMod.stdAddChar B) ^ 3 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have : 3 • B = 0 := by
      rw [hB, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      have h9 : (9 : ZMod (3 ^ 2)) = 0 := by decide
      linear_combination ((x' - x).2 * d.2) * h9
    rw [this]
    exact AddChar.map_zero_eq_one _
  have hB1 : ZMod.stdAddChar B = 1 := by
    have h4 := congrArg (· ^ 4) hAB
    rw [mul_pow, hA4, one_mul] at h4
    have : (ZMod.stdAddChar B) ^ 4 = ZMod.stdAddChar B := by
      calc (ZMod.stdAddChar B) ^ 4
          = (ZMod.stdAddChar B) ^ 3 * ZMod.stdAddChar B := by ring
        _ = ZMod.stdAddChar B := by rw [hB3, one_mul]
    rw [this] at h4
    simpa using h4
  have hA1 : ZMod.stdAddChar A = 1 := by
    have h9 := congrArg (· ^ 9) hAB
    rw [mul_pow] at h9
    have hA9 : (ZMod.stdAddChar A) ^ 9 = ZMod.stdAddChar A := by
      calc (ZMod.stdAddChar A) ^ 9
          = ((ZMod.stdAddChar A) ^ 4) ^ 2 * ZMod.stdAddChar A := by ring
        _ = ZMod.stdAddChar A := by rw [hA4]; norm_num
    have hB9 : (ZMod.stdAddChar B) ^ 9 = 1 := by
      calc (ZMod.stdAddChar B) ^ 9
          = ((ZMod.stdAddChar B) ^ 3) ^ 3 := by ring
        _ = 1 := by rw [hB3]; norm_num
    rw [hA9, hB9, mul_one] at h9
    simpa using h9
  exact ⟨fst_eq_zero_of_stdChar_three_nsmul hd1 hA1,
    three_dvd_val_of_stdChar_three_nsmul hd2 hB1⟩

/-- 比值提取（次坐标阶 3）：固定岸两点差首坐标 0、
次坐标 val 不被 3 整除。 -/
theorem pair_cond_of_ratio_three
    {x x' d : ZMod (2 ^ 2) × ZMod (3 ^ 2)}
    (hratio : (CRTBridge.productChar₂ (x' - x) d) ^ 2
      + CRTBridge.productChar₂ (x' - x) d + 1 = 0)
    (hd1 : addOrderOf d.1 = 4) (hd2 : addOrderOf d.2 = 3) :
    (x' - x).1 = 0 ∧ ¬ 3 ∣ ((x' - x).2).val := by
  have hw3 : (CRTBridge.productChar₂ (x' - x) d) ^ 3 = 1 :=
    cube_eq_one_of_ratio hratio
  have hw1 : CRTBridge.productChar₂ (x' - x) d ≠ 1 :=
    ne_one_of_ratio hratio
  have hχ3 : CRTBridge.productChar₂ (x' - x) (3 • d) = 1 := by
    rw [productChar₂_nsmul_right]
    exact hw3
  have hd2zero : 3 • d.2 = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hd2])
  have hA1 : ZMod.stdAddChar ((x' - x).1 * (3 • d.1)) = 1 := by
    have e : CRTBridge.productChar₂ (x' - x) (3 • d)
        = ZMod.stdAddChar ((x' - x).1 * (3 • d.1)) := by
      simp only [CRTBridge.productChar₂]
      have e2 : (3 • d).2 = 3 • d.2 := rfl
      rw [e2, hd2zero]
      simp
    rw [e] at hχ3
    exact hχ3
  have hfst : (x' - x).1 = 0 :=
    fst_eq_zero_of_stdChar_three_nsmul hd1 hA1
  refine ⟨hfst, ?_⟩
  apply not_three_dvd_val_of_mul_ne_zero hd2
  intro hmul
  apply hw1
  simp only [CRTBridge.productChar₂, hfst, hmul]
  simp

/-- `ζ₃² + ζ₃ + 1 = 0`。 -/
theorem cube_root_sum_zeta3 : zeta 3 ^ 2 + zeta 3 + 1 = 0 := by
  have hprim : IsPrimitiveRoot (zeta 3) 3 :=
    zeta_primitive (by norm_num)
  have hpow : zeta 3 ^ 3 = 1 := hprim.pow_eq_one
  have hne : zeta 3 ≠ 1 := hprim.ne_one (by norm_num)
  have hfact : (zeta 3 - 1) * (zeta 3 ^ 2 + zeta 3 + 1) = 0 := by
    have : (zeta 3 - 1) * (zeta 3 ^ 2 + zeta 3 + 1)
        = zeta 3 ^ 3 - 1 := by ring
    rw [this, hpow, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · exact absurd (eq_of_sub_eq_zero h) hne
  · exact h

/-- 三个不同 mod 3 指数的 `ζ₃` 幂和为零。 -/
theorem sum_zeta3_of_distinct {a b c : ℕ}
    (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    zeta 3 ^ a + zeta 3 ^ b + zeta 3 ^ c = 0 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
      | omega
      | linear_combination cube_root_sum_zeta3

/-- 三个不同、同 mod 3 的 `< 9` 指数的 `ζ₉` 幂和为零。 -/
theorem sum_zeta9_of_same_mod {a b c : ℕ}
    (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmodb : b % 3 = a % 3) (hmodc : c % 3 = a % 3) :
    zeta 9 ^ a + zeta 9 ^ b + zeta 9 ^ c = 0 := by
  set r0 := a % 3 with hr0
  have hr0lt : r0 < 3 := Nat.mod_lt _ (by norm_num)
  have ha_eq : a = r0 + 3 * (a / 3) := by
    have := Nat.mod_add_div a 3
    omega
  have hb_eq : b = r0 + 3 * (b / 3) := by
    have := Nat.mod_add_div b 3
    omega
  have hc_eq : c = r0 + 3 * (c / 3) := by
    have := Nat.mod_add_div c 3
    omega
  have hka : a / 3 < 3 := by omega
  have hkb : b / 3 < 3 := by omega
  have hkc : c / 3 < 3 := by omega
  have hkac : a / 3 ≠ c / 3 := fun h => hac (by omega)
  have hkab : a / 3 ≠ b / 3 := fun h => hab (by omega)
  have hkbc : b / 3 ≠ c / 3 := fun h => hbc (by omega)
  have hω9 : (zeta 9 ^ 3) ^ 2 + zeta 9 ^ 3 + 1 = 0 := by
    have hζ : zeta 9 ^ 3 = zeta 3 := by
      have h := zeta_pow_mul_div (s := 3) (t := 3) (k := 1)
        (by norm_num) (by norm_num)
      simpa using h
    rw [hζ]
    exact cube_root_sum_zeta3
  rw [ha_eq, hb_eq, hc_eq]
  set ka := a / 3 with hka_def
  set kb := b / 3 with hkb_def
  set kc := c / 3 with hkc_def
  interval_cases ka <;> interval_cases kb <;> interval_cases kc <;>
    first
      | omega
      | (rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
         linear_combination (zeta 9) ^ r0 * hω9)

/-- `3 ∣ (a-b).val` ⇒ `a.val % 3 = b.val % 3`。 -/
theorem mod_three_eq_of_three_dvd_sub_val {a b : ZMod (3 ^ 2)}
    (h : 3 ∣ (a - b).val) : a.val % 3 = b.val % 3 := by
  have h1 : ((a - b).val : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h2 : (a.val : ZMod 3) = (b.val : ZMod 3) := by
    have hcast : ZMod.castHom (by norm_num : 3 ∣ 3 ^ 2) (ZMod 3) (a - b)
        = 0 := by
      rw [CRTBridge.castHom_apply_val]
      exact h1
    rw [map_sub, CRTBridge.castHom_apply_val,
      CRTBridge.castHom_apply_val, sub_eq_zero] at hcast
    exact hcast
  exact (ZMod.natCast_eq_natCast_iff' a.val b.val 3).mp h2

/-- `¬ 3 ∣ (a-b).val` ⇒ `a.val % 3 ≠ b.val % 3`。 -/
theorem mod_three_ne_of_not_three_dvd_sub_val {a b : ZMod (3 ^ 2)}
    (h : ¬ 3 ∣ (a - b).val) : a.val % 3 ≠ b.val % 3 := by
  intro hmod
  apply h
  have h2 : (a.val : ZMod 3) = (b.val : ZMod 3) :=
    (ZMod.natCast_eq_natCast_iff' a.val b.val 3).mpr hmod
  have hcast : ZMod.castHom (by norm_num : 3 ∣ 3 ^ 2) (ZMod 3) (a - b)
      = 0 := by
    rw [map_sub, CRTBridge.castHom_apply_val,
      CRTBridge.castHom_apply_val, h2, sub_self]
  rw [CRTBridge.castHom_apply_val] at hcast
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-- **例外支 `(2,3)` 本体**：`N=3`、双标记数 0 的谱对不存在。 -/
theorem exc_case_23
    {X₀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (hcard : X₀.card = 3)
    (hmarkQ : markCountQ22 X₀ = 0) (hmarkR : markCountR22 X₀ = 0)
    (hinjF : Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2))))
    (hinjS : Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2))))
    (hmarkQY : markCountQ22 Y₀ = 0) : False := by
  classical
  haveI : NeZero (2 ^ 2) := ⟨by norm_num⟩
  haveI : NeZero (3 ^ 2) := ⟨by norm_num⟩
  have hYcard : Y₀.card = 3 := by rw [← hpair.card_eq, hcard]
  obtain ⟨y, hy, z, hz, hyz, hd1, hsnd_ne⟩ :=
    exists_pair_order_four hYcard hinjF hinjS
  set d : ZMod (2 ^ 2) × ZMod (3 ^ 2) := z - y with hd_def
  have hd1' : addOrderOf d.1 = 4 := hd1
  obtain ⟨l, hl1, hl2, hlord⟩ :=
    TwoPrimeV7.exists_order_pow_of_ne (by norm_num : Nat.Prime 3) hsnd_ne
  have hd2ord : addOrderOf d.2 = 3 ^ l := hlord
  obtain ⟨x0, x1, x2, hx01, hx02, hx12, hXeq⟩ :=
    Finset.card_eq_three.mp hcard
  have hm0 : x0 ∈ X₀ := by rw [hXeq]; simp
  have hm1 : x1 ∈ X₀ := by rw [hXeq]; simp
  have hm2 : x2 ∈ X₀ := by rw [hXeq]; simp
  have hsum3 : CRTBridge.productChar₂ x0 d
      + CRTBridge.productChar₂ x1 d
      + CRTBridge.productChar₂ x2 d = 0 := by
    have hsum := fourier_zero_of_pair hpair hy hz hyz
    rw [hXeq] at hsum
    simp only [Finset.sum_insert (by simp [hx01, hx02] :
        x0 ∉ ({x1, x2} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)))),
      Finset.sum_pair hx12] at hsum
    linear_combination hsum
  -- 任一对固定岸点的比值方程
  have hratio_of : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' →
      (CRTBridge.productChar₂ (x' - x) d) ^ 2
        + CRTBridge.productChar₂ (x' - x) d + 1 = 0 := by
    intro x hx x' hx' hne
    have hthird : ∃ x'' ∈ X₀, x'' ≠ x ∧ x'' ≠ x' := by
      rw [hXeq] at hx hx' ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx' ⊢
      rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | exact ⟨x0, Or.inl rfl, by constructor <;> simp_all [eq_comm]⟩
          | exact ⟨x1, Or.inr (Or.inl rfl), by constructor <;> simp_all [eq_comm]⟩
          | exact ⟨x2, Or.inr (Or.inr rfl), by constructor <;> simp_all [eq_comm]⟩
    obtain ⟨x'', hx'', h''x, h''x'⟩ := hthird
    have hX3 : X₀ = {x, x', x''} := by
      have hsub : ({x, x', x''} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)))
          ⊆ X₀ := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hx
        · exact hx'
        · exact hx''
      have hcard3 : ({x, x', x''} :
          Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, h''x.symm]),
          Finset.card_pair (Ne.symm h''x')]
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard, hcard3])).symm
    have hsum : CRTBridge.productChar₂ x d
        + CRTBridge.productChar₂ x' d
        + CRTBridge.productChar₂ x'' d = 0 := by
      have hsum := fourier_zero_of_pair hpair hy hz hyz
      rw [hX3] at hsum
      simp only [Finset.sum_insert (by simp [hne, h''x.symm] :
          x ∉ ({x', x''} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)))),
        Finset.sum_pair (Ne.symm h''x')] at hsum
      linear_combination hsum
    have hr := ratio_cube (norm_productChar₂ x d)
      (norm_productChar₂ x' d) (norm_productChar₂ x'' d) hsum
    rwa [← productChar₂_sub_left] at hr
  have hinjSndX : Set.InjOn Prod.snd
      (↑X₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2))) :=
    injOn_snd_of_markCountQ22_eq_zero (by norm_num)
      (spectralPair₂₂_symm hpair) hmarkQY
  have hsnd_distinct : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' → x.2 ≠ x'.2 := by
    intro x hx x' hx' hne h2
    exact hne (hinjSndX (Finset.mem_coe.mpr hx)
      (Finset.mem_coe.mpr hx') h2)
  interval_cases l
  · -- 次坐标差阶 3：次坐标 mod 3 两两不同 ⇒ 层级 1 纯零点
    have hd2 : addOrderOf d.2 = 3 := by
      rw [hd2ord]; norm_num
    have hcond : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' →
        x'.2.val % 3 ≠ x.2.val % 3 := by
      intro x hx x' hx' hne
      exact mod_three_ne_of_not_three_dvd_sub_val
        (pair_cond_of_ratio_three (hratio_of x hx x' hx' hne)
          hd1' hd2).2
    have hpure : PureZeroR22 X₀ 1 := by
      rw [PureZeroR22, hXeq]
      simp only [Finset.sum_insert (by simp [hx01, hx02] :
          x0 ∉ ({x1, x2} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)))),
        Finset.sum_pair hx12]
      simp only [stdChar_eq_zeta_pow, ZMod.val_natCast]
      have hzeta := sum_zeta3_of_distinct
          (Nat.mod_lt _ (by norm_num))
          (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
          (Ne.symm (hcond x0 hm0 x1 hm1 hx01))
          (Ne.symm (hcond x0 hm0 x2 hm2 hx02))
          (Ne.symm (hcond x1 hm1 x2 hm2 hx12))
      simpa [pow_one, add_assoc] using hzeta
    exact not_pureZeroR22_of_markCount_eq_zero hmarkR le_rfl
      (by norm_num) hpure
  · -- 次坐标差阶 9：次坐标同 mod 3 且互异 ⇒ 层级 2 纯零点
    have hd2 : addOrderOf d.2 = 9 := by
      rw [hd2ord]; norm_num
    have hcond : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' →
        x'.2.val % 3 = x.2.val % 3 := by
      intro x hx x' hx' hne
      exact mod_three_eq_of_three_dvd_sub_val
        (pair_cond_of_ratio_nine (hratio_of x hx x' hx' hne)
          hd1' hd2).2
    have hval_distinct : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' →
        x.2.val ≠ x'.2.val := by
      intro x hx x' hx' hne hval
      exact hsnd_distinct x hx x' hx' hne
        (ZMod.val_injective (3 ^ 2) hval)
    have hpure : PureZeroR22 X₀ 2 := by
      rw [PureZeroR22, hXeq]
      simp only [Finset.sum_insert (by simp [hx01, hx02] :
          x0 ∉ ({x1, x2} : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)))),
        Finset.sum_pair hx12]
      simp only [stdChar_eq_zeta_pow, ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt (ZMod.val_lt x0.2),
        Nat.mod_eq_of_lt (ZMod.val_lt x1.2),
        Nat.mod_eq_of_lt (ZMod.val_lt x2.2)]
      have hzeta := sum_zeta9_of_same_mod
          (by have := ZMod.val_lt x0.2; omega)
          (by have := ZMod.val_lt x1.2; omega)
          (by have := ZMod.val_lt x2.2; omega)
          (hval_distinct x0 hm0 x1 hm1 hx01)
          (hval_distinct x0 hm0 x2 hm2 hx02)
          (hval_distinct x1 hm1 x2 hm2 hx12)
          (hcond x0 hm0 x1 hm1 hx01)
          (hcond x0 hm0 x2 hm2 hx02)
      norm_num only [show (3 : ℕ) ^ 2 = 9 from rfl]
      rw [← add_assoc]
      exact hzeta
    exact not_pureZeroR22_of_markCount_eq_zero hmarkR (by norm_num)
      le_rfl hpure

/-- 坐标交换单射。 -/
theorem injOn_swap {a b : ℕ} [NeZero a] [NeZero b]
    (X₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))) :
    Set.InjOn Prod.swap (↑X₀ : Set (ZMod (a ^ 2) × ZMod (b ^ 2))) := by
  intro u _ v _ h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- 交换后 q 纯零点 = 原 r 纯零点。 -/
theorem pureZeroQ22_image_swap {a b : ℕ} [NeZero a] [NeZero b]
    {X₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))} {k : ℕ} :
    PureZeroQ22 (X₀.image Prod.swap) k ↔ PureZeroR22 X₀ k := by
  rw [PureZeroQ22, PureZeroR22,
    Finset.sum_image (injOn_swap X₀)]
  simp [Prod.swap]

/-- 交换后 r 纯零点 = 原 q 纯零点。 -/
theorem pureZeroR22_image_swap {a b : ℕ} [NeZero a] [NeZero b]
    {X₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))} {k : ℕ} :
    PureZeroR22 (X₀.image Prod.swap) k ↔ PureZeroQ22 X₀ k := by
  rw [PureZeroR22, PureZeroQ22,
    Finset.sum_image (injOn_swap X₀)]
  simp [Prod.swap]

/-- q 标记数 0 刻画。 -/
theorem markCountQ22_eq_zero_iff
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    markCountQ22 X₀ = 0
      ↔ ¬ PureZeroQ22 X₀ 1 ∧ ¬ PureZeroQ22 X₀ 2 := by
  constructor
  · intro h
    exact ⟨not_pureZeroQ22_of_markCount_eq_zero h le_rfl (by norm_num),
      not_pureZeroQ22_of_markCount_eq_zero h (by norm_num) le_rfl⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    have hle := markCountQ22_le_two X₀
    have h12 : markCountQ22 X₀ = 1 ∨ markCountQ22 X₀ = 2 := by omega
    rcases h12 with h | h
    · rcases markCountQ22_eq_one_iff.mp h with ⟨hp, -⟩ | ⟨-, hp⟩
      · exact h1 hp
      · exact h2 hp
    · exact h1 (fullTableQ22_iff_markCount_eq_two.mpr h 1 le_rfl
        (by norm_num))

/-- r 标记数 0 刻画。 -/
theorem markCountR22_eq_zero_iff
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    markCountR22 X₀ = 0
      ↔ ¬ PureZeroR22 X₀ 1 ∧ ¬ PureZeroR22 X₀ 2 := by
  constructor
  · intro h
    exact ⟨not_pureZeroR22_of_markCount_eq_zero h le_rfl (by norm_num),
      not_pureZeroR22_of_markCount_eq_zero h (by norm_num) le_rfl⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    have hle := markCountR22_le_two X₀
    have h12 : markCountR22 X₀ = 1 ∨ markCountR22 X₀ = 2 := by omega
    rcases h12 with h | h
    · rcases markCountR22_eq_one_iff.mp h with ⟨hp, -⟩ | ⟨-, hp⟩
      · exact h1 hp
      · exact h2 hp
    · exact h1 (fullTableR22_iff_markCount_eq_two.mpr h 1 le_rfl
        (by norm_num))

/-- 谱对坐标交换。 -/
theorem spectralPair₂₂_swap {a b : ℕ} [NeZero a] [NeZero b]
    {X₀ Y₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    IsSpectralPair₂₂ (X₀.image Prod.swap) (Y₀.image Prod.swap) := by
  refine hpair.image Prod.swap Prod.swap (injOn_swap X₀)
    (injOn_swap Y₀) (fun x _ y _ => ?_)
  unfold CRTBridge.productChar₂
  exact mul_comm _ _

/-- 交换后首坐标单射由原次坐标单射给出。 -/
theorem injOn_fst_image_swap {a b : ℕ} [NeZero a] [NeZero b]
    {Y₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (h : Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (a ^ 2) × ZMod (b ^ 2)))) :
    Set.InjOn Prod.fst
      (↑(Y₀.image Prod.swap) : Set (ZMod (b ^ 2) × ZMod (a ^ 2))) := by
  intro u hu v hv huv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  have hyz : y = z :=
    h (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) huv
  rw [hyz]

/-- 交换后次坐标单射由原首坐标单射给出。 -/
theorem injOn_snd_image_swap {a b : ℕ} [NeZero a] [NeZero b]
    {Y₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (h : Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (a ^ 2) × ZMod (b ^ 2)))) :
    Set.InjOn Prod.snd
      (↑(Y₀.image Prod.swap) : Set (ZMod (b ^ 2) × ZMod (a ^ 2))) := by
  intro u hu v hv huv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  have hyz : y = z :=
    h (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) huv
  rw [hyz]

/-- **非形状例外支闭合**：`SupportCore22NoShapeExc'` 本体证毕。 -/
theorem supportCore22NoShapeExc'_proved :
    SupportCore22NoShapeExc' q r := by
  intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
    hfullQ hfullR hm hinjF hinjS hpartner
  rcases hm with ⟨hq2, hr3, ha, hb, hN3⟩ | ⟨hr2, hq3, ha, hb, hN3⟩
  · subst hq2
    subst hr3
    rcases hpartner with ⟨-, -, hmarkQY, -⟩ | ⟨h3eq2, -⟩
    · exact exc_case_23 hpair hN3 ha hb hinjF hinjS hmarkQY
    · norm_num at h3eq2
  · subst hr2
    subst hq3
    rcases hpartner with ⟨h3eq2, -⟩ | ⟨-, -, hmarkRY, -⟩
    · norm_num at h3eq2
    · -- 坐标交换归约到 (2,3)
      have hmarkQ_swap : markCountQ22 (X₀.image Prod.swap) = 0 := by
        rw [markCountQ22_eq_zero_iff]
        constructor <;> rw [pureZeroQ22_image_swap]
        · exact (markCountR22_eq_zero_iff.mp hb).1
        · exact (markCountR22_eq_zero_iff.mp hb).2
      have hmarkR_swap : markCountR22 (X₀.image Prod.swap) = 0 := by
        rw [markCountR22_eq_zero_iff]
        constructor <;> rw [pureZeroR22_image_swap]
        · exact (markCountQ22_eq_zero_iff.mp ha).1
        · exact (markCountQ22_eq_zero_iff.mp ha).2
      have hmarkQY_swap : markCountQ22 (Y₀.image Prod.swap) = 0 := by
        rw [markCountQ22_eq_zero_iff]
        constructor <;> rw [pureZeroQ22_image_swap]
        · exact (markCountR22_eq_zero_iff.mp hmarkRY).1
        · exact (markCountR22_eq_zero_iff.mp hmarkRY).2
      exact exc_case_23 (spectralPair₂₂_swap hpair)
        (by rw [Finset.card_image_of_injOn (injOn_swap X₀), hN3])
        hmarkQ_swap hmarkR_swap (injOn_fst_image_swap hinjS)
        (injOn_snd_image_swap hinjF) hmarkQY_swap

/-- 例外支原核心闭合。 -/
theorem supportCore22NoShapeExc_proved :
    SupportCore22NoShapeExc q r :=
  supportCore22NoShapeExc_iff_prime.mp
    supportCore22NoShapeExc'_proved

/-- **canonical 六支组装**：例外支已闭合，只剩形状三支 +
非形状三支 primed。 -/
theorem twoPrimeCanonicalSupply22_of_six
    (hshape11 : ∀ k₀ l₀, SupportCore22Shape11At q r k₀ l₀)
    (hbinQ : ∀ l₀, SupportCore22ShapeBinQAt q r l₀)
    (hbinR : ∀ k₀, SupportCore22ShapeBinRAt q r k₀)
    (hnoshape : SupportCore22NoShape11' q r ∧
      SupportCore22NoShape10' q r ∧
      SupportCore22NoShape01' q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_pinpoint_nine hshape11 hbinQ hbinR
    ⟨hnoshape.1, hnoshape.2.1, hnoshape.2.2,
      supportCore22NoShapeExc'_proved⟩

/-! ## 2. 形状三支伙伴数据核心（等价） -/

/-- 伙伴标记数双 `≤1` ⇒ 伙伴满足标记型式（全满表被标记界排除）。 -/
theorem partner_pattern_of_marks_le_one
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card))
    (ha : markCountQ22 Y₀ ≤ 1) (hb : markCountR22 Y₀ ≤ 1) :
    MarkPattern22 q r Y₀ := by
  rcases partner_full_or_pattern22 hq hr hqr hX₀ hpair hdiv with
    h | h | h
  · rw [fullTableQ22_iff_markCount_eq_two] at h; omega
  · rw [fullTableR22_iff_markCount_eq_two] at h; omega
  · exact h

/-- **形状 `(1,1)` pinpoint 核心 Core10**：多带伙伴标记界与
伙伴标记型式。 -/
def SupportCore22Shape11At10 (q r k₀ l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → 1 ≤ k₀ → k₀ ≤ 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        X₀.card = q * r →
        ¬ PureZeroQ22 X₀ k₀ → ¬ PureZeroR22 X₀ l₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        markCountQ22 Y₀ ≤ 1 → markCountR22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        ¬ BadPairAt Y₀ k₀ l₀

/-- 形状 `(1,1)` Core10 等价。 -/
theorem supportCore22Shape11At10_iff_at :
    (∀ k₀ l₀, SupportCore22Shape11At10 q r k₀ l₀) ↔
      ∀ k₀ l₀, SupportCore22Shape11At q r k₀ l₀ := by
  constructor
  · intro hcore k₀ l₀ hq hr hqr hk₀1 hk₀2 hl₀1 hl₀2 s _ hs hqs hrs
      X₀ Y₀ hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN
      hQnot hRnot hQother hRother
    have hvq : padicValNat q X₀.card = 1 := by
      rw [hN]
      have h := padicValNat_q_mul_mul_of_not_dvd hq hr hqr
        (m := 1) one_ne_zero (Nat.Prime.not_dvd_one hq)
      simpa using h
    have hvr : padicValNat r X₀.card = 1 := by
      rw [hN]
      have h := padicValNat_r_mul_mul_of_not_dvd hq hr hqr
        (m := 1) one_ne_zero (Nat.Prime.not_dvd_one hr)
      simpa using h
    have ha' : markCountQ22 Y₀ ≤ 1 := by
      have h := markCountQ22_partner_le_padicVal hq hr hqr hX₀ hpair
      omega
    have hb' : markCountR22 Y₀ ≤ 1 := by
      have h := markCountR22_partner_le_padicVal hq hr hqr hX₀ hpair
      omega
    exact hcore k₀ l₀ hq hr hqr hk₀1 hk₀2 hl₀1 hl₀2 s hs hqs hrs
      X₀ Y₀ hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN
      hQnot hRnot hQother hRother ha' hb'
      (partner_pattern_of_marks_le_one hq hr hqr hX₀ hpair hdiv
        ha' hb')
  · intro hcore k₀ l₀ hq hr hqr hk₀1 hk₀2 hl₀1 hl₀2 s _ hs hqs hrs
      X₀ Y₀ hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN
      hQnot hRnot hQother hRother _ _ _
    exact hcore k₀ l₀ hq hr hqr hk₀1 hk₀2 hl₀1 hl₀2 s hs hqs hrs
      X₀ Y₀ hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN
      hQnot hRnot hQother hRother

/-- **形状二元支 q=2 pinpoint 核心 Core10**：多带伙伴标记
`markQ Y₀=0`、`markR Y₀≤1`、伙伴型式、双岸次坐标单射。 -/
def SupportCore22ShapeBinQAt10 (q r l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → q = 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        r ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 →
        X₀.card = r →
        ¬ PureZeroR22 X₀ l₀ →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        markCountQ22 Y₀ = 0 → markCountR22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        Set.InjOn Prod.snd (↑X₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        ¬ BadPairRAt Y₀ l₀

/-- 形状二元支 q=2 Core10 等价。 -/
theorem supportCore22ShapeBinQAt10_iff_at :
    (∀ l₀, SupportCore22ShapeBinQAt10 q r l₀) ↔
      ∀ l₀, SupportCore22ShapeBinQAt q r l₀ := by
  constructor
  · intro hcore l₀ hq hr hqr hq2 hl₀1 hl₀2 s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
    have hr2 : r ≠ 2 := by omega
    have hvq : padicValNat q X₀.card = 0 := by
      rw [hN, hq2]
      exact padicValNat.eq_zero_of_not_dvd
        (not_two_dvd_prime_ne_two hr hr2)
    have hvr : padicValNat r X₀.card = 1 := by
      rw [hN]
      exact padicValNat_eq_of_mul_pow (p := r) (M := 1) (b := 1)
        hr one_ne_zero (Nat.Prime.not_dvd_one hr) (by ring)
    have ha' : markCountQ22 Y₀ = 0 := by
      have h := markCountQ22_partner_le_padicVal hq hr hqr hX₀ hpair
      omega
    have hb' : markCountR22 Y₀ ≤ 1 := by
      have h := markCountR22_partner_le_padicVal hq hr hqr hX₀ hpair
      omega
    exact hcore l₀ hq hr hqr hq2 hl₀1 hl₀2 s hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
      ha' hb'
      (partner_pattern_of_marks_le_one hq hr hqr hX₀ hpair
        (Or.inr (Or.inl ⟨hq2, hrN⟩)) (by omega) hb')
      (injOn_snd_of_markCountQ22_eq_zero hq hpair ha)
      (injOn_snd_of_markCountQ22_eq_zero hq
        (spectralPair₂₂_symm hpair) ha')
  · intro hcore l₀ hq hr hqr hq2 hl₀1 hl₀2 s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
      _ _ _ _ _
    exact hcore l₀ hq hr hqr hq2 hl₀1 hl₀2 s hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother

/-- **形状二元支 r=2 pinpoint 核心 Core10（镜像）**。 -/
def SupportCore22ShapeBinRAt10 (q r k₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → r = 2 → 1 ≤ k₀ → k₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        q ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 →
        X₀.card = q →
        ¬ PureZeroQ22 X₀ k₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        markCountR22 Y₀ = 0 → markCountQ22 Y₀ ≤ 1 →
        MarkPattern22 q r Y₀ →
        Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        Set.InjOn Prod.fst (↑X₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        ¬ BadPairQAt Y₀ k₀

/-- 形状二元支 r=2 Core10 等价。 -/
theorem supportCore22ShapeBinRAt10_iff_at :
    (∀ k₀, SupportCore22ShapeBinRAt10 q r k₀) ↔
      ∀ k₀, SupportCore22ShapeBinRAt q r k₀ := by
  constructor
  · intro hcore k₀ hq hr hqr hr2 hk₀1 hk₀2 s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
    have hq2 : q ≠ 2 := by omega
    have hvr : padicValNat r X₀.card = 0 := by
      rw [hN, hr2]
      exact padicValNat.eq_zero_of_not_dvd
        (not_two_dvd_prime_ne_two hq hq2)
    have hvq : padicValNat q X₀.card = 1 := by
      rw [hN]
      exact padicValNat_eq_of_mul_pow (p := q) (M := 1) (b := 1)
        hq one_ne_zero (Nat.Prime.not_dvd_one hq) (by ring)
    have hb' : markCountR22 Y₀ = 0 := by
      have h := markCountR22_partner_le_padicVal hq hr hqr hX₀ hpair
      omega
    have ha' : markCountQ22 Y₀ ≤ 1 := by
      have h := markCountQ22_partner_le_padicVal hq hr hqr hX₀ hpair
      omega
    exact hcore k₀ hq hr hqr hr2 hk₀1 hk₀2 s hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
      hb' ha'
      (partner_pattern_of_marks_le_one hq hr hqr hX₀ hpair
        (Or.inr (Or.inr ⟨hr2, hqN⟩)) ha' (by omega))
      (injOn_fst_of_markCountR22_eq_zero hr hpair hb)
      (injOn_fst_of_markCountR22_eq_zero hr
        (spectralPair₂₂_symm hpair) hb')
  · intro hcore k₀ hq hr hqr hr2 hk₀1 hk₀2 s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
      _ _ _ _ _
    exact hcore k₀ hq hr hqr hr2 hk₀1 hk₀2 s hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother

/-! ## 3. 非形状三支 case 分裂核心（等价） -/

/-- 伙伴 r 标记数 `≤1` ⇒ 伙伴全满 q 表或标记型式。 -/
theorem partner_fullQ_or_pattern_of_markR_le_one
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card))
    (hb : markCountR22 Y₀ ≤ 1) :
    FullTableQ22 Y₀ ∨ MarkPattern22 q r Y₀ := by
  rcases partner_full_or_pattern22 hq hr hqr hX₀ hpair hdiv with
    h | h | h
  · exact Or.inl h
  · rw [fullTableR22_iff_markCount_eq_two] at h; omega
  · exact Or.inr h

/-- 伙伴 q 标记数 `≤1` ⇒ 伙伴全满 r 表或标记型式。 -/
theorem partner_fullR_or_pattern_of_markQ_le_one
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card))
    (ha : markCountQ22 Y₀ ≤ 1) :
    FullTableR22 Y₀ ∨ MarkPattern22 q r Y₀ := by
  rcases partner_full_or_pattern22 hq hr hqr hX₀ hpair hdiv with
    h | h | h
  · rw [fullTableQ22_iff_markCount_eq_two] at h; omega
  · exact Or.inl h
  · exact Or.inr h

/-- 非形状 `(1,1)` 支乘子 `m=q` 案核心：伙伴全满 q 表或标记型式。 -/
def SupportCore22NoShape11CaseQ (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        (∃ m, X₀.card = q * r * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r ∧
          X₀.card ≠ 3 ∧
          (m = q ∧ padicValNat q X₀.card = 2 ∧
              padicValNat r X₀.card = 1)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableQ22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(1,1)` 支乘子 `m=r` 案核心（镜像）。 -/
def SupportCore22NoShape11CaseR (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        (∃ m, X₀.card = q * r * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r ∧
          X₀.card ≠ 3 ∧
          (m = r ∧ padicValNat q X₀.card = 1 ∧
              padicValNat r X₀.card = 2)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableR22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(1,1)` 支乘子互素案核心。 -/
def SupportCore22NoShape11CaseCoprime (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        (∃ m, X₀.card = q * r * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r ∧
          X₀.card ≠ 3 ∧
          (¬ q ∣ m ∧ ¬ r ∣ m ∧ padicValNat q X₀.card = 1 ∧
              padicValNat r X₀.card = 1 ∧
              markCountQ22 Y₀ ≤ 1 ∧ markCountR22 Y₀ ≤ 1 ∧
              MarkPattern22 q r Y₀)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        False

/-- 非形状 `(1,0)` 双奇案核心：伙伴全满 r 表或标记型式。 -/
def SupportCore22NoShape10CaseOdd (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 → r < q →
        (q ≠ 2 ∧ r ≠ 2 ∧ ∃ m, X₀.card = q * r * m ∧
            1 ≤ m ∧ r * m ≤ q ∧ ¬ q ∣ m ∧
            padicValNat q X₀.card = 1 ∧
            markCountQ22 Y₀ ≤ 1) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableR22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(1,0)` 二元乘子 `m=2` 案核心：伙伴标记型式。 -/
def SupportCore22NoShape10CaseBin2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 → r < q →
        (r = 2 ∧ ∃ m, X₀.card = q * m ∧
            (m = 2 ∧ padicValNat 2 X₀.card = 1 ∧
                padicValNat q X₀.card = 1)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        MarkPattern22 q r Y₀ →
        False

/-- 非形状 `(1,0)` 二元乘子 `m=3` 案核心：伙伴全满 q 表或标记型式。 -/
def SupportCore22NoShape10CaseBin3 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 → r < q →
        (r = 2 ∧ ∃ m, X₀.card = q * m ∧
            (m = 3 ∧ padicValNat 2 X₀.card = 0)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableQ22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(1,0)` 二元乘子 `m=4` 案核心：伙伴全满 r 表或标记型式。 -/
def SupportCore22NoShape10CaseBin4 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 → r < q →
        (r = 2 ∧ ∃ m, X₀.card = q * m ∧
            (m = 4 ∧ padicValNat 2 X₀.card = 2 ∧
                padicValNat q X₀.card = 1)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableR22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(0,1)` 双奇案核心（镜像）。 -/
def SupportCore22NoShape01CaseOdd (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 → q < r →
        (q ≠ 2 ∧ r ≠ 2 ∧ ∃ m, X₀.card = q * r * m ∧
            1 ≤ m ∧ q * m ≤ r ∧ ¬ r ∣ m ∧
            padicValNat r X₀.card = 1 ∧
            markCountR22 Y₀ ≤ 1) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableQ22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(0,1)` 二元乘子 `m=2` 案核心（镜像）。 -/
def SupportCore22NoShape01CaseBin2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 → q < r →
        (q = 2 ∧ ∃ m, X₀.card = r * m ∧
            (m = 2 ∧ padicValNat 2 X₀.card = 1 ∧
                padicValNat r X₀.card = 1)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        MarkPattern22 q r Y₀ →
        False

/-- 非形状 `(0,1)` 二元乘子 `m=3` 案核心（镜像）。 -/
def SupportCore22NoShape01CaseBin3 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 → q < r →
        (q = 2 ∧ ∃ m, X₀.card = r * m ∧
            (m = 3 ∧ padicValNat 2 X₀.card = 0)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableR22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(0,1)` 二元乘子 `m=4` 案核心（镜像）。 -/
def SupportCore22NoShape01CaseBin4 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 → q < r →
        (q = 2 ∧ ∃ m, X₀.card = r * m ∧
            (m = 4 ∧ padicValNat 2 X₀.card = 2 ∧
                padicValNat r X₀.card = 1)) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        (FullTableQ22 Y₀ ∨ MarkPattern22 q r Y₀) →
        False

/-- 非形状 `(1,1)` 三案合取等价 primed 核心。 -/
theorem supportCore22NoShape11_cases_iff_prime :
    (SupportCore22NoShape11CaseQ q r ∧
      SupportCore22NoShape11CaseR q r ∧
      SupportCore22NoShape11CaseCoprime q r) ↔
      SupportCore22NoShape11' q r := by
  constructor
  · rintro ⟨hQ, hR, hC⟩ hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair
      hdiv hle1 hle2 hfullQ hfullR ha hb hm hpartnerQ hpartnerR
    obtain ⟨m, hm, hm2, hmq, hmr, hcard3, hcase⟩ := hm
    rcases hcase with hcase | hcase | hcase
    · have hb' : markCountR22 Y₀ ≤ 1 := by
        have hvr := hcase.2.2; omega
      exact hQ hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb
        ⟨m, hm, hm2, hmq, hmr, hcard3, hcase⟩ hpartnerQ hpartnerR
        (partner_fullQ_or_pattern_of_markR_le_one hq hr hqr hX₀
          hpair hdiv hb')
    · have ha' : markCountQ22 Y₀ ≤ 1 := by
        have hvq := hcase.2.1; omega
      exact hR hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb
        ⟨m, hm, hm2, hmq, hmr, hcard3, hcase⟩ hpartnerQ hpartnerR
        (partner_fullR_or_pattern_of_markQ_le_one hq hr hqr hX₀
          hpair hdiv ha')
    · exact hC hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb
        ⟨m, hm, hm2, hmq, hmr, hcard3, hcase⟩ hpartnerQ hpartnerR
  · intro hcore
    refine ⟨?_, ?_, ?_⟩
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hm hpartnerQ hpartnerR _
      obtain ⟨m, hm, hm2, hmq, hmr, hcard3, hcase⟩ := hm
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
                hle1 hle2 hfullQ hfullR ha hb _ hpartnerQ hpartnerR
      exact ⟨m, hm, hm2, hmq, hmr, hcard3, Or.inl hcase⟩
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hm hpartnerQ hpartnerR _
      obtain ⟨m, hm, hm2, hmq, hmr, hcard3, hcase⟩ := hm
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
                hle1 hle2 hfullQ hfullR ha hb _ hpartnerQ hpartnerR
      exact ⟨m, hm, hm2, hmq, hmr, hcard3, Or.inr (Or.inl hcase)⟩
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hm hpartnerQ hpartnerR
      obtain ⟨m, hm, hm2, hmq, hmr, hcard3, hcase⟩ := hm
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
                hle1 hle2 hfullQ hfullR ha hb _ hpartnerQ hpartnerR
      exact ⟨m, hm, hm2, hmq, hmr, hcard3, Or.inr (Or.inr hcase)⟩

/-- 非形状 `(1,0)` 四案合取等价 primed 核心。 -/
theorem supportCore22NoShape10_cases_iff_prime :
    (SupportCore22NoShape10CaseOdd q r ∧
      SupportCore22NoShape10CaseBin2 q r ∧
      SupportCore22NoShape10CaseBin3 q r ∧
      SupportCore22NoShape10CaseBin4 q r) ↔
      SupportCore22NoShape10' q r := by
  constructor
  · rintro ⟨hOdd, hB2, hB3, hB4⟩ hq hr hqr s _ hs hqs hrs X₀ Y₀
      hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hrq hm
      hpartnerQ hpartnerR
    rcases hm with hcase | ⟨hr2, m, hm, hinner⟩
    · have hmarkle : markCountQ22 Y₀ ≤ 1 := by
        obtain ⟨-, -, m, -, -, -, -, -, hmarkle⟩ := hcase
        exact hmarkle
      exact hOdd hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR ha hb hrq hcase hpartnerQ
        hpartnerR
        (partner_fullR_or_pattern_of_markQ_le_one hq hr hqr hX₀
          hpair hdiv hmarkle)
    · rcases hinner with hinner | hinner | hinner
      · have ha' : markCountQ22 Y₀ ≤ 1 := by
          have hvq := hinner.2.2; omega
        have hb' : markCountR22 Y₀ ≤ 1 := by
          have hv_r : padicValNat r X₀.card = 1 := by
            rw [congrArg (fun p : ℕ => padicValNat p X₀.card) hr2]
            exact hinner.2.1
          omega
        exact hB2 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
          hle1 hle2 hfullQ hfullR ha hb hrq
          ⟨hr2, m, hm, hinner⟩ hpartnerQ hpartnerR
          (partner_pattern_of_marks_le_one hq hr hqr hX₀ hpair
            hdiv ha' hb')
      · have hb' : markCountR22 Y₀ ≤ 1 := by
          have hv : padicValNat r X₀.card = padicValNat 2 X₀.card :=
            congrArg (fun p : ℕ => padicValNat p X₀.card) hr2
          have hv2 := hinner.2; omega
        exact hB3 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
          hle1 hle2 hfullQ hfullR ha hb hrq
          ⟨hr2, m, hm, hinner⟩ hpartnerQ hpartnerR
          (partner_fullQ_or_pattern_of_markR_le_one hq hr hqr hX₀
            hpair hdiv hb')
      · have ha' : markCountQ22 Y₀ ≤ 1 := by
          have hvq := hinner.2.2; omega
        exact hB4 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
          hle1 hle2 hfullQ hfullR ha hb hrq
          ⟨hr2, m, hm, hinner⟩ hpartnerQ hpartnerR
          (partner_fullR_or_pattern_of_markQ_le_one hq hr hqr hX₀
            hpair hdiv ha')
  · intro hcore
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hrq hcase hpartnerQ hpartnerR _
      exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR ha hb hrq (Or.inl hcase)
        hpartnerQ hpartnerR
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hrq hcase hpartnerQ hpartnerR _
      obtain ⟨hr2, m, hm, hinner⟩ := hcase
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR ha hb hrq _ hpartnerQ hpartnerR
      refine Or.inr ⟨hr2, m, hm, ?_⟩
      exact Or.inl hinner
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hrq hcase hpartnerQ hpartnerR _
      obtain ⟨hr2, m, hm, hinner⟩ := hcase
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
                hle1 hle2 hfullQ hfullR ha hb hrq _ hpartnerQ hpartnerR
      refine Or.inr ⟨hr2, m, hm, ?_⟩
      exact Or.inr (Or.inl hinner)
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hrq hcase hpartnerQ hpartnerR _
      obtain ⟨hr2, m, hm, hinner⟩ := hcase
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
                hle1 hle2 hfullQ hfullR ha hb hrq _ hpartnerQ hpartnerR
      refine Or.inr ⟨hr2, m, hm, ?_⟩
      exact Or.inr (Or.inr hinner)

/-- 非形状 `(0,1)` 四案合取等价 primed 核心（镜像）。 -/
theorem supportCore22NoShape01_cases_iff_prime :
    (SupportCore22NoShape01CaseOdd q r ∧
      SupportCore22NoShape01CaseBin2 q r ∧
      SupportCore22NoShape01CaseBin3 q r ∧
      SupportCore22NoShape01CaseBin4 q r) ↔
      SupportCore22NoShape01' q r := by
  constructor
  · rintro ⟨hOdd, hB2, hB3, hB4⟩ hq hr hqr s _ hs hqs hrs X₀ Y₀
      hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hqr' hm
      hpartnerQ hpartnerR
    rcases hm with hcase | ⟨hq2, m, hm, hinner⟩
    · have hmarkle : markCountR22 Y₀ ≤ 1 := by
        obtain ⟨-, -, m, -, -, -, -, -, hmarkle⟩ := hcase
        exact hmarkle
      exact hOdd hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR ha hb hqr' hcase hpartnerQ
        hpartnerR
        (partner_fullQ_or_pattern_of_markR_le_one hq hr hqr hX₀
          hpair hdiv hmarkle)
    · rcases hinner with hinner | hinner | hinner
      · have hb' : markCountR22 Y₀ ≤ 1 := by
          have hvr := hinner.2.2; omega
        have ha' : markCountQ22 Y₀ ≤ 1 := by
          have hv_q : padicValNat q X₀.card = 1 := by
            rw [congrArg (fun p : ℕ => padicValNat p X₀.card) hq2]
            exact hinner.2.1
          omega
        exact hB2 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
          hle1 hle2 hfullQ hfullR ha hb hqr'
          ⟨hq2, m, hm, hinner⟩ hpartnerQ hpartnerR
          (partner_pattern_of_marks_le_one hq hr hqr hX₀ hpair
            hdiv ha' hb')
      · have ha' : markCountQ22 Y₀ ≤ 1 := by
          have hv : padicValNat q X₀.card = padicValNat 2 X₀.card :=
            congrArg (fun p : ℕ => padicValNat p X₀.card) hq2
          have hv2 := hinner.2; omega
        exact hB3 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
          hle1 hle2 hfullQ hfullR ha hb hqr'
          ⟨hq2, m, hm, hinner⟩ hpartnerQ hpartnerR
          (partner_fullR_or_pattern_of_markQ_le_one hq hr hqr hX₀
            hpair hdiv ha')
      · have hb' : markCountR22 Y₀ ≤ 1 := by
          have hvr := hinner.2.2; omega
        exact hB4 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
          hle1 hle2 hfullQ hfullR ha hb hqr'
          ⟨hq2, m, hm, hinner⟩ hpartnerQ hpartnerR
          (partner_fullQ_or_pattern_of_markR_le_one hq hr hqr hX₀
            hpair hdiv hb')
  · intro hcore
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hqr' hcase hpartnerQ hpartnerR _
      exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR ha hb hqr' (Or.inl hcase)
        hpartnerQ hpartnerR
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hqr' hcase hpartnerQ hpartnerR _
      obtain ⟨hq2, m, hm, hinner⟩ := hcase
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR ha hb hqr' _ hpartnerQ hpartnerR
      refine Or.inr ⟨hq2, m, hm, ?_⟩
      exact Or.inl hinner
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hqr' hcase hpartnerQ hpartnerR _
      obtain ⟨hq2, m, hm, hinner⟩ := hcase
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
                hle1 hle2 hfullQ hfullR ha hb hqr' _ hpartnerQ hpartnerR
      refine Or.inr ⟨hq2, m, hm, ?_⟩
      exact Or.inr (Or.inl hinner)
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hqr' hcase hpartnerQ hpartnerR _
      obtain ⟨hq2, m, hm, hinner⟩ := hcase
      apply hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
                hle1 hle2 hfullQ hfullR ha hb hqr' _ hpartnerQ hpartnerR
      refine Or.inr ⟨hq2, m, hm, ?_⟩
      exact Or.inr (Or.inr hinner)

/-! ## 4. 奇剩余 Core10（等价） -/

/-- **奇剩余核心 Core10**：Core9 多带标记三元组取值、伙伴三元组界、乘子整除 `q^a r^b ∣ m`。 -/
def OddRemainingCore10 (q r t : ℕ) [NeZero q] [NeZero r] [NeZero t] :
    Prop :=
  q.Prime → r.Prime → t.Prime → t ≠ 2 → q ≠ r → t ≠ q → t ≠ r →
    ∀ X' : Finset (Red q r t), X'.Nonempty →
      t ∣ X'.card → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r t) →
      ¬ TwoFullRed X' →
      ¬ (q ^ 2 * r * t < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      (∃ Y' : Finset (Red q r t), IsSpectralPair X' Y') →
      MarkPatternRed X' →
      X'.card ≤ r ^ 2 * t * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * t * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * t ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat t X'.card →
      ¬ SaturatedOddCard q r t X'.card →
      markCountQRed X' ≤ 1 → markCountRRed X' ≤ 1 →
      (∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        markCountQRed Y' ≤ 1 ∧ markCountRRed Y' ≤ 1) →
      X'.card ≤ r ^ 2 * t * q → X'.card ≤ q ^ 2 * t * r →
      (∃ m, X'.card = t * m ∧ m ≤ r ^ 2 * q ∧ m ≤ q ^ 2 * r) →
      ((markCountTRed X' = 1 ∧ markCountQRed X' ≤ 1 ∧
          markCountRRed X' ≤ 1) ∨
        (markCountTRed X' = 0 ∧ markCountQRed X' ≤ 1 ∧
          markCountRRed X' ≤ 1)) →
      (∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        ¬ TwoFullRed Y' ∧ MarkPatternRed Y' ∧
        X'.card ≤ r ^ 2 * t * q ^ markCountQRed Y' ∧
        X'.card ≤ q ^ 2 * t * r ^ markCountRRed Y' ∧
        X'.card ≤ q ^ 2 * r ^ 2 * t ^ markCountTRed Y' ∧
        markCountQRed Y' ≤ padicValNat q X'.card ∧
        markCountRRed Y' ≤ padicValNat r X'.card ∧
        markCountTRed Y' ≤ padicValNat t X'.card) →
      q ^ markCountQRed X' * r ^ markCountRRed X' * t ∣ X'.card →
      (∃ m, X'.card = t * m ∧
        q ^ markCountQRed X' * r ^ markCountRRed X' ≤ m ∧
        m ≤ r ^ 2 * q ∧ m ≤ q ^ 2 * r) →
      ((markCountQRed X' = 0 ∨ markCountQRed X' = 1) ∧
        (markCountRRed X' = 0 ∨ markCountRRed X' = 1) ∧
        (markCountTRed X' = 0 ∨ markCountTRed X' = 1)) →
      (∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        markCountQRed Y' ≤ 1 ∧ markCountRRed Y' ≤ 1 ∧
        markCountTRed Y' ≤ 1) →
      (∃ m, X'.card = t * m ∧
        q ^ markCountQRed X' * r ^ markCountRRed X' ∣ m ∧
        m ≤ r ^ 2 * q ∧ m ≤ q ^ 2 * r) →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **奇 Core10 等价**：多带数据皆由 Core9 假设导出。 -/
theorem oddRemainingCore10_iff_core9 :
    OddRemainingCore10 q r t ↔ OddRemainingCore9 q r t := by
  constructor
  · intro hcore
    intro hq hr ht ht2 hqr htq htr X' hX' htN hsat_card hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR' hm hpattern' hpartner' hdvd hmlow
    have hc1 : markCountTRed X' ≤ 1 := markCountTRed_le_one X'
    have hmlow2 := hmlow
    obtain ⟨m, hm_eq, -, hm1, hm2⟩ := hmlow2
    have hmdvd : q ^ markCountQRed X' * r ^ markCountRRed X' ∣ m := by
      apply Nat.dvd_of_mul_dvd_mul_left ht.pos
      have h : t * (q ^ markCountQRed X' * r ^ markCountRRed X')
          ∣ t * m := by
        rw [← hm_eq]
        convert hdvd using 1
        ring
      exact h
    exact hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat_card
      hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ
      hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR' hm
      hpattern' hpartner' hdvd hmlow
      ⟨by omega, by omega, by omega⟩
      (fun Y' hs => ⟨(hpartner Y' hs).1, (hpartner Y' hs).2,
        markCountTRed_le_one Y'⟩)
      ⟨m, hm_eq, hmdvd, hm1, hm2⟩
  · intro hcore
    intro hq hr ht ht2 hqr htq htr X' hX' htN hsat_card hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR' hm hpattern' hpartner' hdvd hmlow _ _ _
    exact hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat_card
      hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ
      hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR' hm
      hpattern' hpartner' hdvd hmlow

/-- 奇 Core10 ⇒ `OddRemainingSupply'`。 -/
theorem oddRemainingSupply'_of_core10
    (hcore : OddRemainingCore10 q r t) :
    OddRemainingSupply' q r t :=
  oddRemainingSupply'_of_core9
    (oddRemainingCore10_iff_core9.mp hcore)


/-! ## 5. 二元剩余 Core10 五案（等价） -/

/-- **二元 Core10 通用案多带 t 标记界与 `markT=1 ⇒ 2∣N`**。 -/
def BinaryRemainingCore10Gen (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ TwoFullRed X' → ¬ TwoFullRed Y' →
      ¬ SaturatedBinaryCard q r X'.card →
      MarkPatternRed X' → MarkPatternRed Y' →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat 2 X'.card →
      (markCountQRed X' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed X' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      (markCountQRed Y' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed Y' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      markCountQRed X' ≤ 1 → markCountRRed X' ≤ 1 →
      markCountQRed Y' ≤ 1 → markCountRRed Y' ≤ 1 →
      markCountTRed X' ≤ 1 ∧ markCountTRed Y' ≤ 1 ∧
        (markCountTRed X' = 1 → 2 ∣ X'.card) ∧
        (markCountTRed Y' = 1 → 2 ∣ X'.card) →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core10 `N=q²` 案多带精确赋值**。 -/
def BinaryRemainingCore10Q2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ TwoFullRed X' → ¬ TwoFullRed Y' →
      ¬ SaturatedBinaryCard q r X'.card →
      MarkPatternRed X' → MarkPatternRed Y' →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat 2 X'.card →
      (markCountQRed X' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed X' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      (markCountQRed Y' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed Y' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = q ^ 2 → markCountRRed X' = 0 →
      markCountRRed Y' = 0 → markCountTRed X' = 0 →
      markCountTRed Y' = 0 →
      padicValNat q X'.card = 2 ∧ padicValNat r X'.card = 0 ∧
        padicValNat 2 X'.card = 0 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core10 `N=q²r` 案多带精确赋值**。 -/
def BinaryRemainingCore10Q2R (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ TwoFullRed X' → ¬ TwoFullRed Y' →
      ¬ SaturatedBinaryCard q r X'.card →
      MarkPatternRed X' → MarkPatternRed Y' →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat 2 X'.card →
      (markCountQRed X' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed X' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      (markCountQRed Y' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed Y' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = q ^ 2 * r → markCountTRed X' = 0 →
      markCountTRed Y' = 0 → markCountRRed X' ≤ 1 →
      markCountRRed Y' ≤ 1 →
      padicValNat q X'.card = 2 ∧ padicValNat r X'.card = 1 ∧
        padicValNat 2 X'.card = 0 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core10 `N=r²` 案多带精确赋值**。 -/
def BinaryRemainingCore10R2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ TwoFullRed X' → ¬ TwoFullRed Y' →
      ¬ SaturatedBinaryCard q r X'.card →
      MarkPatternRed X' → MarkPatternRed Y' →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat 2 X'.card →
      (markCountQRed X' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed X' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      (markCountQRed Y' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed Y' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = r ^ 2 → markCountQRed X' = 0 →
      markCountQRed Y' = 0 → markCountTRed X' = 0 →
      markCountTRed Y' = 0 →
      padicValNat r X'.card = 2 ∧ padicValNat q X'.card = 0 ∧
        padicValNat 2 X'.card = 0 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core10 `N=qr²` 案多带精确赋值**。 -/
def BinaryRemainingCore10QR2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ TwoFullRed X' → ¬ TwoFullRed Y' →
      ¬ SaturatedBinaryCard q r X'.card →
      MarkPatternRed X' → MarkPatternRed Y' →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat 2 X'.card →
      (markCountQRed X' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed X' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      (markCountQRed Y' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed Y' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = q * r ^ 2 → markCountTRed X' = 0 →
      markCountTRed Y' = 0 → markCountQRed X' ≤ 1 →
      markCountQRed Y' ≤ 1 →
      padicValNat r X'.card = 2 ∧ padicValNat q X'.card = 1 ∧
        padicValNat 2 X'.card = 0 →
      TilesG X' ∧ TilesG Y'


/-- 二元 Core10 gen 案等价 Core9 案。 -/
theorem binaryRemainingCore10_gen_iff_core9 :
    BinaryRemainingCore10Gen q r ↔ BinaryRemainingCore9Gen q r := by
  constructor
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 ha1 hb1 ha1' hb1'
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 ha1 hb1 ha1' hb1' ⟨markCountTRed_le_one X', markCountTRed_le_one Y',
        fun h => by
          have hcardpos : 0 < X'.card := Finset.card_pos.mpr hX'
          have h1le : 1 ≤ padicValNat 2 X'.card := by omega
          simpa using (padicValNat_dvd_iff_le hcardpos.ne').mpr h1le,
        fun h => by
          have hcardpos : 0 < X'.card := Finset.card_pos.mpr hX'
          have h1le : 1 ≤ padicValNat 2 X'.card := by omega
          simpa using (padicValNat_dvd_iff_le hcardpos.ne').mpr h1le⟩
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 ha1 hb1 ha1' hb1' _
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 ha1 hb1 ha1' hb1'

/-- 二元 Core10 q2 案等价 Core9 案。 -/
theorem binaryRemainingCore10_q2_iff_core9 :
    BinaryRemainingCore10Q2 q r ↔ BinaryRemainingCore9Q2 q r := by
  constructor
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmR hmR' hmT hmT'
    have hvq2 : padicValNat q X'.card = 2 := by
      haveI : Fact q.Prime := ⟨hq⟩
      simp [hN]
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmR hmR' hmT hmT' ⟨hvq2,
        (padicValNat_qsq_binary hq hr hq2 hqr hN).1,
        (padicValNat_qsq_binary hq hr hq2 hqr hN).2⟩
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmR hmR' hmT hmT' _
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmR hmR' hmT hmT'

/-- 二元 Core10 q2r 案等价 Core9 案。 -/
theorem binaryRemainingCore10_q2r_iff_core9 :
    BinaryRemainingCore10Q2R q r ↔ BinaryRemainingCore9Q2R q r := by
  constructor
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmR hmR'
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmR hmR' ⟨padicValNat_eq_of_mul_pow (p := q) (M := r) (b := 2) hq
          hr.ne_zero
          (fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd))
          (by rw [hN]; ring),
        (padicValNat_qsq_mul_r_binary hq hr hq2 hr2 hqr hN).2,
        (padicValNat_qsq_mul_r_binary hq hr hq2 hr2 hqr hN).1⟩
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmR hmR' _
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmR hmR'

/-- 二元 Core10 r2 案等价 Core9 案。 -/
theorem binaryRemainingCore10_r2_iff_core9 :
    BinaryRemainingCore10R2 q r ↔ BinaryRemainingCore9R2 q r := by
  constructor
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmQ hmQ' hmT hmT'
    have hvr2 : padicValNat r X'.card = 2 := by
      haveI : Fact r.Prime := ⟨hr⟩
      simp [hN]
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmQ hmQ' hmT hmT' ⟨hvr2,
        (padicValNat_rsq_binary hq hr hr2 hqr hN).1,
        (padicValNat_rsq_binary hq hr hr2 hqr hN).2⟩
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmQ hmQ' hmT hmT' _
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmQ hmQ' hmT hmT'

/-- 二元 Core10 qr2 案等价 Core9 案。 -/
theorem binaryRemainingCore10_qr2_iff_core9 :
    BinaryRemainingCore10QR2 q r ↔ BinaryRemainingCore9QR2 q r := by
  constructor
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmQ hmQ'
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmQ hmQ' ⟨padicValNat_eq_of_mul_pow (p := r) (M := q) (b := 2) hr
          hq.ne_zero
          (fun hd => hqr
            ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm)
          (by rw [hN]),
        (padicValNat_q_mul_rsq_binary hq hr hq2 hr2 hqr hN).2,
        (padicValNat_q_mul_rsq_binary hq hr hq2 hr2 hqr hN).1⟩
  · intro hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmQ hmQ' _
    exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN hmT hmT' hmQ hmQ'

/-- **二元 Core10 五案等价**：合取恰是 `BinaryRemainingCore8`。 -/
theorem binaryRemainingCore10_five_iff_core8 :
    (BinaryRemainingCore10Gen q r ∧ BinaryRemainingCore10Q2 q r ∧
      BinaryRemainingCore10Q2R q r ∧ BinaryRemainingCore10R2 q r ∧
      BinaryRemainingCore10QR2 q r) ↔
      BinaryRemainingCore8 q r := by
  rw [← binaryRemainingCore9_five_iff_core8]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨binaryRemainingCore10_gen_iff_core9.mp h1,
      binaryRemainingCore10_q2_iff_core9.mp h2,
      binaryRemainingCore10_q2r_iff_core9.mp h3,
      binaryRemainingCore10_r2_iff_core9.mp h4,
      binaryRemainingCore10_qr2_iff_core9.mp h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨binaryRemainingCore10_gen_iff_core9.mpr h1,
      binaryRemainingCore10_q2_iff_core9.mpr h2,
      binaryRemainingCore10_q2r_iff_core9.mpr h3,
      binaryRemainingCore10_r2_iff_core9.mpr h4,
      binaryRemainingCore10_qr2_iff_core9.mpr h5⟩

/-- 二元 Core10 五案 ⇒ `BinaryRemainingSupply'`。 -/
theorem binaryRemainingSupply'_of_core10_five
    (h : BinaryRemainingCore10Gen q r ∧ BinaryRemainingCore10Q2 q r ∧
      BinaryRemainingCore10Q2R q r ∧ BinaryRemainingCore10R2 q r ∧
      BinaryRemainingCore10QR2 q r) :
    BinaryRemainingSupply' q r :=
  binaryRemainingSupply'_of_core8
    (binaryRemainingCore10_five_iff_core8.mp h)


/-! ## 6. 组装与含 2 真调用例 -/

/-- Core10 六支（形状伙伴数据三支 + 非形状 case 三支合取）
⇒ 完整 canonical 供给。 -/
theorem twoPrimeCanonicalSupply22_of_six10
    (hshape11 : ∀ k₀ l₀, SupportCore22Shape11At10 q r k₀ l₀)
    (hbinQ : ∀ l₀, SupportCore22ShapeBinQAt10 q r l₀)
    (hbinR : ∀ k₀, SupportCore22ShapeBinRAt10 q r k₀)
    (hnoshape11 : SupportCore22NoShape11CaseQ q r ∧
      SupportCore22NoShape11CaseR q r ∧
      SupportCore22NoShape11CaseCoprime q r)
    (hnoshape10 : SupportCore22NoShape10CaseOdd q r ∧
      SupportCore22NoShape10CaseBin2 q r ∧
      SupportCore22NoShape10CaseBin3 q r ∧
      SupportCore22NoShape10CaseBin4 q r)
    (hnoshape01 : SupportCore22NoShape01CaseOdd q r ∧
      SupportCore22NoShape01CaseBin2 q r ∧
      SupportCore22NoShape01CaseBin3 q r ∧
      SupportCore22NoShape01CaseBin4 q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_six
    (supportCore22Shape11At10_iff_at.mp hshape11)
    (supportCore22ShapeBinQAt10_iff_at.mp hbinQ)
    (supportCore22ShapeBinRAt10_iff_at.mp hbinR)
    ⟨supportCore22NoShape11_cases_iff_prime.mp hnoshape11,
      supportCore22NoShape10_cases_iff_prime.mp hnoshape10,
      supportCore22NoShape01_cases_iff_prime.mp hnoshape01⟩

/-- 例一（canonical 含 2，`(q,r)=(2,5)`）：Core10 六支真调用
完整供给；例外支无条件闭合（不再是假设）。 -/
theorem example_canonical10_25 :
    (((∀ k₀ l₀, SupportCore22Shape11At10 2 5 k₀ l₀) ∧
        (∀ l₀, SupportCore22ShapeBinQAt10 2 5 l₀) ∧
        (∀ k₀, SupportCore22ShapeBinRAt10 2 5 k₀) ∧
        (SupportCore22NoShape11CaseQ 2 5 ∧
          SupportCore22NoShape11CaseR 2 5 ∧
          SupportCore22NoShape11CaseCoprime 2 5) ∧
        (SupportCore22NoShape10CaseOdd 2 5 ∧
          SupportCore22NoShape10CaseBin2 2 5 ∧
          SupportCore22NoShape10CaseBin3 2 5 ∧
          SupportCore22NoShape10CaseBin4 2 5) ∧
        (SupportCore22NoShape01CaseOdd 2 5 ∧
          SupportCore22NoShape01CaseBin2 2 5 ∧
          SupportCore22NoShape01CaseBin3 2 5 ∧
          SupportCore22NoShape01CaseBin4 2 5)) →
      TwoPrimeCanonicalSupply22 2 5) ∧
    SupportCore22NoShapeExc' 2 5 :=
  ⟨fun h => twoPrimeCanonicalSupply22_of_six10 h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
    supportCore22NoShapeExc'_proved⟩

/-- 例二（奇含 2，`(q,r,t)=(2,5,3)`）：Core10 真调用供给，
且与 Core9 等价。 -/
theorem example_odd10_253 :
    (OddRemainingCore10 2 5 3 → OddRemainingSupply' 2 5 3) ∧
    (OddRemainingCore10 2 5 3 ↔ OddRemainingCore9 2 5 3) :=
  ⟨oddRemainingSupply'_of_core10, oddRemainingCore10_iff_core9⟩

/-- 例三（二元，`(q,r)=(3,5)`，第三轴为 2）：Core10 五案
真调用供给，且与 Core8 等价。 -/
theorem example_binary10_35 :
    ((BinaryRemainingCore10Gen 3 5 ∧ BinaryRemainingCore10Q2 3 5 ∧
        BinaryRemainingCore10Q2R 3 5 ∧ BinaryRemainingCore10R2 3 5 ∧
        BinaryRemainingCore10QR2 3 5) →
      BinaryRemainingSupply' 3 5) ∧
    ((BinaryRemainingCore10Gen 3 5 ∧ BinaryRemainingCore10Q2 3 5 ∧
        BinaryRemainingCore10Q2R 3 5 ∧ BinaryRemainingCore10R2 3 5 ∧
        BinaryRemainingCore10QR2 3 5) ↔
      BinaryRemainingCore8 3 5) :=
  ⟨binaryRemainingSupply'_of_core10_five,
    binaryRemainingCore10_five_iff_core8⟩

/-! ## 验收：签名与公理 -/

#check @ratio_cube
#check @exists_pair_order_four
#check @pair_cond_of_ratio_nine
#check @pair_cond_of_ratio_three
#check @exc_case_23
#check @supportCore22NoShapeExc'_proved
#check @supportCore22NoShapeExc_proved
#check @twoPrimeCanonicalSupply22_of_six
#check @SupportCore22Shape11At10
#check @supportCore22Shape11At10_iff_at
#check @supportCore22ShapeBinQAt10_iff_at
#check @supportCore22ShapeBinRAt10_iff_at
#check @supportCore22NoShape11_cases_iff_prime
#check @supportCore22NoShape10_cases_iff_prime
#check @supportCore22NoShape01_cases_iff_prime
#check @OddRemainingCore10
#check @oddRemainingCore10_iff_core9
#check @BinaryRemainingCore10Gen
#check @binaryRemainingCore10_five_iff_core8
#check @twoPrimeCanonicalSupply22_of_six10
#check @example_canonical10_25
#check @example_odd10_253
#check @example_binary10_35

#print axioms ratio_cube
#print axioms fourier_zero_of_pair
#print axioms exists_pair_order_four
#print axioms pair_cond_of_ratio_nine
#print axioms pair_cond_of_ratio_three
#print axioms exc_case_23
#print axioms supportCore22NoShapeExc'_proved
#print axioms supportCore22NoShapeExc_proved
#print axioms twoPrimeCanonicalSupply22_of_six
#print axioms supportCore22Shape11At10_iff_at
#print axioms supportCore22ShapeBinQAt10_iff_at
#print axioms supportCore22ShapeBinRAt10_iff_at
#print axioms supportCore22NoShape11_cases_iff_prime
#print axioms supportCore22NoShape10_cases_iff_prime
#print axioms supportCore22NoShape01_cases_iff_prime
#print axioms oddRemainingCore10_iff_core9
#print axioms oddRemainingSupply'_of_core10
#print axioms binaryRemainingCore10_gen_iff_core9
#print axioms binaryRemainingCore10_q2_iff_core9
#print axioms binaryRemainingCore10_five_iff_core8
#print axioms binaryRemainingSupply'_of_core10_five
#print axioms twoPrimeCanonicalSupply22_of_six10
#print axioms example_canonical10_25
#print axioms example_odd10_253
#print axioms example_binary10_35


end PaqBRC.SquareBatch10B
