module

public import PaqBRC.SquareBatch70A2
public import PaqBRC.SquareBatch70B1

@[expose] public section

/-!
# 三平方 batch71 项 A2（唯一负责 SquareBatch71A2）

派单 batch71 A2/B1 节第一部分（radialization / Bessel /
shell kernel / saturated slices）+ G1–G9 优先项。
原稿：`coordination/papers/note222-original/note-045.md`、
`coordination/papers/note045-dependencies/note-015/041/042/043.md`、
note-202/207（G 线）。反向无条件（batch62 起）、正向仍条件，
本文件不标双向、不宣称 h45 已证。

## 本文件真证（任意指数 a,c；p,q 不同素数，含 2）

* §1 **一般指数 weighted family**（note045 输入逐字推广
  70B1 的 square 形到 `G=C_(p^a)×C_(q^c)`）：`m` 非负有理
  （只在 dual 上，不假设 m̂ 正）、`m 0=1`、total `n`、每
  member 基数 `n` 且 `m̂` 在其一切非零差上为零。
  **Bessel**：正的非原点 atom 是每 member 的真 Fourier 零点；
  **每 atom ≤1**（Gram/Bessel 系数论证，n>0 时）。
* §2 **independent unit radialization**：对两轴单位群独立平均
  `m̄(ξ)=avg_(u,v) m(uξ₁,vξ₂)`。有理权重 + CRT 把独立单位对
  实现为共同乘子 `w`（与 `p^a q^c` 互素）+ cyclotomic Galois
  共轭（有理版 `galois_vanish_rat71`，机制同 65A2 整数版）
  ⇒ `m̄` 仍是同一 family 的 weighted family、单位不变
  （径向）、atom ≤1、原点 1、total n。
* §3 **signed shell kernel**：shell 质量
  `μ(i,j)=Σ_(ord ξ₁=p^i,ord ξ₂=q^j) m̄(ξ)`，`μ(0,0)=1`、
  `Σμ=n`、`μ(i,j)≤φ(p^i)φ(q^j)`（特别 `μ(1,0)≤p−1`）。
  一轴 shell 特征和（子群差分 Möbius 形真证）：差 `x` 首异
  digit 深度 `d`（`s^(d−1)∣x.val`、`s^d∤x.val`；恒等坐标
  `d=h+1`）时归一化因子 `i<d:1`、`i=d:−1/(s−1)`、`i>d:0`。
  两轴 simultaneous equation
  `m̂̄(d)=Σ_(i,j) μ(i,j)K_p(i,d_p)K_q(j,d_q)` 精确成立，
  非零差时 RHS=0；relative mixed additive cube 二阶差分
  恒等式精确成立（内点 `d_p<a,d_q<c`；系数
  `pq/((p−1)(q−1))` 等；边界情形未延拓）。
* §4 **saturated low shell 切片**：`μ(1,0)=p−1` ⇒ shell
  (1,0) 每 atom 恰 1 ⇒ 每 member 在该 shell 全 Fourier 零
  ⇒ p-low digit 各类计数全等 `n/p`（`p∣n`）；剥 pLOW 的
  quotient dual pushforward（纤维求和除以 p）原点 1、
  total `n/p`，每物理切片（固定 low digit、删 digit）基数
  `n/p` 且对 pushforward 真 weighted orthogonality。
  Unary 版：member 本身 unary 且 `μ(1,0)=0` 时无除法
  pushforward 切片仍 exact；单 `μ(1,0)=0` 不推出 unary
  （comparison 论证缺，精确缺口登记文末）。
* §5 **G1–G9 优先有限核**：comparator 等 contrast + 等行/列
  和 ⇒ palette 表全等 ⇒ 整 r 周期 + `r∣card`（202 palette
  步的有限核，r 指数一、p 水平 ≤2、a+b 范围不变）；
  all-variant carry 的平移 Fourier 零保持 + 共同 list 消费
  （207 §C 变体真平移形）。

## 定义对照 / 残余

`productChar₂` 沿 CRTBridge；`WeightedFamily45`（70B1 square）
是本文件 `WeightedFamily71` 在 `a=c=2` 的字面特例（§1 对照
定理）。新定义仅一般族、径向平均、shell 质量/核、pushforward，
均显式定义非 supply 打包。残余（文末详列）：note041 §1 signed
refinement 本体、042/043/045 路径对齐、h45 本体、interior
unary exact weighted deletion（_35 缺失，给精确方程待 root）、
G1 Fourier 来源、G4/G8 168 Fourier lift 等均未证。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch71A2

open Finset
open PaqBRC.SquareBatch70A2
open PaqBRC.SquareBatch70B1
open Polynomial

variable {p q a c : ℕ} [NeZero (p ^ a)] [NeZero (q ^ c)]

/-- 一般指数环境 `G = C_(p^a) × C_(q^c)`（自对偶识别）。 -/
abbrev G71 (p q a c : ℕ) := ZMod (p ^ a) × ZMod (q ^ c)

/-- 两轴 Fourier 和（member 侧）。 -/
noncomputable def fourier71 (Y : Finset (G71 p q a c))
    (ξ : G71 p q a c) : ℂ :=
  ∑ y ∈ Y, CRTBridge.productChar₂ y ξ

/-- weight 的 Fourier 变换 `m̂(d)=Σ_ξ m(ξ)χ(ξ·d)`。 -/
noncomputable def mhat71 (m : G71 p q a c → ℚ)
    (d : G71 p q a c) : ℂ :=
  ∑ ξ, (m ξ : ℂ) * CRTBridge.productChar₂ ξ d

/-- **note045 exact weighted family（任意指数）**：`m` 非负
有理（dual 上）、`m 0=1`、total `n`；每 member 基数 `n` 且
`m̂` 在其一切非零差上消失。不假设 m̂ 正性。 -/
def WeightedFamily71 (m : G71 p q a c → ℚ) (n : ℕ)
    (Fam : Set (Finset (G71 p q a c))) : Prop :=
  (∀ ξ, 0 ≤ m ξ) ∧ m 0 = 1 ∧ (∑ ξ, m ξ) = n ∧
    ∀ Y ∈ Fam, Y.card = n ∧
      ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → mhat71 m (y - y') = 0

/-- square 特例对照：70B1 `WeightedFamily45` 是 `a=c=2` 字面形。 -/
theorem weightedFamily45_iff71 [NeZero p] [NeZero q]
    {m : G71 p q 2 2 → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q 2 2))} :
    WeightedFamily71 m n Fam ↔ WeightedFamily45 m n Fam := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun Y hY => ⟨(h4 Y hY).1,
      fun y hy y' hy' hne => (h4 Y hY).2 y hy y' hy' hne⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun Y hY => ⟨(h4 Y hY).1,
      fun y hy y' hy' hne => (h4 Y hY).2 y hy y' hy' hne⟩⟩

/-! ## §1 特征基本恒等式与 Bessel -/

theorem productChar71_symm (x y : G71 p q a c) :
    CRTBridge.productChar₂ x y = CRTBridge.productChar₂ y x := by
  unfold CRTBridge.productChar₂
  rw [mul_comm x.1 y.1, mul_comm x.2 y.2]

theorem productChar71_zero_right (x : G71 p q a c) :
    CRTBridge.productChar₂ x 0 = 1 := by
  simp [CRTBridge.productChar₂]

theorem productChar71_add_right (x y z : G71 p q a c) :
    CRTBridge.productChar₂ x (y + z) =
      CRTBridge.productChar₂ x y * CRTBridge.productChar₂ x z := by
  unfold CRTBridge.productChar₂
  simp only [Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

theorem productChar71_add_left (x y z : G71 p q a c) :
    CRTBridge.productChar₂ (x + y) z =
      CRTBridge.productChar₂ x z * CRTBridge.productChar₂ y z := by
  rw [productChar71_symm, productChar71_add_right,
    productChar71_symm x z, productChar71_symm y z]

theorem productChar71_norm (x y : G71 p q a c) :
    ‖CRTBridge.productChar₂ x y‖ = 1 := by
  unfold CRTBridge.productChar₂
  rw [norm_mul]
  simp [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem star_mul_self71 {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]
  norm_num

theorem productChar71_sub_right (x y z : G71 p q a c) :
    CRTBridge.productChar₂ x (y - z) =
      CRTBridge.productChar₂ x y *
        star (CRTBridge.productChar₂ x z) := by
  have h : CRTBridge.productChar₂ x (y - z) *
      CRTBridge.productChar₂ x z =
      CRTBridge.productChar₂ x y := by
    rw [← productChar71_add_right, sub_add_cancel]
  have hnorm : star (CRTBridge.productChar₂ x z) *
      CRTBridge.productChar₂ x z = 1 :=
    star_mul_self71 (productChar71_norm x z)
  calc CRTBridge.productChar₂ x (y - z)
      = CRTBridge.productChar₂ x (y - z) *
          (star (CRTBridge.productChar₂ x z) *
            CRTBridge.productChar₂ x z) := by
        rw [hnorm, mul_one]
    _ = CRTBridge.productChar₂ x y *
          star (CRTBridge.productChar₂ x z) := by
        rw [← h]; ring

/-- 能量恒等式：`Σ_η m(η)|Ŷ(η)|² = n²`（实形）。 -/
theorem energy71 {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam) :
    ∑ η, (m η : ℝ) * Complex.normSq (fourier71 Y η)
      = (n : ℝ) ^ 2 := by
  classical
  obtain ⟨hnn, hm0, htot, hmem⟩ := h
  obtain ⟨hcard, hvan⟩ := hmem Y hY
  have henergy : (∑ η, (((m η : ℝ) *
      Complex.normSq (fourier71 Y η) : ℝ) : ℂ)) = (n : ℂ) ^ 2 := by
    have hterm : ∀ η : G71 p q a c,
        (((m η : ℝ) * Complex.normSq (fourier71 Y η) : ℝ) : ℂ)
          = ∑ y ∈ Y, ∑ y' ∈ Y, (m η : ℂ) *
              CRTBridge.productChar₂ η (y - y') := by
      intro η
      have hnorm : (Complex.normSq (fourier71 Y η) : ℂ) =
          fourier71 Y η * star (fourier71 Y η) := by
        rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
        ring
      have hexpand : fourier71 Y η * star (fourier71 Y η) =
          ∑ y ∈ Y, ∑ y' ∈ Y,
            CRTBridge.productChar₂ η (y - y') := by
        unfold fourier71
        rw [star_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro y' _
        rw [productChar71_symm y η, productChar71_symm y' η,
          productChar71_sub_right]
      show (((m η : ℝ) * Complex.normSq (fourier71 Y η) : ℝ) : ℂ)
          = _
      rw [Complex.ofReal_mul, hnorm, hexpand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y' _
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun η _ => hterm η), Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => (n : ℂ))
      (fun y hy => ?_)]
    · rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    · rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl
        (g := fun y' => if y' = y then (n : ℂ) else 0)
        (fun y' hy' => ?_)]
      · simp [hy]
      · by_cases hyy : y' = y
        · subst hyy
          rw [if_pos rfl]
          simp only [sub_self, productChar71_zero_right, mul_one]
          have hsum_m : ∑ η, (m η : ℂ) = (n : ℂ) := by
            rw [← Rat.cast_sum, htot]; norm_cast
          exact hsum_m
        · rw [if_neg hyy]
          have := hvan y hy y' hy' (Ne.symm hyy)
          unfold mhat71 at this
          exact this
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  exact henergy

/-- **Bessel atom 引理**（note045 首步，任意指数）：正的
非原点 atom 是每 member 的真 Fourier 零点。 -/
theorem fourier71_eq_zero_of_atom {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    {ξ : G71 p q a c} (hξ : ξ ≠ 0) (hmξ : 0 < m ξ) :
    fourier71 Y ξ = 0 := by
  classical
  obtain ⟨hnn, hm0, htot, hmem⟩ := h
  obtain ⟨hcard, hvan⟩ := hmem Y hY
  set f : G71 p q a c → ℝ :=
    fun η => (m η : ℝ) * Complex.normSq (fourier71 Y η) with hf
  have hf_nonneg : ∀ η, 0 ≤ f η := fun η =>
    mul_nonneg (by exact_mod_cast hnn η) (Complex.normSq_nonneg _)
  have hsum_real : ∑ η, f η = (n : ℝ) ^ 2 :=
    energy71 ⟨hnn, hm0, htot, hmem⟩ hY
  have hf0 : f 0 = (n : ℝ) ^ 2 := by
    have hfourier0 : fourier71 Y 0 = (n : ℂ) := by
      unfold fourier71
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun y _ => productChar71_zero_right y),
        Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
    show (m 0 : ℝ) * Complex.normSq (fourier71 Y 0) = _
    rw [hm0, hfourier0]
    simp [Complex.normSq_apply, pow_two]
  have hle : f ξ ≤ ∑ η ∈ Finset.univ.erase 0, f η :=
    Finset.single_le_sum (fun η _ => hf_nonneg η)
      (Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ ξ⟩)
  have hsplit : f 0 + ∑ η ∈ Finset.univ.erase 0, f η = ∑ η, f η :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)
  have hfξ : f ξ = 0 := by
    have hle0 : f ξ ≤ 0 := by linarith
    exact le_antisymm hle0 (hf_nonneg ξ)
  have : Complex.normSq (fourier71 Y ξ) = 0 := by
    have hmξ' : (0:ℝ) < m ξ := by exact_mod_cast hmξ
    exact (mul_eq_zero.mp hfξ).resolve_left (ne_of_gt hmξ')
  exact Complex.normSq_eq_zero.mp this

/-- `n > 0`：total `n` 且 `m 0 = 1`、非负。 -/
theorem pos_of_weightedFamily71 {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam) : 0 < n := by
  obtain ⟨hnn, hm0, htot, -⟩ := h
  have hle : m 0 ≤ ∑ ξ, m ξ :=
    Finset.single_le_sum (fun ξ _ => hnn ξ) (Finset.mem_univ 0)
  rw [hm0, htot] at hle
  exact_mod_cast lt_of_lt_of_le one_pos hle

/-- **每 atom ≤ 1**（Bessel 系数论证）：取 member `Y`，
系数 `c_y = conj χ(ξ,y)`，Gram 和 `n·Σ|c_y|²=n²` 展开为
`Σ_η m(η)|Σ_y c_y χ(η,y)|² ≥ m(ξ)n²`。 -/
theorem atom_le_one71 {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    (ξ : G71 p q a c) : m ξ ≤ 1 := by
  classical
  obtain ⟨hnn, hm0, htot, hmem⟩ := h
  obtain ⟨hcard, hvan⟩ := hmem Y hY
  have hn : 0 < n := pos_of_weightedFamily71 ⟨hnn, hm0, htot, hmem⟩
  -- 系数与 Gram 展开
  set cc : G71 p q a c → ℂ :=
    fun y => star (CRTBridge.productChar₂ ξ y) with hcc_def
  set g : G71 p q a c → ℝ := fun η => (m η : ℝ) *
    Complex.normSq (∑ y ∈ Y, cc y * CRTBridge.productChar₂ η y)
    with hg
  have hg_nonneg : ∀ η, 0 ≤ g η := fun η =>
    mul_nonneg (by exact_mod_cast hnn η) (Complex.normSq_nonneg _)
  have hgram : ∑ η, g η = (n : ℝ) ^ 2 := by
    have henergy : (∑ η, ((g η : ℝ) : ℂ)) = (n : ℂ) ^ 2 := by
      have hterm : ∀ η : G71 p q a c, ((g η : ℝ) : ℂ)
          = ∑ y ∈ Y, ∑ y' ∈ Y, (m η : ℂ) * cc y *
              star (cc y') * CRTBridge.productChar₂ η (y - y') := by
        intro η
        have hnorm : (Complex.normSq
            (∑ y ∈ Y, cc y * CRTBridge.productChar₂ η y) : ℂ) =
            (∑ y ∈ Y, cc y * CRTBridge.productChar₂ η y) *
              star (∑ y ∈ Y, cc y * CRTBridge.productChar₂ η y) := by
          rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
          ring
        show (((m η : ℝ) * Complex.normSq _ : ℝ) : ℂ) = _
        rw [Complex.ofReal_mul, hnorm, star_sum, Finset.sum_mul_sum,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y' _
        rw [star_mul, productChar71_sub_right η y y']
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun η _ => hterm η)]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (g := fun _ => (n : ℂ))
        (fun y hy => ?_)]
      · rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      · rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl
          (g := fun y' => if y' = y then (n : ℂ) else 0)
          (fun y' hy' => ?_)]
        · simp [hy]
        · by_cases hyy : y' = y
          · subst hyy
            rw [if_pos rfl]
            have hcc : cc y' * star (cc y') = 1 := by
              show star (CRTBridge.productChar₂ ξ y') *
                  star (star (CRTBridge.productChar₂ ξ y')) = 1
              rw [star_star]
              exact star_mul_self71 (productChar71_norm ξ y')
            simp only [sub_self, productChar71_zero_right, mul_one]
            have hsum_m : ∑ η, (m η : ℂ) = (n : ℂ) := by
              rw [← Rat.cast_sum, htot]; norm_cast
            calc (∑ η, (m η : ℂ) * cc y' * star (cc y'))
                = (∑ η, (m η : ℂ)) * (cc y' * star (cc y')) := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro η _; ring
              _ = n := by rw [hsum_m, hcc, mul_one]
          · rw [if_neg hyy]
            have hzero := hvan y hy y' hy' (Ne.symm hyy)
            unfold mhat71 at hzero
            calc (∑ η, (m η : ℂ) * cc y * star (cc y') *
                    CRTBridge.productChar₂ η (y - y'))
                = (cc y * star (cc y')) *
                    ∑ η, (m η : ℂ) *
                      CRTBridge.productChar₂ η (y - y') := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro η _; ring
              _ = 0 := by rw [hzero, mul_zero]
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    exact henergy
  have hgξ : g ξ = (m ξ : ℝ) * (n : ℝ) ^ 2 := by
    have hsum : (∑ y ∈ Y, cc y * CRTBridge.productChar₂ ξ y)
        = (n : ℂ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun y _ => ?_),
        Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
      show star (CRTBridge.productChar₂ ξ y) *
          CRTBridge.productChar₂ ξ y = 1
      exact star_mul_self71 (productChar71_norm ξ y)
    show (m ξ : ℝ) * Complex.normSq _ = _
    rw [hsum]
    simp [Complex.normSq_apply, pow_two]
  have hle : g ξ ≤ ∑ η, g η :=
    Finset.single_le_sum (fun η _ => hg_nonneg η)
      (Finset.mem_univ ξ)
  rw [hgram, hgξ] at hle
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : (m ξ : ℝ) ≤ 1 := by
    have hpos2 : (0:ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith [hle, hpos2, hn']
  exact_mod_cast this


/-! ## §2 independent unit radialization -/

/-- **有理权重 Galois 共轭消失**（65A2 整数版的有理版，
机制相同）：整/有理系数多项式在本原根处为零 ⇒ 被
cyclotomic 整除 ⇒ 一切互素共轭处为零。 -/
theorem galois_vanish_rat71 {N : ℕ} (hN : 0 < N) {θ : ℂ}
    (hθ : IsPrimitiveRoot θ N)
    {ι : Type*} [Fintype ι] (a : ι → ℚ) (e : ι → ℕ)
    (h : ∑ i, (a i : ℂ) * θ ^ (e i) = 0)
    {w : ℕ} (hw : Nat.Coprime w N) :
    ∑ i, (a i : ℂ) * (θ ^ w) ^ (e i) = 0 := by
  classical
  set P : ℚ[X] := ∑ i, C (a i) * X ^ (e i)
    with hP
  have heval : ∀ z : ℂ, aeval z P
      = ∑ i, (a i : ℂ) * z ^ (e i) := by
    intro z
    simp [hP, map_sum]
  have hmin : cyclotomic N ℚ = minpoly ℚ θ := by
    haveI : NeZero N := ⟨by omega⟩
    exact hθ.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hN)
  have hdvd : cyclotomic N ℚ ∣ P := by
    rw [hmin]
    exact minpoly.dvd ℚ θ (by rw [heval]; exact h)
  obtain ⟨Q, hQ⟩ := hdvd
  have hθw : IsPrimitiveRoot (θ ^ w) N := hθ.pow_of_coprime w hw
  have hroot : aeval (θ ^ w)
      (cyclotomic N ℚ) = 0 := by
    have h1 := hθw.isRoot_cyclotomic (R := ℂ) hN
    rw [IsRoot.def] at h1
    rw [aeval_def, eval₂_eq_eval_map,
      map_cyclotomic]
    exact h1
  have hzero : aeval (θ ^ w) P = 0 := by
    rw [hQ, map_mul, hroot, zero_mul]
  rw [heval] at hzero
  exact hzero

/-- 一轴特征提升到共同 conductor：`stdAddChar` 在
`ZMod s` 上等于共同模 `s*t` 上的 `t` 倍频率。 -/
theorem stdAddChar_lift71 {s t : ℕ} [NeZero s] [NeZero t]
    (x : ZMod s) :
    ZMod.stdAddChar x
      = ZMod.stdAddChar ((t * x.val : ℕ) : ZMod (s * t)) := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne s)
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne t)
  have hx1 : x = ((x.val : ℤ) : ZMod s) := by simp
  have hx2 : ((t * x.val : ℕ) : ZMod (s * t))
      = (((t * x.val : ℕ) : ℤ) : ZMod (s * t)) := by
    push_cast
    ring_nf
  nth_rewrite 1 [hx1]
  rw [hx2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- 同上，共同模写成 `t*s` 形（第二轴用）。 -/
theorem stdAddChar_lift71' {s t : ℕ} [NeZero s] [NeZero t]
    (x : ZMod s) :
    ZMod.stdAddChar x
      = ZMod.stdAddChar ((t * x.val : ℕ) : ZMod (t * s)) := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne s)
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne t)
  have hx1 : x = ((x.val : ℤ) : ZMod s) := by simp
  have hx2 : ((t * x.val : ℕ) : ZMod (t * s))
      = (((t * x.val : ℕ) : ℤ) : ZMod (t * s)) := by
    push_cast
    ring_nf
  nth_rewrite 1 [hx1]
  rw [hx2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- 提升到 `s^(h+1)` 形共同模。 -/
theorem stdAddChar_lift71'' {s h : ℕ} [NeZero s] [NeZero (s ^ (h + 1))]
    (x : ZMod s) :
    ZMod.stdAddChar x
      = ZMod.stdAddChar ((s ^ h * x.val : ℕ) : ZMod (s ^ (h + 1))) := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne s)
  have hx1 : x = ((x.val : ℤ) : ZMod s) := by simp
  have hx2 : ((s ^ h * x.val : ℕ) : ZMod (s ^ (h + 1)))
      = (((s ^ h * x.val : ℕ) : ℤ) : ZMod (s ^ (h + 1))) := by
    push_cast
    ring_nf
  nth_rewrite 1 [hx1]
  rw [hx2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp
  ring

/-- 提升到任意写法的共同模 `n = s*t`。 -/
theorem stdAddChar_lift71''' {s t n : ℕ} [NeZero s] [NeZero n]
    (hn : n = s * t) (x : ZMod s) :
    ZMod.stdAddChar x
      = ZMod.stdAddChar ((t * x.val : ℕ) : ZMod n) := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne s)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have ht : (t : ℂ) ≠ 0 := by
    intro h
    apply hn'
    rw [hn]
    push_cast [h]
    simp
  have hx1 : x = ((x.val : ℤ) : ZMod s) := by simp
  have hx2 : ((t * x.val : ℕ) : ZMod n)
      = (((t * x.val : ℕ) : ℤ) : ZMod n) := by
    push_cast
    ring_nf
  nth_rewrite 1 [hx1]
  rw [hx2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hnc : (n : ℂ) = s * t := by exact_mod_cast hn
  push_cast
  field_simp
  linear_combination (x.val : ℂ) * hnc

/-- 共同本原根 `θ = stdAddChar 1`（conductor `p^a q^c`）。 -/
noncomputable def theta71 (p q a c : ℕ) [NeZero (p ^ a * q ^ c)] :
    ℂ :=
  ZMod.stdAddChar (1 : ZMod (p ^ a * q ^ c))

theorem theta71_primitive [NeZero (p ^ a * q ^ c)] :
    IsPrimitiveRoot (theta71 p q a c) (p ^ a * q ^ c) := by
  have hN : p ^ a * q ^ c ≠ 0 := NeZero.ne _
  unfold theta71
  have h1 : ZMod.stdAddChar (1 : ZMod (p ^ a * q ^ c))
      = Complex.exp (2 * Real.pi * Complex.I
        / ((p ^ a * q ^ c : ℕ) : ℂ)) := by
    have hx : (1 : ZMod (p ^ a * q ^ c))
        = ((1 : ℤ) : ZMod (p ^ a * q ^ c)) := by simp
    rw [hx, ZMod.stdAddChar_coe]
    congr 1
    simp
  rw [h1]
  exact Complex.isPrimitiveRoot_exp _ hN

/-- `χ(ξ,d) = θ^(q^c·(ξ₁d₁).val + p^a·(ξ₂d₂).val)`。 -/
theorem productChar_eq_pow71 [NeZero (p ^ a * q ^ c)]
    (ξ d : G71 p q a c) :
    CRTBridge.productChar₂ ξ d = theta71 p q a c ^
      (q ^ c * (ξ.1 * d.1).val + p ^ a * (ξ.2 * d.2).val) := by
  have hθ : theta71 p q a c ^
        (q ^ c * (ξ.1 * d.1).val + p ^ a * (ξ.2 * d.2).val)
      = ZMod.stdAddChar
          ((q ^ c * (ξ.1 * d.1).val + p ^ a * (ξ.2 * d.2).val : ℕ) :
            ZMod (p ^ a * q ^ c)) := by
    unfold theta71
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    simp [nsmul_eq_mul]
  rw [hθ]
  unfold CRTBridge.productChar₂
  have h1 := stdAddChar_lift71 (s := p ^ a) (t := q ^ c) (ξ.1 * d.1)
  have h2 := stdAddChar_lift71' (s := q ^ c) (t := p ^ a) (ξ.2 * d.2)
  rw [h1, h2, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

/-- `(x*y).val ≡ x.val*y.val [MOD n]`。 -/
theorem val_mul_modEq71 {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x * y).val ≡ x.val * y.val [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [ZMod.natCast_zmod_val]

/-- `(w : ZMod n).val ≡ w [MOD n]`。 -/
theorem val_cast_modEq71 (w n : ℕ) :
    (w : ZMod n).val ≡ w [MOD n] := by
  rw [ZMod.val_natCast]
  exact Nat.mod_modEq w n

/-- **共同乘子 Galois 步**：`w` 与 conductor 互素时
`m̂(d)=0 ⇒ m̂(w·d)=0`（两轴同乘 `w`）。 -/
theorem mhat_mul_common71 {m : G71 p q a c → ℚ}
    {d : G71 p q a c} {w : ℕ}
    (hw : Nat.Coprime w (p ^ a * q ^ c))
    (h : mhat71 m d = 0) :
    mhat71 m ((w : ZMod (p ^ a)) * d.1,
      (w : ZMod (q ^ c)) * d.2) = 0 := by
  haveI : NeZero (p ^ a * q ^ c) :=
    ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hN : 0 < p ^ a * q ^ c :=
    Nat.pos_of_ne_zero (NeZero.ne _)
  set e : G71 p q a c → ℕ := fun ξ =>
    q ^ c * (ξ.1 * d.1).val + p ^ a * (ξ.2 * d.2).val with he
  have hsum : ∑ ξ, (m ξ : ℂ) * theta71 p q a c ^ (e ξ) = 0 := by
    have := h
    unfold mhat71 at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [productChar_eq_pow71]
  have hgal := galois_vanish_rat71 hN (theta71_primitive)
    m e hsum hw
  unfold mhat71
  rw [← hgal]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [productChar_eq_pow71]
  congr 1
  -- 指数同余 mod conductor
  have hmod1 : (ξ.1 * ((w : ZMod (p ^ a)) * d.1)).val
      ≡ w * (ξ.1 * d.1).val [MOD p ^ a] := by
    calc (ξ.1 * ((w : ZMod (p ^ a)) * d.1)).val
        ≡ ξ.1.val * ((w : ZMod (p ^ a)) * d.1).val
          [MOD p ^ a] := val_mul_modEq71 _ _
      _ ≡ ξ.1.val * (w * d.1.val) [MOD p ^ a] := by
          apply Nat.ModEq.mul_left
          calc ((w : ZMod (p ^ a)) * d.1).val
              ≡ (w : ZMod (p ^ a)).val * d.1.val [MOD p ^ a] :=
                val_mul_modEq71 _ _
            _ ≡ w * d.1.val [MOD p ^ a] :=
                Nat.ModEq.mul_right _ (val_cast_modEq71 w _)
      _ ≡ w * (ξ.1.val * d.1.val) [MOD p ^ a] := by
          rw [show ξ.1.val * (w * d.1.val)
            = w * (ξ.1.val * d.1.val) by ring]
      _ ≡ w * (ξ.1 * d.1).val [MOD p ^ a] :=
          Nat.ModEq.mul_left w (val_mul_modEq71 ξ.1 d.1).symm
  have hmod2 : (ξ.2 * ((w : ZMod (q ^ c)) * d.2)).val
      ≡ w * (ξ.2 * d.2).val [MOD q ^ c] := by
    calc (ξ.2 * ((w : ZMod (q ^ c)) * d.2)).val
        ≡ ξ.2.val * ((w : ZMod (q ^ c)) * d.2).val
          [MOD q ^ c] := val_mul_modEq71 _ _
      _ ≡ ξ.2.val * (w * d.2.val) [MOD q ^ c] := by
          apply Nat.ModEq.mul_left
          calc ((w : ZMod (q ^ c)) * d.2).val
              ≡ (w : ZMod (q ^ c)).val * d.2.val [MOD q ^ c] :=
                val_mul_modEq71 _ _
            _ ≡ w * d.2.val [MOD q ^ c] :=
                Nat.ModEq.mul_right _ (val_cast_modEq71 w _)
      _ ≡ w * (ξ.2.val * d.2.val) [MOD q ^ c] := by
          rw [show ξ.2.val * (w * d.2.val)
            = w * (ξ.2.val * d.2.val) by ring]
      _ ≡ w * (ξ.2 * d.2).val [MOD q ^ c] :=
          Nat.ModEq.mul_left w (val_mul_modEq71 ξ.2 d.2).symm
  have hE : (q ^ c * (ξ.1 * ((w : ZMod (p ^ a)) * d.1)).val
        + p ^ a * (ξ.2 * ((w : ZMod (q ^ c)) * d.2)).val)
      ≡ w * e ξ [MOD p ^ a * q ^ c] := by
    have g1 := Nat.ModEq.mul_left' (q ^ c) hmod1
    rw [mul_comm (q ^ c) (p ^ a)] at g1
    have g2 := Nat.ModEq.mul_left' (p ^ a) hmod2
    have g := g1.add g2
    have hrw : q ^ c * (w * (ξ.1 * d.1).val)
        + p ^ a * (w * (ξ.2 * d.2).val) = w * e ξ := by
      simp only [he]
      ring
    rwa [hrw] at g
  have hθ := theta71_primitive (p := p) (q := q) (a := a) (c := c)
  have hpow : theta71 p q a c ^
        (q ^ c * (ξ.1 * ((w : ZMod (p ^ a)) * d.1)).val
          + p ^ a * (ξ.2 * ((w : ZMod (q ^ c)) * d.2)).val)
      = theta71 p q a c ^ (w * e ξ) := by
    have hord : orderOf (theta71 p q a c) = p ^ a * q ^ c :=
      hθ.eq_orderOf.symm
    rw [← pow_mod_orderOf, ← pow_mod_orderOf (x := theta71 p q a c)
      (n := w * e ξ), hord, hE]
  rw [hpow, pow_mul]

/-- CRT：独立单位对实现为共同乘子（两轴互素时）。 -/
theorem exists_common_multiplier71
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    (u : (ZMod (p ^ a))ˣ) (v : (ZMod (q ^ c))ˣ) :
    ∃ w : ℕ, Nat.Coprime w (p ^ a * q ^ c)
      ∧ (w : ZMod (p ^ a)) = (u : ZMod (p ^ a))
      ∧ (w : ZMod (q ^ c)) = (v : ZMod (q ^ c)) := by
  obtain ⟨w, hw1, hw2⟩ := Nat.chineseRemainder hcop
    (u : ZMod (p ^ a)).val (v : ZMod (q ^ c)).val
  have hcast1 : (w : ZMod (p ^ a)) = (u : ZMod (p ^ a)) := by
    rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ a)),
      ZMod.natCast_eq_natCast_iff]
    exact hw1
  have hcast2 : (w : ZMod (q ^ c)) = (v : ZMod (q ^ c)) := by
    rw [← ZMod.natCast_zmod_val (v : ZMod (q ^ c)),
      ZMod.natCast_eq_natCast_iff]
    exact hw2
  have hcop1 : Nat.Coprime w (p ^ a) := by
    apply Nat.coprime_of_mul_modEq_one
      ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val
    calc w * ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val
        ≡ (u : ZMod (p ^ a)).val
            * ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val
          [MOD p ^ a] := hw1.mul_right _
      _ ≡ 1 [MOD p ^ a] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast [ZMod.natCast_zmod_val]
          simp
  have hcop2 : Nat.Coprime w (q ^ c) := by
    apply Nat.coprime_of_mul_modEq_one
      ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)).val
    calc w * ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)).val
        ≡ (v : ZMod (q ^ c)).val
            * ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)).val
          [MOD q ^ c] := hw2.mul_right _
      _ ≡ 1 [MOD q ^ c] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast [ZMod.natCast_zmod_val]
          simp
  exact ⟨w, hcop1.mul_right hcop2, hcast1, hcast2⟩

/-- **独立单位 Galois 步**：`m̂(d)=0` ⇒ 两轴独立单位倍
`m̂(u d₁, v d₂)=0`（CRT + 共同乘子）。 -/
theorem mhat_mul_units71 {m : G71 p q a c → ℚ}
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    (u : (ZMod (p ^ a))ˣ) (v : (ZMod (q ^ c))ˣ)
    {d : G71 p q a c} (h : mhat71 m d = 0) :
    mhat71 m ((u : ZMod (p ^ a)) * d.1,
      (v : ZMod (q ^ c)) * d.2) = 0 := by
  obtain ⟨w, hw, hw1, hw2⟩ := exists_common_multiplier71 hcop u v
  have := mhat_mul_common71 hw h
  rwa [hw1, hw2] at this

/-- 单位作用置换（坐标wise 乘单位）。 -/
def unitActEquiv71 (u : (ZMod (p ^ a))ˣ) (v : (ZMod (q ^ c))ˣ) :
    G71 p q a c ≃ G71 p q a c where
  toFun ξ := ((u : ZMod (p ^ a)) * ξ.1, (v : ZMod (q ^ c)) * ξ.2)
  invFun ξ := ((u⁻¹ : (ZMod (p ^ a))ˣ) * ξ.1,
    (v⁻¹ : (ZMod (q ^ c))ˣ) * ξ.2)
  left_inv ξ := by
    ext <;> simp [← mul_assoc]
  right_inv ξ := by
    ext <;> simp [← mul_assoc]

/-- **径向化**：两轴单位群独立平均。 -/
noncomputable def radial71 (m : G71 p q a c → ℚ) :
    G71 p q a c → ℚ :=
  fun ξ => (∑ u : (ZMod (p ^ a))ˣ, ∑ v : (ZMod (q ^ c))ˣ,
      m ((u : ZMod (p ^ a)) * ξ.1, (v : ZMod (q ^ c)) * ξ.2))
    / (Fintype.card (ZMod (p ^ a))ˣ
        * Fintype.card (ZMod (q ^ c))ˣ)

theorem radial71_nonneg {m : G71 p q a c → ℚ}
    (hm : ∀ ξ, 0 ≤ m ξ) (ξ : G71 p q a c) :
    0 ≤ radial71 m ξ := by
  unfold radial71
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro v _
    exact hm _
  · positivity

theorem radial71_zero {m : G71 p q a c → ℚ} (hm0 : m 0 = 1) :
    radial71 m 0 = 1 := by
  unfold radial71
  have hterm : ∀ u : (ZMod (p ^ a))ˣ, ∀ v : (ZMod (q ^ c))ˣ,
      m ((u : ZMod (p ^ a)) * (0 : G71 p q a c).1,
        (v : ZMod (q ^ c)) * (0 : G71 p q a c).2) = 1 := by
    intro u v
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero]
    exact hm0
  rw [Finset.sum_congr rfl (fun u _ =>
    Finset.sum_congr rfl (fun v _ => hterm u v))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact div_self (by positivity)

theorem radial71_total {m : G71 p q a c → ℚ} {n : ℕ}
    (htot : (∑ ξ, m ξ) = n) :
    (∑ ξ, radial71 m ξ) = n := by
  unfold radial71
  rw [← Finset.sum_div]
  have hswap : (∑ ξ : G71 p q a c, ∑ u : (ZMod (p ^ a))ˣ,
        ∑ v : (ZMod (q ^ c))ˣ,
        m ((u : ZMod (p ^ a)) * ξ.1, (v : ZMod (q ^ c)) * ξ.2))
      = (Fintype.card (ZMod (p ^ a))ˣ
          * Fintype.card (ZMod (q ^ c))ˣ : ℚ) * n := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ =>
      (Fintype.card (ZMod (q ^ c))ˣ : ℚ) * n) (fun u _ => ?_)]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      ring
    · rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (g := fun _ => (n : ℚ))
        (fun v _ => ?_)]
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · have hbij : (∑ ξ : G71 p q a c,
              m ((u : ZMod (p ^ a)) * ξ.1,
              (v : ZMod (q ^ c)) * ξ.2))
            = ∑ ξ : G71 p q a c, m ξ :=
          Equiv.sum_comp (unitActEquiv71 u v) m
        rw [hbij, htot]
  rw [hswap]
  field_simp

/-- 单位群右乘置换（显式定义，避免 mulRight 展开超时）。 -/
def unitMulRightEquiv71 {α : Type*} [Group α] (u₀ : α) : α ≃ α where
  toFun u := u * u₀
  invFun u := u * u₀⁻¹
  left_inv u := by simp [mul_assoc]
  right_inv u := by simp [mul_assoc]

/-- 径向不变性：`m̄(uξ₁,vξ₂)=m̄(ξ)`。 -/
theorem radial71_invariant (m : G71 p q a c → ℚ)
    (u₀ : (ZMod (p ^ a))ˣ) (v₀ : (ZMod (q ^ c))ˣ)
    (ξ : G71 p q a c) :
    radial71 m ((u₀ : ZMod (p ^ a)) * ξ.1,
      (v₀ : ZMod (q ^ c)) * ξ.2) = radial71 m ξ := by
  unfold radial71
  congr 1
  have h1 : (∑ u : (ZMod (p ^ a))ˣ, ∑ v : (ZMod (q ^ c))ˣ,
        m ((u : ZMod (p ^ a)) * ((u₀ : ZMod (p ^ a)) * ξ.1),
          (v : ZMod (q ^ c)) * ((v₀ : ZMod (q ^ c)) * ξ.2)))
      = ∑ u : (ZMod (p ^ a))ˣ, ∑ v : (ZMod (q ^ c))ˣ,
        m (((u * u₀ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * ξ.1,
          ((v * v₀ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * ξ.2) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    congr 1 <;> simp [mul_assoc]
  rw [h1]
  have step1 := Equiv.sum_comp (unitMulRightEquiv71 u₀)
    (fun u => ∑ v : (ZMod (q ^ c))ˣ,
      m ((u : ZMod (p ^ a)) * ξ.1,
        ((v * v₀ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * ξ.2))
  simp only [unitMulRightEquiv71, Equiv.coe_fn_mk] at step1
  rw [step1]
  apply Finset.sum_congr rfl
  intro u _
  have step2 := Equiv.sum_comp (unitMulRightEquiv71 v₀)
    (fun v => m ((u : ZMod (p ^ a)) * ξ.1,
      (v : ZMod (q ^ c)) * ξ.2))
  simp only [unitMulRightEquiv71, Equiv.coe_fn_mk] at step2
  exact step2

/-- `m̂̄(d)` = 独立单位倍 `m̂` 的平均。 -/
theorem mhat_radial71 (m : G71 p q a c → ℚ) (d : G71 p q a c) :
    mhat71 (radial71 m) d
      = (∑ u : (ZMod (p ^ a))ˣ, ∑ v : (ZMod (q ^ c))ˣ,
          mhat71 m (((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * d.1,
            ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * d.2))
        / (Fintype.card (ZMod (p ^ a))ˣ
            * Fintype.card (ZMod (q ^ c))ˣ : ℂ) := by
  classical
  set D : ℂ := (Fintype.card (ZMod (p ^ a))ˣ
    * Fintype.card (ZMod (q ^ c))ˣ : ℂ) with hD
  have hterm : ∀ ξ : G71 p q a c,
      ((radial71 m ξ : ℚ) : ℂ) * CRTBridge.productChar₂ ξ d
        = (∑ u : (ZMod (p ^ a))ˣ, ∑ v : (ZMod (q ^ c))ˣ,
            ((m ((u : ZMod (p ^ a)) * ξ.1,
              (v : ZMod (q ^ c)) * ξ.2) : ℚ) : ℂ)
              * CRTBridge.productChar₂ ξ d) / D := by
    intro ξ
    unfold radial71
    rw [Rat.cast_div, Rat.cast_sum]
    have hDcast : ((Fintype.card (ZMod (p ^ a))ˣ
        * Fintype.card (ZMod (q ^ c))ˣ : ℚ) : ℂ) = D := by
      simp [hD]
    rw [hDcast, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [Rat.cast_sum, Finset.sum_mul]
  unfold mhat71
  rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ), ← Finset.sum_div,
    Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hreindex : (∑ ξ : G71 p q a c,
        ((m ((u : ZMod (p ^ a)) * ξ.1,
          (v : ZMod (q ^ c)) * ξ.2) : ℚ) : ℂ)
        * CRTBridge.productChar₂ ξ d)
      = ∑ η, (m η : ℂ) * CRTBridge.productChar₂ η
          (((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * d.1,
            ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * d.2) := by
    rw [← Equiv.sum_comp (unitActEquiv71 u v)
      (fun η => (m η : ℂ) * CRTBridge.productChar₂ η
        (((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * d.1,
          ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * d.2))]
    apply Finset.sum_congr rfl
    intro ξ _
    congr 1
    have hu : (u : ZMod (p ^ a))
        * ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = 1 := by
      simp [← Units.val_mul]
    have hv : (v : ZMod (q ^ c))
        * ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) = 1 := by
      simp [← Units.val_mul]
    have e1 : ((u : ZMod (p ^ a)) * ξ.1)
        * (((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * d.1)
        = ξ.1 * d.1 := by
      rw [show ((u : ZMod (p ^ a)) * ξ.1)
          * (((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * d.1)
          = ((u : ZMod (p ^ a))
            * ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)))
            * (ξ.1 * d.1) by ring, hu, one_mul]
    have e2 : ((v : ZMod (q ^ c)) * ξ.2)
        * (((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * d.2)
        = ξ.2 * d.2 := by
      rw [show ((v : ZMod (q ^ c)) * ξ.2)
          * (((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * d.2)
          = ((v : ZMod (q ^ c))
            * ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)))
            * (ξ.2 * d.2) by ring, hv, one_mul]
    unfold CRTBridge.productChar₂ unitActEquiv71
    simp only [Equiv.coe_fn_mk]
    rw [e1, e2]
  exact hreindex

/-- **径向化保持 weighted family**（note045 首步真证）：
两轴互素时 `m̄` 仍是同一 family、原点 1、total n。 -/
theorem radial71_weightedFamily {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    (h : WeightedFamily71 m n Fam) :
    WeightedFamily71 (radial71 m) n Fam := by
  obtain ⟨hnn, hm0, htot, hmem⟩ := h
  refine ⟨radial71_nonneg hnn, radial71_zero hm0,
    radial71_total htot, fun Y hY => ?_⟩
  obtain ⟨hcard, hvan⟩ := hmem Y hY
  refine ⟨hcard, fun y hy y' hy' hne => ?_⟩
  rw [mhat_radial71]
  have hzero : ∀ u : (ZMod (p ^ a))ˣ, ∀ v : (ZMod (q ^ c))ˣ,
      mhat71 m (((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a))
          * (y - y').1,
        ((v⁻¹ : (ZMod (q ^ c))ˣ) : ZMod (q ^ c)) * (y - y').2)
        = 0 :=
    fun u v => mhat_mul_units71 hcop u⁻¹ v⁻¹
      (hvan y hy y' hy' hne)
  rw [Finset.sum_congr rfl (fun u _ =>
    Finset.sum_congr rfl (fun v _ => hzero u v))]
  simp

/-- 径向 atom ≤1（member 存在时，平均 of atoms ≤1）。 -/
theorem radial71_atom_le_one {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    (ξ : G71 p q a c) : radial71 m ξ ≤ 1 := by
  unfold radial71
  rw [div_le_one (by positivity : (0:ℚ) <
    Fintype.card (ZMod (p ^ a))ˣ
      * Fintype.card (ZMod (q ^ c))ˣ)]
  calc (∑ u : (ZMod (p ^ a))ˣ, ∑ v : (ZMod (q ^ c))ˣ,
        m ((u : ZMod (p ^ a)) * ξ.1, (v : ZMod (q ^ c)) * ξ.2))
      ≤ ∑ _u : (ZMod (p ^ a))ˣ, ∑ _v : (ZMod (q ^ c))ˣ, (1:ℚ) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          atom_le_one71 h hY _
    _ = Fintype.card (ZMod (p ^ a))ˣ
          * Fintype.card (ZMod (q ^ c))ˣ := by
        simp [Finset.sum_const, Finset.card_univ]


/-! ## §3 signed shell kernel -/

/-- 一轴 shell：阶恰 `s^i` 的元素。 -/
noncomputable def shell71 (s h i : ℕ) [NeZero (s ^ h)] :
    Finset (ZMod (s ^ h)) :=
  Finset.univ.filter (fun ξ => addOrderOf ξ = s ^ i)

/-- 首异 digit 深度：`s^(d−1)∣x.val` 且（恒等坐标 `d=h+1`
或 `s^d∤x.val`）。 -/
def Depth71 (s h d : ℕ) (x : ZMod (s ^ h)) : Prop :=
  1 ≤ d ∧ d ≤ h + 1 ∧ s ^ (d - 1) ∣ x.val
    ∧ (d = h + 1 ∨ ¬ s ^ d ∣ x.val)

/-- signed shell kernel 因子：`i<d:1`、`i=d:−1/(s−1)`、
`i>d:0`（恒等坐标 `d=h+1` 时一切 `i≤h` 因子 1）。 -/
def kernel71 (s i d : ℕ) : ℚ :=
  if i < d then 1 else if i = d then -1 / (s - 1) else 0

theorem depth71_exists {s h : ℕ} (hs : s.Prime) [NeZero (s ^ h)]
    (x : ZMod (s ^ h)) : ∃ d, Depth71 s h d x := by
  by_cases hx : x = 0
  · refine ⟨h + 1, by omega, le_refl _, ?_, Or.inl rfl⟩
    subst hx
    simp
  · have hval : x.val ≠ 0 := by
      intro hv
      apply hx
      have : ((x.val : ℕ) : ZMod (s ^ h)) = x :=
        ZMod.natCast_zmod_val x
      rw [hv] at this
      simpa using this.symm
    haveI : Fact s.Prime := ⟨hs⟩
    set v := padicValNat s x.val with hv
    have hvdvd : s ^ v ∣ x.val :=
      (padicValNat_dvd_iff_le hval).mpr le_rfl
    have hvlt : v < h := by
      by_contra hge
      push_neg at hge
      have h1 : s ^ h ∣ x.val :=
        dvd_trans (pow_dvd_pow s hge) hvdvd
      have h2 : x.val < s ^ h := ZMod.val_lt x
      have h3 : s ^ h ≤ x.val :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hval) h1
      omega
    refine ⟨v + 1, by omega, by omega, ?_, Or.inr ?_⟩
    · simpa using hvdvd
    · intro hdvd
      have : v + 1 ≤ v := (padicValNat_dvd_iff_le hval).mp hdvd
      omega

theorem depth71_eq_top_iff {s h d : ℕ} [NeZero (s ^ h)]
    {x : ZMod (s ^ h)} (hd : Depth71 s h d x)
    (hdeq : d = h + 1) : x = 0 := by
  obtain ⟨-, -, hdvd, -⟩ := hd
  subst hdeq
  have h1 : s ^ h ∣ x.val := by simpa using hdvd
  have h2 : x.val < s ^ h := ZMod.val_lt x
  have h3 : x.val = 0 := by
    by_contra hv
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) h1
    omega
  have : ((x.val : ℕ) : ZMod (s ^ h)) = x :=
    ZMod.natCast_zmod_val x
  rw [h3] at this
  simpa using this.symm

/-- 子群 `H_k={ξ : s^k∣ξ.val}` 上的特征和：
`s^(h−k)∣x.val` 时为 `s^(h−k)`，否则 0。 -/
theorem sum_subgroup71 {s h k : ℕ} (hs : 1 < s) [NeZero (s ^ h)]
    (hk : k ≤ h) (x : ZMod (s ^ h)) :
    (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (s ^ h) => s ^ k ∣ ξ.val),
      ZMod.stdAddChar (ξ * x))
      = if s ^ (h - k) ∣ x.val then (s ^ (h - k) : ℂ) else 0 := by
  classical
  set N := s ^ (h - k) with hN
  have hspos : 0 < s := by omega
  have hsk : 0 < s ^ k := pow_pos hspos k
  have hsh : s ^ h = s ^ k * N := by
    rw [hN, ← pow_add]
    congr 1
    omega
  have hval_lt : ∀ t : Fin N, s ^ k * t.val < s ^ h := by
    intro t
    rw [hsh]
    exact (Nat.mul_lt_mul_left hsk).mpr t.isLt
  have hbij : (∑ t : Fin N, ZMod.stdAddChar
        (((s ^ k * t.val : ℕ) : ZMod (s ^ h)) * x))
      = ∑ ξ ∈ Finset.univ.filter
          (fun ξ : ZMod (s ^ h) => s ^ k ∣ ξ.val),
        ZMod.stdAddChar (ξ * x) := by
    apply Finset.sum_bij (fun t _ =>
      ((s ^ k * t.val : ℕ) : ZMod (s ^ h)))
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hval : (((s ^ k * t.val : ℕ) : ZMod (s ^ h))).val
          = s ^ k * t.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hval_lt t)]
      rw [hval]
      exact Dvd.intro _ rfl
    · intro t₁ _ t₂ _ heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hval_lt t₁),
        ZMod.val_natCast, Nat.mod_eq_of_lt (hval_lt t₂)] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hsk hv)
    · intro ξ hξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      have htlt : ξ.val / s ^ k < N := by
        rw [Nat.div_lt_iff_lt_mul hsk]
        calc ξ.val < s ^ h := ZMod.val_lt ξ
          _ = s ^ k * N := hsh
          _ = N * s ^ k := by ring
      refine ⟨⟨ξ.val / s ^ k, htlt⟩, Finset.mem_univ _, ?_⟩
      have : s ^ k * (ξ.val / s ^ k) = ξ.val :=
        Nat.mul_div_cancel' hξ
      rw [this]
      exact ZMod.natCast_zmod_val ξ
    · intro t _
      rfl
  rw [← hbij]
  -- 几何级数
  set ζ : ℂ := ZMod.stdAddChar (((s ^ k : ℕ) : ZMod (s ^ h)) * x)
    with hζ
  have hterm : ∀ t : Fin N, ZMod.stdAddChar
        (((s ^ k * t.val : ℕ) : ZMod (s ^ h)) * x) = ζ ^ t.val := by
    intro t
    have heq : ((s ^ k * t.val : ℕ) : ZMod (s ^ h)) * x
        = t.val • (((s ^ k : ℕ) : ZMod (s ^ h)) * x) := by
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [heq, AddChar.map_nsmul_eq_pow]
  rw [Finset.sum_congr rfl (fun t _ => hterm t),
    Fin.sum_univ_eq_sum_range (fun t => ζ ^ t) N]
  have hζN : ζ ^ N = 1 := by
    rw [hζ, ← AddChar.map_nsmul_eq_pow]
    have heq : N • (((s ^ k : ℕ) : ZMod (s ^ h)) * x) = 0 := by
      rw [nsmul_eq_mul]
      have : ((N : ℕ) : ZMod (s ^ h))
          * (((s ^ k : ℕ) : ZMod (s ^ h)) * x)
          = (((N * s ^ k : ℕ)) : ZMod (s ^ h)) * x := by
        push_cast
        ring
      rw [this]
      have hNs : N * s ^ k = s ^ h := by
        rw [hsh]; ring
      rw [hNs]
      simp
    rw [heq]
    exact AddChar.map_zero_eq_one
      (ZMod.stdAddChar : AddChar (ZMod (s ^ h)) ℂ)
  have hζ1 : ζ = 1 ↔ s ^ (h - k) ∣ x.val := by
    constructor
    · intro hζeq
      have hy : ((s ^ k : ℕ) : ZMod (s ^ h)) * x = 0 := by
        have h1 : ZMod.stdAddChar
            (((s ^ k : ℕ) : ZMod (s ^ h)) * x)
            = ZMod.stdAddChar (0 : ZMod (s ^ h)) := by
          have hone : ZMod.stdAddChar
              (((s ^ k : ℕ) : ZMod (s ^ h)) * x) = 1 := hζeq
          rw [hone]
          exact (AddChar.map_zero_eq_one
            (ZMod.stdAddChar : AddChar (ZMod (s ^ h)) ℂ)).symm
        exact ZMod.injective_stdAddChar h1
      have h2 : ((s ^ k * x.val : ℕ) : ZMod (s ^ h)) = 0 := by
        have : ((s ^ k : ℕ) : ZMod (s ^ h)) * x
            = ((s ^ k * x.val : ℕ) : ZMod (s ^ h)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          push_cast
          ring
        rwa [this] at hy
      rw [ZMod.natCast_eq_zero_iff] at h2
      obtain ⟨t, ht⟩ := h2
      have ht' : s ^ k * x.val = s ^ k * (N * t) := by
        calc s ^ k * x.val = s ^ h * t := ht
          _ = s ^ k * (N * t) := by rw [hsh]; ring
      exact ⟨t, Nat.eq_of_mul_eq_mul_left hsk ht'⟩
    · intro hdvd
      have hy : ((s ^ k : ℕ) : ZMod (s ^ h)) * x = 0 := by
        have h2 : ((s ^ k * x.val : ℕ) : ZMod (s ^ h)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          obtain ⟨t, ht⟩ := hdvd
          exact ⟨t, by
            calc s ^ k * x.val = s ^ k * (N * t) := by rw [ht]
              _ = s ^ h * t := by rw [hsh]; ring⟩
        have heq : ((s ^ k : ℕ) : ZMod (s ^ h)) * x
            = ((s ^ k * x.val : ℕ) : ZMod (s ^ h)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          push_cast
          ring
        rwa [heq]
      rw [hζ, hy]
      exact AddChar.map_zero_eq_one _
  by_cases hdvd : s ^ (h - k) ∣ x.val
  · rw [if_pos hdvd]
    have hζeq : ζ = 1 := hζ1.mpr hdvd
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun t _ => by rw [hζeq, one_pow])]
    simp [hN]
  · rw [if_neg hdvd]
    have hζne : ζ ≠ 1 := fun h => hdvd (hζ1.mp h)
    have hgeom : (ζ - 1) * (∑ t ∈ Finset.range N, ζ ^ t) = 0 := by
      rw [mul_comm, geom_sum_mul, hζN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left
      (sub_ne_zero.mpr hζne)

/-- `n • ξ = 0 ↔ s^h ∣ n * ξ.val`。 -/
theorem nsmul_eq_zero_iff71 {s h n : ℕ} [NeZero (s ^ h)]
    (ξ : ZMod (s ^ h)) :
    n • ξ = 0 ↔ s ^ h ∣ n * ξ.val := by
  have heq : n • ξ = ((n * ξ.val : ℕ) : ZMod (s ^ h)) := by
    rw [nsmul_eq_mul]
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
    push_cast
    ring
  rw [heq, ZMod.natCast_eq_zero_iff]

/-- shell 刻画（`1≤i≤h`）：阶 `s^i` ⇔
`s^(h−i)∣ξ.val ∧ ¬s^(h−i+1)∣ξ.val`。 -/
theorem mem_shell71_iff {s h i : ℕ} (hs : s.Prime)
    [NeZero (s ^ h)] (hi1 : 1 ≤ i) (hih : i ≤ h)
    (ξ : ZMod (s ^ h)) :
    addOrderOf ξ = s ^ i
      ↔ s ^ (h - i) ∣ ξ.val ∧ ¬ s ^ (h - i + 1) ∣ ξ.val := by
  have hspos : 0 < s := hs.pos
  have hdiv1 : s ^ i • ξ = 0 ↔ s ^ (h - i) ∣ ξ.val := by
    rw [nsmul_eq_zero_iff71]
    have hsh : s ^ h = s ^ i * s ^ (h - i) := by
      rw [← pow_add]
      congr 1
      omega
    constructor
    · intro hdvd
      obtain ⟨t, ht⟩ := hdvd
      have ht' : s ^ i * ξ.val = s ^ i * (s ^ (h - i) * t) := by
        calc s ^ i * ξ.val = s ^ h * t := ht
          _ = s ^ i * (s ^ (h - i) * t) := by rw [hsh]; ring
      exact ⟨t, Nat.eq_of_mul_eq_mul_left (pow_pos hspos i) ht'⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht, ← mul_assoc, ← pow_add,
        show i + (h - i) = h by omega]⟩
  have hdiv2 : s ^ (i - 1) • ξ = 0 ↔ s ^ (h - i + 1) ∣ ξ.val := by
    rw [nsmul_eq_zero_iff71]
    have hsh : s ^ h = s ^ (i - 1) * s ^ (h - i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    constructor
    · intro hdvd
      obtain ⟨t, ht⟩ := hdvd
      have ht' : s ^ (i - 1) * ξ.val
          = s ^ (i - 1) * (s ^ (h - i + 1) * t) := by
        calc s ^ (i - 1) * ξ.val = s ^ h * t := ht
          _ = s ^ (i - 1) * (s ^ (h - i + 1) * t) := by
              rw [hsh]; ring
      exact ⟨t, Nat.eq_of_mul_eq_mul_left
        (pow_pos hspos (i - 1)) ht'⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht, ← mul_assoc, ← pow_add,
        show i - 1 + (h - i + 1) = h by omega]⟩
  constructor
  · intro hord
    constructor
    · rw [← hdiv1]
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
    · rw [← hdiv2]
      intro hzero
      have hdvd : addOrderOf ξ ∣ s ^ (i - 1) :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
      rw [hord] at hdvd
      have hle : s ^ i ≤ s ^ (i - 1) :=
        Nat.le_of_dvd (pow_pos hspos _) hdvd
      have hlt : s ^ (i - 1) < s ^ i :=
        Nat.pow_lt_pow_right hs.one_lt (by omega)
      omega
  · rintro ⟨hdvd1, hdvd2⟩
    have hdvd : addOrderOf ξ ∣ s ^ i :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hdiv1.mpr hdvd1)
    obtain ⟨j, hji, hj⟩ := (Nat.dvd_prime_pow hs).mp hdvd
    by_cases hjeq : j = i
    · rw [hj, hjeq]
    · exfalso
      apply hdvd2
      rw [← hdiv2]
      have : addOrderOf ξ ∣ s ^ (i - 1) := by
        rw [hj]
        exact pow_dvd_pow s (by omega)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp this

/-- **一轴 signed shell kernel**：shell 特征和
`= φ(s^i)·K_s(i,d)`，`d` 为差的首异 digit 深度。 -/
theorem shell_sum71 {s h i d : ℕ} (hs : s.Prime)
    [NeZero (s ^ h)] (hih : i ≤ h) (x : ZMod (s ^ h))
    (hd : Depth71 s h d x) :
    (∑ ξ ∈ shell71 s h i, ZMod.stdAddChar (ξ * x))
      = (Nat.totient (s ^ i) : ℂ) * (kernel71 s i d : ℂ) := by
  classical
  obtain ⟨hd1, hdh, hdvd, hdcase⟩ := hd
  rcases Nat.eq_zero_or_pos i with hi0 | hi1
  · subst hi0
    have hshell : shell71 s h 0 = {0} := by
      ext ξ
      simp [shell71, AddMonoid.addOrderOf_eq_one_iff]
    rw [hshell]
    have hker : kernel71 s 0 d = 1 := by
      unfold kernel71
      rw [if_pos (by omega : 0 < d)]
    rw [hker]
    simp
  · have hshell : shell71 s h i
        = (Finset.univ.filter
            (fun ξ : ZMod (s ^ h) => s ^ (h - i) ∣ ξ.val))
          \ (Finset.univ.filter
            (fun ξ : ZMod (s ^ h) => s ^ (h - i + 1) ∣ ξ.val)) := by
      ext ξ
      simp only [shell71, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_sdiff]
      rw [mem_shell71_iff hs hi1 hih ξ]
    have hsub : (Finset.univ.filter
          (fun ξ : ZMod (s ^ h) => s ^ (h - i + 1) ∣ ξ.val))
        ⊆ Finset.univ.filter
          (fun ξ : ZMod (s ^ h) => s ^ (h - i) ∣ ξ.val) := by
      intro ξ hξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
      exact dvd_trans (pow_dvd_pow s (by omega)) hξ
    rw [hshell]
    have hsdiff := Finset.sum_sdiff (f := fun ξ =>
      ZMod.stdAddChar (ξ * x)) hsub
    rw [← eq_sub_iff_add_eq] at hsdiff
    rw [hsdiff]
    have hA := sum_subgroup71 hs.one_lt (k := h - i)
      (by omega) x
    have hB := sum_subgroup71 hs.one_lt (k := h - i + 1)
      (by omega) x
    have hAi : h - (h - i) = i := by omega
    have hBi : h - (h - i + 1) = i - 1 := by omega
    rw [hAi] at hA
    rw [hBi] at hB
    rw [hA, hB]
    have htot : Nat.totient (s ^ i) = s ^ (i - 1) * (s - 1) := by
      have h := Nat.totient_prime_pow_succ hs (i - 1)
      rwa [show i - 1 + 1 = i by omega] at h
    have hs1c : (s : ℂ) - 1 ≠ 0 := by
      intro hcon
      have hs_eq : (s : ℂ) = 1 := by linear_combination hcon
      have : s = 1 := by exact_mod_cast hs_eq
      have := hs.one_lt
      omega
    by_cases hlt : i < d
    · have hdvd_i : s ^ i ∣ x.val :=
        dvd_trans (pow_dvd_pow s (by omega)) hdvd
      have hdvd_i1 : s ^ (i - 1) ∣ x.val :=
        dvd_trans (pow_dvd_pow s (by omega)) hdvd
      rw [if_pos hdvd_i, if_pos hdvd_i1]
      have hker : kernel71 s i d = 1 := by
        unfold kernel71
        rw [if_pos hlt]
      rw [hker, htot]
      push_cast [Nat.cast_sub hs.one_lt.le]
      have hsi : (s : ℂ) ^ i = (s : ℂ) ^ (i - 1) * s := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hsi]
      ring
    · by_cases heq : i = d
      · have hndvd : ¬ s ^ i ∣ x.val := by
          rcases hdcase with htop | hnd
          · omega
          · rwa [← heq] at hnd
        have hdvd_i1 : s ^ (i - 1) ∣ x.val := by
          have : i - 1 = d - 1 := by omega
          rwa [this]
        rw [if_neg hndvd, if_pos hdvd_i1]
        have hker : kernel71 s i d = -1 / (s - 1) := by
          unfold kernel71
          rw [if_neg hlt, if_pos heq]
        rw [hker, htot]
        push_cast [Nat.cast_sub hs.one_lt.le]
        field_simp
        ring
      · have hgt : d < i := by omega
        have hndvd_d : ¬ s ^ d ∣ x.val := by
          rcases hdcase with htop | hnd
          · omega
          · exact hnd
        have hndvd_i : ¬ s ^ i ∣ x.val := fun hdvd_i =>
          hndvd_d (dvd_trans (pow_dvd_pow s hgt.le) hdvd_i)
        have hndvd_i1 : ¬ s ^ (i - 1) ∣ x.val := fun hdvd_i1 =>
          hndvd_d (dvd_trans (pow_dvd_pow s (by omega)) hdvd_i1)
        rw [if_neg hndvd_i, if_neg hndvd_i1]
        have hker : kernel71 s i d = 0 := by
          unfold kernel71
          rw [if_neg hlt, if_neg heq]
        rw [hker]
        simp

/-- shell 基数 `= φ(s^i)`（`x=0`、深度 `h+1` 特化）。 -/
theorem shell71_card {s h i : ℕ} (hs : s.Prime)
    [NeZero (s ^ h)] (hih : i ≤ h) :
    (shell71 s h i).card = Nat.totient (s ^ i) := by
  have hd : Depth71 s h (h + 1) (0 : ZMod (s ^ h)) :=
    ⟨by omega, le_refl _, by simp, Or.inl rfl⟩
  have hsum := shell_sum71 hs hih (0 : ZMod (s ^ h)) hd
  have hker : kernel71 s i (h + 1) = 1 := by
    unfold kernel71
    rw [if_pos (by omega)]
  rw [hker] at hsum
  have hcard : (∑ ξ ∈ shell71 s h i,
        ZMod.stdAddChar (ξ * (0 : ZMod (s ^ h))))
      = ((shell71 s h i).card : ℂ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun ξ _ => by simp)]
    simp
  rw [hcard] at hsum
  have : ((shell71 s h i).card : ℂ)
      = (Nat.totient (s ^ i) : ℂ) := by
    rw [hsum]
    simp
  exact_mod_cast this


/-- 両軸 shell filter。 -/
noncomputable def shellFilter71 (i j : ℕ) :
    Finset (G71 p q a c) :=
  Finset.univ.filter (fun ξ =>
    addOrderOf ξ.1 = p ^ i ∧ addOrderOf ξ.2 = q ^ j)

/-- shell 质量 `μ(i,j)`（对任意 weight 定义，径向时用）。 -/
noncomputable def mu71 (m : G71 p q a c → ℚ) (i j : ℕ) : ℚ :=
  ∑ ξ ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c) i j, m ξ

theorem exists_order_pow71 {s h : ℕ} (hs : s.Prime)
    [NeZero (s ^ h)] (ξ : ZMod (s ^ h)) :
    ∃ i ≤ h, addOrderOf ξ = s ^ i := by
  have hdvd : addOrderOf ξ ∣ s ^ h := by
    have hcard : addOrderOf ξ ∣ Fintype.card (ZMod (s ^ h)) :=
      addOrderOf_dvd_card
    rwa [ZMod.card (s ^ h)] at hcard
  obtain ⟨i, hi, hord⟩ := (Nat.dvd_prime_pow hs).mp hdvd
  exact ⟨i, hi, hord⟩

/-- shell 分割：全和 = 各 shell 和（任意加法幺半群值）。 -/
theorem partition71 {β : Type*} [AddCommMonoid β]
    (hp : p.Prime) (hq : q.Prime) (f : G71 p q a c → β) :
    (∑ ξ, f ξ) = ∑ i ∈ Finset.range (a + 1),
      ∑ j ∈ Finset.range (c + 1),
      ∑ ξ ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c) i j,
        f ξ := by
  classical
  have hlog_p : ∀ ξ : G71 p q a c,
      Nat.log p (addOrderOf ξ.1) ∈ Finset.range (a + 1) := by
    intro ξ
    obtain ⟨i, hi, hord⟩ := exists_order_pow71 hp ξ.1
    rw [hord, Nat.log_pow hp.one_lt]
    simp [hi]
  have hlog_q : ∀ ξ : G71 p q a c,
      Nat.log q (addOrderOf ξ.2) ∈ Finset.range (c + 1) := by
    intro ξ
    obtain ⟨j, hj, hord⟩ := exists_order_pow71 hq ξ.2
    rw [hord, Nat.log_pow hq.one_lt]
    simp [hj]
  have hfilter_p : ∀ i ∈ Finset.range (a + 1),
      Finset.univ.filter
          (fun ξ : G71 p q a c => Nat.log p (addOrderOf ξ.1) = i)
        = Finset.univ.filter
          (fun ξ : G71 p q a c => addOrderOf ξ.1 = p ^ i) := by
    intro i _
    ext ξ
    obtain ⟨k, -, hord⟩ := exists_order_pow71 hp ξ.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hord, Nat.log_pow hp.one_lt]
    constructor
    · intro hki
      rw [← hki]
    · intro hki
      exact Nat.pow_right_injective hp.one_lt (show p ^ k = p ^ i from hki)
  have hstep1 : (∑ ξ, f ξ) = ∑ i ∈ Finset.range (a + 1),
      ∑ ξ ∈ Finset.univ.filter
        (fun ξ : G71 p q a c => addOrderOf ξ.1 = p ^ i), f ξ := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ξ : G71 p q a c => Nat.log p (addOrderOf ξ.1))
      (fun ξ _ => hlog_p ξ)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfilter_p i hi]
  rw [hstep1]
  apply Finset.sum_congr rfl
  intro i _
  have hfilter_q : ∀ j ∈ Finset.range (c + 1),
      (Finset.univ.filter
          (fun ξ : G71 p q a c => addOrderOf ξ.1 = p ^ i)).filter
          (fun ξ => Nat.log q (addOrderOf ξ.2) = j)
        = shellFilter71 (p := p) (q := q) (a := a) (c := c) i j := by
    intro j _
    ext ξ
    obtain ⟨l, -, hord⟩ := exists_order_pow71 hq ξ.2
    simp only [shellFilter71, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [hord, Nat.log_pow hq.one_lt]
    constructor
    · rintro ⟨h1, hlj⟩
      exact ⟨h1, by rw [← hlj]⟩
    · rintro ⟨h1, hlj⟩
      exact ⟨h1, Nat.pow_right_injective hq.one_lt
        (show q ^ l = q ^ j from hlj)⟩
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun ξ : G71 p q a c => Nat.log q (addOrderOf ξ.2))
    (fun ξ _ => hlog_q ξ)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hfilter_q j hj]

theorem mu71_zero_zero (m : G71 p q a c → ℚ) :
    mu71 m 0 0 = m 0 := by
  have hshell : shellFilter71 (p := p) (q := q) (a := a) (c := c) 0 0
      = {0} := by
    ext ξ
    simp [shellFilter71, AddMonoid.addOrderOf_eq_one_iff,
      Prod.ext_iff]
  unfold mu71
  rw [hshell]
  simp

theorem mu71_total {m : G71 p q a c → ℚ} {n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (htot : (∑ ξ, m ξ) = n) :
    (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (c + 1),
      mu71 m i j) = n := by
  simp only [mu71]
  rw [← partition71 hp hq m, htot]

theorem shellFilter71_eq_product (i j : ℕ) :
    shellFilter71 (p := p) (q := q) (a := a) (c := c) i j
      = shell71 p a i ×ˢ shell71 q c j := by
  ext ξ
  simp [shellFilter71, shell71, Finset.mem_product]

theorem shellFilter71_card (hp : p.Prime) (hq : q.Prime)
    {i j : ℕ} (hi : i ≤ a) (hj : j ≤ c) :
    (shellFilter71 (p := p) (q := q) (a := a) (c := c) i j).card
      = Nat.totient (p ^ i) * Nat.totient (q ^ j) := by
  rw [shellFilter71_eq_product, Finset.card_product,
    shell71_card hp hi, shell71_card hq hj]

/-- `μ(i,j) ≤ φ(p^i)φ(q^j)`（径向 atom ≤1）；特别
`μ(1,0) ≤ p−1` 是饱和阈值。 -/
theorem mu71_le {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (hp : p.Prime) (hq : q.Prime)
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    {i j : ℕ} (hi : i ≤ a) (hj : j ≤ c) :
    mu71 (radial71 m) i j
      ≤ Nat.totient (p ^ i) * Nat.totient (q ^ j) := by
  unfold mu71
  calc (∑ ξ ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c) i j,
        radial71 m ξ)
      ≤ (shellFilter71 (p := p) (q := q) (a := a) (c := c) i j).card
          • (1 : ℚ) :=
        Finset.sum_le_card_nsmul _ _ _
          (fun ξ _ => radial71_atom_le_one h hY ξ)
    _ = Nat.totient (p ^ i) * Nat.totient (q ^ j) := by
        rw [shellFilter71_card hp hq hi hj]
        simp

/-- 同阶元素单位传递（一轴）。 -/
theorem exists_unit_mul71 {s h i : ℕ} (hs : s.Prime)
    [NeZero (s ^ h)] (hih : i ≤ h)
    {ξ η : ZMod (s ^ h)} (hξ : addOrderOf ξ = s ^ i)
    (hη : addOrderOf η = s ^ i) :
    ∃ u : (ZMod (s ^ h))ˣ, (u : ZMod (s ^ h)) * ξ = η := by
  classical
  rcases Nat.eq_zero_or_pos i with hi0 | hi1
  · subst hi0
    simp only [pow_zero] at hξ hη
    rw [AddMonoid.addOrderOf_eq_one_iff] at hξ hη
    exact ⟨1, by simp [hξ, hη]⟩
  · have hξ' := (mem_shell71_iff hs hi1 hih ξ).mp hξ
    have hη' := (mem_shell71_iff hs hi1 hih η).mp hη
    set t := ξ.val / s ^ (h - i) with ht
    set t' := η.val / s ^ (h - i) with ht'
    have hξval : ξ.val = s ^ (h - i) * t :=
      (Nat.mul_div_cancel' hξ'.1).symm
    have hηval : η.val = s ^ (h - i) * t' :=
      (Nat.mul_div_cancel' hη'.1).symm
    have hst : ¬ s ∣ t := by
      intro hdvd
      apply hξ'.2
      obtain ⟨u, hu⟩ := hdvd
      exact ⟨u, by
        rw [hξval, hu]
        rw [show h - i + 1 = (h - i) + 1 by omega, pow_succ]
        ring⟩
    have hst' : ¬ s ∣ t' := by
      intro hdvd
      apply hη'.2
      obtain ⟨u, hu⟩ := hdvd
      exact ⟨u, by
        rw [hηval, hu]
        rw [show h - i + 1 = (h - i) + 1 by omega, pow_succ]
        ring⟩
    haveI : NeZero (s ^ i) := ⟨pow_ne_zero i hs.pos.ne'⟩
    have hcop_t : Nat.Coprime t (s ^ i) :=
      Nat.Coprime.pow_right i
        ((Nat.Prime.coprime_iff_not_dvd hs).mpr hst).symm
    have hcop_t' : Nat.Coprime t' (s ^ i) :=
      Nat.Coprime.pow_right i
        ((Nat.Prime.coprime_iff_not_dvd hs).mpr hst').symm
    have hut : IsUnit ((t : ℕ) : ZMod (s ^ i)) :=
      (ZMod.isUnit_iff_coprime t (s ^ i)).mpr hcop_t
    have hut' : IsUnit ((t' : ℕ) : ZMod (s ^ i)) :=
      (ZMod.isUnit_iff_coprime t' (s ^ i)).mpr hcop_t'
    set u₀ : (ZMod (s ^ i))ˣ := hut'.unit / hut.unit with hu₀
    set w := (u₀ : ZMod (s ^ i)).val with hw
    have hwcop : Nat.Coprime w (s ^ i) :=
      ZMod.val_coe_unit_coprime u₀
    have hwmod : w * t ≡ t' [MOD s ^ i] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hcast : ((w * t : ℕ) : ZMod (s ^ i))
          = (u₀ : ZMod (s ^ i)) * ((t : ℕ) : ZMod (s ^ i)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [hcast]
      have hunit : u₀ * hut.unit = hut'.unit := by
        rw [hu₀]
        exact div_mul_cancel _ _
      have hcoe := congrArg Units.val hunit
      simpa [IsUnit.unit_spec] using hcoe
    have hwcop_h : Nat.Coprime w (s ^ h) := by
      apply Nat.Coprime.pow_right
      exact Nat.Coprime.coprime_dvd_right
        (dvd_pow_self s hi1.ne') hwcop
    have hu : IsUnit ((w : ℕ) : ZMod (s ^ h)) :=
      (ZMod.isUnit_iff_coprime w (s ^ h)).mpr hwcop_h
    refine ⟨hu.unit, ?_⟩
    rw [IsUnit.unit_spec]
    have hcast : ((w : ℕ) : ZMod (s ^ h)) * ξ
        = ((w * ξ.val : ℕ) : ZMod (s ^ h)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      push_cast
      ring
    rw [hcast, ← ZMod.natCast_zmod_val η,
      ZMod.natCast_eq_natCast_iff, hξval, hηval]
    have hmul := Nat.ModEq.mul_left' (s ^ (h - i)) hwmod
    have hpow : s ^ (h - i) * s ^ i = s ^ h := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow] at hmul
    calc w * (s ^ (h - i) * t) = s ^ (h - i) * (w * t) := by ring
      _ ≡ s ^ (h - i) * t' [MOD s ^ h] := hmul

/-- 径向权在 shell 上常值。 -/
theorem radial71_eq_of_shell (m : G71 p q a c → ℚ)
    (hp : p.Prime) (hq : q.Prime) {i j : ℕ}
    (hi : i ≤ a) (hj : j ≤ c) {ξ η : G71 p q a c}
    (hξ : addOrderOf ξ.1 = p ^ i ∧ addOrderOf ξ.2 = q ^ j)
    (hη : addOrderOf η.1 = p ^ i ∧ addOrderOf η.2 = q ^ j) :
    radial71 m ξ = radial71 m η := by
  obtain ⟨u, hu⟩ := exists_unit_mul71 hp hi hξ.1 hη.1
  obtain ⟨v, hv⟩ := exists_unit_mul71 hq hj hξ.2 hη.2
  have hηeq : η = ((u : ZMod (p ^ a)) * ξ.1,
      (v : ZMod (q ^ c)) * ξ.2) := by
    ext
    · exact hu.symm
    · exact hv.symm
  rw [hηeq]
  exact (radial71_invariant m u v ξ).symm

/-- shell 见证元阶。 -/
theorem addOrderOf_pow_cast71 {s h i : ℕ} (hs : s.Prime)
    [NeZero (s ^ h)] (hi : i ≤ h) :
    addOrderOf (((s ^ (h - i) : ℕ)) : ZMod (s ^ h)) = s ^ i := by
  rw [ZMod.addOrderOf_coe _ (pow_ne_zero h hs.pos.ne')]
  have hgcd : Nat.gcd (s ^ h) (s ^ (h - i)) = s ^ (h - i) :=
    Nat.gcd_eq_right (pow_dvd_pow s (by omega))
  rw [hgcd, Nat.pow_div (by omega) hs.pos]
  congr 1
  omega


/-- **p/q simultaneous equation**（note041/045 径向方程精确形）：
`m̂̄(d)=Σ_(i,j) μ(i,j)K_p(i,d_p)K_q(j,d_q)`。 -/
theorem simultaneous71 (hp : p.Prime) (hq : q.Prime)
    (m : G71 p q a c → ℚ) (d : G71 p q a c) {dp dq : ℕ}
    (hdp : Depth71 p a dp d.1) (hdq : Depth71 q c dq d.2) :
    mhat71 (radial71 m) d
      = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (c + 1),
        (mu71 (radial71 m) i j : ℂ) * (kernel71 p i dp : ℂ)
          * (kernel71 q j dq : ℂ) := by
  classical
  unfold mhat71
  rw [partition71 hp hq
    (fun ξ => (radial71 m ξ : ℂ) * CRTBridge.productChar₂ ξ d)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hi' : i ≤ a := by omega
  have hj' : j ≤ c := by omega
  -- 见证元
  set ξ₀ : G71 p q a c :=
    (((p ^ (a - i) : ℕ) : ZMod (p ^ a)),
      ((q ^ (c - j) : ℕ) : ZMod (q ^ c))) with hξ₀
  have hξ₀ord : addOrderOf ξ₀.1 = p ^ i
      ∧ addOrderOf ξ₀.2 = q ^ j :=
    ⟨addOrderOf_pow_cast71 hp hi', addOrderOf_pow_cast71 hq hj'⟩
  have hmu : mu71 (radial71 m) i j
      = (Nat.totient (p ^ i) * Nat.totient (q ^ j) : ℕ)
          * radial71 m ξ₀ := by
    unfold mu71
    rw [Finset.sum_congr rfl (g := fun _ => radial71 m ξ₀)
      (fun ξ hξ => ?_)]
    · rw [Finset.sum_const, shellFilter71_card hp hq hi' hj',
        nsmul_eq_mul]
    · simp only [shellFilter71, Finset.mem_filter, Finset.mem_univ,
        true_and] at hξ
      exact radial71_eq_of_shell m hp hq hi' hj' hξ hξ₀ord
  have hinner : (∑ ξ ∈ shellFilter71 (p := p) (q := q) (a := a)
        (c := c) i j,
        (radial71 m ξ : ℂ) * CRTBridge.productChar₂ ξ d)
      = (radial71 m ξ₀ : ℂ)
          * ∑ ξ ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c)
              i j, CRTBridge.productChar₂ ξ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ hξ
    simp only [shellFilter71, Finset.mem_filter, Finset.mem_univ,
      true_and] at hξ
    rw [radial71_eq_of_shell m hp hq hi' hj' hξ hξ₀ord]
  have hshellsum : (∑ ξ ∈ shellFilter71 (p := p) (q := q) (a := a)
        (c := c) i j, CRTBridge.productChar₂ ξ d)
      = ((Nat.totient (p ^ i) : ℂ) * (kernel71 p i dp : ℂ))
          * ((Nat.totient (q ^ j) : ℂ)
            * (kernel71 q j dq : ℂ)) := by
    rw [shellFilter71_eq_product]
    have hterm : ∀ ξ : G71 p q a c, CRTBridge.productChar₂ ξ d
        = ZMod.stdAddChar (ξ.1 * d.1)
            * ZMod.stdAddChar (ξ.2 * d.2) := fun ξ => rfl
    rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ),
      Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum,
      shell_sum71 hp hi' d.1 hdp, shell_sum71 hq hj' d.2 hdq]
  rw [hinner, hshellsum, hmu]
  push_cast
  ring

/-- 径向方程 RHS 的有理形 `F(d_p,d_q)`。 -/
noncomputable def F71 (m : G71 p q a c → ℚ) (dp dq : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (c + 1),
    mu71 (radial71 m) i j * kernel71 p i dp * kernel71 q j dq

theorem F71_cast (hp : p.Prime) (hq : q.Prime)
    (m : G71 p q a c → ℚ) (d : G71 p q a c) {dp dq : ℕ}
    (hdp : Depth71 p a dp d.1) (hdq : Depth71 q c dq d.2) :
    (F71 m dp dq : ℂ) = mhat71 (radial71 m) d := by
  unfold F71
  rw [Rat.cast_sum, simultaneous71 hp hq m d hdp hdq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- member 非零差 ⇒ simultaneous equation RHS 为零
（relative mixed 方程的实际来源）。 -/
theorem F71_eq_zero_of_diff {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    {y y' : G71 p q a c} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hne : y ≠ y') {dp dq : ℕ}
    (hdp : Depth71 p a dp (y - y').1)
    (hdq : Depth71 q c dq (y - y').2) :
    F71 m dp dq = 0 := by
  have hrad := radial71_weightedFamily hcop h
  obtain ⟨hcard, hvan⟩ := (hrad.2.2.2 Y hY)
  have hzero : mhat71 (radial71 m) (y - y') = 0 :=
    hvan y hy y' hy' hne
  have hcast : (F71 m dp dq : ℂ) = 0 := by
    rw [F71_cast hp hq m (y - y') hdp hdq, hzero]
  exact_mod_cast hcast

/-- kernel 一阶差分值。 -/
theorem kernel71_diff {s i d : ℕ} (hs : 1 < s) :
    kernel71 s i d - kernel71 s i (d + 1)
      = if i = d then -(s : ℚ) / (s - 1)
        else if i = d + 1 then 1 / (s - 1) else 0 := by
  unfold kernel71
  by_cases h1 : i < d
  · rw [if_pos h1, if_pos (by omega : i < d + 1),
      if_neg (by omega : i ≠ d), if_neg (by omega : i ≠ d + 1)]
    ring
  · by_cases h2 : i = d
    · rw [if_neg h1, if_pos h2, if_pos (by omega : i < d + 1),
        if_pos h2]
      have hs1 : (s : ℚ) - 1 ≠ 0 := by
        have : (1 : ℚ) < s := by exact_mod_cast hs
        intro hcon
        linarith
      field_simp
      ring
    · by_cases h3 : i = d + 1
      · rw [if_neg h1, if_neg h2, if_neg (by omega : ¬ i < d + 1),
          if_pos h3, if_neg h2, if_pos h3]
        ring
      · rw [if_neg h1, if_neg h2, if_neg (by omega : ¬ i < d + 1),
          if_neg h3, if_neg h2, if_neg h3]
        ring

/-- **relative mixed additive cube**：`F` 的二阶差分精确
等于四角 μ 的带符号组合（系数 `pq/((p−1)(q−1))` 等）。 -/
theorem cube71 (hp : p.Prime) (hq : q.Prime)
    (m : G71 p q a c → ℚ) {dp dq : ℕ}
    (hdp : dp < a) (hdq : dq < c) :
    (F71 m dp dq - F71 m (dp + 1) dq)
        - (F71 m dp (dq + 1) - F71 m (dp + 1) (dq + 1))
      = ((p : ℚ) * q * mu71 (radial71 m) dp dq
          - p * mu71 (radial71 m) dp (dq + 1)
          - q * mu71 (radial71 m) (dp + 1) dq
          + mu71 (radial71 m) (dp + 1) (dq + 1))
        / ((p - 1) * (q - 1)) := by
  classical
  set Δp : ℕ → ℚ := fun i =>
    kernel71 p i dp - kernel71 p i (dp + 1) with hΔp
  set Δq : ℕ → ℚ := fun j =>
    kernel71 q j dq - kernel71 q j (dq + 1) with hΔq
  have hsum : (F71 m dp dq - F71 m (dp + 1) dq)
        - (F71 m dp (dq + 1) - F71 m (dp + 1) (dq + 1))
      = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (c + 1),
        mu71 (radial71 m) i j * Δp i * Δq j := by
    unfold F71
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hΔp, hΔq]
    ring
  rw [hsum]
  have hΔp_val : ∀ i, Δp i
      = if i = dp then -(p : ℚ) / (p - 1)
        else if i = dp + 1 then 1 / (p - 1) else 0 :=
    fun i => kernel71_diff hp.one_lt
  have hΔq_val : ∀ j, Δq j
      = if j = dq then -(q : ℚ) / (q - 1)
        else if j = dq + 1 then 1 / (q - 1) else 0 :=
    fun j => kernel71_diff hq.one_lt
  have hinner : ∀ i, (∑ j ∈ Finset.range (c + 1),
        mu71 (radial71 m) i j * Δp i * Δq j)
      = mu71 (radial71 m) i dq * Δp i * Δq dq
        + mu71 (radial71 m) i (dq + 1) * Δp i * Δq (dq + 1) := by
    intro i
    have hsub : ({dq, dq + 1} : Finset ℕ) ⊆ Finset.range (c + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_range]
      rcases hj with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub (fun j _ hj => ?_)]
    · rw [Finset.sum_pair (by omega : dq ≠ dq + 1)]
    · simp only [Finset.mem_insert, Finset.mem_singleton,
        not_or] at hj
      rw [hΔq_val j, if_neg hj.1, if_neg hj.2]
      ring
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  have houter : (∑ i ∈ Finset.range (a + 1),
        (mu71 (radial71 m) i dq * Δp i * Δq dq
          + mu71 (radial71 m) i (dq + 1) * Δp i * Δq (dq + 1)))
      = (mu71 (radial71 m) dp dq * Δp dp * Δq dq
          + mu71 (radial71 m) dp (dq + 1) * Δp dp * Δq (dq + 1))
        + (mu71 (radial71 m) (dp + 1) dq * Δp (dp + 1) * Δq dq
          + mu71 (radial71 m) (dp + 1) (dq + 1) * Δp (dp + 1)
            * Δq (dq + 1)) := by
    have hsub : ({dp, dp + 1} : Finset ℕ) ⊆ Finset.range (a + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_range]
      rcases hi with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub (fun i _ hi => ?_)]
    · rw [Finset.sum_pair (by omega : dp ≠ dp + 1)]
    · simp only [Finset.mem_insert, Finset.mem_singleton,
        not_or] at hi
      rw [hΔp_val i, if_neg hi.1, if_neg hi.2]
      ring
  rw [houter, hΔp_val dp, hΔp_val (dp + 1), hΔq_val dq,
    hΔq_val (dq + 1)]
  simp only [show ¬ (dp = dp + 1) by omega,
    show ¬ (dp + 1 = dp) by omega,
    show ¬ (dq = dq + 1) by omega,
    show ¬ (dq + 1 = dq) by omega,
    eq_self_iff_true, if_false, if_true]
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    intro hcon
    linarith
  have hq1 : (q : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
    intro hcon
    linarith
  field_simp
  ring


/-! ## §4 saturated low shell 与物理切片 -/

/-- low shell 点 `ξ_k=(k·p^(a−1),0)`。 -/
noncomputable def lowPt71 (k : Fin p) : G71 p q a c :=
  (((k.val * p ^ (a - 1) : ℕ) : ZMod (p ^ a)), 0)

theorem lowPt71_mem_shell (hp : p.Prime) (ha : 1 ≤ a)
    {k : Fin p} (hk : k.val ≠ 0) :
    lowPt71 (p := p) (q := q) (a := a) (c := c) k
      ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c) 1 0 := by
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
  have hval : (lowPt71 (p := p) (q := q) (a := a) (c := c) k).1.val
      = k.val * p ^ (a - 1) := by
    show (((k.val * p ^ (a - 1) : ℕ) : ZMod (p ^ a))).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    calc k.val * p ^ (a - 1) < p * p ^ (a - 1) :=
          (Nat.mul_lt_mul_right (pow_pos hp.pos _)).mpr k.isLt
      _ = p ^ a := by
          rw [← pow_succ']
          congr 1
          omega
  simp only [shellFilter71, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rw [mem_shell71_iff hp le_rfl ha]
    constructor
    · rw [hval]
      exact dvd_mul_left _ _
    · rw [hval, show a - 1 + 1 = a by omega]
      intro hdvd
      have hle : p ^ a ≤ k.val * p ^ (a - 1) :=
        Nat.le_of_dvd (mul_pos hkpos (pow_pos hp.pos _)) hdvd
      have hlt : k.val * p ^ (a - 1) < p ^ a := by
        calc k.val * p ^ (a - 1) < p * p ^ (a - 1) :=
              (Nat.mul_lt_mul_right (pow_pos hp.pos _)).mpr k.isLt
          _ = p ^ a := by
              rw [← pow_succ']
              congr 1
              omega
      omega
  · show addOrderOf (0 : ZMod (q ^ c)) = q ^ 0
    simp

/-- **饱和 ⇒ shell(1,0) 每 atom 恰 1**。 -/
theorem saturated_atom71 {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a)
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    (hsat : mu71 (radial71 m) 1 0 = ((p - 1 : ℕ) : ℚ))
    {ξ : G71 p q a c}
    (hξ : ξ ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c) 1 0) :
    radial71 m ξ = 1 := by
  classical
  have hcard : (shellFilter71 (p := p) (q := q) (a := a) (c := c)
        1 0).card = p - 1 := by
    rw [shellFilter71_card hp hq ha (Nat.zero_le c)]
    simp [Nat.totient_prime hp]
  by_contra hne
  have hlt : radial71 m ξ < 1 :=
    lt_of_le_of_ne (radial71_atom_le_one h hY ξ) hne
  have hsum_lt : (∑ η ∈ shellFilter71 (p := p) (q := q) (a := a)
        (c := c) 1 0, radial71 m η)
      < ∑ _η ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c)
          1 0, (1 : ℚ) :=
    Finset.sum_lt_sum
      (fun η _ => radial71_atom_le_one h hY η)
      ⟨ξ, hξ, hlt⟩
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at hsum_lt
  unfold mu71 at hsat
  rw [hsat] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- 饱和 ⇒ 每 member 在 shell(1,0) 全 Fourier 零（Bessel）。 -/
theorem saturated_fourier_zero71 {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a)
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    (hsat : mu71 (radial71 m) 1 0 = ((p - 1 : ℕ) : ℚ))
    {ξ : G71 p q a c}
    (hξ : ξ ∈ shellFilter71 (p := p) (q := q) (a := a) (c := c) 1 0) :
    fourier71 Y ξ = 0 := by
  have hrad := radial71_weightedFamily hcop h
  have hatom : radial71 m ξ = 1 :=
    saturated_atom71 hp hq ha h hY hsat hξ
  have hξ0 : ξ ≠ 0 := by
    simp only [shellFilter71, Finset.mem_filter, Finset.mem_univ,
      true_and] at hξ
    intro hzero
    rw [hzero] at hξ
    simp at hξ
    have := hp.one_lt
    omega
  exact fourier71_eq_zero_of_atom hrad hY hξ0
    (by rw [hatom]; norm_num)

/-- `χ(y,ξ_k)=ω^(k·(y₁ mod p))`，`ω=stdAddChar 1`（模 p）。 -/
theorem productChar_lowPt71 [NeZero p] (hp : p.Prime) (ha : 1 ≤ a)
    (y : G71 p q a c) (k : Fin p) :
    CRTBridge.productChar₂ y
        (lowPt71 (p := p) (q := q) (a := a) (c := c) k)
      = (ZMod.stdAddChar (1 : ZMod p)) ^ (k.val * (y.1.val % p)) := by
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  haveI : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hpow : p ^ (a - 1) * p = p ^ a := by
    rw [← pow_succ]
    congr 1
    omega
  unfold CRTBridge.productChar₂ lowPt71
  simp only [Prod.fst, Prod.snd, mul_zero,
    AddChar.map_zero_eq_one, mul_one]
  have heq1 : y.1 * ((k.val * p ^ (a - 1) : ℕ) : ZMod (p ^ a))
      = ((p ^ (a - 1) * (k.val * y.1.val) : ℕ) : ZMod (p ^ a)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y.1]
    push_cast
    ring
  rw [heq1]
  have hcast : ((p ^ (a - 1) * (k.val * y.1.val) : ℕ) :
        ZMod (p ^ a))
      = ((p ^ (a - 1) * ((k.val * (y.1.val % p)) % p) : ℕ) :
        ZMod (p ^ a)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    have hmod : (k.val * (y.1.val % p)) % p
        ≡ k.val * y.1.val [MOD p] := by
      calc (k.val * (y.1.val % p)) % p
          ≡ k.val * (y.1.val % p) [MOD p] := Nat.mod_modEq _ _
        _ ≡ k.val * y.1.val [MOD p] :=
            Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    have hmul := Nat.ModEq.mul_left' (p ^ (a - 1)) hmod.symm
    rwa [hpow] at hmul
  rw [hcast]
  have hlift := stdAddChar_lift71'' (s := p) (h := a - 1)
    (((k.val * (y.1.val % p) : ℕ)) : ZMod p)
  rw [show a - 1 + 1 = a by omega] at hlift
  rw [ZMod.val_natCast] at hlift
  rw [← hlift]
  have hω : (ZMod.stdAddChar (1 : ZMod p))
        ^ (k.val * (y.1.val % p))
      = ZMod.stdAddChar
          (((k.val * (y.1.val % p) : ℕ)) : ZMod p) := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    simp [nsmul_eq_mul]
  rw [hω]

/-- **pLOW 均匀**：饱和 ⇒ member 的 p-low digit 各类计数
全等，且 `p∣n`、每类 `n/p`。 -/
theorem low_digit_uniform71 {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a)
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    (hsat : mu71 (radial71 m) 1 0 = ((p - 1 : ℕ) : ℚ)) :
    p ∣ n ∧ ∀ t : Fin p,
      (Y.filter (fun y => y.1.val % p = t.val)).card = n / p := by
  classical
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨hcard, -⟩ := h.2.2.2 Y hY
  set cnt : ℕ → ℕ := fun t =>
    (Y.filter (fun y => y.1.val % p = t)).card with hcnt
  set ω : ℂ := ZMod.stdAddChar (1 : ZMod p) with hω
  have hωprim : IsPrimitiveRoot ω p := by
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    rw [hω]
    have h1 : ZMod.stdAddChar (1 : ZMod p)
        = Complex.exp (2 * Real.pi * Complex.I / ((p : ℕ) : ℂ)) := by
      have hx : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by simp
      rw [hx, ZMod.stdAddChar_coe]
      congr 1
      simp
    rw [h1]
    exact Complex.isPrimitiveRoot_exp _ hp.pos.ne'
  -- 分组 Fourier 和
  have hgroup : ∀ k : Fin p, fourier71 Y
        (lowPt71 (p := p) (q := q) (a := a) (c := c) k)
      = ∑ t ∈ Finset.range p, (cnt t : ℂ) * ω ^ (k.val * t) := by
    intro k
    unfold fourier71
    rw [Finset.sum_congr rfl (fun y _ =>
      productChar_lowPt71 (p := p) (q := q) (a := a) (c := c) hp ha y k)]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun y : G71 p q a c => y.1.val % p)
      (fun y _ => Finset.mem_range.mpr
        (Nat.mod_lt _ hp.pos))]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hterm : ∀ y ∈ Y.filter (fun y => y.1.val % p = t),
        ω ^ (k.val * (y.1.val % p)) = ω ^ (k.val * t) := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      rw [hy.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hzero1 : (∑ t ∈ Finset.range p, (cnt t : ℂ) * ω ^ t) = 0 := by
    have hk1 : (⟨1, hp.one_lt⟩ : Fin p).val ≠ 0 := by simp
    have h := saturated_fourier_zero71 hp hq ha hcop h hY hsat
      (lowPt71_mem_shell hp ha hk1)
    rw [hgroup ⟨1, hp.one_lt⟩] at h
    simpa using h
  -- 多项式 P，cyclotomic 整除
  set P : ℚ[X] := ∑ t ∈ Finset.range p, C (cnt t : ℚ) * X ^ t
    with hP
  have hPω : Polynomial.aeval ω P = 0 := by
    have heval : Polynomial.aeval ω P
        = ∑ t ∈ Finset.range p, (cnt t : ℂ) * ω ^ t := by
      simp [hP, map_sum]
    rw [heval, hzero1]
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd : Polynomial.cyclotomic p ℚ ∣ P := by
    have hmin : Polynomial.cyclotomic p ℚ = minpoly ℚ ω := by
      haveI : NeZero p := ⟨hp.pos.ne'⟩
      exact hωprim.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat hp.pos)
    rw [hmin]
    exact minpoly.dvd ℚ ω hPω
  obtain ⟨Q, hQ⟩ := hdvd
  have hPne : P ≠ 0 := by
    intro hzero
    have h1 : Polynomial.aeval (1 : ℂ) P = n := by
      have heval : Polynomial.aeval (1 : ℂ) P
          = ∑ t ∈ Finset.range p, (cnt t : ℂ) := by
        simp [hP, map_sum]
      rw [heval]
      have hsum : (∑ t ∈ Finset.range p, cnt t) = n := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Y) (t := Finset.range p)
          (g := fun y : G71 p q a c => y.1.val % p)
          (f := fun _ => 1)
          (fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
        exact hfib.trans hcard
      rw [← Nat.cast_sum, hsum]
    rw [hzero] at h1
    simp only [map_zero] at h1
    have hn : 0 < n := pos_of_weightedFamily71 h
    have hn0 : n = 0 := by exact_mod_cast h1.symm
    omega
  have hQne : Q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hQ
    exact hPne hQ
  have hdegP : P.natDegree ≤ p - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro t ht
    rw [Finset.mem_range] at ht
    calc (C (cnt t : ℚ) * X ^ t).natDegree
        ≤ t := Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ p - 1 := by omega
  have hdegC : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hdegQ : Q.natDegree = 0 := by
    have hmul : P.natDegree
        = (Polynomial.cyclotomic p ℚ).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul
        (Polynomial.cyclotomic_ne_zero p ℚ) hQne]
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℚ, Q = C r :=
    ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdegQ⟩
  have hcoeff : ∀ t < p, (cnt t : ℚ) = r := by
    intro t ht
    have h1 : P.coeff t = cnt t := by
      rw [hP, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single t]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro u hu hut
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        exact fun h => hut h.symm
      · intro hcon
        rw [Finset.mem_range] at hcon
        omega
    have h2 : P.coeff t = r := by
      rw [hQ, hr, Polynomial.coeff_mul_C,
        Polynomial.cyclotomic_prime ℚ p,
        Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single t]
      · rw [Polynomial.coeff_X_pow, if_pos rfl, one_mul]
      · intro u _ hut
        rw [Polynomial.coeff_X_pow, if_neg]
        exact fun h => hut h.symm
      · intro hcon
        rw [Finset.mem_range] at hcon
        omega
    rw [← h1, h2]
  have hcnt_eq : ∀ t < p, cnt t = cnt 0 := by
    intro t ht
    have h1 := hcoeff t ht
    have h2 := hcoeff 0 hp.pos
    have : (cnt t : ℚ) = cnt 0 := by rw [h1, h2]
    exact_mod_cast this
  have hsum : (∑ t ∈ Finset.range p, cnt t) = n := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Y) (t := Finset.range p)
      (g := fun y : G71 p q a c => y.1.val % p)
      (f := fun _ => 1)
      (fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
    exact hfib.trans hcard
  have hn_eq : n = p * cnt 0 := by
    rw [← hsum, Finset.sum_congr rfl (g := fun _ => cnt 0)
      (fun t ht => hcnt_eq t (Finset.mem_range.mp ht))]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨⟨cnt 0, hn_eq⟩, fun t => ?_⟩
  have : cnt t.val = cnt 0 := hcnt_eq t.val t.isLt
  show cnt t.val = n / p
  rw [this, hn_eq, Nat.mul_div_cancel_left _ hp.pos]



/-- 剥 pLOW 的 quotient dual pushforward（无除法版）：
纤维求和。 -/
noncomputable def pushNoDiv71 (m : G71 p q a c → ℚ) :
    G71 p q (a - 1) c → ℚ :=
  fun η => ∑ k : Fin p, m (((η.1.val + k.val * p ^ (a - 1) : ℕ) :
    ZMod (p ^ a)), η.2)

/-- 饱和版 pushforward：纤维求和除以 p。 -/
noncomputable def push71 (m : G71 p q a c → ℚ) :
    G71 p q (a - 1) c → ℚ :=
  fun η => pushNoDiv71 m η / p

/-- 物理切片点：删 p-low digit。 -/
noncomputable def slicePt71 (y : G71 p q a c) :
    G71 p q (a - 1) c :=
  (((y.1.val / p : ℕ) : ZMod (p ^ (a - 1))), y.2)

/-- 固定 low digit `t` 的物理切片。 -/
noncomputable def slice71 (Y : Finset (G71 p q a c)) (t : Fin p) :
    Finset (G71 p q (a - 1) c) :=
  (Y.filter (fun y => y.1.val % p = t.val)).image slicePt71

/-- 差的 lift：`(p·d₁.val, d₂)`。 -/
noncomputable def liftDiff71 (d : G71 p q (a - 1) c) :
    G71 p q a c :=
  (((p * d.1.val : ℕ) : ZMod (p ^ a)), d.2)

/-- 纤维双射 `(η,k) ↦ lift`。 -/
noncomputable def liftEquiv71 [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (ha : 1 ≤ a) :
    (G71 p q (a - 1) c × Fin p) ≃ G71 p q a c where
  toFun x := (((x.1.1.val + x.2.val * p ^ (a - 1) : ℕ) :
    ZMod (p ^ a)), x.1.2)
  invFun ξ := ((((ξ.1.val % p ^ (a - 1) : ℕ) :
      ZMod (p ^ (a - 1))), ξ.2),
    ⟨ξ.1.val / p ^ (a - 1), by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      calc ξ.1.val < p ^ a := ZMod.val_lt ξ.1
        _ = p * p ^ (a - 1) := by
            rw [← pow_succ']
            congr 1
            omega⟩)
  left_inv x := by
    obtain ⟨⟨η1, η2⟩, k⟩ := x
    have hM : 0 < p ^ (a - 1) := pow_pos hp.pos _
    have hlt : η1.val + k.val * p ^ (a - 1) < p ^ a := by
      calc η1.val + k.val * p ^ (a - 1)
          < p ^ (a - 1) + k.val * p ^ (a - 1) :=
            Nat.add_lt_add_right (ZMod.val_lt η1) _
        _ = (k.val + 1) * p ^ (a - 1) := by ring
        _ ≤ p * p ^ (a - 1) :=
            Nat.mul_le_mul_right _ k.isLt
        _ = p ^ a := by
            rw [← pow_succ']
            congr 1
            omega
    have hval : (((η1.val + k.val * p ^ (a - 1) : ℕ) :
          ZMod (p ^ a))).val
        = η1.val + k.val * p ^ (a - 1) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · dsimp only
      rw [hval, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (ZMod.val_lt η1),
        ZMod.natCast_zmod_val]
    · rfl
    · dsimp only
      rw [hval, Nat.add_mul_div_right _ _ hM,
        Nat.div_eq_of_lt (ZMod.val_lt η1), zero_add]
  right_inv ξ := by
    obtain ⟨ξa, ξb⟩ := ξ
    ext
    · dsimp only
      rw [ZMod.val_natCast,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos _)),
        mul_comm (ξa.val / p ^ (a - 1)) (p ^ (a - 1)),
        Nat.mod_add_div, ZMod.natCast_zmod_val]
    · rfl

theorem pushNoDiv71_nonneg {m : G71 p q a c → ℚ}
    (hm : ∀ ξ, 0 ≤ m ξ) (η : G71 p q (a - 1) c) :
    0 ≤ pushNoDiv71 m η :=
  Finset.sum_nonneg fun k _ => hm _

/-- pushforward 原点 `= 1 + μ(1,0)`（饱和时 `=p`，
unary 零 shell 时 `=1`，无除法类比的来源）。 -/
theorem pushNoDiv71_zero (hp : p.Prime) (hq : q.Prime)
    (ha : 1 ≤ a) (m : G71 p q a c → ℚ)
    (hm0 : m 0 = 1) :
    pushNoDiv71 (radial71 m) 0
      = 1 + mu71 (radial71 m) 1 0 := by
  classical
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hterm : ∀ k : Fin p, radial71 m
        (((((0 : G71 p q (a - 1) c).1.val
          + k.val * p ^ (a - 1) : ℕ)) : ZMod (p ^ a)),
          (0 : G71 p q (a - 1) c).2)
      = radial71 m (lowPt71 (p := p) (q := q) (a := a) (c := c) k) := by
    intro k
    congr 1
    ext
    · simp [lowPt71, mul_comm]
    · simp [lowPt71]
  unfold pushNoDiv71
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin p => radial71 m
      (lowPt71 (p := p) (q := q) (a := a) (c := c) k))
    (Finset.mem_univ 0)
  have h0 : radial71 m
      (lowPt71 (p := p) (q := q) (a := a) (c := c) 0) = 1 := by
    have : lowPt71 (p := p) (q := q) (a := a) (c := c) (0 : Fin p)
        = 0 := by
      ext <;> simp [lowPt71]
    rw [this]
    exact radial71_zero hm0
  have hmu : (∑ k ∈ Finset.univ.erase (0 : Fin p),
        radial71 m (lowPt71 (p := p) (q := q) (a := a) (c := c) k))
      = mu71 (radial71 m) 1 0 := by
    unfold mu71
    apply Finset.sum_bij (fun k _ =>
      lowPt71 (p := p) (q := q) (a := a) (c := c) k)
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact lowPt71_mem_shell hp ha
        (fun h => hk (Fin.ext (by simp [h])))
    · intro k₁ _ k₂ _ heq
      have hv := congrArg (fun ξ : G71 p q a c => ξ.1.val) heq
      have hval : ∀ k : Fin p,
          (lowPt71 (p := p) (q := q) (a := a) (c := c) k).1.val
            = k.val * p ^ (a - 1) := by
        intro k
        show (((k.val * p ^ (a - 1) : ℕ) : ZMod (p ^ a))).val = _
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
        calc k.val * p ^ (a - 1) < p * p ^ (a - 1) :=
              (Nat.mul_lt_mul_right (pow_pos hp.pos _)).mpr k.isLt
          _ = p ^ a := by
              rw [← pow_succ']
              congr 1
              omega
      rw [hval, hval] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right
        (pow_pos hp.pos _) hv)
    · intro ξ hξ
      simp only [shellFilter71, Finset.mem_filter, Finset.mem_univ,
        true_and] at hξ
      have hξ2 : ξ.2 = 0 := by
        have h := hξ.2
        simp only [pow_zero] at h
        rwa [AddMonoid.addOrderOf_eq_one_iff] at h
      have hξ1 := (mem_shell71_iff hp le_rfl ha ξ.1).mp hξ.1
      obtain ⟨t, ht⟩ := hξ1.1
      have htlt : t < p := by
        have ht_eq : t = ξ.1.val / p ^ (a - 1) := by
          rw [ht]
          exact (Nat.mul_div_cancel_left t
            (pow_pos hp.pos _)).symm
        rw [ht_eq, Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
        calc ξ.1.val < p ^ a := ZMod.val_lt ξ.1
          _ = p * p ^ (a - 1) := by
              rw [← pow_succ']
              congr 1
              omega
      refine ⟨⟨t, htlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro hzero
        have ht0 : t = 0 := by
          have := congrArg Fin.val hzero
          simpa using this
        subst ht0
        simp at ht
        rw [ht] at hξ
        simp at hξ
        have := hp.one_lt
        omega
      · ext
        · show ((t * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) = ξ.1
          rw [mul_comm, ← ht]
          exact ZMod.natCast_zmod_val ξ.1
        · show (0 : ZMod (q ^ c)) = ξ.2
          rw [hξ2]
    · intro k _
      rfl
  rw [← hsplit, h0, hmu]

theorem pushNoDiv71_total [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (ha : 1 ≤ a)
    {m : G71 p q a c → ℚ} {n : ℕ} (htot : (∑ ξ, m ξ) = n) :
    (∑ η, pushNoDiv71 m η) = n := by
  classical
  haveI : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  have hsum : (∑ η, pushNoDiv71 m η)
      = ∑ x : G71 p q (a - 1) c × Fin p,
        m (liftEquiv71 hp ha x) := by
    rw [Fintype.sum_prod_type
      (fun x : G71 p q (a - 1) c × Fin p =>
        m (liftEquiv71 hp ha x))]
    apply Finset.sum_congr rfl
    intro η _
    rfl
  rw [hsum, Equiv.sum_comp (liftEquiv71 hp ha) m, htot]

/-- quotient 特征恒等式。 -/
theorem productChar_quotient71 [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (ha : 1 ≤ a)
    (ξ : G71 p q a c) (d : G71 p q (a - 1) c) :
    CRTBridge.productChar₂
        ((((ξ.1.val % p ^ (a - 1) : ℕ)) : ZMod (p ^ (a - 1))), ξ.2) d
      = CRTBridge.productChar₂ ξ (liftDiff71 d) := by
  haveI : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  have hpow : p ^ (a - 1) * p = p ^ a := by
    rw [← pow_succ]
    congr 1
    omega
  unfold CRTBridge.productChar₂ liftDiff71
  simp only [Prod.fst, Prod.snd]
  congr 1
  have hL : ((ξ.1.val % p ^ (a - 1) : ℕ) : ZMod (p ^ (a - 1))) * d.1
      = (((ξ.1.val % p ^ (a - 1)) * d.1.val : ℕ) :
        ZMod (p ^ (a - 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val d.1]
    push_cast
    ring
  have hR : ξ.1 * ((p * d.1.val : ℕ) : ZMod (p ^ a))
      = ((p * (ξ.1.val * d.1.val) : ℕ) : ZMod (p ^ a)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ.1]
    push_cast
    ring
  rw [hL, hR]
  have hlift' := stdAddChar_lift71''' (s := p ^ (a - 1)) (t := p)
    (n := p ^ a) hpow.symm
    (((ξ.1.val % p ^ (a - 1)) * d.1.val : ℕ) : ZMod (p ^ (a - 1)))
  rw [hlift']
  congr 1
  rw [ZMod.natCast_eq_natCast_iff, ZMod.val_natCast]
  have hmod : ((ξ.1.val % p ^ (a - 1)) * d.1.val) % p ^ (a - 1)
      ≡ ξ.1.val * d.1.val [MOD p ^ (a - 1)] := by
    calc ((ξ.1.val % p ^ (a - 1)) * d.1.val) % p ^ (a - 1)
        ≡ (ξ.1.val % p ^ (a - 1)) * d.1.val
          [MOD p ^ (a - 1)] := Nat.mod_modEq _ _
      _ ≡ ξ.1.val * d.1.val [MOD p ^ (a - 1)] :=
          Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
  have hmul := Nat.ModEq.mul_left' p hmod
  rwa [show p * p ^ (a - 1) = p ^ a by
    rw [← pow_succ']
    congr 1
    omega] at hmul

/-- pushforward Fourier 公式（无除法版）。 -/
theorem mhat_pushNoDiv71 [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (ha : 1 ≤ a)
    (m : G71 p q a c → ℚ) (d : G71 p q (a - 1) c) :
    mhat71 (pushNoDiv71 m) d = mhat71 m (liftDiff71 d) := by
  classical
  haveI : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  unfold mhat71 pushNoDiv71
  have hterm : ∀ η : G71 p q (a - 1) c,
      ((∑ k : Fin p, m (((η.1.val + k.val * p ^ (a - 1) : ℕ) :
          ZMod (p ^ a)), η.2) : ℚ) : ℂ)
        * CRTBridge.productChar₂ η d
      = ∑ k : Fin p, (m (((η.1.val + k.val * p ^ (a - 1) : ℕ) :
          ZMod (p ^ a)), η.2) : ℂ)
        * CRTBridge.productChar₂ η d := by
    intro η
    rw [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun η _ => hterm η)]
  have hsum : (∑ η, ∑ k : Fin p,
        (m (((η.1.val + k.val * p ^ (a - 1) : ℕ) :
          ZMod (p ^ a)), η.2) : ℂ)
        * CRTBridge.productChar₂ η d)
      = ∑ x : G71 p q (a - 1) c × Fin p,
        (m (liftEquiv71 hp ha x) : ℂ)
          * CRTBridge.productChar₂ x.1 d := by
    rw [Fintype.sum_prod_type (fun x : G71 p q (a - 1) c × Fin p =>
        (m (liftEquiv71 hp ha x) : ℂ)
          * CRTBridge.productChar₂ x.1 d)]
    apply Finset.sum_congr rfl
    intro η _
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rw [hsum]
  have hquot : ∀ x : G71 p q (a - 1) c × Fin p,
      CRTBridge.productChar₂ x.1 d
        = CRTBridge.productChar₂
          (((((liftEquiv71 hp ha x).1.val % p ^ (a - 1) : ℕ) :
            ZMod (p ^ (a - 1))), (liftEquiv71 hp ha x).2)) d := by
    intro x
    have h := congrArg Prod.fst
      ((liftEquiv71 hp ha).left_inv x)
    exact congrArg (fun η' => CRTBridge.productChar₂ η' d) h.symm
  rw [Finset.sum_congr rfl (fun x _ => by rw [hquot x]),
    Equiv.sum_comp (liftEquiv71 hp ha)
    (fun ξ => (m ξ : ℂ) * CRTBridge.productChar₂
      ((((ξ.1.val % p ^ (a - 1) : ℕ)) : ZMod (p ^ (a - 1))), ξ.2) d)]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [productChar_quotient71 hp ha ξ d]

theorem mhat_push71 [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (ha : 1 ≤ a)
    (m : G71 p q a c → ℚ) (d : G71 p q (a - 1) c) :
    mhat71 (push71 m) d = mhat71 m (liftDiff71 d) / p := by
  haveI : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  have hdiv : mhat71 (push71 m) d
      = mhat71 (pushNoDiv71 m) d / p := by
    unfold mhat71 push71
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro η _
    push_cast
    ring
  rw [hdiv, mhat_pushNoDiv71 hp ha m d]


/-- 切片基数 = 该 low digit 类计数（slicePt 在类内单射）。 -/
theorem slice71_card [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (ha : 1 ≤ a)
    (Y : Finset (G71 p q a c)) (t : Fin p) :
    (slice71 Y t).card
      = (Y.filter (fun y => y.1.val % p = t.val)).card := by
  classical
  unfold slice71
  apply Finset.card_image_of_injOn
  intro y hy z hz heq
  obtain ⟨hyY, hy⟩ := Finset.mem_filter.mp hy
  obtain ⟨hzY, hz⟩ := Finset.mem_filter.mp hz
  have h2 : y.2 = z.2 := congrArg
    (fun η : G71 p q (a - 1) c => η.2) heq
  have hdivlt : ∀ w : G71 p q a c, w.1.val / p < p ^ (a - 1) := by
    intro w
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    calc w.1.val < p ^ a := ZMod.val_lt w.1
      _ = p ^ (a - 1) * p := by
          rw [← pow_succ]
          congr 1
          omega
  have h1div : y.1.val / p = z.1.val / p := by
    have hf := congrArg (fun η : G71 p q (a - 1) c => η.1.val) heq
    simp only [slicePt71, Prod.fst] at hf
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hdivlt y),
      Nat.mod_eq_of_lt (hdivlt z)] at hf
  have hval : ∀ w : G71 p q a c, w.1.val % p = t.val →
      w.1.val = t.val + p * (w.1.val / p) := by
    intro w hw
    have h := Nat.mod_add_div w.1.val p
    rw [hw] at h
    omega
  have h1 : y.1 = z.1 := by
    rw [← ZMod.natCast_zmod_val y.1,
      ← ZMod.natCast_zmod_val z.1,
      hval y hy, hval z hz, h1div]
  exact Prod.ext h1 h2

/-- 同 low digit 两点的切片差 lift 回原差。 -/
theorem liftDiff71_slicePt_sub [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (ha : 1 ≤ a) {t : Fin p}
    {y y' : G71 p q a c}
    (hy : y.1.val % p = t.val) (hy' : y'.1.val % p = t.val) :
    liftDiff71 (slicePt71 y - slicePt71 y') = y - y' := by
  have hval : ∀ w : G71 p q a c, w.1.val % p = t.val →
      w.1.val = t.val + p * (w.1.val / p) := by
    intro w hw
    have h := Nat.mod_add_div w.1.val p
    rw [hw] at h
    omega
  ext
  · show ((p * (slicePt71 y - slicePt71 y').1.val : ℕ) :
        ZMod (p ^ a)) = y.1 - y'.1
    have hsub : (slicePt71 y - slicePt71 y').1
        = ((((y.1.val / p : ℕ) : ℤ) - ((y'.1.val / p : ℕ) : ℤ) : ℤ) :
          ZMod (p ^ (a - 1))) := by
      show (((y.1.val / p : ℕ) : ZMod (p ^ (a - 1)))
          - ((y'.1.val / p : ℕ) : ZMod (p ^ (a - 1)))) = _
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have hmodeq : ((slicePt71 y - slicePt71 y').1.val : ℤ)
        ≡ ((y.1.val / p : ℕ) : ℤ) - ((y'.1.val / p : ℕ) : ℤ)
          [ZMOD ((p ^ (a - 1) : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      rw [hsub]
      simp
    have hmul := Int.ModEq.mul_left' (c := (p : ℤ)) hmodeq
    rw [show (p : ℤ) * (p ^ (a - 1) : ℕ)
        = ((p ^ a : ℕ) : ℤ) by
        push_cast
        rw [← pow_succ']
        congr 1
        omega] at hmul
    have hcast : ((p * (slicePt71 y - slicePt71 y').1.val : ℕ) :
          ZMod (p ^ a))
        = (((p : ℤ) * (((y.1.val / p : ℕ) : ℤ)
            - ((y'.1.val / p : ℕ) : ℤ)) : ℤ) : ZMod (p ^ a)) := by
      have hnat : ((p * (slicePt71 y - slicePt71 y').1.val : ℕ) :
            ZMod (p ^ a))
          = ((((p * (slicePt71 y - slicePt71 y').1.val : ℕ) : ℤ)) :
            ZMod (p ^ a)) := by
        push_cast
        ring
      rw [hnat, ZMod.intCast_eq_intCast_iff]
      push_cast
      exact hmul
    rw [hcast]
    have hy1 : y.1 = ((t.val + p * (y.1.val / p) : ℕ) :
        ZMod (p ^ a)) := by
      rw [← hval y hy, ZMod.natCast_zmod_val]
    have hy1' : y'.1 = ((t.val + p * (y'.1.val / p) : ℕ) :
        ZMod (p ^ a)) := by
      rw [← hval y' hy', ZMod.natCast_zmod_val]
    conv_rhs => rw [hy1, hy1']
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    ring
  · rfl

/-- 切片内不同点的 pushforward 差 Fourier 消失（径向权）。 -/
theorem slice71_mhat_zero [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a)
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam) (t : Fin p)
    {η η' : G71 p q (a - 1) c}
    (hη : η ∈ slice71 Y t) (hη' : η' ∈ slice71 Y t)
    (hne : η ≠ η') :
    mhat71 (radial71 m) (liftDiff71 (η - η')) = 0 := by
  classical
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hη
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hη'
  simp only [Finset.mem_filter] at hy hy'
  have hyne : y ≠ y' := fun he => hne (by rw [he])
  rw [liftDiff71_slicePt_sub hp ha hy.2 hy'.2]
  exact ((radial71_weightedFamily hcop h).2.2.2 Y hY).2
    y hy.1 y' hy'.1 hyne

/-- **unary 零-shell 类比（无除法）**：member 本身 unary
（low digit 恒为 t）且 `μ(1,0)=0` 时，无除法 pushforward
在切片上仍是 exact weighted family（原点 1、total n）。
注意：单 `μ(1,0)=0` 不推出 unary，comparison 论证仍缺。 -/
theorem unary_zero_shell71 [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a)
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam) (t : Fin p)
    (hunary : ∀ y ∈ Y, y.1.val % p = t.val)
    (hmu0 : mu71 (radial71 m) 1 0 = 0) :
    WeightedFamily71 (pushNoDiv71 (radial71 m)) n
      {slice71 Y t} := by
  classical
  refine ⟨fun η => pushNoDiv71_nonneg
      (radial71_nonneg h.1) η, ?_, ?_, ?_⟩
  · rw [pushNoDiv71_zero hp hq ha m h.2.1, hmu0, add_zero]
  · exact pushNoDiv71_total hp ha (radial71_total h.2.2.1)
  · intro Z hZ
    simp only [Set.mem_singleton_iff] at hZ
    subst hZ
    constructor
    · rw [slice71_card hp ha, Finset.filter_true_of_mem hunary]
      exact (h.2.2.2 Y hY).1
    · intro η hη η' hη' hne
      rw [mhat_pushNoDiv71 hp ha]
      exact slice71_mhat_zero hp hq ha hcop h hY t hη hη' hne

/-- **饱和切片定理**：`μ(1,0)=p−1` 时除以 p 的
pushforward 原点 1、total `n/p`，每张物理切片基数 `n/p`
且加权正交，即 exact weighted family。 -/
theorem saturated_slice71 [NeZero (p ^ (a - 1))]
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a)
    (hcop : Nat.Coprime (p ^ a) (q ^ c))
    {m : G71 p q a c → ℚ} {n : ℕ}
    {Fam : Set (Finset (G71 p q a c))}
    (h : WeightedFamily71 m n Fam)
    {Y : Finset (G71 p q a c)} (hY : Y ∈ Fam)
    (hsat : mu71 (radial71 m) 1 0 = ((p - 1 : ℕ) : ℚ))
    (t : Fin p) :
    WeightedFamily71 (push71 (radial71 m)) (n / p)
      {slice71 Y t} := by
  classical
  obtain ⟨hdvd, hunif⟩ :=
    low_digit_uniform71 hp hq ha hcop h hY hsat
  refine ⟨fun η => div_nonneg
      (pushNoDiv71_nonneg (radial71_nonneg h.1) η)
      (by positivity), ?_, ?_, ?_⟩
  · show pushNoDiv71 (radial71 m) 0 / p = 1
    rw [pushNoDiv71_zero hp hq ha m h.2.1, hsat]
    have hpq : ((p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast hp.pos.ne'
    field_simp
    rw [Nat.cast_sub hp.one_lt.le]
    push_cast
    ring
  · have hsum : (∑ η, push71 (radial71 m) η)
        = (∑ η, pushNoDiv71 (radial71 m) η) / p := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro η _
      rfl
    rw [hsum, pushNoDiv71_total hp ha
      (radial71_total h.2.2.1)]
    rw [Nat.cast_div hdvd (by exact_mod_cast hp.pos.ne')]
  · intro Z hZ
    simp only [Set.mem_singleton_iff] at hZ
    subst hZ
    constructor
    · rw [slice71_card hp ha]
      exact hunif t
    · intro η hη η' hη' hne
      rw [mhat_push71 hp ha,
        slice71_mhat_zero hp hq ha hcop h hY t hη hη' hne,
        zero_div]


/-! ## §5 G1–G9 优先有限核（comparator/palette/carry） -/

/-- **comparator 有限核**：等 contrast + 等行和 + 等列和
⇒ 两表全等。差表 additive（70A2）后行/列和迫势函数常值、
总和迫常值零。等 contrast 的 Fourier 来源仍是 G1 残余。 -/
theorem eq_of_equal_contrast_row_col71 {p q : ℕ}
    [Nonempty (Fin p)] [Nonempty (Fin q)]
    (A B : Fin p → Fin q → ℤ)
    (hcontrast : ∀ i i' j j',
      contrast70 A i i' j j' = contrast70 B i i' j j')
    (hrow : ∀ i, (∑ j, A i j) = ∑ j, B i j)
    (hcol : ∀ j, (∑ i, A i j) = ∑ i, B i j) :
    A = B := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty (Fin p)›
  obtain ⟨j0⟩ := ‹Nonempty (Fin q)›
  obtain ⟨row, col, hdiff⟩ :=
    additive_diff_of_equal_contrast70 A B hcontrast
  have hpq : (0 : ℤ) < p := by
    exact_mod_cast Fin.pos i0
  have hqq : (0 : ℤ) < q := by
    exact_mod_cast Fin.pos j0
  have hrow' : ∀ i, (q : ℤ) * row i + ∑ j, col j = 0 := by
    intro i
    have h := hrow i
    have hsum : (∑ j, (A i j - B i j)) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    rw [Finset.sum_congr rfl (fun j _ => hdiff i j),
      Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  have hcol' : ∀ j, (p : ℤ) * col j + ∑ i, row i = 0 := by
    intro j
    have h := hcol j
    have hsum : (∑ i, (A i j - B i j)) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    rw [Finset.sum_congr rfl (fun i _ => hdiff i j),
      Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      add_comm] at hsum
    exact hsum
  have hrow_const : ∀ i, row i = row i0 := by
    intro i
    have h1 := hrow' i
    have h2 := hrow' i0
    have : (q : ℤ) * row i = q * row i0 := by linarith
    exact mul_left_cancel₀ (ne_of_gt hqq) this
  have hcol_const : ∀ j, col j = col j0 := by
    intro j
    have h1 := hcol' j
    have h2 := hcol' j0
    have : (p : ℤ) * col j = p * col j0 := by linarith
    exact mul_left_cancel₀ (ne_of_gt hpq) this
  have htotal : (∑ i, ∑ j, (A i j - B i j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_sub_distrib, hrow i, sub_self]
  have hconst : ∀ i j, A i j - B i j = row i0 + col j0 := by
    intro i j
    rw [hdiff i j, hrow_const i, hcol_const j]
  rw [Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => hconst i j)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htotal
  have hinner : (∑ _j : Fin q, (row i0 + col j0))
      = (q : ℤ) * (row i0 + col j0) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hinner] at htotal
  have hc0 : row i0 + col j0 = 0 := by
    have hne : (p : ℤ) * q ≠ 0 :=
      mul_ne_zero (ne_of_gt hpq) (ne_of_gt hqq)
    have : (p : ℤ) * q * (row i0 + col j0) = 0 := by
      linarith [htotal]
    exact (mul_eq_zero.mp this).resolve_left hne
  funext i j
  have h := hconst i j
  rw [hc0] at h
  linarith

/-- **palette 全等**：每 r-tag palette 与固定 palette
等 contrast、等行/列和 ⇒ 所有 palette 两两全等
（202 palette 步有限核；r 指数一、p 水平 ≤2、a+b 范围
不变，Fourier 来源 G1 未证）。 -/
theorem palette_eq71 {p q r : ℕ}
    [Nonempty (Fin p)] [Nonempty (Fin q)]
    (pal : Fin r → Fin p → Fin q → ℤ)
    (P0 : Fin p → Fin q → ℤ)
    (hcontrast : ∀ t i i' j j',
      contrast70 (pal t) i i' j j' = contrast70 P0 i i' j j')
    (hrow : ∀ t i, (∑ j, pal t i j) = ∑ j, P0 i j)
    (hcol : ∀ t j, (∑ i, pal t i j) = ∑ i, P0 i j) :
    ∀ t t', pal t = pal t' := by
  intro t t'
  rw [eq_of_equal_contrast_row_col71 (pal t) P0
      (hcontrast t) (hrow t) (hcol t),
    eq_of_equal_contrast_row_col71 (pal t') P0
      (hcontrast t') (hrow t') (hcol t')]

/-- palette 全等 + membership 只依赖 palette 值
⇒ 整 r 周期且 `r∣card`（70A2 消费）。membership 依赖
关系的来源不在本核内。 -/
theorem fullRPeriod_of_palette71 {p q r : ℕ}
    [Nonempty (Fin p)] [Nonempty (Fin q)]
    {H : Type*} [DecidableEq H] [Fintype H]
    (pal : Fin r → Fin p → Fin q → ℤ)
    (P0 : Fin p → Fin q → ℤ)
    (hcontrast : ∀ t i i' j j',
      contrast70 (pal t) i i' j j' = contrast70 P0 i i' j j')
    (hrow : ∀ t i, (∑ j, pal t i j) = ∑ j, P0 i j)
    (hcol : ∀ t j, (∑ i, pal t i j) = ∑ i, P0 i j)
    (Y : Finset (Fin r × H)) (t0 : Fin r)
    (hmem : ∀ t t' h, pal t = pal t' →
      ((t, h) ∈ Y ↔ (t', h) ∈ Y)) :
    IsFullRPeriod70 Y ∧ r ∣ Y.card := by
  have hpal := palette_eq71 pal P0 hcontrast hrow hcol
  have hper : IsFullRPeriod70 Y := fun t t' h =>
    hmem t t' h (hpal t t')
  exact ⟨hper, r_dvd_card_of_fullRPeriod70 Y hper t0⟩

/-- **平移 Fourier 公式**（207 §C all-variant carry 的
真平移形）：平移 member 的 Fourier 和 = 相位 × 原和，
特别零点保持。207 carry Fourier lift 本体仍 G4 残余。 -/
theorem fourier71_image_add (Y : Finset (G71 p q a c))
    (cc ξ : G71 p q a c) :
    fourier71 (Y.image (· + cc)) ξ
      = CRTBridge.productChar₂ cc ξ * fourier71 Y ξ := by
  classical
  unfold fourier71
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [productChar71_add_left]
    ring
  · intro y _ z _ heq
    exact add_right_cancel heq

theorem fourier71_image_add_eq_zero (Y : Finset (G71 p q a c))
    (cc ξ : G71 p q a c) (h : fourier71 Y ξ = 0) :
    fourier71 (Y.image (· + cc)) ξ = 0 := by
    rw [fourier71_image_add, h, mul_zero]

/-- all-variant 消费：一切平移变体共享同一 Fourier 零点。 -/
theorem all_variant_fourier_zero71 {S : Type*}
    (Y : Finset (G71 p q a c)) (cc : S → G71 p q a c)
    (ξ : G71 p q a c) (h : fourier71 Y ξ = 0) :
    ∀ s, fourier71 (Y.image (· + cc s)) ξ = 0 :=
  fun s => fourier71_image_add_eq_zero Y (cc s) ξ h

/-! ## 回归例（真调用主定理） -/

example : kernel71 2 1 1 = -1 ∧ kernel71 3 0 2 = 1
    ∧ kernel71 3 2 2 = -1 / 2 ∧ kernel71 3 3 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [kernel71]

example (A : Fin 2 → Fin 3 → ℤ) : A = A :=
  eq_of_equal_contrast_row_col71 A A
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

example : ∃! d : ℕ, d < 2 ∧ ∃ c : ℕ, c ≤ 1
    ∧ 1 + d = 0 + 2 * c ∧ (c = 1 ↔ 0 < 1) :=
  carry_digit70 2 1 0 (by norm_num) (by norm_num)
    (by norm_num)

example (Y : Finset (G71 2 3 2 2)) (c ξ : G71 2 3 2 2)
    (h : fourier71 Y ξ = 0) :
    fourier71 (Y.image (· + c)) ξ = 0 :=
  fourier71_image_add_eq_zero Y c ξ h

/-! ## 残余登记（未证，不打包 supply）

* note041 §1 signed refinement 本体（q 分支无负 stopping、
  zero propagation、balanced child）未证。
* note042 active-word independence / hidden witness /
  cost-minimal common radial weight 未证。
* note043 common signature forcing 未证。
* note045 opposite-path crossing / raw saturation 与完整
  h45 family 定理未证；本文件只到 radialization + shell
  simultaneous/cube + saturated/unary 切片 exact weighted
  family 一步。`h45` 不得由 ordinary CM、odd total 或命名
  supply 推出。
* interior unary exact weighted deletion（note-035 缺失）：
  缺的是内层轴删除的精确加权运算——需要形如
  `m'(η) = Σ_{k} α_k · m(lift_k η)`（系数 α 由 035 的
  signed shell 方程决定）使 `m̂'(d') = m̂(lift d')` 且
  原点/total 保持；朴素删正 shell（α 全 1 或全 0）一般
  破坏原点 `1+μ(1,0)` 与正交性。本文件只证 pLOW 两端
  （饱和除 p、unary 零 shell 无除法），内层待 035 方程。
* 单 `μ(1,0)=0` 不推出 member unary：缺 comparison/
  path 论证（041/045 路径对齐的一部分）。
* cube 边界 `d_p=a` 或 `d_q=c` 未延拓（内点版已证）。
* G1：等 contrast / palette moments 的 Fourier 来源未证。
* G2：fibre 上界与 saturated-fibre 识别的 trie/Fourier
  来源未证。G3：two-prime base / Song–Wang / CM mixed-zero
  cover / r-spectator 整性未证。
* G4/G8：207 carry Fourier lift 与 168 reciprocal deletion
  Fourier lift/orthogonality 未证（本文件只有平移零保持
  与有限 comparator/palette 核）。G5/G6/G7/G9 残余同
  batch70A2，未在本批关闭。
-/

#print axioms fourier71_eq_zero_of_atom
#print axioms atom_le_one71
#print axioms radial71_weightedFamily
#print axioms shell_sum71
#print axioms simultaneous71
#print axioms F71_eq_zero_of_diff
#print axioms cube71
#print axioms saturated_atom71
#print axioms low_digit_uniform71
#print axioms pushNoDiv71_zero
#print axioms mhat_pushNoDiv71
#print axioms unary_zero_shell71
#print axioms saturated_slice71
#print axioms eq_of_equal_contrast_row_col71
#print axioms palette_eq71
#print axioms fullRPeriod_of_palette71
#print axioms fourier71_image_add
#print axioms all_variant_fourier_zero71

end PaqBRC.SquareBatch71A2
