module

public import PaqBRC.SquareBatch69A1

@[expose] public section

/-!
# 三平方 batch70 项 B1：mate 侧 OR / common complement 连接

派单 batch70 A1/B1 节（B1 线，与 A1 并行、硬核不重叠：
A1 owns two-primary no-both 本体，本线 owns mate 侧
OR/common complement 连接）。原稿：
`coordination/papers/two-primary-CM-no-both-unmarked.md`
§6（fixed CM source、一切 genuine spectrum 同一 reflected
complement）、note-045（two-primary rational saturated
family theorem）、note-139/207/213（common slab / weighted
push / confinement，本线只用其 exact weighted 形，见下）。

## 本文件真证

* §1 **note045 exact weighted input 形式化**（square
  `H = C_{q²}×C_{r²}`）：`WeightedFamily45 m n Fam`
  —— `m : H → ℚ` 非负、`m 0 = 1`（unit origin）、
  total `∑ m = n`、每 member `Y ∈ Fam` 基数 `n` 且
  `m̂` 在 `Y` 的一切非零差上为零（`m̂(d) = Σ_ξ m(ξ)
  χ(ξ·d)`，`χ = productChar₂`）。这是 note045 原稿
  输入的逐字形式化，不是 generic ordinary spectral
  assumption。真证：weight 平移不变性（unit atom 移到
  origin，note207 §D 的 translate 步）、Bessel atom
  引理（note045 首步：`m(ξ) > 0, ξ ≠ 0 ⇒ Ŷ(ξ) = 0`
  对一切 member）。
* §2 **actual Red even 连接**（note207 §D weighted
  push 的 binary 形）：`S Y ⊆ Red q r 2` 真谱对、
  `|S| = 2qr`、`hquota` 的 mate 岸片界（显式假设，
  原签名保留）、`S` 有一条 full binary fibre
  （unit atom 来源）⇒ mate 的两片 `sliceH Y j` 构成
  exact weighted family，weight 为 `S` 的 binary lift
  计数 `/2` 平移到 unit origin。**不**凭奇基数删 2：
  odd 形在 §3 单独精确登记其 switch-pair 障碍方程。
* §3 **odd switch-pair 精确障碍**：`|S| = qr` 时 lift
  weight 的 `m̂(d) ∝ Ŝ(d,0)`；mate 差 `d` 的真谱方程
  只给 `Ŝ(d, δ) = 0`（`δ` = binary 差）。同 binary
  时 `m̂(d) = 0` 真证；switch（`δ = 1`）时
  `m̂(d) = 0 ⇔ Ŝ(d,0) = 0 ⇔` 两片 Fourier
  `A(d) = B(d) = 0`，这是奇基数本身不供给的额外
  方程（`A - B = 0` 不蕴含 `A + B = 0`，线性代数
  pinpoint 真证）。故 odd weighted family 不是
  automatic binary delete。
* §4 **two-primary mate common complement**（原稿
  §6）：固定 square two-primary CM source
  `A ⊆ H`（经 `Crt q r 2 2 2 0` 嵌入的 `CM65`，
  `|A| = qr`），A1 的 no-both 本体以**显式精确假设**
  `hNoBoth` 引用（mate 差至少一轴 marked order，
  `MateCover65` 原形，待 A1 供给、集成时核对；
  不新造 supply Prop）。真证：`sel` 每轴恰一 mark
  （T1 + 互素计数）、`dBox65` 投影 `= compD68 εq εr`
  （`ε` 由 actual selected list 决定）、一切 genuine
  spectrum `B`（两轴谱对）共用同一 `D = compD68 εq εr`：
  `OR68 B D ∧ TilesWith B ↑D`，无 aligned charts。
  纯单轴差 marked 无条件（`mateCover65_pure` 消费）。
* §5 **接入 69 consumer**：note045 family theorem
  以显式精确假设 `h45` 引用（weighted family ⇒
  common `compD68 ε` 对一切 member OR；本体是
  note045 的归纳，未证，登记文末）⇒ even 形
  `horEven` 在「full binary fibre」子类真证；
  `note222_forward70` 逐字保留 `h23/h32/hquota`
  与未证的 `horOdd`、一般 `horEven` 残余，只把
  B1 真证部分（§4 common-D、§2/§5 even 子类）
  接入。旧 `hsel/htrans` foils 原样保留（import
  69A1/68B1，不改）。不宣称 universal OR 已证。

## 定义对照

`Red/projH/sliceH/compD68/chart68/aligned68` 沿
64B1/68B1 原义；`OR68/TilesWith` 沿 68A1/
SquareMissing；`CM65/sel65/dBox65/MateCover65/
axisBox65` 沿 65A1；`IsSpectralPair₂₂` 沿
SquareBatch4D（`productChar₂` 核）。本文件新定义
仅 `fourierH70/WeightedFamily45/liftWeight70`
（note045 输入与 actual lift weight 的显式定义，
非 supply 打包：§1 证 Bessel、§2 证 actual Red
数据满足之）。`hNoBoth/h45` 为定理签名中的显式
假设、非新 Prop 定义。

## 残余（文末详列）

A1 no-both 本体、note045 family theorem 本体、
无 full binary fibre 的 even `S`、odd switch-pair
方程、`h23/h32/hquota/horOdd` 本体均未证。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch70B1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch65B1
open PaqBRC.SquareBatch67B1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch69A1

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §1 note045 exact weighted input（square H） -/

/-- 两轴 Fourier 和（`productChar₂` 核，未归一化）。 -/
noncomputable def fourierH70
    (Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) : ℂ :=
  ∑ y ∈ Y, CRTBridge.productChar₂ y ξ

/-- **note045 exact weighted family 输入**（square
特化）：`m` 非负有理、unit origin `m 0 = 1`、total
`n`；每 member 基数 `n` 且 `m̂` 在其一切非零差上
消失。`m` 在 dual 上（`H` 自对偶识别）。 -/
def WeightedFamily45 (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
    (n : ℕ)
    (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    Prop :=
  (∀ ξ, 0 ≤ m ξ) ∧ m 0 = 1 ∧ (∑ ξ, m ξ) = n ∧
    ∀ Y ∈ Fam, Y.card = n ∧
      ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
        ∑ ξ, (m ξ : ℂ) *
          CRTBridge.productChar₂ ξ (y - y') = 0

/-- `productChar₂` 对第二变元的加法性与共轭。 -/
theorem productChar₂_add_right70
    (x y z : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    CRTBridge.productChar₂ x (y + z) =
      CRTBridge.productChar₂ x y *
        CRTBridge.productChar₂ x z := by
  unfold CRTBridge.productChar₂
  simp only [Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

theorem productChar₂_sub_right70
    (x y z : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    CRTBridge.productChar₂ x (y - z) =
      CRTBridge.productChar₂ x y *
        star (CRTBridge.productChar₂ x z) := by
  have h : CRTBridge.productChar₂ x (y - z) *
      CRTBridge.productChar₂ x z =
      CRTBridge.productChar₂ x y := by
    rw [← productChar₂_add_right70, sub_add_cancel]
  have hnorm : star (CRTBridge.productChar₂ x z) *
      CRTBridge.productChar₂ x z = 1 := by
    apply star_mul_self_of_norm_one
    unfold CRTBridge.productChar₂
    rw [norm_mul]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  calc CRTBridge.productChar₂ x (y - z)
      = CRTBridge.productChar₂ x (y - z) *
          (star (CRTBridge.productChar₂ x z) *
            CRTBridge.productChar₂ x z) := by
        rw [hnorm, mul_one]
    _ = CRTBridge.productChar₂ x y *
          star (CRTBridge.productChar₂ x z) := by
        rw [← h]; ring

/-- **weight 平移不变性**：unit atom 在 `h₀` 时平移
weight 使 atom 到 origin，`m̂` 只多单位模相位，
weighted family 输入保持（note207 §D translate 步）。 -/
theorem weightedFamily45_translate70
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} {n : ℕ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h₀ : ZMod (q ^ 2) × ZMod (r ^ 2))
    (hm0 : m h₀ = 1)
    (h : (∀ ξ, 0 ≤ m ξ) ∧ (∑ ξ, m ξ) = n ∧
      ∀ Y ∈ Fam, Y.card = n ∧
        ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
          ∑ ξ, (m ξ : ℂ) *
            CRTBridge.productChar₂ ξ (y - y') = 0) :
    WeightedFamily45 (fun ξ => m (ξ + h₀)) n Fam := by
  obtain ⟨hnn, htot, hmem⟩ := h
  refine ⟨fun ξ => hnn _, ?_, ?_, fun Y hY => ?_⟩
  · simpa using hm0
  · rw [← htot]
    exact Equiv.sum_comp (Equiv.addRight h₀) m
  · obtain ⟨hcard, hvan⟩ := hmem Y hY
    refine ⟨hcard, fun y hy y' hy' hne => ?_⟩
    have hreindex :
        ∑ ξ, ((m (ξ + h₀) : ℚ) : ℂ) *
            CRTBridge.productChar₂ ξ (y - y') =
          star (CRTBridge.productChar₂ h₀ (y - y')) *
            ∑ η, (m η : ℂ) *
              CRTBridge.productChar₂ η (y - y') := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addRight h₀)
        (fun η => star (CRTBridge.productChar₂ h₀ (y - y')) *
          ((m η : ℂ) *
            CRTBridge.productChar₂ η (y - y')))]
      apply Finset.sum_congr rfl
      intro ξ _
      simp only [Equiv.coe_addRight]
      have hχ : CRTBridge.productChar₂ (ξ + h₀) (y - y') =
          CRTBridge.productChar₂ ξ (y - y') *
            CRTBridge.productChar₂ h₀ (y - y') := by
        unfold CRTBridge.productChar₂
        simp only [Prod.fst_add, Prod.snd_add, add_mul,
          AddChar.map_add_eq_mul]
        ring
      rw [hχ]
      have hnorm :
          star (CRTBridge.productChar₂ h₀ (y - y')) *
            CRTBridge.productChar₂ h₀ (y - y') = 1 := by
        apply star_mul_self_of_norm_one
        unfold CRTBridge.productChar₂
        rw [norm_mul]
        simp [ZMod.stdAddChar_apply, Circle.norm_coe]
      have hterm : star (CRTBridge.productChar₂ h₀ (y - y')) *
            ((m (ξ + h₀) : ℂ) *
              (CRTBridge.productChar₂ ξ (y - y') *
                CRTBridge.productChar₂ h₀ (y - y'))) =
          ((m (ξ + h₀) : ℚ) : ℂ) *
            CRTBridge.productChar₂ ξ (y - y') := by
        have hrw : star (CRTBridge.productChar₂ h₀ (y - y')) *
              ((m (ξ + h₀) : ℂ) *
                (CRTBridge.productChar₂ ξ (y - y') *
                  CRTBridge.productChar₂ h₀ (y - y'))) =
            (((m (ξ + h₀) : ℚ) : ℂ) *
              CRTBridge.productChar₂ ξ (y - y')) *
              (star (CRTBridge.productChar₂ h₀ (y - y')) *
                CRTBridge.productChar₂ h₀ (y - y')) := by ring
        rw [hrw, hnorm, mul_one]
      exact hterm.symm
    rw [hreindex, hvan y hy y' hy' hne, mul_zero]

/-- `productChar₂` 对称且在 `0` 处为 `1`。 -/
theorem productChar₂_symm70
    (x y : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    CRTBridge.productChar₂ x y =
      CRTBridge.productChar₂ y x := by
  unfold CRTBridge.productChar₂
  rw [mul_comm x.1 y.1, mul_comm x.2 y.2]

theorem productChar₂_zero_right70
    (x : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    CRTBridge.productChar₂ x 0 = 1 := by
  simp [CRTBridge.productChar₂]

/-- **Bessel atom 引理**（note045 首步真证）：
weighted family 的正 atom `ξ ≠ 0` 是每 member 的
Fourier 零点。能量 `Σ_η m(η)|Ŷ(η)|² = n²`，
`η = 0` 项已占满，故其余项为零。 -/
theorem fourierH70_eq_zero_of_atom70
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} {n : ℕ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m n Fam)
    {Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hY : Y ∈ Fam)
    {ξ : ZMod (q ^ 2) × ZMod (r ^ 2)} (hξ : ξ ≠ 0)
    (hmξ : 0 < m ξ) :
    fourierH70 Y ξ = 0 := by
  classical
  obtain ⟨hnn, hm0, htot, hmem⟩ := h
  obtain ⟨hcard, hvan⟩ := hmem Y hY
  set f : ZMod (q ^ 2) × ZMod (r ^ 2) → ℝ :=
    fun η => (m η : ℝ) * Complex.normSq (fourierH70 Y η)
    with hf
  have hf_nonneg : ∀ η, 0 ≤ f η := fun η =>
    mul_nonneg (by exact_mod_cast hnn η)
      (Complex.normSq_nonneg _)
  have henergy : ∑ η, (f η : ℂ) = (n : ℂ) ^ 2 := by
    have hterm : ∀ η : ZMod (q ^ 2) × ZMod (r ^ 2),
        (f η : ℂ) = ∑ y ∈ Y, ∑ y' ∈ Y, (m η : ℂ) *
          CRTBridge.productChar₂ η (y - y') := by
      intro η
      have hnorm : (Complex.normSq (fourierH70 Y η) : ℂ) =
          fourierH70 Y η * star (fourierH70 Y η) := by
        rw [Complex.star_def,
          Complex.normSq_eq_conj_mul_self]
        ring
      have hexpand : fourierH70 Y η *
            star (fourierH70 Y η) =
          ∑ y ∈ Y, ∑ y' ∈ Y,
            CRTBridge.productChar₂ η (y - y') := by
        unfold fourierH70
        rw [star_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro y' _
        rw [productChar₂_symm70 y η,
          productChar₂_symm70 y' η,
          productChar₂_sub_right70]
      show (((m η : ℝ) *
          Complex.normSq (fourierH70 Y η) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, hnorm, hexpand,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y' _
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun η _ => hterm η),
      Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => (n : ℂ))
      (fun y hy => ?_)]
    · rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    · rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl
        (g := fun y' => if y' = y then (n : ℂ) else 0)
        (fun y' hy' => ?_)]
      · simp [hy]
      · by_cases hyy : y' = y
        · subst hyy
          rw [if_pos rfl]
          simp only [sub_self, productChar₂_zero_right70,
            mul_one]
          have hsum_m : ∑ η, (m η : ℂ) = (n : ℂ) := by
            rw [← Rat.cast_sum, htot]
            norm_cast
          exact hsum_m
        · rw [if_neg hyy]
          exact hvan y hy y' hy' (Ne.symm hyy)
  have hsum_real : ∑ η, f η = (n : ℝ) ^ 2 := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    exact henergy
  have hf0 : f 0 = (n : ℝ) ^ 2 := by
    have hfourier0 : fourierH70 Y 0 = (n : ℂ) := by
      unfold fourierH70
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun y _ => productChar₂_zero_right70 y),
        Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
    show (m 0 : ℝ) * Complex.normSq (fourierH70 Y 0) = _
    rw [hm0, hfourier0]
    simp [Complex.normSq_apply, pow_two]
  have hle : f ξ ≤ ∑ η ∈ Finset.univ.erase 0, f η :=
    Finset.single_le_sum (fun η _ => hf_nonneg η)
      (Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ ξ⟩)
  have hsplit : f 0 + ∑ η ∈ Finset.univ.erase 0, f η =
      ∑ η, f η :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)
  have hfξ : f ξ = 0 := by
    have hle0 : f ξ ≤ 0 := by linarith
    exact le_antisymm hle0 (hf_nonneg ξ)
  have hnorm0 : Complex.normSq (fourierH70 Y ξ) = 0 := by
    have h : (m ξ : ℝ) * Complex.normSq (fourierH70 Y ξ) =
        0 := hfξ
    rcases mul_eq_zero.mp h with hm | hn
    · exfalso
      have : (m ξ : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt hmξ
      exact this hm
    · exact hn
  exact Complex.normSq_eq_zero.mp hnorm0

/-! ## §2 actual Red lift weight 与 even weighted family -/

/-- actual lift weight：`S` 在 `ξ` 上的 binary lift
计数 `/2`（note207 §D counting lifts / p，`p = 2`）。 -/
noncomputable def liftWeight70 (S : Finset (Red q r 2))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) : ℚ :=
  ((S.filter (fun s => (s.1, s.2.1) = ξ)).card : ℚ) / 2

theorem liftWeight70_nonneg (S : Finset (Red q r 2))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    0 ≤ liftWeight70 S ξ := by
  unfold liftWeight70
  positivity

/-- lift weight total = `|S|/2`（纤维计数）。 -/
theorem sum_liftWeight70 (S : Finset (Red q r 2)) :
    ∑ ξ, liftWeight70 S ξ = (S.card : ℚ) / 2 := by
  classical
  unfold liftWeight70
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  exact (Finset.card_eq_sum_card_fiberwise
    (s := S) (t := Finset.univ)
    (f := fun s => (s.1, s.2.1))
    (fun s _ => Finset.mem_univ _)).symm

/-- full binary fibre ⇒ unit atom（note207 §D 的
unit atom 来源，不是奇基数自动供给）。 -/
theorem liftWeight70_eq_one_of_full_fibre70
    {S : Finset (Red q r 2)}
    {h₀ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (h0 : (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S)
    (h1 : (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) :
    liftWeight70 S h₀ = 1 := by
  classical
  have hfilter : S.filter (fun s => (s.1, s.2.1) = h₀) =
      {(h₀.1, h₀.2, (0 : ZMod 2)),
        (h₀.1, h₀.2, (1 : ZMod 2))} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hsS, hsH⟩
      have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
      have hs1 : s.1 = h₀.1 := congrArg Prod.fst hsH
      have hs2 : s.2.1 = h₀.2 := congrArg Prod.snd hsH
      rcases hcases s.2.2 with h2 | h2
      · left
        exact Prod.ext hs1 (Prod.ext hs2 h2)
      · right
        exact Prod.ext hs1 (Prod.ext hs2 h2)
    · rintro (rfl | rfl)
      · exact ⟨h0, rfl⟩
      · exact ⟨h1, rfl⟩
  unfold liftWeight70
  rw [hfilter]
  have hne : (h₀.1, h₀.2, (0 : ZMod 2)) ≠
      (h₀.1, h₀.2, (1 : ZMod 2)) := by
    intro h
    have := congrArg (fun s : Red q r 2 => s.2.2) h
    simp at this
  rw [Finset.card_insert_of_notMem (by simp [hne]),
    Finset.card_singleton]
  norm_num

/-- lift weight 的 `m̂` = 两片横向 Gram 和的一半
（65B1 `Hgram` actual Fourier 层）。 -/
theorem mhat_liftWeight70 (S : Finset (Red q r 2))
    (y z : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    ∑ ξ, (liftWeight70 S ξ : ℂ) *
        CRTBridge.productChar₂ ξ (z - y) =
      (1 / 2 : ℂ) *
        (Hgram (sliceH S 0) y z +
          Hgram (sliceH S 1) y z) := by
  classical
  have hstep1 :
      ∑ ξ, (liftWeight70 S ξ : ℂ) *
          CRTBridge.productChar₂ ξ (z - y) =
        (1 / 2 : ℂ) * ∑ s ∈ S,
          CRTBridge.productChar₂ (s.1, s.2.1) (z - y) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := S) (t := Finset.univ)
      (g := fun s => (s.1, s.2.1))
      (fun s _ => Finset.mem_univ _)
      (f := fun s => (1 / 2 : ℂ) *
        CRTBridge.productChar₂ (s.1, s.2.1) (z - y))]
    apply Finset.sum_congr rfl
    intro ξ _
    have hconst :
        ∑ s ∈ S.filter (fun s => (s.1, s.2.1) = ξ),
            (1 / 2 : ℂ) *
              CRTBridge.productChar₂ (s.1, s.2.1) (z - y) =
          ((S.filter (fun s => (s.1, s.2.1) = ξ)).card : ℂ) *
            ((1 / 2 : ℂ) *
              CRTBridge.productChar₂ ξ (z - y)) := by
      rw [Finset.sum_congr rfl (g := fun _ =>
        (1 / 2 : ℂ) * CRTBridge.productChar₂ ξ (z - y))
        (fun s hs => by
          have hsH : (s.1, s.2.1) = ξ :=
            (Finset.mem_filter.mp hs).2
          rw [hsH]), Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    unfold liftWeight70
    push_cast
    ring
  rw [hstep1]
  congr 1
  have hsplit :
      ∑ s ∈ S, CRTBridge.productChar₂ (s.1, s.2.1) (z - y) =
        ∑ l : ZMod 2, ∑ s ∈ S.filter (fun s => s.2.2 = l),
          CRTBridge.productChar₂ (s.1, s.2.1) (z - y) :=
    (Finset.sum_fiberwise_of_maps_to
      (s := S) (t := Finset.univ) (g := fun s => s.2.2)
      (fun s _ => Finset.mem_univ _)
      (fun s => CRTBridge.productChar₂ (s.1, s.2.1)
        (z - y))).symm
  rw [hsplit, sum_zmod_two65]
  congr 1 <;>
    · rw [Hgram_sliceH]
      apply Finset.sum_congr rfl
      intro s _
      rw [productChar₂_sub_right70]
      ring

/-- **even weighted family core**：`S` 有 full binary
fibre 时，一切 mate 的一切片（基数 `qr` 者）构成
exact weighted family，weight 只依赖 `S`。同 tag
消失由 65B1 `binary_same_tag65` 真证消费。 -/
theorem weightedFamily45_slices70
    {S : Finset (Red q r 2)} (hScard : S.card = 2 * q * r)
    {h₀ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (h0 : (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S)
    (h1 : (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S)
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : ∀ Z ∈ Fam, ∃ Y : Finset (Red q r 2),
      IsSpectralPair S Y ∧ ∃ j : ZMod 2,
        Z = sliceH Y j ∧ (sliceH Y j).card = q * r) :
    WeightedFamily45 (fun ξ => liftWeight70 S (ξ + h₀))
      (q * r) Fam := by
  apply weightedFamily45_translate70 h₀
    (liftWeight70_eq_one_of_full_fibre70 h0 h1)
  refine ⟨fun ξ => liftWeight70_nonneg S ξ, ?_,
    fun Z hZ => ?_⟩
  · rw [sum_liftWeight70, hScard]
    push_cast
    ring
  · obtain ⟨Y, hsY, j, rfl, hcard⟩ := hFam Z hZ
    refine ⟨hcard, fun y hy y' hy' hne => ?_⟩
    -- lifts 同 tag
    obtain ⟨yt, hytY, hytj, hytH⟩ : ∃ yt ∈ Y, yt.2.2 = j ∧
        (yt.1, yt.2.1) = y := by
      have := hy
      unfold sliceH at this
      obtain ⟨yt, hyt, hH⟩ := Finset.mem_image.mp this
      obtain ⟨hytY, hytj⟩ := Finset.mem_filter.mp hyt
      exact ⟨yt, hytY, hytj, hH⟩
    obtain ⟨yt', hyt'Y, hyt'j, hyt'H⟩ : ∃ yt' ∈ Y, yt'.2.2 = j ∧
        (yt'.1, yt'.2.1) = y' := by
      have := hy'
      unfold sliceH at this
      obtain ⟨yt', hyt', hH⟩ := Finset.mem_image.mp this
      obtain ⟨hyt'Y, hyt'j⟩ := Finset.mem_filter.mp hyt'
      exact ⟨yt', hyt'Y, hyt'j, hH⟩
    have hne' : yt ≠ yt' := fun h => hne (by
      rw [← hytH, ← hyt'H, h])
    have hgram := binary_same_tag65 hsY hyt'Y hytY
      (Ne.symm hne') (by rw [hytj, hyt'j])
    rw [hyt'H, hytH] at hgram
    have hmhat := mhat_liftWeight70 S y' y
    rw [hgram] at hmhat
    -- m̂(y-y') 与 m̂(z-y) 形式对齐：z:=y, y:=y'
    simpa using hmhat

/-- **even all-mates weighted family**（`hquota`
mate 岸界显式保留）：family = 一切 mate 的两片，
weight 只依赖 `S`，故 note045 的 common list 对
一切 mate 同时成立（§5 消费）。 -/
theorem weightedFamily45_all_slices70
    {S : Finset (Red q r 2)} (hScard : S.card = 2 * q * r)
    {h₀ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (h0 : (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S)
    (h1 : (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S)
    (hquotaS : ∀ Y : Finset (Red q r 2),
      IsSpectralPair S Y → ∀ j : ZMod 2,
        (sliceH Y j).card ≤ q * r) :
    WeightedFamily45 (fun ξ => liftWeight70 S (ξ + h₀))
      (q * r)
      {Z | ∃ Y : Finset (Red q r 2), IsSpectralPair S Y ∧
        ∃ j : ZMod 2, Z = sliceH Y j} := by
  apply weightedFamily45_slices70 hScard h0 h1
  rintro Z ⟨Y, hsY, j, rfl⟩
  exact ⟨Y, hsY, j, rfl,
    slice_card_eq_qr_of_quotaY67 hsY hScard
      (hquotaS Y hsY) j⟩

/-! ## §3 odd switch-pair 精确障碍（不自动删 2） -/

/-- **odd 同 tag 消失**：mate 两点同 binary tag 时
lift weight 的 `m̂` 在其横向差上为零（65B1 同 tag
Gram 和）。 -/
theorem mhat_liftWeight70_same_tag70
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    {y z : Red q r 2} (hy : y ∈ Y) (hz : z ∈ Y)
    (hne : y ≠ z) (htag : z.2.2 = y.2.2) :
    ∑ ξ, (liftWeight70 S ξ : ℂ) *
        CRTBridge.productChar₂ ξ
          ((z.1, z.2.1) - (y.1, y.2.1)) = 0 := by
  rw [mhat_liftWeight70, binary_same_tag65 hs hy hz hne htag,
    mul_zero]

/-- **odd switch-pair 障碍方程**：mate 两点 binary
tag 不同时，lift weight 的 `m̂` 消失 **iff** 两片
横向 Gram 各自为零。真谱只给两片 Gram 相等
（65B1 `binary_cross_tag65`），奇基数不供给这个
额外方程——这正是不能凭 `|S| = qr` 奇自动删 2
的精确位置。 -/
theorem mhat_liftWeight70_cross_tag70
    {S Y : Finset (Red q r 2)} (hs : IsSpectralPair S Y)
    {y z : Red q r 2} (hy : y ∈ Y) (hz : z ∈ Y)
    (hne : y ≠ z) (htag : z.2.2 ≠ y.2.2) :
    (∑ ξ, (liftWeight70 S ξ : ℂ) *
        CRTBridge.productChar₂ ξ
          ((z.1, z.2.1) - (y.1, y.2.1)) = 0) ↔
      Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1) = 0 ∧
        Hgram (sliceH S 1) (y.1, y.2.1) (z.1, z.2.1) = 0 := by
  have heq := binary_cross_tag65 hs hy hz hne htag
  rw [mhat_liftWeight70]
  constructor
  · intro h
    have hsum : Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1) +
        Hgram (sliceH S 1) (y.1, y.2.1) (z.1, z.2.1) = 0 := by
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    constructor
    · linear_combination hsum / 2 + heq / 2
    · linear_combination hsum / 2 - heq / 2
  · rintro ⟨h0, h1⟩
    rw [h0, h1, add_zero, mul_zero]

/-- 线性代数 pinpoint：`A - B = 0`（switch 真谱方程）
不蕴含 `A + B = 0`（weighted 消失方程）。 -/
theorem sub_eq_zero_not_imp_add_eq_zero70 :
    ∃ A B : ℂ, A - B = 0 ∧ A + B ≠ 0 :=
  ⟨1, 1, by norm_num, by norm_num⟩

/-! ## §4 two-primary mate common complement（原稿 §6） -/

/-- `H` 嵌入三轴 `Crt q r 2 2 2 0`（第三轴指数 0，
即 two-primary 本体）。 -/
def embedH70 (x : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    CRTBox.Crt q r 2 2 2 0 :=
  (x.1, x.2, 0)

theorem embedH70_injective : Function.Injective
    (embedH70 (q := q) (r := r)) := by
  intro x y h
  have h1 : x.1 = y.1 := congrArg (fun z : CRTBox.Crt q r 2 2 2 0 => z.1) h
  have h2 : x.2 = y.2 := congrArg (fun z => z.2.1) h
  exact Prod.ext h1 h2

/-- 两轴谱对 = 嵌入三轴谱对（第三坐标平凡）。 -/
theorem spectralPair_embed70
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    IsSpectralPair (A.image embedH70) (B.image embedH70) ↔
      SquareBatch4D.IsSpectralPair₂₂ A B := by
  classical
  have hχ : ∀ a b : ZMod (q ^ 2) × ZMod (r ^ 2),
      productChar (embedH70 a) (embedH70 b) =
        CRTBridge.productChar₂ a b := by
    intro a b
    simp [embedH70, productChar, CRTBridge.productChar₂]
  have hgram : ∀ (X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
      (u v : ZMod (q ^ 2) × ZMod (r ^ 2)),
      Selector.gram productChar (X.image embedH70)
          (embedH70 u) (embedH70 v) =
        Selector.gram CRTBridge.productChar₂ X u v := by
    intro X u v
    unfold Selector.gram
    rw [Finset.sum_image
      (fun a _ b _ h => embedH70_injective h)]
    apply Finset.sum_congr rfl
    intro a _
    rw [hχ, hχ]
  constructor
  · intro hs
    refine ⟨?_, fun u hu v hv huv => ?_⟩
    · have h := hs.card_eq
      rwa [Finset.card_image_of_injective _ embedH70_injective,
        Finset.card_image_of_injective _ embedH70_injective]
        at h
    · rw [← hgram]
      exact hs.orthogonal _ (Finset.mem_image.mpr
        ⟨u, hu, rfl⟩) _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
        (fun h => huv (embedH70_injective h))
  · intro hs
    refine ⟨?_, fun u hu v hv huv => ?_⟩
    · rw [Finset.card_image_of_injective _ embedH70_injective,
        Finset.card_image_of_injective _ embedH70_injective]
      exact hs.card_eq
    · obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
      rw [hgram]
      exact hs.orthogonal u₀ hu₀ v₀ hv₀
        (fun h => huv (by rw [h]))

/-- 单点层级 digitSum 化简。 -/
theorem digitSum_singleton70 {s e α : ℕ}
    (ε : ({α} : Finset ℕ) → Fin s) :
    ReverseDirection.digitSum e ε =
      (((ε ⟨α, by simp⟩).val * s ^ (e - α) : ℕ) :
        ZMod (s ^ e)) := by
  unfold ReverseDirection.digitSum ReverseDirection.digitNat
  congr 1

/-- 单轴 digitbox 单点层级识别：`{1}` = TOP，
`{2}` = LOW（square 反射）。 -/
theorem axisBox65_two_singleton_one70 (s : ℕ) :
    axisBox65 s 2 {1} = topSet68 s := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨ε, hε⟩ := mem_axisBox65.mp hx
    refine mem_topSet68.mpr
      ⟨(ε ⟨1, by simp⟩).val, (ε ⟨1, by simp⟩).isLt, ?_⟩
    rw [← hε]
    rw [digitSum_singleton70]; push_cast; ring
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_topSet68.mp hx
    refine mem_axisBox65.mpr ⟨fun _ => ⟨i, hi⟩, ?_⟩
    rw [digitSum_singleton70]; push_cast; ring

theorem axisBox65_two_singleton_two70 (s : ℕ) :
    axisBox65 s 2 {2} = lowSet68 s := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨ε, hε⟩ := mem_axisBox65.mp hx
    refine mem_lowSet68.mpr
      ⟨(ε ⟨2, by simp⟩).val, (ε ⟨2, by simp⟩).isLt, ?_⟩
    rw [← hε]
    rw [digitSum_singleton70]; push_cast; ring
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_lowSet68.mp hx
    refine mem_axisBox65.mpr ⟨fun _ => ⟨i, hi⟩, ?_⟩
    rw [digitSum_singleton70]; push_cast; ring

/-- CM source 每轴恰一 mark（T1 + `|A| = qr` +
互素计数；第三轴指数 0 无 mark）。 -/
theorem sel_card_eq_one70 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r) :
    (sel65 (A.image embedH70) 0).card = 1 ∧
      (sel65 (A.image embedH70) 1).card = 1 ∧
      sel65 (A.image embedH70) 2 = ∅ := by
  classical
  have hsel2 : sel65 (A.image embedH70) 2 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro α hα
    have hb := sel65_bounds (A.image embedH70) 2 α hα
    simp [CRTBox.axes] at hb
    omega
  have hT1 := card_eq_of_finiteT1_65 hCM.1
  rw [Finset.card_image_of_injective _ embedH70_injective,
    hcard, hsel2] at hT1
  simp only [Finset.card_empty, pow_zero, mul_one] at hT1
  have hu : (sel65 (A.image embedH70) 0).card ≤ 2 := by
    have h := sel65_card_le (A.image embedH70) 0
    simpa [CRTBox.axes] using h
  have hv : (sel65 (A.image embedH70) 1).card ≤ 2 := by
    have h := sel65_card_le (A.image embedH70) 1
    simpa [CRTBox.axes] using h
  -- 逐素数 factorization 读出指数
  have hfact : ∀ (ℓ : ℕ), ℓ.Prime →
      (q * r).factorization ℓ =
        (q ^ (sel65 (A.image embedH70) 0).card *
          r ^ (sel65 (A.image embedH70) 1).card).factorization
          ℓ :=
    fun ℓ _ => congrArg (fun N => N.factorization ℓ) hT1
  have hfactq := hfact q hq
  rw [Nat.factorization_mul hq.ne_zero hr.ne_zero,
    Nat.factorization_mul
      (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hr.ne_zero),
    Nat.Prime.factorization_pow hq,
    Nat.Prime.factorization_pow hr,
    hq.factorization, hr.factorization] at hfactq
  simp [Finsupp.add_apply, hqr] at hfactq
  have hfactr := hfact r hr
  rw [Nat.factorization_mul hq.ne_zero hr.ne_zero,
    Nat.factorization_mul
      (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hr.ne_zero),
    Nat.Prime.factorization_pow hq,
    Nat.Prime.factorization_pow hr,
    hq.factorization, hr.factorization] at hfactr
  simp [Finsupp.add_apply, Ne.symm hqr] at hfactr
  exact ⟨hfactq.symm, hfactr.symm, hsel2⟩

/-- 第三轴指数 0 ⇒ 无 mark。 -/
theorem sel65_third_empty70
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    sel65 (A.image embedH70) 2 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  have hb := sel65_bounds (A.image embedH70) 2 α hα
  simp [CRTBox.axes] at hb
  omega

/-- **纯单轴差 marked（无条件）**：genuine spectrum
两点差只在一轴非零时该轴 order 必 marked
（65A1 `mateCover65_pure` 的 two-primary 形）。
混合差 both-unmarked 的排除即 A1 本体，下条以
显式假设引用。 -/
theorem marked_of_pure_diff70 (hq : q.Prime) (hr : r.Prime)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hs : SquareBatch4D.IsSpectralPair₂₂ A B)
    {x x' : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hx : x ∈ B) (hx' : x' ∈ B) (hne : x ≠ x')
    (hpure : x'.2 = x.2 ∨ x'.1 = x.1) :
    (∃ α ∈ sel65 (A.image embedH70) 0,
      addOrderOf (x'.1 - x.1) = q ^ α) ∨
    (∃ β ∈ sel65 (A.image embedH70) 1,
      addOrderOf (x'.2 - x.2) = r ^ β) := by
  have hspec : IsSpectralPair (A.image embedH70)
      (B.image embedH70) := spectralPair_embed70.mpr hs
  have hpure3 :
      ((embedH70 x').2.1 = (embedH70 x).2.1 ∧
        (embedH70 x').2.2 = (embedH70 x).2.2) ∨
      ((embedH70 x').1 = (embedH70 x).1 ∧
        (embedH70 x').2.2 = (embedH70 x).2.2) ∨
      ((embedH70 x').1 = (embedH70 x).1 ∧
        (embedH70 x').2.1 = (embedH70 x).2.1) := by
    rcases hpure with h | h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
  rcases mateCover65_pure hq hr (by norm_num) hspec
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (Finset.mem_image.mpr ⟨x', hx', rfl⟩)
      (fun h => hne (embedH70_injective h)) hpure3 with
    h | h | ⟨γ, hγ, -⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [sel65_third_empty70] at hγ
    exact absurd hγ (Finset.notMem_empty γ)

/-- **two-primary mate common complement**（原稿
§6，B1 连接真证）：固定 CM source `A`（`|A| = qr`），
A1 no-both 本体以显式精确假设 `hNoBoth` 引用
（待 A1 供给、集成时核对签名；不新造 supply Prop）
⇒ 存在只依赖 `A` actual selected list 的
`(εq, εr)`，一切 genuine spectrum `B` 共用同一
`D = compD68 εq εr`：`OR68 B D ∧ TilesWith B ↑D`，
无 aligned charts。 -/
theorem exists_common_compD70 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r)
    (hNoBoth : ∀ B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      SquareBatch4D.IsSpectralPair₂₂ A B →
      ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
        (∃ α ∈ sel65 (A.image embedH70) 0,
          addOrderOf (x'.1 - x.1) = q ^ α) ∨
        (∃ β ∈ sel65 (A.image embedH70) 1,
          addOrderOf (x'.2 - x.2) = r ^ β)) :
    ∃ εq εr : Bool,
      ∀ B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        SquareBatch4D.IsSpectralPair₂₂ A B →
        OR68 B (compD68 (q := q) (r := r) εq εr) ∧
          TilesWith B ↑(compD68 (q := q) (r := r) εq εr) := by
  classical
  obtain ⟨hu1, hv1, hsel2⟩ :=
    sel_card_eq_one70 hq hr hqr hCM hcard
  -- sel 每轴为 {1} 或 {2}，ε 由之决定
  have hsel_cases : ∀ (i : Fin 3),
      (sel65 (A.image embedH70) i).card = 1 →
      (∀ α ∈ sel65 (A.image embedH70) i, 1 ≤ α ∧ α ≤ 2) →
      sel65 (A.image embedH70) i = {1} ∨
        sel65 (A.image embedH70) i = {2} := by
    intro i hcard1 hb
    obtain ⟨α, hα⟩ := Finset.card_eq_one.mp hcard1
    have hαb := hb α (by rw [hα]; simp)
    obtain ⟨hα1, hα2⟩ := hαb
    interval_cases α
    · exact Or.inl hα
    · exact Or.inr hα
  have hb0 : ∀ α ∈ sel65 (A.image embedH70) 0,
      1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have h := sel65_bounds (A.image embedH70) 0 α hα
    simpa [CRTBox.axes] using h
  have hb1 : ∀ α ∈ sel65 (A.image embedH70) 1,
      1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have h := sel65_bounds (A.image embedH70) 1 α hα
    simpa [CRTBox.axes] using h
  -- 单轴 complement 识别
  have haxis : ∀ (s : ℕ) (L : Finset ℕ),
      L = {1} ∨ L = {2} →
      ∃ ε : Bool, axisBox65 s 2 (Finset.Icc 1 2 \ L) =
        axisD68 ε s := by
    intro s L hL
    rcases hL with rfl | rfl
    · refine ⟨false, ?_⟩
      have : Finset.Icc 1 2 \ ({1} : Finset ℕ) = {2} := by
        decide
      rw [this, axisBox65_two_singleton_two70]
      rfl
    · refine ⟨true, ?_⟩
      have : Finset.Icc 1 2 \ ({2} : Finset ℕ) = {1} := by
        decide
      rw [this, axisBox65_two_singleton_one70]
      rfl
  obtain ⟨εq, hεq⟩ := haxis q _
    (hsel_cases 0 hu1 hb0)
  obtain ⟨εr, hεr⟩ := haxis r _
    (hsel_cases 1 hv1 hb1)
  refine ⟨εq, εr, fun B hsB => ?_⟩
  -- dBox65 投影 = compD68
  have hunsel0 : unsel65 (A.image embedH70) 0 =
      Finset.Icc 1 2 \ sel65 (A.image embedH70) 0 := by
    simp [unsel65, CRTBox.axes]
  have hunsel1 : unsel65 (A.image embedH70) 1 =
      Finset.Icc 1 2 \ sel65 (A.image embedH70) 1 := by
    simp [unsel65, CRTBox.axes]
  have hthird : axisBox65 2 0
      (unsel65 (A.image embedH70) 2) = {0} := by
    have hunsel2 : unsel65 (A.image embedH70) 2 = ∅ := by
      unfold unsel65
      rw [hsel2]
      decide
    rw [hunsel2]
    haveI : Subsingleton (ZMod (2 ^ 0)) :=
      inferInstanceAs (Subsingleton (ZMod 1))
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro _
      exact Subsingleton.elim x 0
    · intro _
      refine mem_axisBox65.mpr
        ⟨fun α => (Finset.notMem_empty α.val α.property).elim,
          Subsingleton.elim _ _⟩
  have hmem_dBox : ∀ y : ZMod (q ^ 2) × ZMod (r ^ 2),
      y ∈ compD68 (q := q) (r := r) εq εr →
      embedH70 y ∈ dBox65 (A.image embedH70) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
    show (y.1, y.2, (0 : ZMod (2 ^ 0))) ∈
      dBox65 (A.image embedH70)
    unfold dBox65
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
      ⟨?_, ?_⟩⟩
    · rw [hunsel0, hεq]; exact hy1
    · rw [hunsel1, hεr]; exact hy2
    · rw [hthird]; exact Finset.mem_singleton_self 0
  -- MateCover65 嵌入形
  have hcover : MateCover65 (A.image embedH70)
      (B.image embedH70) := by
    intro u hu u' hu' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hu'
    rcases hNoBoth B hsB x hx x' hx'
        (fun h => hne (by rw [h])) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have htiles_embed : TilesWith (B.image embedH70)
      ↑(dBox65 (A.image embedH70)) :=
    tilesWith_dBox65_mate_of_cover hq hr (by norm_num)
      hCM (spectralPair_embed70.mpr hsB) hcover
  have hOR_embed : OR68 (B.image embedH70)
      (dBox65 (A.image embedH70)) :=
    (or68_card_of_tilesWith htiles_embed).1
  have hOR : OR68 B (compD68 (q := q) (r := r) εq εr) := by
    intro x hx x' hx' y hy y' hy' hsum
    have hsum_embed : embedH70 x + embedH70 y =
        embedH70 x' + embedH70 y' := by
      have h1 : x.1 + y.1 = x'.1 + y'.1 :=
        congrArg Prod.fst hsum
      have h2 : x.2 + y.2 = x'.2 + y'.2 :=
        congrArg Prod.snd hsum
      exact Prod.ext h1 (Prod.ext h2 rfl)
    obtain ⟨hxx, hyy⟩ := hOR_embed _ (Finset.mem_image.mpr
      ⟨x, hx, rfl⟩) _ (Finset.mem_image.mpr ⟨x', hx', rfl⟩)
      _ (hmem_dBox y hy) _ (hmem_dBox y' hy') hsum_embed
    exact ⟨embedH70_injective hxx, embedH70_injective hyy⟩
  refine ⟨hOR, tilesWith_compD68_of_or69 ?_ hOR⟩
  rw [← hsB.card_eq, hcard]

/-- **reflected firstdiff digit OR**：`hNoBoth` 的
digit 形——mate 两点至少一轴在 reflected selected
物理深度 `3 - α`（`α` marked）digit 不同。 -/
theorem reflected_digit_or70 (hq : q.Prime) (hr : r.Prime)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hNoBoth : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      (∃ α ∈ sel65 (A.image embedH70) 0,
        addOrderOf (x'.1 - x.1) = q ^ α) ∨
      (∃ β ∈ sel65 (A.image embedH70) 1,
        addOrderOf (x'.2 - x.2) = r ^ β))
    {x x' : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hx : x ∈ B) (hx' : x' ∈ B) (hne : x ≠ x') :
    (∃ α ∈ sel65 (A.image embedH70) 0,
      digitAt65 (3 - α) x.1 ≠ digitAt65 (3 - α) x'.1) ∨
    (∃ β ∈ sel65 (A.image embedH70) 1,
      digitAt65 (3 - β) x.2 ≠ digitAt65 (3 - β) x'.2) := by
  rcases hNoBoth x hx x' hx' hne with
    ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩
  · left
    refine ⟨α, hα, digitAt65_ne_of_order hq ⟨?_, ?_⟩ ?_⟩
    · have h := sel65_bounds (A.image embedH70) 0 α hα
      simp [CRTBox.axes] at h
      omega
    · have h := sel65_bounds (A.image embedH70) 0 α hα
      simp [CRTBox.axes] at h
      omega
    · have h := sel65_bounds (A.image embedH70) 0 α hα
      simp [CRTBox.axes] at h
      rw [show 2 + 1 - (3 - α) = α by omega]
      exact hord
  · right
    refine ⟨β, hβ, digitAt65_ne_of_order hr ⟨?_, ?_⟩ ?_⟩
    · have h := sel65_bounds (A.image embedH70) 1 β hβ
      simp [CRTBox.axes] at h
      omega
    · have h := sel65_bounds (A.image embedH70) 1 β hβ
      simp [CRTBox.axes] at h
      omega
    · have h := sel65_bounds (A.image embedH70) 1 β hβ
      simp [CRTBox.axes] at h
      rw [show 2 + 1 - (3 - β) = β by omega]
      exact hord

/-! ## §5 接入 69 consumer（h23/h32/hquota 逐字保留） -/

/-- **even `horEven` full-fibre 子类**（B1 真证部分
接入）：note045 family theorem 本体以显式精确假设
`h45` 引用（weighted family ⇒ common `compD68 ε`
对一切 member OR；本体归纳未证，登记文末），
`hquota` 原签名保留 ⇒ 有 full binary fibre 的
even source 满足 `horEven` 形。无 full fibre 的
`S` 不在此列（残余）。 -/
theorem horEven_fullFibre70
    (h45 : ∀ (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
      (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))),
      WeightedFamily45 m (q * r) Fam →
      ∃ εq εr : Bool, ∀ Z ∈ Fam,
        OR68 Z (compD68 (q := q) (r := r) εq εr))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ h₀ : ZMod (q ^ 2) × ZMod (r ^ 2),
        (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr) := by
  intro S hS hcard ⟨h₀, h0, h1⟩
  obtain ⟨εq, εr, hε⟩ := h45 _ _
    (weightedFamily45_all_slices70 hcard h0 h1
      (fun Y hsY => hquota S hS hcard Y hsY))
  exact ⟨εq, εr, fun Y hsY j =>
    hε _ ⟨Y, hsY, j, rfl⟩⟩

/-- **note222 正向组装（batch70 B1 版）**：
`h23/h32/hquota/horEven/horOdd` 与 69 逐字相同
（未证者保留，不降前提）；新增分量为 B1 真证的
even full-fibre 子类 OR（经显式 `h45`）。不宣称
universal OR 已证：一般 `horEven`（无 full fibre）
与 `horOdd`（switch-pair 方程）仍为残余。 -/
theorem note222_forward70 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (horEven : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr))
    (horOdd : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := q) (r := r) εq εr))
    (h45 : ∀ (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
      (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))),
      WeightedFamily45 m (q * r) Fam →
      ∃ εq εr : Bool, ∀ Z ∈ Fam,
        OR68 Z (compD68 (q := q) (r := r) εq εr)) :
    (SquareBatch52A.FKMSOdd23 ∧
    (∀ S : Finset (Red q r 2), S.Nonempty →
        ∃ C : Set (Red q r 2),
          ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
            TilesWith Y C) ∧
    (∀ (X B : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X → IsSpectralPair X B →
        SquareBatch65A1.MateCover65 X B →
        TilesWith B ↑(SquareBatch65A1.dBox65 X)) ∧
    ∀ (εq εr : Bool)
        {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))},
        X.card = q * r →
        OR68 X (compD68 (q := q) (r := r) εq εr) →
        TilesWith X ↑(compD68 (q := q) (r := r) εq εr)) ∧
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ h₀ : ZMod (q ^ 2) × ZMod (r ^ 2),
        (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr) :=
  ⟨note222_forward69 hq hr hq2 hr2 hqr h23 h32 hquota
      horEven horOdd,
    horEven_fullFibre70 h45 hquota⟩

/-! ## 回归真调用（非空具体） -/

/-- 回归：foil even 真谱对的两片构成 exact weighted
family（`q=3, r=5`，full binary fibre 在 origin），
且 Bessel atom `(1,0)` 是 slice 的 Fourier 零点。 -/
example :
    WeightedFamily45
        (fun ξ => liftWeight70 (foilS2_68 3 5) (ξ + (0, 0)))
        (3 * 5)
        {sliceH (foilY2_68 3 5) 0, sliceH (foilY2_68 3 5) 1} ∧
      fourierH70 (sliceH (foilY2_68 3 5) 0) (1, 0) = 0 := by
  have hmemS : ∀ j : ZMod 2,
      ((0 : ZMod (3 ^ 2)), (0 : ZMod (5 ^ 2)), j) ∈
        foilS2_68 3 5 := by
    intro j
    unfold foilS2_68
    exact Finset.mem_product.mpr ⟨zero_mem_lowSet68 3,
      Finset.mem_product.mpr ⟨zero_mem_lowSet68 5,
        Finset.mem_univ j⟩⟩
  have hWF : WeightedFamily45
      (fun ξ => liftWeight70 (foilS2_68 3 5) (ξ + (0, 0)))
      (3 * 5)
      {sliceH (foilY2_68 3 5) 0, sliceH (foilY2_68 3 5) 1} := by
    apply weightedFamily45_slices70 foilS2_68_card
      (hmemS 0) (hmemS 1)
    intro Z hZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      at hZ
    rcases hZ with rfl | rfl
    · exact ⟨foilY2_68 3 5,
        foil2_68_spectral (by norm_num) (by norm_num),
        0, rfl, sliceH_foilY2_68_card 0⟩
    · exact ⟨foilY2_68 3 5,
        foil2_68_spectral (by norm_num) (by norm_num),
        1, rfl, sliceH_foilY2_68_card 1⟩
  refine ⟨hWF, ?_⟩
  have hatom : 0 < liftWeight70 (foilS2_68 3 5)
      ((1, 0) + (0, 0)) := by
    rw [show ((1, 0) + (0, 0) :
        ZMod (3 ^ 2) × ZMod (5 ^ 2)) = (1, 0) from rfl]
    rw [liftWeight70_eq_one_of_full_fibre70
      (S := foilS2_68 3 5) (h₀ := (1, 0)) ?_ ?_]
    · norm_num
    · unfold foilS2_68
      refine Finset.mem_product.mpr ⟨?_,
        Finset.mem_product.mpr ⟨zero_mem_lowSet68 5,
          Finset.mem_univ 0⟩⟩
      exact mem_lowSet68.mpr ⟨1, by norm_num, by norm_num⟩
    · unfold foilS2_68
      refine Finset.mem_product.mpr ⟨?_,
        Finset.mem_product.mpr ⟨zero_mem_lowSet68 5,
          Finset.mem_univ 1⟩⟩
      exact mem_lowSet68.mpr ⟨1, by norm_num, by norm_num⟩
  exact fourierH70_eq_zero_of_atom70 hWF
    (by simp) (fun h => (by decide : (1 : ZMod (3 ^ 2)) ≠ 0) (congrArg Prod.fst h)) hatom

/-- 回归：two-primary common complement 真调用
（`hCM/hNoBoth` 显式假设形，`A = TOP×TOP` 非空）。 -/
example
    (hCM : CM65 ((topSet68 3 ×ˢ topSet68 5).image
      embedH70))
    (hNoBoth : ∀ B : Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2)),
      SquareBatch4D.IsSpectralPair₂₂
        (topSet68 3 ×ˢ topSet68 5) B →
      ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
        (∃ α ∈ sel65 ((topSet68 3 ×ˢ topSet68 5).image
            embedH70) 0,
          addOrderOf (x'.1 - x.1) = 3 ^ α) ∨
        (∃ β ∈ sel65 ((topSet68 3 ×ˢ topSet68 5).image
            embedH70) 1,
          addOrderOf (x'.2 - x.2) = 5 ^ β)) :
    ∃ εq εr : Bool,
      ∀ B : Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2)),
        SquareBatch4D.IsSpectralPair₂₂
          (topSet68 3 ×ˢ topSet68 5) B →
        OR68 B (compD68 (q := 3) (r := 5) εq εr) ∧
          TilesWith B ↑(compD68 (q := 3) (r := 5) εq εr) := by
  apply exists_common_compD70 (by norm_num) (by norm_num)
    (by norm_num) hCM _ hNoBoth
  rw [Finset.card_product, topSet68_card, topSet68_card]

/-- 回归：odd switch 障碍 + 线性 pinpoint 真调用。 -/
example :
    (∃ A B : ℂ, A - B = 0 ∧ A + B ≠ 0) ∧
    ∀ {S Y : Finset (Red 3 5 2)}, IsSpectralPair S Y →
      ∀ {y z : Red 3 5 2}, y ∈ Y → z ∈ Y → y ≠ z →
        z.2.2 ≠ y.2.2 →
        ((∑ ξ, (liftWeight70 S ξ : ℂ) *
            CRTBridge.productChar₂ ξ
              ((z.1, z.2.1) - (y.1, y.2.1)) = 0) ↔
          Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1) = 0 ∧
            Hgram (sliceH S 1) (y.1, y.2.1)
              (z.1, z.2.1) = 0) :=
  ⟨sub_eq_zero_not_imp_add_eq_zero70,
    fun {S Y} hs {y z} hy hz hne htag =>
      mhat_liftWeight70_cross_tag70 hs hy hz hne htag⟩

#check @weightedFamily45_translate70
#check @fourierH70_eq_zero_of_atom70
#check @sum_liftWeight70
#check @liftWeight70_eq_one_of_full_fibre70
#check @mhat_liftWeight70
#check @weightedFamily45_slices70
#check @weightedFamily45_all_slices70
#check @mhat_liftWeight70_same_tag70
#check @mhat_liftWeight70_cross_tag70
#check @spectralPair_embed70
#check @axisBox65_two_singleton_one70
#check @axisBox65_two_singleton_two70
#check @sel_card_eq_one70
#check @marked_of_pure_diff70
#check @exists_common_compD70
#check @reflected_digit_or70
#check @horEven_fullFibre70
#check @note222_forward70
#print axioms weightedFamily45_translate70
#print axioms fourierH70_eq_zero_of_atom70
#print axioms sum_liftWeight70
#print axioms liftWeight70_eq_one_of_full_fibre70
#print axioms mhat_liftWeight70
#print axioms weightedFamily45_slices70
#print axioms weightedFamily45_all_slices70
#print axioms mhat_liftWeight70_same_tag70
#print axioms mhat_liftWeight70_cross_tag70
#print axioms spectralPair_embed70
#print axioms axisBox65_two_singleton_one70
#print axioms axisBox65_two_singleton_two70
#print axioms sel_card_eq_one70
#print axioms marked_of_pure_diff70
#print axioms exists_common_compD70
#print axioms reflected_digit_or70
#print axioms horEven_fullFibre70
#print axioms note222_forward70
/-!
## 残余 obligations（精确登记，未证，不 claim false）
forward 仍 conditional。旧 `hsel/htrans` foils
（68B1/69A1）原样保留、不得再用；本线不宣称
universal OR 已证。
1. **A1 no-both 本体**：`exists_common_compD70` /
   `reflected_digit_or70` 的 `hNoBoth`（fixed CM
   source、一切 genuine spectrum 差至少一轴 marked
   order）待 A1 供给，集成时核对签名（本线形：
   square `H`、sel 经 `Crt q r 2 2 2 0` 嵌入；
   若 A1 产出任意指数形，square 特化后对接）。
   纯单轴差 marked 已无条件（§4）。
2. **note045 family theorem 本体**：`h45`
   （weighted family ⇒ common `compD68 ε` OR）
   是 note045 归纳本体，未证；本线真证其 exact
   input 形式化、Bessel 首步、actual Red even
   数据满足 input（full fibre + quota）。
3. **even 无 full binary fibre**：`horEven` 一般形
   仍未证——lift weight 的 unit atom 需要一条
   full fibre（或 note139 common slab / 其他
   actual unit atom 来源）；`hquota` 本体亦未证
   （原签名保留，69 已证 OR even supply 蕴含它）。
4. **odd `horOdd`**：switch-pair 方程
   `Hgram (sliceH S 0) = Hgram (sliceH S 1) = 0`
   （§3 iff 精确登记）未供给；奇基数本身不给
   （`A - B = 0` 不蕴含 `A + B = 0`）。需要
   note045 weighted 路线的其他 weight 构造或
   note139/213 的 actual 结构输入。
5. `h23/h32`（`TilesG S` 形，与 69 逐字）本体
   未证；CM 混合差 `MateCover65` 三轴形本体
   未证（与 69 相同登记）。
-/
end PaqBRC.SquareBatch70B1
