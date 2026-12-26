module

public import PaqBRC.SquareBatch76B1
public import PaqBRC.SquareBatch76B3
public import PaqBRC.SquareBatch76B4
public import PaqBRC.SquareBatch54B

@[expose] public section

/-!
# 三平方 batch77 线 B3：note-221 Two（TwoType221Core11）

派单 batch77 77B3/B4：complete B3 actual neighbour shape,
PR mirror and binary swap, full cube propagation for other
common axes, mode-specific line invariance; use actual B1
arbitrary-subset minor (76B1 `fourier_minor_ne_zero76`) and
physical line-mode compression rank=trace; derive numeric
packages hB3P/Q/R from original spectral hypotheses and hand
to 76B4.twoType221Core11_of_b3. 76B4 顺序矛盾不重做。

本文件增量（边写边编）：
§1 `aCount` 低位 filter 特征化与轴置换搬运；
§2 对型/`Peeled221Hyps` 沿 rotate2 搬运（76B1 补缺）；
§3 数值包搬运 hB3P ⇒ hB3Q/hB3R（公共 Q/R 支归约到
   公共 P 支，只剩 hB3P 本体）；
§4 物理线模压缩 rank=trace（幂等矩阵 + 76B1 加权秩）。

无 sorry/admit/自定义公理/新 supply Prop；不改旧签名、
不改根。残余登记见文末。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch77B3

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 `aCount` 特征化与搬运 -/

/-- `lowZ 0 (ePt y)` 的 val 即 `lowP y`。 -/
theorem lowZ_ePt_zero_val (y : Sq p q r) :
    (SquareStar.lowZ 0 (SquareStar.ePt y)).val = lowP y := by
  rw [SquareStar.lowZ_ePt_val]
  rfl

theorem lowZ_ePt_one_val (y : Sq p q r) :
    (SquareStar.lowZ 1 (SquareStar.ePt y)).val = lowQ y := by
  rw [SquareStar.lowZ_ePt_val]
  rfl

theorem lowZ_ePt_two_val (y : Sq p q r) :
    (SquareStar.lowZ 2 (SquareStar.ePt y)).val = lowR y := by
  rw [SquareStar.lowZ_ePt_val]
  rfl

/-- `aCount · 0` = 低位 `(1,0,0)` 的真实点数（`p > 1`）。 -/
theorem aCount_zero_eq_filter_card (hp : 1 < p)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      (Y.filter fun y => lowP y = 1 ∧ lowQ y = 0 ∧
        lowR y = 0).card := by
  haveI : Fact (1 < ![p, q, r] 0) := ⟨by simpa using hp⟩
  classical
  unfold SquareStar.aCount SquareStar.cellCount SquareStar.cell
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, h0, hrest⟩
    refine ⟨y, ⟨hyY, ?_, ?_, ?_⟩, rfl⟩
    · have hv := congrArg ZMod.val h0
      rw [lowZ_ePt_zero_val] at hv
      rw [hv, ZMod.val_one]
    · have h1 := hrest 1 (by decide)
      have hv := congrArg ZMod.val h1
      rw [lowZ_ePt_one_val] at hv
      rwa [ZMod.val_zero] at hv
    · have h2 := hrest 2 (by decide)
      have hv := congrArg ZMod.val h2
      rw [lowZ_ePt_two_val] at hv
      rwa [ZMod.val_zero] at hv
  · rintro ⟨y, ⟨hyY, hP, hQ, hR⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, ?_, ?_⟩
    · apply ZMod.val_injective
      rw [lowZ_ePt_zero_val, hP, ZMod.val_one]
    · intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by
        fin_cases j <;> simp
      rcases hjj with rfl | rfl | rfl
      · exact absurd rfl hj
      · apply ZMod.val_injective
        rw [lowZ_ePt_one_val, hQ, ZMod.val_zero]
      · apply ZMod.val_injective
        rw [lowZ_ePt_two_val, hR, ZMod.val_zero]

/-- `aCount · 1` = 低位 `(0,1,0)` 的真实点数（`q > 1`）。 -/
theorem aCount_one_eq_filter_card (hq : 1 < q)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      (Y.filter fun y => lowP y = 0 ∧ lowQ y = 1 ∧
        lowR y = 0).card := by
  haveI : Fact (1 < ![p, q, r] 1) := ⟨by simpa using hq⟩
  classical
  unfold SquareStar.aCount SquareStar.cellCount SquareStar.cell
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, h1, hrest⟩
    refine ⟨y, ⟨hyY, ?_, ?_, ?_⟩, rfl⟩
    · have h0 := hrest 0 (by decide)
      have hv := congrArg ZMod.val h0
      rw [lowZ_ePt_zero_val] at hv
      rwa [ZMod.val_zero] at hv
    · have hv := congrArg ZMod.val h1
      rw [lowZ_ePt_one_val] at hv
      rw [hv, ZMod.val_one]
    · have h2 := hrest 2 (by decide)
      have hv := congrArg ZMod.val h2
      rw [lowZ_ePt_two_val] at hv
      rwa [ZMod.val_zero] at hv
  · rintro ⟨y, ⟨hyY, hP, hQ, hR⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, ?_, ?_⟩
    · apply ZMod.val_injective
      rw [lowZ_ePt_one_val, hQ, ZMod.val_one]
    · intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by
        fin_cases j <;> simp
      rcases hjj with rfl | rfl | rfl
      · apply ZMod.val_injective
        rw [lowZ_ePt_zero_val, hP, ZMod.val_zero]
      · exact absurd rfl hj
      · apply ZMod.val_injective
        rw [lowZ_ePt_two_val, hR, ZMod.val_zero]

/-- `aCount · 2` = 低位 `(0,0,1)` 的真实点数（`r > 1`）。 -/
theorem aCount_two_eq_filter_card (hr : 1 < r)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      (Y.filter fun y => lowP y = 0 ∧ lowQ y = 0 ∧
        lowR y = 1).card := by
  haveI : Fact (1 < ![p, q, r] 2) := ⟨by simpa using hr⟩
  classical
  unfold SquareStar.aCount SquareStar.cellCount SquareStar.cell
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, h2, hrest⟩
    refine ⟨y, ⟨hyY, ?_, ?_, ?_⟩, rfl⟩
    · have h0 := hrest 0 (by decide)
      have hv := congrArg ZMod.val h0
      rw [lowZ_ePt_zero_val] at hv
      rwa [ZMod.val_zero] at hv
    · have h1 := hrest 1 (by decide)
      have hv := congrArg ZMod.val h1
      rw [lowZ_ePt_one_val] at hv
      rwa [ZMod.val_zero] at hv
    · have hv := congrArg ZMod.val h2
      rw [lowZ_ePt_two_val] at hv
      rw [hv, ZMod.val_one]
  · rintro ⟨y, ⟨hyY, hP, hQ, hR⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, ?_, ?_⟩
    · apply ZMod.val_injective
      rw [lowZ_ePt_two_val, hR, ZMod.val_one]
    · intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by
        fin_cases j <;> simp
      rcases hjj with rfl | rfl | rfl
      · apply ZMod.val_injective
        rw [lowZ_ePt_zero_val, hP, ZMod.val_zero]
      · apply ZMod.val_injective
        rw [lowZ_ePt_one_val, hQ, ZMod.val_zero]
      · exact absurd rfl hj

/-- filter 沿单射像的基数：谓词拉回形。 -/
theorem card_filter_image_rotate (Y : Finset (Sq p q r))
    (P : Sq q r p → Prop) [DecidablePred P] :
    ((Y.image rotate).filter P).card =
      (Y.filter fun y => P (rotate y)).card := by
  classical
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ rotate_injective

theorem card_filter_image_rotate2 (Y : Finset (Sq p q r))
    (P : Sq r p q → Prop) [DecidablePred P] :
    ((Y.image rotate2).filter P).card =
      (Y.filter fun y => P (rotate2 y)).card := by
  classical
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ rotate2_injective

/-- `aCount` 沿 `rotate`：新 0/1/2 轴 = 旧 1/2/0 轴。 -/
theorem aCount_image_rotate_zero (hq : 1 < q)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image rotate).image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  rw [aCount_zero_eq_filter_card hq, aCount_one_eq_filter_card hq,
    card_filter_image_rotate]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_rotate,
    SquareBatch76B1.lowQ_rotate, SquareBatch76B1.lowR_rotate]
  tauto

theorem aCount_image_rotate_one (hr : 1 < r)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image rotate).image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  rw [aCount_one_eq_filter_card hr, aCount_two_eq_filter_card hr,
    card_filter_image_rotate]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_rotate,
    SquareBatch76B1.lowQ_rotate, SquareBatch76B1.lowR_rotate]
  tauto

theorem aCount_image_rotate_two (hp : 1 < p)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image rotate).image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  rw [aCount_two_eq_filter_card hp, aCount_zero_eq_filter_card hp,
    card_filter_image_rotate]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_rotate,
    SquareBatch76B1.lowQ_rotate, SquareBatch76B1.lowR_rotate]
  tauto

/-- `aCount` 沿 `rotate2`：新 0/1/2 轴 = 旧 2/0/1 轴。 -/
theorem aCount_image_rotate2_zero (hr : 1 < r)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image rotate2).image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  rw [aCount_zero_eq_filter_card hr, aCount_two_eq_filter_card hr,
    card_filter_image_rotate2]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_rotate2,
    SquareBatch76B1.lowQ_rotate2, SquareBatch76B1.lowR_rotate2]
  tauto

theorem aCount_image_rotate2_one (hp : 1 < p)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image rotate2).image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  rw [aCount_one_eq_filter_card hp, aCount_zero_eq_filter_card hp,
    card_filter_image_rotate2]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_rotate2,
    SquareBatch76B1.lowQ_rotate2, SquareBatch76B1.lowR_rotate2]
  tauto

theorem aCount_image_rotate2_two (hq : 1 < q)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image rotate2).image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  rw [aCount_two_eq_filter_card hq, aCount_one_eq_filter_card hq,
    card_filter_image_rotate2]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_rotate2,
    SquareBatch76B1.lowQ_rotate2, SquareBatch76B1.lowR_rotate2]
  tauto

/-! ## §2 对型沿 rotate 搬运（76B1 补缺两条） -/

/-- 对型沿 `rotate`：01 型（PQ）成 02 型（PR 位置）。 -/
theorem pairType02_image_rotate_of_pair01
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType01 X) :
    SquareBatch4C.PairType02 (X.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hP : topP x ≠ topP x' := by
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hQ : topQ x ≠ topQ x' := by
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x = topR x' := by
    by_contra hne
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  refine ⟨rotate x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    rotate x', Finset.mem_image.mpr ⟨x', hx', rfl⟩,
    h2, h3, h1, ?_⟩
  ext i
  fin_cases i <;>
    simp [SquareBatch2B.mem_topDiffSet,
      SquareBatch76B1.topP_rotate, SquareBatch76B1.topQ_rotate,
      SquareBatch76B1.topR_rotate, hP, hQ, hR]

/-- 对型沿 `rotate`：02 型成 12 型。 -/
theorem pairType12_image_rotate_of_pair02
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType02 X) :
    SquareBatch4C.PairType12 (X.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hP : topP x ≠ topP x' := by
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x ≠ topR x' := by
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hQ : topQ x = topQ x' := by
    by_contra hne
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  refine ⟨rotate x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    rotate x', Finset.mem_image.mpr ⟨x', hx', rfl⟩,
    h2, h3, h1, ?_⟩
  ext i
  fin_cases i <;>
    simp [SquareBatch2B.mem_topDiffSet,
      SquareBatch76B1.topP_rotate, SquareBatch76B1.topQ_rotate,
      SquareBatch76B1.topR_rotate, hP, hQ, hR]

/-- `rotate2 = rotate ∘ rotate`（像集形）。 -/
theorem image_rotate2_eq (X : Finset (Sq p q r)) :
    X.image rotate2 = (X.image rotate).image rotate := by
  rw [Finset.image_image]
  rfl

/-- `Peeled221Hyps` 沿 `rotate2`（两次 rotate）。 -/
theorem peeled221Hyps_image_rotate2 {X Y : Finset (Sq p q r)}
    (h : SquareBatch6C.Peeled221Hyps p q r X Y) :
    SquareBatch6C.Peeled221Hyps r p q (X.image rotate2)
      (Y.image rotate2) := by
  rw [image_rotate2_eq, image_rotate2_eq]
  exact SquareBatch76B1.peeled221Hyps_image_rotate
    (SquareBatch76B1.peeled221Hyps_image_rotate h)

/-! ## §3 数值包搬运：hB3P ⇒ hB3Q / hB3R

公共 Q/R 支的数值包由公共 P 支经轴置换导出；三支只剩
hB3P 本体（公共 P、01+02）待证。类型逐字同 76B4
`twoType221Core11_of_b3` 的 `hB3P/hB3Q/hB3R` 签名。 -/

/-- `(X.image rotate2).image rotate = X`。 -/
theorem image_rotate_rotate2 (X : Finset (Sq p q r)) :
    (X.image rotate2).image rotate = X := by
  rw [Finset.image_image]
  simp only [Function.comp_def, SquareBatch76B1.rotate_rotate2]
  exact Finset.image_id

/-- `(X.image rotate).image rotate2 = X`。 -/
theorem image_rotate2_rotate (X : Finset (Sq p q r)) :
    (X.image rotate).image rotate2 = X := by
  rw [Finset.image_image]
  simp only [Function.comp_def, SquareBatch76B1.rotate2_rotate]
  exact Finset.image_id

/-- 对型沿 `rotate2`：02 型成 01 型。 -/
theorem pairType01_image_rotate2_of_pair02
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType02 X) :
    SquareBatch4C.PairType01 (X.image rotate2) := by
  rw [image_rotate2_eq]
  exact SquareBatch76B1.pairType01_image_rotate_of_pair12
    (pairType12_image_rotate_of_pair02 h)

/-- 对型沿 `rotate2`：12 型成 02 型。 -/
theorem pairType02_image_rotate2_of_pair12
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType12 X) :
    SquareBatch4C.PairType02 (X.image rotate2) := by
  rw [image_rotate2_eq]
  exact pairType02_image_rotate_of_pair01
    (SquareBatch76B1.pairType01_image_rotate_of_pair12 h)

/-- **hB3Q 由 hB3P 导出**（rotate 搬运，五支逐支对齐）。 -/
theorem hB3Q_of_hB3P
    (hB3P : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType02 X →
      ¬ SquareBatch4C.PairType12 X →
      (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card)) :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType12 X →
      ¬ SquareBatch4C.PairType02 X →
      (∃ m : ℕ, q < p ∧ q < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 = q ∧
  X.card = q ^ 2 * m ∧ 2 ≤ m ∧ m ≤ p ∧ m ≤ r) ∨
(p < r ∧ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ q * p) ∨
(r < p ∧ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ q * r) ∨
(∃ mB mC dB dC : ℕ, p < q ∧ q < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ p ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  X.card * dB = mB *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = p) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < q ∧ q < p ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ p ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  (2 ≤ dC → mC = p) ∧ (2 ≤ dB → mB = r) ∧
  p ≤ (centerCube Y).card) := by
  intro p q r _ _ _ X Y hhyps h01 h12 hnot02
  have hp1 : 1 < p := hhyps.1.one_lt
  have hq1 : 1 < q := hhyps.2.1.one_lt
  have hr1 : 1 < r := hhyps.2.2.1.one_lt
  have hnot12' : ¬ SquareBatch4C.PairType12 (X.image rotate) := by
    intro hbad
    apply hnot02
    have h1 := SquareBatch76B1.pairType01_image_rotate_of_pair12 hbad
    have h2 := pairType02_image_rotate_of_pair01 h1
    have hX : ((X.image rotate).image rotate).image rotate = X := by
      rw [← image_rotate2_eq]
      exact image_rotate2_rotate X
    rwa [hX] at h2
  have h := hB3P (SquareBatch76B1.peeled221Hyps_image_rotate hhyps)
    (SquareBatch76B1.pairType01_image_rotate_of_pair12 h12)
    (pairType02_image_rotate_of_pair01 h01) hnot12'
  rw [Finset.card_image_of_injective _ rotate_injective,
    aCount_image_rotate_zero hq1, aCount_image_rotate_one hr1,
    aCount_image_rotate_two hp1,
    SquareBatch76B1.centerCube_image_rotate,
    Finset.card_image_of_injective _ rotate_injective] at h
  rcases h with ⟨m, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13⟩ |
    ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13⟩
  · exact Or.inl ⟨m, h2, h1, h3, h4, h5, h7, h6⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13⟩)))

/-- **hB3R 由 hB3P 导出**（rotate2 搬运，五支逐支对齐）。 -/
theorem hB3R_of_hB3P
    (hB3P : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType02 X →
      ¬ SquareBatch4C.PairType12 X →
      (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card)) :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType02 X →
      SquareBatch4C.PairType12 X →
      ¬ SquareBatch4C.PairType01 X →
      (∃ m : ℕ, r < p ∧ r < q ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 = r ∧
  X.card = r ^ 2 * m ∧ 2 ≤ m ∧ m ≤ p ∧ m ≤ q) ∨
(p < q ∧ r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ r * p) ∨
(q < p ∧ r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ r * q) ∨
(∃ mB mC dB dC : ℕ, p < r ∧ r < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ p ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  X.card * dB = mB *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = p) ∧
  q ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, q < r ∧ r < p ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ p ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  (2 ≤ dC → mC = p) ∧ (2 ≤ dB → mB = q) ∧
  p ≤ (centerCube Y).card) := by
  intro p q r _ _ _ X Y hhyps h02 h12 hnot01
  have hp1 : 1 < p := hhyps.1.one_lt
  have hq1 : 1 < q := hhyps.2.1.one_lt
  have hr1 : 1 < r := hhyps.2.2.1.one_lt
  have hnot12' : ¬ SquareBatch4C.PairType12 (X.image rotate2) := by
    intro hbad
    apply hnot01
    have h1 := SquareBatch76B1.pairType01_image_rotate_of_pair12 hbad
    rwa [image_rotate_rotate2] at h1
  have h := hB3P (peeled221Hyps_image_rotate2 hhyps)
    (pairType01_image_rotate2_of_pair02 h02)
    (pairType02_image_rotate2_of_pair12 h12) hnot12'
  rw [Finset.card_image_of_injective _ rotate2_injective,
    aCount_image_rotate2_zero hr1, aCount_image_rotate2_one hp1,
    aCount_image_rotate2_two hq1,
    SquareBatch76B1.centerCube_image_rotate2,
    Finset.card_image_of_injective _ rotate2_injective] at h
  rcases h with ⟨m, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13⟩ |
    ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13⟩
  · exact Or.inl ⟨m, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mB, mC, dB, dC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13⟩)))

/-! ## §4 组装：hB3P 本体 ⇒ TwoType221Core11 -/

/-- **只剩 hB3P 本体**：公共 P 数值包（76B4 签名逐字）
经 §3 搬运得 hB3Q/hB3R，喂 76B4 组装得原签名
`TwoType221Core11`。 -/
theorem twoType221Core11_of_hB3P
    (hB3P : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      SquareBatch4C.PairType02 X →
      ¬ SquareBatch4C.PairType12 X →
      (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card)) :
    SquareBatch11C.TwoType221Core11 :=
  SquareBatch76B4.twoType221Core11_of_b3 hB3P
    (hB3Q_of_hB3P hB3P) (hB3R_of_hB3P hB3P)

/-! ## §5 实际邻立方形状（公共 P，hstruct 支1 导出）

`TwoType221Core11` 的 `hstruct` 支1（顶 P 单射、顶 Q/R
一侧常数、立方 `≤ p`）+ `¬PureTopP` 经 75B7 palette
分类给每立方 PQ/PR/单点三分，并导出 76B3 满立方定理
所需的邻立方形状假设 `hshapeP/hshapeQ`（及 PR 镜像形
`hshapeR`）：邻立方沿 Q 边或顶 Q 单射或顶 Q 常数，
沿 R 边同理。单点/空立方归入单射支（真空成立），
纯 P 顶比较由 palette 分类排除。 -/

/-- hstruct 支1 的逐立方 palette 三分。 -/
theorem cube_palette_of_structP {X : Finset (Sq p q r)}
    (hpure : ¬ PureTopP X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        x ≠ x' → topP x ≠ topP x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
          topQ x = topQ x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
          topR x = topR x')) ∧
      (cube X a b c).card ≤ p)
    (a b c : ℕ) :
    (cube X a b c).card ≤ 1 ∨
    ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v)) ∨
    ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v)) := by
  obtain ⟨hinj, hconst, -⟩ := hstruct a b c
  apply SquareBatch75B7.cube_palette_classify hpure _ hconst
  intro u hu v hv htop
  by_contra hne
  exact hinj u hu v hv hne htop

/-- 邻立方形状包（76B3 `hshapeP/hshapeQ` + PR 镜像
`hshapeR`，由 hstruct 支1 无条件导出）。 -/
theorem neighbour_shape_of_structP {X : Finset (Sq p q r)}
    (hpure : ¬ PureTopP X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        x ≠ x' → topP x ≠ topP x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
          topQ x = topQ x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
          topR x = topR x')) ∧
      (cube X a b c).card ≤ p) :
    (∀ a b c : ℕ, ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v) ∧
    (∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∨
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v)) ∧
    (∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v) ∨
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v)) := by
  refine ⟨fun a b c u hu v hv htop => ?_,
    fun a b c => ?_, fun a b c => ?_⟩
  · by_contra hne
    exact (hstruct a b c).1 u hu v hv hne htop
  · rcases cube_palette_of_structP hpure hstruct a b c with
      hle | ⟨-, hinjQ⟩ | ⟨hconstQ, -⟩
    · left
      intro u hu v hv _
      by_contra hne
      have h2 : 2 ≤ (cube X a b c).card :=
        Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
      omega
    · exact Or.inl hinjQ
    · exact Or.inr hconstQ
  · rcases cube_palette_of_structP hpure hstruct a b c with
      hle | ⟨hconstR, -⟩ | ⟨-, hinjR⟩
    · left
      intro u hu v hv _
      by_contra hne
      have h2 : 2 ≤ (cube X a b c).card :=
        Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
      omega
    · exact Or.inr hconstR
    · exact Or.inl hinjR

/-! ## §6 PR 镜像（swap23 搬运 76B3 PQ 满立方） -/

theorem card_filter_image_swap23 (Y : Finset (Sq p q r))
    (P : Sq p r q → Prop) [DecidablePred P] :
    ((Y.image swap23).filter P).card =
      (Y.filter fun y => P (swap23 y)).card := by
  classical
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ swap23_injective

/-- `aCount` 沿 `swap23`：0 轴不变，1/2 轴互换。 -/
theorem aCount_image_swap23_zero (hp : 1 < p)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image swap23).image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  rw [aCount_zero_eq_filter_card hp, aCount_zero_eq_filter_card hp,
    card_filter_image_swap23]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_swap23,
    SquareBatch76B1.lowQ_swap23, SquareBatch76B1.lowR_swap23]
  tauto

theorem aCount_image_swap23_one (hr : 1 < r)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image swap23).image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  rw [aCount_one_eq_filter_card hr, aCount_two_eq_filter_card hr,
    card_filter_image_swap23]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_swap23,
    SquareBatch76B1.lowQ_swap23, SquareBatch76B1.lowR_swap23]
  tauto

theorem aCount_image_swap23_two (hq : 1 < q)
    (Y : Finset (Sq p q r)) :
    SquareStar.aCount ((Y.image swap23).image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  rw [aCount_two_eq_filter_card hq, aCount_one_eq_filter_card hq,
    card_filter_image_swap23]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp only [SquareBatch76B1.lowP_swap23,
    SquareBatch76B1.lowQ_swap23, SquareBatch76B1.lowR_swap23]
  tauto

/-- `cellCount` 低位 filter 特征化（任意标签，1 轴）。 -/
theorem cellCount_one_eq_filter_card (Y : Finset (Sq p q r))
    (a : ZMod q) :
    SquareStar.cellCount (Y.image SquareStar.ePt) 1 a =
      (Y.filter fun y => lowP y = 0 ∧ lowQ y = a.val ∧
        lowR y = 0).card := by
  classical
  unfold SquareStar.cellCount SquareStar.cell
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, h1, hrest⟩
    refine ⟨y, ⟨hyY, ?_, ?_, ?_⟩, rfl⟩
    · have hv := congrArg ZMod.val (hrest 0 (by decide))
      rw [lowZ_ePt_zero_val, ZMod.val_zero] at hv
      exact hv
    · have hv := congrArg ZMod.val h1
      rwa [lowZ_ePt_one_val] at hv
    · have hv := congrArg ZMod.val (hrest 2 (by decide))
      rw [lowZ_ePt_two_val, ZMod.val_zero] at hv
      exact hv
  · rintro ⟨y, ⟨hyY, hP, hQ, hR⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, ?_, ?_⟩
    · apply ZMod.val_injective
      exact (lowZ_ePt_one_val y).trans hQ
    · intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by
        fin_cases j <;> simp
      rcases hjj with rfl | rfl | rfl
      · apply ZMod.val_injective
        rw [lowZ_ePt_zero_val, hP, ZMod.val_zero]
      · exact absurd rfl hj
      · apply ZMod.val_injective
        rw [lowZ_ePt_two_val, hR, ZMod.val_zero]

theorem cellCount_two_eq_filter_card (Y : Finset (Sq p q r))
    (a : ZMod r) :
    SquareStar.cellCount (Y.image SquareStar.ePt) 2 a =
      (Y.filter fun y => lowP y = 0 ∧ lowQ y = 0 ∧
        lowR y = a.val).card := by
  classical
  unfold SquareStar.cellCount SquareStar.cell
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, h2, hrest⟩
    refine ⟨y, ⟨hyY, ?_, ?_, ?_⟩, rfl⟩
    · have hv := congrArg ZMod.val (hrest 0 (by decide))
      rw [lowZ_ePt_zero_val, ZMod.val_zero] at hv
      exact hv
    · have hv := congrArg ZMod.val (hrest 1 (by decide))
      rw [lowZ_ePt_one_val, ZMod.val_zero] at hv
      exact hv
    · have hv := congrArg ZMod.val h2
      rwa [lowZ_ePt_two_val] at hv
  · rintro ⟨y, ⟨hyY, hP, hQ, hR⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, ?_, ?_⟩
    · apply ZMod.val_injective
      exact (lowZ_ePt_two_val y).trans hR
    · intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by
        fin_cases j <;> simp
      rcases hjj with rfl | rfl | rfl
      · apply ZMod.val_injective
        rw [lowZ_ePt_zero_val, hP, ZMod.val_zero]
      · apply ZMod.val_injective
        rw [lowZ_ePt_one_val, hQ, ZMod.val_zero]
      · exact absurd rfl hj

theorem cellCount_zero_eq_filter_card (Y : Finset (Sq p q r))
    (a : ZMod p) :
    SquareStar.cellCount (Y.image SquareStar.ePt) 0 a =
      (Y.filter fun y => lowP y = a.val ∧ lowQ y = 0 ∧
        lowR y = 0).card := by
  classical
  unfold SquareStar.cellCount SquareStar.cell
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, h0, hrest⟩
    refine ⟨y, ⟨hyY, ?_, ?_, ?_⟩, rfl⟩
    · have hv := congrArg ZMod.val h0
      rwa [lowZ_ePt_zero_val] at hv
    · have hv := congrArg ZMod.val (hrest 1 (by decide))
      rw [lowZ_ePt_one_val, ZMod.val_zero] at hv
      exact hv
    · have hv := congrArg ZMod.val (hrest 2 (by decide))
      rw [lowZ_ePt_two_val, ZMod.val_zero] at hv
      exact hv
  · rintro ⟨y, ⟨hyY, hP, hQ, hR⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, ?_, ?_⟩
    · apply ZMod.val_injective
      exact (lowZ_ePt_zero_val y).trans hP
    · intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by
        fin_cases j <;> simp
      rcases hjj with rfl | rfl | rfl
      · exact absurd rfl hj
      · apply ZMod.val_injective
        rw [lowZ_ePt_one_val, hQ, ZMod.val_zero]
      · apply ZMod.val_injective
        rw [lowZ_ePt_two_val, hR, ZMod.val_zero]

/-- `Uniform` 沿 `swap23`：新 0/1/2 轴 = 旧 0/2/1 轴。 -/
theorem uniform_image_swap23_zero (hp : 1 < p)
    {Y : Finset (Sq p q r)}
    (h : SquareStar.Uniform (Y.image SquareStar.ePt) 0) :
    SquareStar.Uniform ((Y.image swap23).image SquareStar.ePt) 0 := by
  intro a ha
  have ha' : (a : ZMod p) ≠ 0 := ha
  calc SquareStar.cellCount ((Y.image swap23).image
        SquareStar.ePt) 0 a
      = ((Y.image swap23).filter fun y => lowP y = a.val ∧
          lowQ y = 0 ∧ lowR y = 0).card :=
        cellCount_zero_eq_filter_card _ _
    _ = (Y.filter fun y => lowP y = a.val ∧ lowQ y = 0 ∧
          lowR y = 0).card := by
        rw [card_filter_image_swap23]
        congr 1
        apply Finset.filter_congr
        intro y _
        simp only [SquareBatch76B1.lowP_swap23,
          SquareBatch76B1.lowQ_swap23, SquareBatch76B1.lowR_swap23]
        tauto
    _ = SquareStar.cellCount (Y.image SquareStar.ePt) 0 a :=
        (cellCount_zero_eq_filter_card Y a).symm
    _ = SquareStar.aCount (Y.image SquareStar.ePt) 0 := h a ha'
    _ = SquareStar.aCount ((Y.image swap23).image
          SquareStar.ePt) 0 :=
        (aCount_image_swap23_zero hp Y).symm

theorem uniform_image_swap23_one (hr : 1 < r)
    {Y : Finset (Sq p q r)}
    (h : SquareStar.Uniform (Y.image SquareStar.ePt) 2) :
    SquareStar.Uniform ((Y.image swap23).image SquareStar.ePt) 1 := by
  intro a ha
  have ha' : (a : ZMod r) ≠ 0 := ha
  calc SquareStar.cellCount ((Y.image swap23).image
        SquareStar.ePt) 1 a
      = ((Y.image swap23).filter fun y => lowP y = 0 ∧
          lowQ y = a.val ∧ lowR y = 0).card :=
        cellCount_one_eq_filter_card _ _
    _ = (Y.filter fun y => lowP y = 0 ∧ lowQ y = 0 ∧
          lowR y = a.val).card := by
        rw [card_filter_image_swap23]
        congr 1
        apply Finset.filter_congr
        intro y _
        simp only [SquareBatch76B1.lowP_swap23,
          SquareBatch76B1.lowQ_swap23, SquareBatch76B1.lowR_swap23]
        tauto
    _ = SquareStar.cellCount (Y.image SquareStar.ePt) 2 a :=
        (cellCount_two_eq_filter_card Y a).symm
    _ = SquareStar.aCount (Y.image SquareStar.ePt) 2 := h a ha'
    _ = SquareStar.aCount ((Y.image swap23).image
          SquareStar.ePt) 1 :=
        (aCount_image_swap23_one hr Y).symm

theorem uniform_image_swap23_two (hq : 1 < q)
    {Y : Finset (Sq p q r)}
    (h : SquareStar.Uniform (Y.image SquareStar.ePt) 1) :
    SquareStar.Uniform ((Y.image swap23).image SquareStar.ePt) 2 := by
  intro a ha
  have ha' : (a : ZMod q) ≠ 0 := ha
  calc SquareStar.cellCount ((Y.image swap23).image
        SquareStar.ePt) 2 a
      = ((Y.image swap23).filter fun y => lowP y = 0 ∧
          lowQ y = 0 ∧ lowR y = a.val).card :=
        cellCount_two_eq_filter_card _ _
    _ = (Y.filter fun y => lowP y = 0 ∧ lowQ y = a.val ∧
          lowR y = 0).card := by
        rw [card_filter_image_swap23]
        congr 1
        apply Finset.filter_congr
        intro y _
        simp only [SquareBatch76B1.lowP_swap23,
          SquareBatch76B1.lowQ_swap23, SquareBatch76B1.lowR_swap23]
        tauto
    _ = SquareStar.cellCount (Y.image SquareStar.ePt) 1 a :=
        (cellCount_one_eq_filter_card Y a).symm
    _ = SquareStar.aCount (Y.image SquareStar.ePt) 1 := h a ha'
    _ = SquareStar.aCount ((Y.image swap23).image
          SquareStar.ePt) 2 :=
        (aCount_image_swap23_two hq Y).symm

/-- 吸收块沿 `swap23` 的像形与基数。 -/
theorem absQ_image_swap23 (Y cR : Finset (Sq p q r)) :
    SquareBatch62B4.absQ (Y.image swap23) (cR.image swap23) =
      (SquareBatch62B4.absR Y cR).image swap23 := by
  unfold SquareBatch62B4.absQ SquareBatch62B4.absR
  rw [SquareBatch54B.armQ_image_swap23, Finset.image_union]

theorem absR_image_swap23 (Y cQ : Finset (Sq p q r)) :
    SquareBatch62B4.absR (Y.image swap23) (cQ.image swap23) =
      (SquareBatch62B4.absQ Y cQ).image swap23 := by
  unfold SquareBatch62B4.absR SquareBatch62B4.absQ
  rw [Finset.image_union]
  congr 1
  ext y'
  simp only [armR, armQ, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    exact ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩

theorem absP_image_swap23 (Y cP : Finset (Sq p q r)) :
    SquareBatch62B4.absP (Y.image swap23) (cP.image swap23) =
      (SquareBatch62B4.absP Y cP).image swap23 := by
  unfold SquareBatch62B4.absP
  rw [SquareBatch54B.armP_image_swap23, Finset.image_union]

/-- 立方顶谓词沿 `swap23` 搬运（单射形）。 -/
theorem inj_top_image_swap23 {X : Finset (Sq p q r)} {a b c : ℕ}
    {f : Sq p r q → ℕ} {g : Sq p q r → ℕ}
    (hfg : ∀ x, f (swap23 x) = g x)
    (h : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      g u = g v → u = v) :
    ∀ u ∈ cube (X.image swap23) a c b,
      ∀ v ∈ cube (X.image swap23) a c b,
        f u = f v → u = v := by
  rw [SquareBatch76B1.cube_image_swap23]
  intro u hu v hv htop
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hv
  rw [hfg, hfg] at htop
  rw [h x hx x' hx' htop]

/-- 立方顶谓词沿 `swap23` 搬运（常数形）。 -/
theorem const_top_image_swap23 {X : Finset (Sq p q r)} {a b c : ℕ}
    {f : Sq p r q → ℕ} {g : Sq p q r → ℕ}
    (hfg : ∀ x, f (swap23 x) = g x)
    (h : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      g u = g v) :
    ∀ u ∈ cube (X.image swap23) a c b,
      ∀ v ∈ cube (X.image swap23) a c b,
        f u = f v := by
  rw [SquareBatch76B1.cube_image_swap23]
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hv
  rw [hfg, hfg]
  exact h x hx x' hx'

/-- **PR 镜像满立方（中心 P 正）**：76B3
`full_PQ_cube_of_centerP_pos` 经 swap23 搬运——
PR 立方满 `r` 且 `z_R = 0`。 -/
theorem full_PR_cube_of_centerP_pos
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : SquareBatch62B4.CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (habsQ : 0 < (SquareBatch62B4.absQ Y cQ).card)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v)
    (hshapeP : ∀ a' : ℕ,
      ∀ u ∈ cube X a' b c, ∀ v ∈ cube X a' b c,
        topP u = topP v → u = v)
    (hzPpos : 0 < cP.card) :
    (cube X a b c).card = r ∧ cR.card = 0 := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hr1 : 1 < r := hr.one_lt
  have h := SquareBatch76B3.full_PQ_cube_of_centerP_pos
    (p := p) (q := r) (r := q)
    hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs)
    (SquareBatch76B1.fullLowStar_image_swap23 hY)
    (SquareBatch76B1.centerAbsorption_image_swap23 habs)
    (uniform_image_swap23_zero hp1 huni0)
    (uniform_image_swap23_one hr1 huni2)
    (uniform_image_swap23_two hq1 huni1)
    (by rw [SquareBatch54B.armP_image_swap23,
      Finset.card_image_of_injective _ swap23_injective,
      aCount_image_swap23_zero hp1]
        exact harmP)
    (by rw [SquareBatch54B.armQ_image_swap23,
      Finset.card_image_of_injective _ swap23_injective,
      aCount_image_swap23_one hr1]
        exact harmR)
    (by rw [aCount_image_swap23_zero hp1]
        exact ha0)
    (by rw [aCount_image_swap23_one hr1]
        exact ha2)
    (by rw [absR_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact habsQ)
    (inj_top_image_swap23 SquareBatch76B1.topP_swap23 hCinjP)
    (inj_top_image_swap23 SquareBatch76B1.topQ_swap23 hCinjR)
    (by rw [SquareBatch76B1.cube_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact hCcard)
    (const_top_image_swap23 SquareBatch76B1.topR_swap23 hCconstQ)
    (fun a' => inj_top_image_swap23
      SquareBatch76B1.topP_swap23 (hshapeP a'))
    (by rw [Finset.card_image_of_injective _ swap23_injective]
        exact hzPpos)
  rw [SquareBatch76B1.cube_image_swap23,
    Finset.card_image_of_injective _ swap23_injective,
    Finset.card_image_of_injective _ swap23_injective] at h
  exact h

/-- **PR 镜像满立方（中心 R 正）**：PR 立方满 `p`
且 `z_P = 0`。 -/
theorem full_PR_cube_of_centerR_pos
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : SquareBatch62B4.CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (habsQ : 0 < (SquareBatch62B4.absQ Y cQ).card)
    (habsR : 0 < (SquareBatch62B4.absR Y cR).card)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v)
    (hshapeRinjP : ∀ c' : ℕ,
      ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
        topP u = topP v → u = v)
    (hshapeR : ∀ c' : ℕ,
      (∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
        topR u = topR v → u = v) ∨
      (∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
        topR u = topR v))
    (hzR : 0 < cR.card) :
    (cube X a b c).card = p ∧ cP.card = 0 := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hr1 : 1 < r := hr.one_lt
  have h := SquareBatch76B3.full_PQ_cube_of_centerQ_pos
    (p := p) (q := r) (r := q)
    hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs)
    (SquareBatch76B1.fullLowStar_image_swap23 hY)
    (SquareBatch76B1.centerAbsorption_image_swap23 habs)
    (uniform_image_swap23_zero hp1 huni0)
    (uniform_image_swap23_one hr1 huni2)
    (uniform_image_swap23_two hq1 huni1)
    (by rw [SquareBatch54B.armP_image_swap23,
      Finset.card_image_of_injective _ swap23_injective,
      aCount_image_swap23_zero hp1]
        exact harmP)
    (by rw [SquareBatch54B.armQ_image_swap23,
      Finset.card_image_of_injective _ swap23_injective,
      aCount_image_swap23_one hr1]
        exact harmR)
    (by rw [aCount_image_swap23_zero hp1]
        exact ha0)
    (by rw [aCount_image_swap23_one hr1]
        exact ha2)
    (by rw [absQ_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact habsR)
    (by rw [absR_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact habsQ)
    (inj_top_image_swap23 SquareBatch76B1.topP_swap23 hCinjP)
    (inj_top_image_swap23 SquareBatch76B1.topQ_swap23 hCinjR)
    (by rw [SquareBatch76B1.cube_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact hCcard)
    (const_top_image_swap23 SquareBatch76B1.topR_swap23 hCconstQ)
    (fun c' => inj_top_image_swap23
      SquareBatch76B1.topP_swap23 (hshapeRinjP c'))
    (fun c' => by
      rcases hshapeR c' with hinj | hconst
      · exact Or.inl (inj_top_image_swap23
          SquareBatch76B1.topQ_swap23 hinj)
      · exact Or.inr (const_top_image_swap23
          SquareBatch76B1.topQ_swap23 hconst))
    (by rw [Finset.card_image_of_injective _ swap23_injective]
        exact hzR)
  rw [SquareBatch76B1.cube_image_swap23,
    Finset.card_image_of_injective _ swap23_injective,
    Finset.card_image_of_injective _ swap23_injective] at h
  exact h

/-- **PR 镜像中心二分**：PR 立方存在时中心 P/R
不能同正。 -/
theorem not_centerP_and_centerR_of_PR_cube
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : SquareBatch62B4.CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (habsQ : 0 < (SquareBatch62B4.absQ Y cQ).card)
    (habsR : 0 < (SquareBatch62B4.absR Y cR).card)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v)
    (hshapeP : ∀ a' : ℕ,
      ∀ u ∈ cube X a' b c, ∀ v ∈ cube X a' b c,
        topP u = topP v → u = v)
    (hshapeRinjP : ∀ c' : ℕ,
      ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
        topP u = topP v → u = v)
    (hshapeR : ∀ c' : ℕ,
      (∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
        topR u = topR v → u = v) ∨
      (∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
        topR u = topR v))
    (hzP : 0 < cP.card) (hzR : 0 < cR.card) :
    False := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hr1 : 1 < r := hr.one_lt
  exact SquareBatch76B3.not_centerP_and_centerQ_of_PQ_cube
    (p := p) (q := r) (r := q)
    hp hr hq hpr hpq (Ne.symm hqr)
    (spectralPair_swap23 hs)
    (SquareBatch76B1.fullLowStar_image_swap23 hY)
    (SquareBatch76B1.centerAbsorption_image_swap23 habs)
    (uniform_image_swap23_zero hp1 huni0)
    (uniform_image_swap23_one hr1 huni2)
    (uniform_image_swap23_two hq1 huni1)
    (by rw [SquareBatch54B.armP_image_swap23,
      Finset.card_image_of_injective _ swap23_injective,
      aCount_image_swap23_zero hp1]
        exact harmP)
    (by rw [SquareBatch54B.armQ_image_swap23,
      Finset.card_image_of_injective _ swap23_injective,
      aCount_image_swap23_one hr1]
        exact harmR)
    (by rw [aCount_image_swap23_zero hp1]
        exact ha0)
    (by rw [aCount_image_swap23_one hr1]
        exact ha2)
    (by rw [absQ_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact habsR)
    (by rw [absR_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact habsQ)
    (inj_top_image_swap23 SquareBatch76B1.topP_swap23 hCinjP)
    (inj_top_image_swap23 SquareBatch76B1.topQ_swap23 hCinjR)
    (by rw [SquareBatch76B1.cube_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
        exact hCcard)
    (const_top_image_swap23 SquareBatch76B1.topR_swap23 hCconstQ)
    (fun a' => inj_top_image_swap23
      SquareBatch76B1.topP_swap23 (hshapeP a'))
    (fun c' => inj_top_image_swap23
      SquareBatch76B1.topP_swap23 (hshapeRinjP c'))
    (fun c' => by
      rcases hshapeR c' with hinj | hconst
      · exact Or.inl (inj_top_image_swap23
          SquareBatch76B1.topQ_swap23 hinj)
      · exact Or.inr (const_top_image_swap23
          SquareBatch76B1.topQ_swap23 hconst))
    (by rw [Finset.card_image_of_injective _ swap23_injective]
        exact hzP)
    (by rw [Finset.card_image_of_injective _ swap23_injective]
        exact hzR)

/-! ## §7 binary swap PR 镜像、线压缩 rank=trace、
中心轴满立方传播 -/

/-- **binary 无序交换 PR 镜像**（`k = 2`，邻立方沿
Q 边）：匹配方程退化为 `p c0 = r d0`。76B3
`same_PQ_binary_swap` 经 swap23 搬运。 -/
theorem same_PR_binary_swap
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : SquareBatch62B4.CenterAbsorption Y cP cQ cR)
    {a b c b' : ℕ} (hb' : b' ≠ b)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hCcard : (cube X a b c).card = 2)
    (hCconstQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v)
    {z tP tR : Sq p q r} (hz : z ∈ cube X a b' c)
    (htP : tP ∈ cube X a b c) (htR : tR ∈ cube X a b c)
    (htPmatch : topP tP = topP z)
    (htRmatch : topR tR = topR z)
    (htPne : tP ≠ tR) :
    ∃ c0 d0 : ℂ, p * c0 = r * d0 ∧
      ∀ (w : Sq p q r → ℂ),
        (∀ t ∈ X, t ∉ cube X a b c → w t = 0) →
        (∑ t ∈ cube X a b c, w t = 0) →
        ∀ z' ∈ cube X a b' c,
          p * c0 * ∑ t ∈ cube X a b c,
              (if topP t = topP z' then w t else 0) +
            r * d0 * ∑ t ∈ cube X a b c,
              (if topR t = topR z' then w t else 0) = 0 := by
  classical
  have hz' : swap23 z ∈ cube (X.image swap23) a c b' := by
    rw [SquareBatch76B1.cube_image_swap23]
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have htP' : swap23 tP ∈ cube (X.image swap23) a c b := by
    rw [SquareBatch76B1.cube_image_swap23]
    exact Finset.mem_image.mpr ⟨tP, htP, rfl⟩
  have htR' : swap23 tR ∈ cube (X.image swap23) a c b := by
    rw [SquareBatch76B1.cube_image_swap23]
    exact Finset.mem_image.mpr ⟨tR, htR, rfl⟩
  have hCcard' : (cube (X.image swap23) a c b).card = 2 := by
    rw [SquareBatch76B1.cube_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
    exact hCcard
  have htPmatch' : topP (swap23 tP) = topP (swap23 z) := by
    rw [SquareBatch76B1.topP_swap23, SquareBatch76B1.topP_swap23]
    exact htPmatch
  have htRmatch' : topQ (swap23 tR) = topQ (swap23 z) := by
    rw [SquareBatch76B1.topQ_swap23, SquareBatch76B1.topQ_swap23]
    exact htRmatch
  obtain ⟨c0, d0, hswap, hmatch⟩ :=
    SquareBatch76B3.same_PQ_binary_swap
      (p := p) (q := r) (r := q)
      hp hr hq hpr hpq (Ne.symm hqr)
      (spectralPair_swap23 hs)
      (SquareBatch76B1.fullLowStar_image_swap23 hY)
      (SquareBatch76B1.centerAbsorption_image_swap23 habs)
      hb'
      (inj_top_image_swap23 SquareBatch76B1.topP_swap23 hCinjP)
      (inj_top_image_swap23 SquareBatch76B1.topQ_swap23 hCinjR)
      hCcard'
      (const_top_image_swap23 SquareBatch76B1.topR_swap23
        hCconstQ)
      hz' htP' htR'
      htPmatch' htRmatch'
      (fun he => htPne (swap23_injective he))
  refine ⟨c0, d0, hswap, fun w hsupp hsum z' hz' => ?_⟩
  have hsum_image : ∀ (f : Sq p r q → ℂ),
      ∑ t ∈ cube (X.image swap23) a c b, f t =
        ∑ t ∈ cube X a b c, f (swap23 t) := by
    intro f
    rw [SquareBatch76B1.cube_image_swap23,
      Finset.sum_image (fun x _ y _ h => swap23_injective h)]
  have hz'' : swap23 z' ∈ cube (X.image swap23) a c b' := by
    rw [SquareBatch76B1.cube_image_swap23]
    exact Finset.mem_image.mpr ⟨z', hz', rfl⟩
  have h := hmatch (fun u => w (swap23 u))
    (by
      intro t ht htC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      apply hsupp x hx
      intro hxC
      apply htC
      rw [SquareBatch76B1.cube_image_swap23]
      exact Finset.mem_image.mpr ⟨x, hxC, rfl⟩)
    (by
      rw [hsum_image]
      simp only [SquareBatch76B1.swap23_swap23]
      exact hsum)
    (swap23 z') hz''
  rw [hsum_image, hsum_image] at h
  simp only [SquareBatch76B1.topP_swap23,
    SquareBatch76B1.topQ_swap23, SquareBatch76B1.swap23_swap23] at h
  exact h

/-- **物理线模压缩 rank = trace**：源块 `A ⊆ Y` 的入口
矩阵限制在实际线集 `S ⊆ X` 上，off-line 耦合消失时
限制矩阵幂等，故秩 = 迹 `= |S|·|A|/N`（整数形
`N · rank = |S| · |A|`）。模式识别（限制矩阵 =
76B1 mode 矩阵、秩 `= min m d`）为登记残余；
聚合 off-line 消失本身不给单模式保持，须与
`same_PQ/PR_binary_swap` 的 palette 限制合用。 -/
theorem entry_restrict_rank_trace {X Y A S : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hA : A ⊆ Y) (hS : S ⊆ X)
    (hoff : ∀ x ∈ S, ∀ z ∈ X, z ∉ S →
      SquareBatch58B2.entry X A x z = 0) :
    X.card * (Matrix.of fun x z : S =>
        SquareBatch58B2.entry X A x z).rank =
      S.card * A.card := by
  classical
  set M : Matrix S S ℂ := Matrix.of fun x z : S =>
    SquareBatch58B2.entry X A x z with hM
  have hidem : IsIdempotentElem (Matrix.toLin' M) := by
    show Matrix.toLin' M * Matrix.toLin' M = Matrix.toLin' M
    rw [show Matrix.toLin' M * Matrix.toLin' M
        = Matrix.toLin' M ∘ₗ Matrix.toLin' M from rfl,
      ← Matrix.toLin'_mul]
    congr 1
    ext x z
    simp only [hM, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_coe_sort S
      (fun w => SquareBatch58B2.entry X A x w *
        SquareBatch58B2.entry X A w z)]
    exact SquareBatch75B7.entry_restrict_idempotent
      hs hX hA hS hoff x.2 z.2
  have htrace : Matrix.trace M =
      ((Matrix.rank M : ℕ) : ℂ) := by
    rw [← Matrix.trace_toLin'_eq]
    exact LinearMap.IsProj.trace
      (LinearMap.IsIdempotentElem.isProj_range _ hidem)
  have hdiag : Matrix.trace M =
      (S.card : ℂ) * A.card / X.card := by
    rw [Matrix.trace]
    simp only [Matrix.diag, hM, Matrix.of_apply]
    rw [Finset.sum_coe_sort S
      (fun x => SquareBatch58B2.entry X A x x)]
    exact SquareBatch75B7.entry_restrict_trace hS
  rw [hdiag] at htrace
  by_cases hX0 : X.card = 0
  · have hS0 : S.card = 0 :=
      Nat.eq_zero_of_le_zero (hX0 ▸ Finset.card_le_card hS)
    rw [hX0, hS0]; simp
  · have hNc : (X.card : ℂ) ≠ 0 := by exact_mod_cast hX0
    have hmul : ((S.card * A.card : ℕ) : ℂ) =
        ((X.card * Matrix.rank M : ℕ) : ℂ) := by
      field_simp at htrace
      push_cast at htrace ⊢
      linear_combination htrace
    have hmul_nat : S.card * A.card = X.card * Matrix.rank M := by
      exact_mod_cast hmul
    exact hmul_nat.symm

/-- **中心轴满立方传播三分**（公共 P，两型立方皆
存在且形状已备）：中心质量恰落一轴——
P 轴时 PQ 立方满 `q`、PR 立方满 `r`、另两中心块空；
Q 轴时 PQ 立方满 `p` 且 `z_P = 0`；R 轴镜像。 -/
theorem center_axis_propagation
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : SquareBatch62B4.CenterAbsorption Y cP cQ cR)
    (hcenter : 0 < (centerCube Y).card)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (habsQ : 0 < (SquareBatch62B4.absQ Y cQ).card)
    (habsR : 0 < (SquareBatch62B4.absR Y cR).card)
    {a b c a' b' c' : ℕ}
    (hPQinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hPQinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hPQcard : 2 ≤ (cube X a b c).card)
    (hPQconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (hPRinjP : ∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
      topP u = topP v → u = v)
    (hPRinjR : ∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
      topR u = topR v → u = v)
    (hPRcard : 2 ≤ (cube X a' b' c').card)
    (hPRconstQ : ∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
      topQ u = topQ v)
    (hshapeP : ∀ x : ℕ,
      ∀ u ∈ cube X x b c, ∀ v ∈ cube X x b c,
        topP u = topP v → u = v)
    (hshapeP' : ∀ x : ℕ,
      ∀ u ∈ cube X x b' c', ∀ v ∈ cube X x b' c',
        topP u = topP v → u = v)
    (hshapeQinjP : ∀ y : ℕ,
      ∀ u ∈ cube X a y c, ∀ v ∈ cube X a y c,
        topP u = topP v → u = v)
    (hshapeQ : ∀ y : ℕ,
      (∀ u ∈ cube X a y c, ∀ v ∈ cube X a y c,
        topQ u = topQ v → u = v) ∨
      (∀ u ∈ cube X a y c, ∀ v ∈ cube X a y c,
        topQ u = topQ v))
    (hshapeRinjP : ∀ z : ℕ,
      ∀ u ∈ cube X a' b' z, ∀ v ∈ cube X a' b' z,
        topP u = topP v → u = v)
    (hshapeR : ∀ z : ℕ,
      (∀ u ∈ cube X a' b' z, ∀ v ∈ cube X a' b' z,
        topR u = topR v → u = v) ∨
      (∀ u ∈ cube X a' b' z, ∀ v ∈ cube X a' b' z,
        topR u = topR v)) :
    (0 < cP.card ∧ cQ.card = 0 ∧ cR.card = 0 ∧
      (cube X a b c).card = q ∧
      (cube X a' b' c').card = r) ∨
    (0 < cQ.card ∧ cP.card = 0 ∧
      (cube X a b c).card = p) ∨
    (0 < cR.card ∧ cP.card = 0 ∧
      (cube X a' b' c').card = p) := by
  have hsome : 0 < cP.card ∨ 0 < cQ.card ∨ 0 < cR.card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have e1 : cP = ∅ := Finset.card_eq_zero.mp (by omega)
    have e2 : cQ = ∅ := Finset.card_eq_zero.mp (by omega)
    have e3 : cR = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [e1, e2, e3] at habs
    have hunion := habs.hunion
    simp at hunion
    rw [← hunion] at hcenter
    simp at hcenter
  rcases hsome with hzP | hzQ | hzR
  · have hPQ := SquareBatch76B3.full_PQ_cube_of_centerP_pos
      hp hq hr hpq hpr hqr hs hY habs huni0 huni1 huni2
      harmP harmQ ha0 ha1 habsR hPQinjP hPQinjQ hPQcard
      hPQconstR hshapeP hzP
    have hPR := full_PR_cube_of_centerP_pos
      hp hq hr hpq hpr hqr hs hY habs huni0 huni1 huni2
      harmP harmR ha0 ha2 habsQ hPRinjP hPRinjR hPRcard
      hPRconstQ hshapeP' hzP
    exact Or.inl ⟨hzP, hPQ.2, hPR.2, hPQ.1, hPR.1⟩
  · have hPQ := SquareBatch76B3.full_PQ_cube_of_centerQ_pos
      hp hq hr hpq hpr hqr hs hY habs huni0 huni1 huni2
      harmP harmQ ha0 ha1 habsQ habsR hPQinjP hPQinjQ hPQcard
      hPQconstR hshapeQinjP hshapeQ hzQ
    exact Or.inr (Or.inl ⟨hzQ, hPQ.2, hPQ.1⟩)
  · have hPR := full_PR_cube_of_centerR_pos
      hp hq hr hpq hpr hqr hs hY habs huni0 huni1 huni2
      harmP harmR ha0 ha2 habsQ habsR hPRinjP hPRinjR hPRcard
      hPRconstQ hshapeRinjP hshapeR hzR
    exact Or.inr (Or.inr ⟨hzR, hPR.2, hPR.1⟩)

/-! ## 回归（真调用）与残余登记 -/

/-- 回归：aCount 搬运在 `(2,3,5)` 真调用。 -/
example {Y : Finset (Sq 2 3 5)} :
    SquareStar.aCount ((Y.image rotate).image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
  aCount_image_rotate_zero (by norm_num) Y

/-- 回归：邻立方形状在 `(2,3,5)` 真调用。 -/
example {X : Finset (Sq 2 3 5)} (hpure : ¬ PureTopP X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        x ≠ x' → topP x ≠ topP x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
          topQ x = topQ x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
          topR x = topR x')) ∧
      (cube X a b c).card ≤ 2) :
    ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v) ∨
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) :=
  (neighbour_shape_of_structP hpure hstruct).2.2

/-!
### 残余登记（精确，不冒充闭合）

* `TwoType221Core11` **未无条件闭合**。本文件把三支
  数值包归约到单支 hB3P（§3 搬运 + §4 组装
  `twoType221Core11_of_hB3P`），并补齐 76B3 残余
  2（PR 镜像满立方/中心二分 §6、binary swap 镜像
  §7）与残余 1 的邻立方形状导出（§5，由核心
  `hstruct` 支1；hB3P 本体无 hstruct 输入，形状须
  从谱假设经 note-221 §1 局部投影另导）。
* hB3P 本体残余（公共 P、01+02 ⇒ 五选一数值包）：
  (i) §1 全立方传播：每非空立方恰一型且大小 =
  较小活跃素数、较小轴中心质量零——现只有形状已备
  时的满立方/中心轴三分（§7 `center_axis_propagation`），
  立方大小下界（单点立方排除）与型识别未从
  `Peeled221Hyps` 导出；
  (ii) 单模式线保持：聚合 off-line 消失（跨型耦合
  76B3 + palette 分组/binary 交换）到单源模式 `s`
  投影保线未证；线限制 rank=trace 已备
  （§7 `entry_restrict_rank_trace`，整数形），
  限制矩阵与 76B1 mode 矩阵的识别（秩 `min m d`、
  源标签数 `d`、满线 `d≥2⇒m=` 活跃素数）未接；
  (iii) 三排序数值包组装：最小支 `a₀=p∧N=p²m`、
  最大支整除、中间支迹方程 + 中心界，未由
  (i)(ii) 组装。
* 纸稿大缺口不硬上：以上 (i) 的 §1 局部投影特征值
  论证（αI+βJ 局部形 + 幂等排除单点/非满立方）
  是 hB3P 的最小卡点。
-/

#check @aCount_image_rotate_zero
#check @hB3Q_of_hB3P
#check @hB3R_of_hB3P
#check @twoType221Core11_of_hB3P
#check @neighbour_shape_of_structP
#check @full_PR_cube_of_centerP_pos
#check @full_PR_cube_of_centerR_pos
#check @not_centerP_and_centerR_of_PR_cube
#check @same_PR_binary_swap
#check @entry_restrict_rank_trace
#check @center_axis_propagation

#print axioms aCount_zero_eq_filter_card
#print axioms aCount_image_rotate_zero
#print axioms aCount_image_rotate2_zero
#print axioms aCount_image_swap23_one
#print axioms uniform_image_swap23_one
#print axioms pairType02_image_rotate_of_pair01
#print axioms peeled221Hyps_image_rotate2
#print axioms hB3Q_of_hB3P
#print axioms hB3R_of_hB3P
#print axioms twoType221Core11_of_hB3P
#print axioms cube_palette_of_structP
#print axioms neighbour_shape_of_structP
#print axioms full_PR_cube_of_centerP_pos
#print axioms full_PR_cube_of_centerR_pos
#print axioms not_centerP_and_centerR_of_PR_cube
#print axioms same_PR_binary_swap
#print axioms entry_restrict_rank_trace
#print axioms center_axis_propagation

end PaqBRC.SquareBatch77B3
