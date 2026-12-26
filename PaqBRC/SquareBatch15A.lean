module

public import PaqBRC.SquareBatch14A
public import PaqBRC.SquareMissing

@[expose] public section

/-!
# 三平方 batch15：原 missing 几何的真实零族与双岸普通铺砌

消费交接 commit `21ab5c2`（13:03 节）。环境同 `SquareMissing`：
`Amb q r t = C_{q²} × C_{r²} × C_{t²}`，`q r t` 两两不同素数，
真谱对 `(X, Y)`，源岸 `Y` 缺一个最低 `t` 标签。只接原 missing，
不把主动 period 当被动；不引入 FKMS 或新的共同补集供给。

## 轴向审计（先说清，避免错接镜像）

* `rowZeroFamily_one_of_missing`：由原真谱对与缺低标签假设，用
  `SquareMissing.oldBin_zero_of_low_ne` /
  `oldBin_zero_of_low_eq_highNat_ne` 证
  `ReflectTrue.RowZeroFamily (B := 1) 1 X Y`。此处 `d = 1`：
  数据 `X` 删顶位（保留低位），源 `Y` 删低位（保留高位）；
  实际 child `child 1 Y v τ` 仅 `v = 0` 时非空且恰为原
  `low = τ` 桶（`child_one_eq`），`τ ≥ t` 时同为空。
* 镜像 `DeleteSupply.colZeroFamily_of_rowZeroFamily_mirror`
  （`d = 0`、互换两岸）由上条给出
  `ReflectTrue.ColZeroFamily (B := 1) 0 Y X`。
* **精确缺口**：互换 `X, Y`、`d = 0` 后
  `SquareBatch14A.passive_lift_of_li_t2` 的实质输入是
  `RowZeroFamily (B := 1) 0 Y X`（它经
  `InactiveCarry.injOn_shiftedPoint` 供给变体单射性），而
  `ColZeroFamily 0 Y X` 在该定理里是未用参数 `_hB`。
  `RowZeroFamily 0 Y X` 与 `ColZeroFamily 1 X Y` 互为镜像，
  **不能**由 `RowZeroFamily 1 X Y` 经现有镜像定理推出：
  前者要求对低标签不同的 `y₁, y₂ ∈ Y`，`X` 按第三坐标
  精确值 `(low, high)` 分桶的 Gram 子和逐桶为零；现有
  `oldBin_*` 只给 `Y` 按低标签分桶的子和为零
  （`CoarseChar.restricted_gram` 在互换角色时也只给按
  `low` 分桶、即对 `high` 求和后的子和为零）。故本文件
  不声称 `RowZeroFamily 0 Y X`。
* 绕行不改原题：`passive_lift_of_li_t2` 消费
  `RowZeroFamily 0 Y X` 的唯一途径是变体单射性
  `∀ σ, Set.InjOn (shiftedPoint 0 σ) Y`。而变体恰是原
  `sourceMap` 逐标签高位平移（`shiftedVariant_zero_eq`，
  固定对岸为 `dataMap X`），其单射性已由
  `SquareMissing.square_missing_reduction` 的 `source_inj`
  无条件给出。故本文件以单射性为输入重述同一回提组装
  （`passive_lift_of_inj`，证明体与 batch14 全链相同：
  `common_complement_of_li_t2` + 13E 第 3 步 carry 回提），
  再以 missing 几何的真实单射性实例化。变体铺砌由已接
  小包 v2（`SquareBatch13A.tilesG_fst_of_isSpectralPair`）
  给；另一岸 `X` 沿旧商 `dataMap` 全纤维原像回提
  （`SquareMissing.tilesWith_data_preimage`）。本文件
  （15A）把变体铺砌与数据岸约化铺砌留作显式输入；
  `SquareBatch15B` 以已接小包 v2 无条件供给之并给出
  最终双岸定理与 `t = 2` 验收例。

## 残余

唯一显式未证 Prop：`SquareBatch13E.LiT2Input (p := t) (B := 1)
0 Y`（低阶 `C_{q²} × C_{r²} × C_t` 中每个变体真铺砌 ⇒
`FiniteT2'`），不在本轮啃全篇 Li。不标三平方顶层/双向过
Lean；结论只是保留原 missing 条件的双岸普通铺砌。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch15A

open Finset
open PaqBRC.SquareMissing
open PaqBRC.InactiveCarry

variable {q r t : ℕ} [NeZero q] [NeZero r] [NeZero t]

/-! ## 1. child 的实际形状与 `RowZeroFamily 1 X Y` -/

/-- `ReflectTrue.low 0` 恒为 `0`（`val % t^0 = val % 1`）。 -/
theorem reflectLow_zero (y : Amb q r t) :
    ReflectTrue.low (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1) 0 y = 0 := by
  show y.2.2.val % t ^ 0 = 0
  rw [pow_zero, Nat.mod_one]

/-- `ReflectTrue.dig 0` 恰是原最低 `t` 标签 `SquareMissing.low`。 -/
theorem reflectDig_zero (y : Amb q r t) :
    ReflectTrue.dig (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1) 0 y
      = SquareMissing.low y := by
  simp [ReflectTrue.dig, ReflectDigit.digitAt, SquareMissing.low]

/-- `ReflectTrue.low 1` 恰是原最低 `t` 标签。 -/
theorem reflectLow_one (x : Amb q r t) :
    ReflectTrue.low (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1) 1 x
      = SquareMissing.low x := by
  simp [ReflectTrue.low, SquareMissing.low]

/-- `ReflectTrue.dig 1` 恰是原高位数字 `val / t`。 -/
theorem reflectDig_one (x : Amb q r t) :
    ReflectTrue.dig (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1) 1 x
      = x.2.2.val / t := by
  have hlt : x.2.2.val / t < t := SquareMissing.highNat_lt x
  simp [ReflectTrue.dig, ReflectDigit.digitAt, Nat.mod_eq_of_lt hlt]

/-- **实际 child 形状**：`d = 1, B = 1` 时
`child 1 Y v τ` 仅 `v = 0` 时可能非空，且恰为原
`low = τ` 桶；`v ≠ 0` 时为空。 -/
theorem child_one_eq (Y : Finset (Amb q r t)) (v τ : ℕ) :
    ReflectTrue.child (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1) 1 Y v τ
      = if v = 0 then Y.filter (fun y => SquareMissing.low y = τ)
        else ∅ := by
  by_cases hv : v = 0
  · rw [if_pos hv]
    ext y
    simp only [ReflectTrue.child, Finset.mem_filter, hv]
    constructor
    · rintro ⟨hy, -, hdig⟩
      exact ⟨hy, by rw [← reflectDig_zero y]; exact hdig⟩
    · rintro ⟨hy, hlow⟩
      refine ⟨hy, ?_, ?_⟩
      · show ReflectTrue.low (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1)
            (1 - 1) y = 0
        exact reflectLow_zero y
      · show ReflectTrue.dig (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1)
            (1 - 1) y = τ
        rw [reflectDig_zero y]; exact hlow
  · rw [if_neg hv]
    ext y
    simp only [ReflectTrue.child, Finset.mem_filter, Finset.notMem_empty,
      iff_false]
    rintro ⟨-, hlow, -⟩
    apply hv
    have h0 : ReflectTrue.low (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1)
        (1 - 1) y = 0 := reflectLow_zero y
    rw [hlow] at h0
    exact h0

/-- **原 missing 几何的真实行零族**：真谱对 + `Y` 缺一最低
`t` 标签 ⇒ `RowZeroFamily (B := 1) 1 X Y`。两行
`(low₁, dig₁) = (low, highNat)` 不同分两案：低标签不同用
`oldBin_zero_of_low_ne`（`τ ≥ t` 时桶为空）；低标签相同、
高位不同用 `oldBin_zero_of_low_eq_highNat_ne`（缺标签假设
在此案消费）。 -/
theorem rowZeroFamily_one_of_missing (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b) :
    ReflectTrue.RowZeroFamily (p := t) (m := q ^ 2) (k := r ^ 2)
      (B := 1) 1 X Y := by
  classical
  intro x₁ hx₁ x₂ hx₂ hne hpair v τ
  rw [child_one_eq]
  by_cases hv : v = 0
  · rw [if_pos hv]
    have hc : t.Coprime ((q ^ 2) * (r ^ 2)) :=
      SquareMissing.coprime_t_of_distinct ht hq hr htq htr
    by_cases hlow : SquareMissing.low x₁ ≠ SquareMissing.low x₂
    · by_cases hτ : τ < t
      · exact SquareMissing.oldBin_zero_of_low_ne ht hc hs hx₁ hx₂ hne
          hlow hτ
      · have hempty : Y.filter (fun y => SquareMissing.low y = τ) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro y hy
          have h := (Finset.mem_filter.mp hy).2
          exact hτ (h ▸ SquareMissing.low_lt y)
        rw [hempty]; simp
    · push_neg at hlow
      have hhigh : x₁.2.2.val / t ≠ x₂.2.2.val / t := by
        intro he
        apply hpair
        rw [reflectLow_one, reflectLow_one, reflectDig_one,
          reflectDig_one, hlow, he]
      exact SquareMissing.oldBin_zero_of_low_eq_highNat_ne ht hc hs miss
        hx₁ hx₂ hlow hhigh τ
  · rw [if_neg hv]; simp

/-- **列零族（镜像，轴向核对后）**：互换两岸、`d = 0` 时
`DeleteSupply.colZeroFamily_of_rowZeroFamily_mirror` 由
`RowZeroFamily 1 X Y` 给 `ColZeroFamily (B := 1) 0 Y X`。
注意这不是 `passive_lift_of_li_t2` 在互换后实质消费的
`RowZeroFamily 0 Y X`（见文件头轴向审计）。 -/
theorem colZeroFamily_zero_swap_of_missing (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b) :
    ReflectTrue.ColZeroFamily (p := t) (m := q ^ 2) (k := r ^ 2)
      (B := 1) 0 Y X :=
  DeleteSupply.colZeroFamily_of_rowZeroFamily_mirror (B := 1) (d := 0)
    (by norm_num)
    (rowZeroFamily_one_of_missing ht hq hr htq htr hs miss)

/-! ## 2. 变体 = 原 `sourceMap` 逐标签高位平移 -/

/-- 平移函数 `σ` 在 `d = 0` 时对应的原 `sourceMap` 合法平移：
第 `b` 个低标签的高位平移量为 `σ 0 b`（`low₀ = 0`、
`dig₀ = low`）。 -/
def shiftOfSigma (σ : ℕ → ℕ → ℕ) : ℕ → ZMod t :=
  fun b => ((σ 0 b : ℕ) : ZMod t)

/-- `redEquivCrt` 的第三轴 cast（`ZMod t ≃+ ZMod (t^1)`，与
batch13A 同一 cast，此处自备以免 15A 依赖小包闭包）：
`Red q r t → C_{q²} × C_{r²} × C_{t^1}`，前两轴恒等。 -/
def redCast (q r t : ℕ) :
    Red q r t ≃+ ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod (t ^ 1) :=
  (AddEquiv.refl _).prodCongr
    ((AddEquiv.refl _).prodCongr
      (ZMod.ringEquivCongr (pow_one t).symm).toAddEquiv)

theorem redCast_apply (x : Red q r t) :
    redCast q r t x =
      (x.1, x.2.1, ZMod.ringEquivCongr (pow_one t).symm x.2.2) :=
  rfl

/-- **变体点识别**：`shiftedPoint 0 σ y`（删低位 + 按
`(low₀, dig₀) = (0, low y)` 平移）恰为原
`sourceMap (shiftOfSigma σ) y`（保留高位 + 按低标签平移）
经第三轴 cast。固定对岸同理为 `dataMap X`（删顶位保留
低位）。 -/
theorem shiftedPoint_zero_eq (σ : ℕ → ℕ → ℕ) (y : Amb q r t) :
    InactiveCarry.shiftedPoint (p := t) (m := q ^ 2) (k := r ^ 2)
        (B := 1) 0 σ y
      = redCast q r t (sourceMap (shiftOfSigma σ) y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [InactiveCarry.shiftedPoint, ReflectDigit.deleteAxis,
      redCast_apply, sourceMap]
  · simp [InactiveCarry.shiftedPoint, ReflectDigit.deleteAxis,
      redCast_apply, sourceMap]
  show (ReflectDigit.deleteAxis (p := t) (m := q ^ 2) (k := r ^ 2)
        (B := 1) 0 y).2.2
      + ((σ (ReflectTrue.low (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1)
            0 y)
          (ReflectTrue.dig (p := t) (m := q ^ 2) (k := r ^ 2) (B := 1)
            0 y) * t ^ 0 : ℕ) : ZMod (t ^ 1))
    = ZMod.ringEquivCongr (pow_one t).symm
        (sourceMap (shiftOfSigma σ) y).2.2
  rw [reflectLow_zero, reflectDig_zero]
  have hdel : (ReflectDigit.deleteAxis (p := t) (m := q ^ 2)
        (k := r ^ 2) (B := 1) 0 y).2.2
      = ((y.2.2.val / t : ℕ) : ZMod (t ^ 1)) := by
    show ReflectDigit.deleteDigit (p := t) (n := 1) 0 y.2.2 = _
    unfold ReflectDigit.deleteDigit ReflectDigit.deleteDigitNat
    simp [Nat.mod_one]
  rw [hdel]
  show ((y.2.2.val / t : ℕ) : ZMod (t ^ 1))
      + ((σ 0 (SquareMissing.low y) * t ^ 0 : ℕ) : ZMod (t ^ 1))
    = ZMod.ringEquivCongr (pow_one t).symm
        (high y + shiftOfSigma σ (SquareMissing.low y))
  unfold high shiftOfSigma
  rw [pow_zero, mul_one, ← Nat.cast_add, ← Nat.cast_add, map_natCast]

/-- **变体集识别**：`shiftedVariant 0 σ Y` 恰为原
`Y.image (sourceMap (shiftOfSigma σ))` 经第三轴 cast。 -/
theorem shiftedVariant_zero_eq (σ : ℕ → ℕ → ℕ)
    (Y : Finset (Amb q r t)) :
    InactiveCarry.shiftedVariant (p := t) (m := q ^ 2) (k := r ^ 2)
        (B := 1) 0 σ Y
      = (Y.image (sourceMap (shiftOfSigma σ))).image (redCast q r t) := by
  unfold InactiveCarry.shiftedVariant
  rw [Finset.image_image]
  apply Finset.image_congr
  intro y _
  exact shiftedPoint_zero_eq σ y

/-- **变体单射性（missing 几何真实供给）**：由变体识别 +
`square_missing_reduction` 的 `source_inj`。这正是
`passive_lift_of_li_t2` 互换后经 `RowZeroFamily 0 Y X`
消费的唯一后果（见文件头轴向审计），此处不经零族、
不把零族当输入。 -/
theorem injOn_shiftedPoint_zero_of_missing (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b)
    (σ : ℕ → ℕ → ℕ) :
    Set.InjOn (InactiveCarry.shiftedPoint (p := t) (m := q ^ 2)
      (k := r ^ 2) (B := 1) 0 σ) (↑Y : Set (Amb q r t)) := by
  have red := SquareMissing.square_missing_reduction ht hq hr htq htr
    hs miss
  intro y hy y' hy' h
  rw [shiftedPoint_zero_eq, shiftedPoint_zero_eq] at h
  exact red.source_inj (shiftOfSigma σ) hy hy'
    ((redCast q r t).injective h)

/-! ## 3. 以单射性为输入的被动回提（batch14 全链同体） -/

/-- **被动回提（单射性版）**：与
`SquareBatch14A.passive_lift_of_li_t2` 结论与证明体相同
（共同数字补集 `common_complement_of_li_t2` + 13E 第 3 步
carry 回提 `step3_lift_of_common_complement`），只是把
`RowZeroFamily d X Y`（其唯一消费点是经
`injOn_shiftedPoint` 给变体单射性；`ColZeroFamily` 在
batch14 全链中为未用参数）换成变体单射性本身。显式残余
仍只有 `LiT2Input`。 -/
theorem passive_lift_of_inj {q r p a b B d : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hqr : q ≠ r) (hqp : q ≠ p) (hrp : r ≠ p) (hd : d ≤ B)
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (hinj : ∀ σ : ℕ → ℕ → ℕ,
      Set.InjOn (InactiveCarry.shiftedPoint (p := p) (m := q ^ a)
        (k := r ^ b) (B := B) d σ)
        (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))))
    (htiles : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (InactiveCarry.shiftedVariant (p := p) (m := q ^ a)
          (k := r ^ b) (B := B) d σ X))
    (hLi : SquareBatch13E.LiT2Input (p := p) (B := B) d X) :
    ∀ z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)),
      ∃! w : X × {u : ZMod (q ^ a) × ZMod (r ^ b)
          × ZMod (p ^ (B + 1)) //
          ReflectDigit.deleteAxis d u
            ∈ SquareBatch14A.commonComplementF d X
              (InactiveCarry.forcedMarks d X B)},
        w.1.val + w.2.val = z :=
  SquareBatch13E.step3_lift_of_common_complement hd hinj
    (SquareBatch14A.common_complement_of_li_t2 hq hr hp hqr hqp hrp hd
      hinj htiles hLi)

/-! ## 4. missing 双岸普通铺砌（变体/数据岸铺砌为显式输入） -/

/-- **原 missing 双岸普通铺砌**：保留原 missing 条件。
输入：真谱对、`Y` 缺低标签、每变体真铺砌（15B 由小包
v2 供给）、数据岸约化 `X.image dataMap` 真铺砌（15B 同
由小包 v2 供给）、最小真实 `LiT2Input`（显式残余）。
源岸 `Y` 经互换 `X, Y`、`d = 0` 的被动回提（变体 =
`sourceMap` 逐标签高位平移、单射性由 missing 几何给）；
数据岸 `X` 沿旧商 `dataMap` 全纤维原像回提。不引入
FKMS 或新的共同补集供给。 -/
theorem tiles_both_of_missing_li_of_variant_tiles
    (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b)
    (htilesVariant : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := q) (q := r) (r := t) (A := 2) (B := 2) (C := 1)
        (InactiveCarry.shiftedVariant (p := t) (m := q ^ 2)
          (k := r ^ 2) (B := 1) 0 σ Y))
    (htilesData : TilesG (X.image dataMap))
    (hLi : SquareBatch13E.LiT2Input (p := t) (B := 1)
      (q := q) (r := r) (a := 2) (b := 2) 0 Y) :
    TilesG X ∧ TilesG Y
      ∧ ∀ z : Amb q r t,
        ∃! w : Y × {u : Amb q r t //
            ReflectDigit.deleteAxis (p := t) (m := q ^ 2) (k := r ^ 2)
                (B := 1) 0 u
              ∈ SquareBatch14A.commonComplementF (q := q) (r := r)
                  (p := t) (a := 2) (b := 2) (B := 1) 0 Y
                  (InactiveCarry.forcedMarks (p := t) (m := q ^ 2)
                    (k := r ^ 2) (B := 1) 0 Y 1)},
          w.1.val + w.2.val = z := by
  classical
  have red := SquareMissing.square_missing_reduction ht hq hr htq htr
    hs miss
  have hYlift := passive_lift_of_inj (q := q) (r := r) (p := t)
    (a := 2) (b := 2) (B := 1) (d := 0) hq hr ht hqr
    (fun e => htq e.symm) (fun e => htr e.symm) (by norm_num)
    (fun σ => injOn_shiftedPoint_zero_of_missing ht hq hr htq htr
      hs miss σ)
    htilesVariant hLi
  have hTilesY : TilesG Y :=
    ⟨{u : Amb q r t | ReflectDigit.deleteAxis (p := t) (m := q ^ 2)
        (k := r ^ 2) (B := 1) 0 u
      ∈ SquareBatch14A.commonComplementF (q := q) (r := r) (p := t)
          (a := 2) (b := 2) (B := 1) 0 Y
          (InactiveCarry.forcedMarks (p := t) (m := q ^ 2) (k := r ^ 2)
            (B := 1) 0 Y 1)}, hYlift⟩
  obtain ⟨C', hC'⟩ := htilesData
  have hTilesX : TilesG X :=
    ⟨dataMap ⁻¹' C',
      SquareMissing.tilesWith_data_preimage red.data_inj hC'⟩
  exact ⟨hTilesX, hTilesY, hYlift⟩

/-! ## 5. `t = 2` 验收例的 `LiT2Input`（具体供给） -/

/-- 轴 0 坐标恒为 `0` 的非空集在轴 0 无纯层级
（纯和 = 基数 `> 0`）。 -/
theorem pureLevels_fst_eq_empty {A : Finset (ZMod (q ^ 2)
      × ZMod (r ^ 2) × ZMod (t ^ 1))}
    (hA : A.Nonempty) (h : ∀ a ∈ A, a.1 = 0) :
    ReverseDirection.pureLevels (p := q) (q := r) (r := t)
      (a := 2) (b := 2) (c := 1) A 0 = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨-, -, hPure⟩ := ReverseT1.mem_pureLevels.mp hk
  rw [CRTBox.pureZero_iff] at hPure
  have hterm : ∀ a ∈ A,
      ZMod.stdAddChar (((CRTBox.equiv q r t 2 2 1 a 0).val : ℕ)
        : ZMod ((CRTBox.axes q r t 0) ^ k)) = 1 := by
    intro a ha
    have hv : (CRTBox.equiv q r t 2 2 1 a 0).val = 0 := by
      show a.1.val = 0
      rw [h a ha]
      simp
    rw [hv]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_one] at hPure
  exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne') hPure

/-- 轴 1 坐标恒为 `0` 的非空集在轴 1 无纯层级。 -/
theorem pureLevels_snd_eq_empty {A : Finset (ZMod (q ^ 2)
      × ZMod (r ^ 2) × ZMod (t ^ 1))}
    (hA : A.Nonempty) (h : ∀ a ∈ A, a.2.1 = 0) :
    ReverseDirection.pureLevels (p := q) (q := r) (r := t)
      (a := 2) (b := 2) (c := 1) A 1 = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨-, -, hPure⟩ := ReverseT1.mem_pureLevels.mp hk
  rw [CRTBox.pureZero_iff] at hPure
  have hterm : ∀ a ∈ A,
      ZMod.stdAddChar (((CRTBox.equiv q r t 2 2 1 a 1).val : ℕ)
        : ZMod ((CRTBox.axes q r t 1) ^ k)) = 1 := by
    intro a ha
    have hv : (CRTBox.equiv q r t 2 2 1 a 1).val = 0 := by
      show a.2.1.val = 0
      rw [h a ha]
      simp
    rw [hv]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_one] at hPure
  exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne') hPure

/-- 验收例源岸 `exampleSource (q := 3) (r := 5) (t := 2)`
（`Y = {(0,0,0), (0,0,2)}`，低标签恒 `0`、缺标签 `1`）
的最小 `LiT2Input` 具体成立：每变体两横向坐标恒 `0`，
故只有第三轴可能有纯层级，`FiniteT2'` 由
`ReverseT2.finiteT2'_of_only_thd_pureLevels` 给。 -/
theorem liT2Input_exampleSource :
    SquareBatch13E.LiT2Input (p := 2) (B := 1) (q := 3) (r := 5)
      (a := 2) (b := 2) 0 (exampleSource (q := 3) (r := 5) (t := 2)) := by
  intro σ _htiles
  have hYne : (exampleSource (q := 3) (r := 5) (t := 2)).Nonempty :=
    ⟨(0, 0, 0), by decide⟩
  apply ReverseT2.finiteT2'_of_only_thd_pureLevels
  · apply pureLevels_fst_eq_empty
    · exact hYne.image _
    · intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      rfl
  · apply pureLevels_snd_eq_empty
    · exact hYne.image _
    · intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      rfl

/-! ## 6. 签名与公理核查 -/

#check @child_one_eq
#check @rowZeroFamily_one_of_missing
#check @colZeroFamily_zero_swap_of_missing
#check @shiftedPoint_zero_eq
#check @shiftedVariant_zero_eq
#check @injOn_shiftedPoint_zero_of_missing
#check @passive_lift_of_inj
#check @tiles_both_of_missing_li_of_variant_tiles
#check @liT2Input_exampleSource

#print axioms rowZeroFamily_one_of_missing
#print axioms colZeroFamily_zero_swap_of_missing
#print axioms shiftedVariant_zero_eq
#print axioms injOn_shiftedPoint_zero_of_missing
#print axioms passive_lift_of_inj
#print axioms tiles_both_of_missing_li_of_variant_tiles
#print axioms liT2Input_exampleSource

end PaqBRC.SquareBatch15A
