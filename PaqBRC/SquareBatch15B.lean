module

public import PaqBRC.SquareBatch15A
public import PaqBRC.SquareBatch13A

@[expose] public section

/-!
# 三平方 batch15 B 路：小包 v2 供给变体铺砌 + 最终双岸定理

消费交接 commit `21ab5c2`（13:03 节）。15A 已证原 missing
几何的 `RowZeroFamily 1 X Y`、镜像列零族
`ColZeroFamily 0 Y X`（轴向审计见 15A 文件头：
`passive_lift_of_li_t2` 互换后实质消费的
`RowZeroFamily 0 Y X` 不能由现有镜像推出，其唯一消费
后果变体单射性已由 missing 几何真实供给），并把双岸
普通铺砌组装到「每变体真铺砌 + 数据岸约化真铺砌 +
`LiT2Input`」。

本文件以已接小包 v2
（`SquareBatch13A.tilesG_fst_of_isSpectralPair`，无条件）
供给前两项：变体 `shiftedVariant 0 σ Y` 即原
`sourceMap` 逐标签高位平移像（15A `shiftedVariant_zero_eq`，
固定对岸 `dataMap X`），与 `X.image dataMap` 成真谱对
（`square_missing_reduction` 的 `spectral`），故小包给
其普通铺砌；数据岸约化同理。最终定理保留原 missing
条件，唯一显式残余 `LiT2Input`，不引入 FKMS 或新的
共同补集供给，不标三平方顶层/双向过 Lean。

验收例 `t = 2, q = 3, r = 5`：`exampleData =
{(0,0,0), (0,0,1)}` 非空，`exampleSource =
{(0,0,0), (0,0,2)}` 低标签恒 `0`、确实缺标签 `1`；
原始几何调用（真谱对 + 缺标签 + 具体 `LiT2Input`，
不把两零族当输入）经最终定理给双岸铺砌与源岸唯一
表示，两零族另由 15A 定理从同一原始输入导出。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch15B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch15A

variable {q r t : ℕ} [NeZero q] [NeZero r] [NeZero t]

/-- 15A 自备 cast 与 batch13A `redEquivCrt` 是同一加法等价。 -/
theorem redCast_eq_redEquivCrt :
    redCast q r t = SquareBatch13A.redEquivCrt q r t :=
  rfl

/-- **变体铺砌（小包 v2 供给）**：每变体
`shiftedVariant 0 σ Y`（= 原 `sourceMap` 逐标签高位平移，
固定对岸 `dataMap X`）在低阶群
`C_{q²} × C_{r²} × C_{t^1}` 真铺砌。 -/
theorem tiles_variant_of_missing (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b)
    (σ : ℕ → ℕ → ℕ) :
    CRTBox.Tiles (p := q) (q := r) (r := t) (A := 2) (B := 2) (C := 1)
      (InactiveCarry.shiftedVariant (p := t) (m := q ^ 2)
        (k := r ^ 2) (B := 1) 0 σ Y) := by
  classical
  have red := SquareMissing.square_missing_reduction ht hq hr htq htr
    hs miss
  have hYne : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  have hTilesG : TilesG (Y.image (sourceMap (shiftOfSigma σ))) :=
    SquareBatch13A.tilesG_fst_of_isSpectralPair hq hr ht hqr htq htr
      (hYne.image _) (red.spectral (shiftOfSigma σ)).symm
  have hG : TilesG (InactiveCarry.shiftedVariant (p := t) (m := q ^ 2)
      (k := r ^ 2) (B := 1) 0 σ Y) := by
    rw [shiftedVariant_zero_eq, redCast_eq_redEquivCrt]
    exact (SquareBatch13A.tilesG_image_addEquiv
      (SquareBatch13A.redEquivCrt q r t)).mpr hTilesG
  exact hG

/-- **数据岸约化铺砌（小包 v2 供给）**：
`X.image dataMap` 在 `Red q r t` 真铺砌（与未平移源岸
`Y.image (sourceMap 0)` 成真谱对）。 -/
theorem tiles_data_of_missing (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b) :
    TilesG (X.image dataMap) := by
  have red := SquareMissing.square_missing_reduction ht hq hr htq htr
    hs miss
  exact SquareBatch13A.tilesG_fst_of_isSpectralPair hq hr ht hqr htq
    htr (hX.image _) (red.spectral (fun _ => 0))

/-- **原 missing 双岸普通铺砌（最终形）**：真谱对 + `Y`
缺一最低 `t` 标签 + 最小真实 `LiT2Input`（唯一显式
残余）⇒ 双岸普通铺砌，且源岸 `Y` 以共同数字补集
`commonComplementF 0 Y (forcedMarks 0 Y 1)` 的
`deleteAxis 0` 全纤维原像唯一铺砌原群。变体铺砌由
已接小包 v2 给，另一岸沿旧商 `dataMap` 原像回提；
不引入 FKMS 或新的共同补集供给。 -/
theorem tiles_both_of_missing_li (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, SquareMissing.low y ≠ b)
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
          w.1.val + w.2.val = z :=
  tiles_both_of_missing_li_of_variant_tiles ht hq hr hqr htq htr hs miss
    (fun σ => tiles_variant_of_missing ht hq hr hqr htq htr hX hs miss σ)
    (tiles_data_of_missing ht hq hr hqr htq htr hX hs miss)
    hLi

/-! ## `t = 2` 验收例（原始几何调用） -/

/-- **验收例**（`q = 3, r = 5, t = 2`）：
`X = exampleData = {(0,0,0), (0,0,1)}` 非空，
`Y = exampleSource = {(0,0,0), (0,0,2)}` 低标签恒 `0`、
确实缺低标签 `1`。双岸铺砌与源岸唯一表示经最终定理
`tiles_both_of_missing_li` 从原始输入（真谱对
`example_spectral` + 缺标签 `example_miss` + 具体
`liT2Input_exampleSource`）得到，不把两零族当输入；
两零族 `RowZeroFamily 1 X Y` / `ColZeroFamily 0 Y X`
另由 15A 定理从同一原始输入导出。 -/
theorem example_t2_missing_package :
    (exampleData (q := 3) (r := 5) (t := 2)).Nonempty
      ∧ (∀ y ∈ exampleSource (q := 3) (r := 5) (t := 2),
          SquareMissing.low y ≠ 1)
      ∧ TilesG (exampleData (q := 3) (r := 5) (t := 2))
      ∧ TilesG (exampleSource (q := 3) (r := 5) (t := 2))
      ∧ ReflectTrue.RowZeroFamily (p := 2) (m := 3 ^ 2) (k := 5 ^ 2)
          (B := 1) 1 (exampleData (q := 3) (r := 5) (t := 2))
          (exampleSource (q := 3) (r := 5) (t := 2))
      ∧ ReflectTrue.ColZeroFamily (p := 2) (m := 3 ^ 2) (k := 5 ^ 2)
          (B := 1) 0 (exampleSource (q := 3) (r := 5) (t := 2))
          (exampleData (q := 3) (r := 5) (t := 2))
      ∧ ∀ z : Amb 3 5 2,
        ∃! w : exampleSource (q := 3) (r := 5) (t := 2)
            × {u : Amb 3 5 2 //
              ReflectDigit.deleteAxis (p := 2) (m := 3 ^ 2) (k := 5 ^ 2)
                  (B := 1) 0 u
                ∈ SquareBatch14A.commonComplementF (q := 3) (r := 5)
                    (p := 2) (a := 2) (b := 2) (B := 1) 0
                    (exampleSource (q := 3) (r := 5) (t := 2))
                    (InactiveCarry.forcedMarks (p := 2) (m := 3 ^ 2)
                      (k := 5 ^ 2) (B := 1) 0
                      (exampleSource (q := 3) (r := 5) (t := 2)) 1)},
          w.1.val + w.2.val = z := by
  have hs := example_spectral (q := 3) (r := 5) (t := 2) Nat.prime_two
  have miss := example_miss (q := 3) (r := 5) (t := 2) Nat.prime_two
  have hX : (exampleData (q := 3) (r := 5) (t := 2)).Nonempty :=
    ⟨(0, 0, 0), by decide⟩
  have miss_one : ∀ y ∈ exampleSource (q := 3) (r := 5) (t := 2),
      SquareMissing.low y ≠ 1 := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    show SquareMissing.low (0, 0, ((2 * j.val : ℕ) : ZMod (2 ^ 2))) ≠ 1
    unfold SquareMissing.low
    have hj : 2 * j.val < 2 ^ 2 := by
      have := j.isLt
      nlinarith
    rw [ZMod.val_natCast_of_lt hj]
    simp
  have main := tiles_both_of_missing_li Nat.prime_two Nat.prime_three
    (by decide) (by decide) (by decide) (by decide) hX hs miss
    liT2Input_exampleSource
  exact ⟨hX, miss_one, main.1, main.2.1,
    rowZeroFamily_one_of_missing Nat.prime_two Nat.prime_three
      (by decide) (by decide) (by decide) hs miss,
    colZeroFamily_zero_swap_of_missing Nat.prime_two Nat.prime_three
      (by decide) (by decide) (by decide) hs miss,
    main.2.2⟩

/-! ## 签名与公理核查 -/

#check @tiles_variant_of_missing
#check @tiles_data_of_missing
#check @tiles_both_of_missing_li
#check @example_t2_missing_package

#print axioms tiles_variant_of_missing
#print axioms tiles_data_of_missing
#print axioms tiles_both_of_missing_li
#print axioms example_t2_missing_package

end PaqBRC.SquareBatch15B
