module

public import PaqBRC.SquareBatch75A1
public import PaqBRC.SquareBatch67B1
public import PaqBRC.SquareBatch62B1
public import PaqBRC.SquareBatch54A
public import PaqBRC.SquareBatch61B1
public import PaqBRC.SquareBatch8A
public import PaqBRC.SquareBatch7A
public import PaqBRC.SquareBatch3A

@[expose] public section

/-!
# 三平方 batch75 线 B2：bothFull 字段本体核查 + 证明

目标原形（`SquareBatch3C.ForwardSupplies'.bothFull` 字段，
75B `forwardSupplies75` 消费点逐字）：任意三不同素数
`p q r`（含 2），`Sq p q r` 谱对双岸满边际 + 双岸
`FullPrimPair` ⇒ 双岸 `TilesG`。

## 核查结论（先行，精确）

**bothFull 不需要 `AtlasCrossPeriodRow11` 本体。**
75B 登记的「215 交叉楔 `AtlasCrossPeriodRow11` 残余
析取（66C2 未闭合）」是旧路由
（54A `bothFullField_of_rows54`：两行本体 + 周期出口）
的残余形，不是 bothFull 本体的最小卡点。楔核心
`WedgeCore215`（双 no-cross 锚上下文）可直分：
交叉锚 ∨ 整顶周期支走锚支（7A
`wedgeAnchor215_of_periodExit`，unit-additive 已证），
双无交叉锚支走已证 no-cross 图册核（8A
`atlasNoCrossCore215_of_cores`，消费 54A 错误一元 +
61B1 `graphAtlasUnitlessRow11_proved61`）。
`AtlasCrossPeriodRow11` 的四分量结论（周期行 +
交叉图册片）在本路由中从不被消费——周期支直接
双铺砌（62B1 direct receiver），不经 atlas 行；
交叉支经 unit-additive 化周期后同理。
66C2 残余析取五支每支或含周期、或含交叉锚，
在本路由下全部落入锚支。故 atlas 本体未证不阻塞
bothFull（其本体仍未证，本文件不声称证之）。

**唯一剩余输入：`SquareBatch52A.FKMSBinaryClose`**
（二元周期轴、横向奇素数对接近
`max ≤ 2*min` 时 `Red q r 2` 受限 FKMS 共补集）。
其余全部无条件：
* `FKMSOdd23` 无条件（§1）：h23（75A1
  `h23_original75`）+ h32（74A2 `h32_original74`）
  经 67B1 `fkmsOdd23_of_fold_tilesG67`。于是奇周期
  出口全覆盖（62B1 非 `{2,3}` Uyar + `{2,3}` FKMS）。
* 二元周期横向拉开（`2*min < max`）Uyar 无条件
  （62B1）；接近支恰吃 `FKMSBinaryClose`。
* 开关核心无条件（54A `switchCore216_proved54`，
  53A 本体）；楔核心如上；周期出口如上。
组装经 3A `bothFull_of_blockers`（三卡点全填）。

`FKMSBinaryClose` 的 discharge 路径（A 线）：五接口
组装的二元共同补集（forward73 第二成分：
`∀ u v` 不同奇素数、`∀ S ≠ ∅`、`∃ C` 服务一切
谱伙伴）经 §6 `fkmsBinaryClose_of_binaryCommon75`
（52A 等价 + 13A 小包）即得。故 A 线 horEven/horOdd
组装完成、五接口齐备后，bothFull 随之无条件；
在此之前不标 bothFull 无条件闭合。hquota（75A2）
在本线不直接消费（其消费点在 horEven 组装内）。

定义对照：`Sq/FullPrimPair/PureTop*/PeriodP` 沿
SquareBranches；`PeriodQ/PeriodR/CrossedWedge215`
沿 3A/2A；`WedgeCore215/WedgeAnchor215` 沿 4B；
`PeriodWedgeExit215/AtlasX215/AtlasY215` 沿 5A；
`AtlasSliceX/Y` 沿 6A；`FKMSOdd23/FKMSBinaryClose`
沿 52A。本文件无新定义、无新 supply Prop、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B2

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareMissing

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 FKMSOdd23 无条件（h23 + h32） -/

/-- **`FKMSOdd23` 无条件**：75A1 `h23_original75` +
74A2 `h32_original74` 经 67B1 fold 消费定理。 -/
theorem fkmsOdd23_proved75 : SquareBatch52A.FKMSOdd23 :=
  SquareBatch67B1.fkmsOdd23_of_fold_tilesG67
    SquareBatch75A1.h23_original75
    SquareBatch74A2.h32_original74

/-! ## §2 整顶周期出口（奇轴无条件 / 二元轴接近支
条件于 `FKMSBinaryClose`） -/

/-- **`PeriodQ` 出口**：`q` 奇走 62B1 奇周期全覆盖
（FKMS 由 §1 无条件供给）；`q = 2` 横向拉开走
Uyar、接近走 `FKMSBinaryClose`。 -/
theorem tiles_both_of_periodQ75
    (hbin : SquareBatch52A.FKMSBinaryClose)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X) :
    TilesG X ∧ TilesG Y := by
  by_cases hq2 : q = 2
  · subst hq2
    by_cases hfar : 2 * min p r < max p r
    · exact SquareBatch62B1.tiles_both_of_periodQ_binary
        hp hr hpq hpr hqr hfar hs hX hper
    · have hclose : max p r ≤ 2 * min p r := by omega
      exact SquareBatch62B1.tiles_both_of_periodQ_binaryClose_of_fkms
        hbin hp hr hpq hpr hqr hclose hs hX hper
  · exact SquareBatch62B1.tiles_both_of_periodQ_odd_of_fkms
      fkmsOdd23_proved75 hp hq hr hpq hpr hqr hq2 hs hX hper

/-- **`PeriodR` 出口**：rotate 搬到 `PeriodQ` 形
（周期轴 `r` 居中），§2 真消费后搬回。 -/
theorem tiles_both_of_periodR75
    (hbin : SquareBatch52A.FKMSBinaryClose)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodR X) :
    TilesG X ∧ TilesG Y := by
  obtain ⟨h1, h2⟩ := tiles_both_of_periodQ75 hbin hq hr hp hqr
    (Ne.symm hpq) (Ne.symm hpr) (spectralPair_rotate hs)
    (hX.image rotate)
    (SquareBatch3A.periodQ_image_rotate_iff.mpr hper)
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
    SquareBatch2D.tilesG_rotate_iff.mp h2⟩

/-- **`PeriodP` 出口**：rotate 后 `PeriodP X` 变
`PeriodR (X.image rotate)`（第三轴即原 `p` 轴，
`shiftTopR` 与 `rotate ∘ shiftTopP` 逐点相等），
§2 镜像真消费后搬回。 -/
theorem tiles_both_of_periodP75
    (hbin : SquareBatch52A.FKMSBinaryClose)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X) :
    TilesG X ∧ TilesG Y := by
  have hperR : SquareBatch3A.PeriodR (X.image rotate) := by
    intro y hy t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨shiftTopP x t, hper x hx t ht, ?_⟩
    rfl
  obtain ⟨h1, h2⟩ := tiles_both_of_periodR75 hbin hq hr hp hqr
    (Ne.symm hpq) (Ne.symm hpr) (spectralPair_rotate hs)
    (hX.image rotate) hperR
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h1,
    SquareBatch2D.tilesG_rotate_iff.mp h2⟩

/-- **215 周期出口**（`PeriodWedgeExit215` 原签名）：
条件恰为 `FKMSBinaryClose`；交叉型假设不需要
（周期出口本身给双铺砌），保留原签名。 -/
theorem periodWedgeExit215_of_fkmsBinaryClose75
    (hbin : SquareBatch52A.FKMSBinaryClose) :
    SquareBatch5A.PeriodWedgeExit215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs _hLUx _hLUy
    hPX _hPY _hQX hRY _hnRX _hnQY hper
  rcases hper with hper | hper
  · obtain ⟨x, hx, -⟩ := hPX
    exact tiles_both_of_periodQ75 hbin hp hq hr hpq hpr hqr
      hs ⟨x, hx⟩ hper
  · obtain ⟨y, hy, -⟩ := hRY
    exact (tiles_both_of_periodR75 hbin hp hq hr hpq hpr hqr
      hs.symm ⟨y, hy⟩ hper).symm

/-- **216 周期出口**（`PeriodExit216` 原签名）：
条件恰为 `FKMSBinaryClose`。 -/
theorem periodExit216_of_fkmsBinaryClose75
    (hbin : SquareBatch52A.FKMSBinaryClose) :
    SquareBatch3A.PeriodExit216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs _hfmX _hfmY
    hfpX _hfpY hper _hnQX _hnRX
  obtain ⟨x, hx, -⟩ := hfpX
  exact tiles_both_of_periodP75 hbin hp hq hr hpq hpr hqr
    hs ⟨x, hx⟩ hper

/-! ## §3 楔核心直证（不经 AtlasCrossPeriodRow11） -/

/-- **楔核心**（`WedgeCore215` 原签名）：交叉锚 ∨
整顶周期支走锚支（7A，周期出口由 §2 供给）；
双无交叉锚支走已证 no-cross 图册核（8A，消费
54A 错误一元 + 61B1 unitless 行），切片打包
（6A 正确一元片图册 + 5A 图册铺砌）给双铺砌。
条件恰为 `FKMSBinaryClose`（仅锚支周期出口用）。 -/
theorem wedgeCore215_of_fkmsBinaryClose75
    (hbin : SquareBatch52A.FKMSBinaryClose) :
    SquareBatch4B.WedgeCore215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY
  by_cases hanchor : SquareBatch3A.PeriodQ X ∨
      SquareBatch3A.PeriodR Y ∨ SquareBatch4B.CrossAnchor X ∨
      SquareBatch4B.CrossAnchor Y
  · exact SquareBatch7A.wedgeAnchor215_of_periodExit
      (periodWedgeExit215_of_fkmsBinaryClose75 hbin)
      hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
      hnRX hnQY hanchor
  · push Not at hanchor
    obtain ⟨-, -, hncrossX, hncrossY⟩ := hanchor
    obtain ⟨hX, hY⟩ :=
      SquareBatch8A.atlasNoCrossCore215_of_cores
        SquareBatch54A.wrongUnaryHard215_proved54
        (SquareBatch54A.graphUnitlessAtlas215_of_unitlessRow54
          SquareBatch61B1.graphAtlasUnitlessRow11_proved61)
        hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
        hnRX hnQY hcard hncX hncY hncrossX hncrossY
    have hcardY : Y.card = p ^ 2 * q * r := by
      rw [← hs.card_eq, hcard]
    constructor
    · apply SquareBatch5A.tilesG_of_atlasX hp.pos hq.pos hr.pos
        hcard
      intro u hu i hi δ hδ
      rcases hX u hu with ⟨b₀, hb₀, hunary⟩ | hatlas
      · exact SquareBatch6A.atlasSliceX_of_lowQ_unary hp.pos
          hq.pos hr.pos hnRX hu hb₀ hunary
          (SquareBatch5A.slice_mass_eq_of_card hp hs hPY hcard
            hu) i hi δ hδ
      · exact hatlas i hi δ hδ
    · apply SquareBatch5A.tilesG_of_atlasY hp.pos hq.pos hr.pos
        hcardY
      intro s hslt i hi b hb
      rcases hY s hslt with ⟨c₀, hc₀, hunary⟩ | hatlas
      · exact SquareBatch6A.atlasSliceY_of_lowR_unary hp.pos
          hq.pos hr.pos hnQY hslt hc₀ hunary
          (SquareBatch5A.slice_mass_eq_of_card hp hs.symm hPX
            hcardY hslt) i hi b hb
      · exact hatlas i hi b hb

/-- **215 交叉楔**（`CrossedWedge215` 原签名）：
楔核心 §3 + 锚支（7A）经 4B 分工组装。 -/
theorem crossedWedge215_of_fkmsBinaryClose75
    (hbin : SquareBatch52A.FKMSBinaryClose) :
    SquareBatch2A.CrossedWedge215 :=
  SquareBatch4B.crossedWedge215_of_core_anchor
    (wedgeCore215_of_fkmsBinaryClose75 hbin)
    (SquareBatch7A.wedgeAnchor215_of_periodExit
      (periodWedgeExit215_of_fkmsBinaryClose75 hbin))

/-- **216 开关约化**（`SwitchReduction216` 原签名）：
交叉楔 + 已证开关核心（54A）经 4B 组装。 -/
theorem switchReduction216_of_fkmsBinaryClose75
    (hbin : SquareBatch52A.FKMSBinaryClose) :
    SquareBatch3A.SwitchReduction216 :=
  SquareBatch4B.switchReduction216_of_wedge_core
    (crossedWedge215_of_fkmsBinaryClose75 hbin)
    SquareBatch54A.switchCore216_proved54

/-! ## §4 bothFull 字段本体 -/

/-- **bothFull 字段本体**：签名与
`SquareBatch3C.ForwardSupplies'.bothFull` 字段逐字
一致（任意三不同素数含 2；素数/不同假设在外层，
与 75B `forwardSupplies75` 的 `hBothFull` 消费形
相同）。三卡点（交叉楔 / 开关 / 周期出口）由
§2–§3 全填，唯一剩余输入 `FKMSBinaryClose`；
`AtlasCrossPeriodRow11` 不被消费（见文件头）。 -/
theorem bothFull75_of_fkmsBinaryClose
    (hbin : SquareBatch52A.FKMSBinaryClose)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      TilesG X ∧ TilesG Y :=
  SquareBatch3A.bothFull_of_blockers
    (crossedWedge215_of_fkmsBinaryClose75 hbin)
    (switchReduction216_of_fkmsBinaryClose75 hbin)
    (periodExit216_of_fkmsBinaryClose75 hbin)
    hp hq hr hpq hpr hqr

/-! ## §5 二元共同补集 ⇒ FKMSBinaryClose
（A 线 discharge 入口） -/

/-- **二元共同补集 ⇒ `FKMSBinaryClose`**：forward73
第二成分形（一切不同奇素数对 `u v`、固定非空岸
有服务一切谱伙伴的共同补集）经 52A 等价
（13A 小包真填）给受限 FKMS。A 线五接口组装后
由此 discharge §4 的唯一输入。 -/
theorem fkmsBinaryClose_of_binaryCommon75
    (hcommon : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (SquareMissing.Red u v 2), S.Nonempty →
        ∃ C : Set (SquareMissing.Red u v 2),
          ∀ Y : Finset (SquareMissing.Red u v 2),
            IsSpectralPair S Y → TilesWith Y C) :
    SquareBatch52A.FKMSBinaryClose := by
  apply (SquareBatch52A.familyBinaryCloseSupply_iff_fkmsBinaryClose
    SquareBatch13A.smallPackV2Ordinary_proved).mp
  intro u v _ _ hu hv hu2 hv2 huv _hclose
  intro _ _ _ _ _ S hS
  exact hcommon u v hu hv hu2 hv2 huv S hS

/-- **bothFull（五接口二元共同补集形）**：§4 + §5，
输入恰为 forward73 二元共同补集成分。 -/
theorem bothFull75_of_binaryCommon
    (hcommon : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (SquareMissing.Red u v 2), S.Nonempty →
        ∃ C : Set (SquareMissing.Red u v 2),
          ∀ Y : Finset (SquareMissing.Red u v 2),
            IsSpectralPair S Y → TilesWith Y C)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      TilesG X ∧ TilesG Y :=
  bothFull75_of_fkmsBinaryClose
    (fkmsBinaryClose_of_binaryCommon75 hcommon)
    hp hq hr hpq hpr hqr

/-! ## §6 回归例（含 2，真调用） -/

/-- 回归例：bothFull 在 `(2,3,5)` 真调用
（`FKMSBinaryClose` 显式保留——横向 `{3,5}` 接近，
正是残余支）。 -/
theorem example75_b2_bothFull_235
    (hbin : SquareBatch52A.FKMSBinaryClose)
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hXm : SquareStar.FullMarginal X)
    (hYm : SquareStar.FullMarginal Y)
    (hXF : FullPrimPair X) (hYF : FullPrimPair Y) :
    TilesG X ∧ TilesG Y :=
  bothFull75_of_fkmsBinaryClose hbin (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    X Y hs hXm hYm hXF hYF

/-- 回归例：奇周期出口无条件真调用 `(2,3,5)`
`PeriodQ`（`q = 3` 奇、横向 `{2,5}`；`hbin`
在此支不被消费，签名保留仅为统一入口）。 -/
theorem example75_b2_periodQ_235
    (hbin : SquareBatch52A.FKMSBinaryClose)
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : SquareBatch3A.PeriodQ X) :
    TilesG X ∧ TilesG Y :=
  tiles_both_of_periodQ75 hbin (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hper

#check @fkmsOdd23_proved75
#check @tiles_both_of_periodQ75
#check @tiles_both_of_periodR75
#check @tiles_both_of_periodP75
#check @periodWedgeExit215_of_fkmsBinaryClose75
#check @periodExit216_of_fkmsBinaryClose75
#check @wedgeCore215_of_fkmsBinaryClose75
#check @crossedWedge215_of_fkmsBinaryClose75
#check @switchReduction216_of_fkmsBinaryClose75
#check @bothFull75_of_fkmsBinaryClose
#check @fkmsBinaryClose_of_binaryCommon75
#check @bothFull75_of_binaryCommon
#check @example75_b2_bothFull_235
#check @example75_b2_periodQ_235

#print axioms fkmsOdd23_proved75
#print axioms tiles_both_of_periodQ75
#print axioms tiles_both_of_periodR75
#print axioms tiles_both_of_periodP75
#print axioms periodWedgeExit215_of_fkmsBinaryClose75
#print axioms periodExit216_of_fkmsBinaryClose75
#print axioms wedgeCore215_of_fkmsBinaryClose75
#print axioms crossedWedge215_of_fkmsBinaryClose75
#print axioms switchReduction216_of_fkmsBinaryClose75
#print axioms bothFull75_of_fkmsBinaryClose
#print axioms fkmsBinaryClose_of_binaryCommon75
#print axioms bothFull75_of_binaryCommon
#print axioms example75_b2_bothFull_235
#print axioms example75_b2_periodQ_235

end PaqBRC.SquareBatch75B2
