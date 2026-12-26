module

public import PaqBRC.SquareBatch75B
public import PaqBRC.SquareBatch75A1
public import PaqBRC.SquareBatch75A2
public import PaqBRC.SquareBatch67B1
public import PaqBRC.SquareBatch61B2
public import PaqBRC.SquareBatch11C
public import PaqBRC.SquareBatch13A
public import PaqBRC.SquareBatch13B
public import PaqBRC.SquareBatch52A
public import PaqBRC.SquareBatch4C
public import PaqBRC.SquareBatch5C

@[expose] public section

/-!
# 三平方 batch75 线 B3：exactlyOne 字段本体核查 + 证明

目标原形（`SquareBatch3C.ForwardSupplies'.exactlyOne` 字段，
素数前提在消费端 `square_forward_of_supplies'`）：
任意三不同素数 `p q r`（含 2），
`∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
  FullMarginal X → FullMarginal Y →
  (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
  (¬ FullPrimPair X ∧ FullPrimPair Y) → TilesG X ∧ TilesG Y`。

## 核查结论（先行，精确）

经 61B2 `exactlyOne_of_remaining61`，exactlyOne 残余恰三项：
`periodCarry`（周期商公共补集）、220
`PureFreeResidualSupply`、221 `PureFreePeeledSupply`
（218 已由 53B 填、219 已由 61B2 删）。本文件逐项核销/
压缩如下，不假装全闭合：

* §1 `FKMSOdd23` **无条件闭合**：67B1
  `fkmsOdd23_of_fold_tilesG67` 真消费 75A1
  `h23_original75` 与 74A2 `h32_original74`（原签名逐字）。
* §2 奇缺位供给 **无条件闭合**：任意三不同素数 `a b c`、
  `c ≠ 2` ⇒ `OddSingletonCanonicalSupply' a b c`
  （75B `missing_supply75` 的奇支路线，FKMS 改由 §1 供给，
  不再吃五接口；Uyar 路由同 75B）。
* §3 `periodCarry` 压缩：公共补集
  `CommonComplement122 p q r` ⇒ periodCarry 缩减形
  （∃ C' D' 商补集 + 公共重置补集）；奇轴 `p ≠ 2` 由 §2
  无条件；二元轴 `p = 2` 恰等价于
  `BinaryCommonComplementSupply' q r`（216 §3 公共性），
  而后者由 horEven + horOdd 原签名（+ 已无条件的
  h23/h32/hquota，经 75B `fkms_and_binaryCommon75`）供给。
  故 periodCarry 残余精确 = horEven ∧ horOdd 原签名
  （A 线本体，不在本线重证）。
* §4 220/221 压缩到 11C 十核心：220 三比较核心
  （`TilesOfSqDvd22011/TilesOfBigCube22011/
  BinaryComparator22011`）+ 两小 k 网格核心
  （`GridTiles220InjectiveSmallCore11/
  GridTiles220NonInjectiveSmallCore11`）⇒
  `PureFreeResidualSupply`（11C→10C→…→5C→4C 链真消费）；
  221 五案核心（`Triple/OneType/TwoType/ThreeType/
  NoneType221Core11`）⇒ `PureFreePeeledSupply`。
  十核心本体未证（note-220 §§1–5 / note-221 §§1–5，
  62B3–66C1 已备接收器/比较供给，谱导出与 shear/
  一型铺砌本体仍缺，见文末登记），本文件不冒充。
* §5 exactlyOne 组装：horEven + horOdd（原签名）+
  220/221 两供给 ⇒ exactlyOne 原形；进而
  horEven + horOdd + 十核心 ⇒ exactlyOne 原形。
  这是当前最小卡点清单：两 hor 接口 + 十核心，
  均为已登记原签名，无新 supply Prop。
* §6 回归例 (2,3,5) 真调用 + FKMS/奇供给无条件真调用。

定义对照：`Sq/FullPrimPair/quotP/resetP/lowSliceP` 沿
SquareBranches；`FullMarginal` 沿 SquareStar；
`ForwardSupplies'/OddSingletonCanonicalSupply'` 沿 3C；
`CommonComplement122/BinaryCommonComplementSupply'` 沿 4C；
`FKMSOdd23` 沿 52A；220/221 核心沿 11C；
`PureFreeResidualSupply/PureFreePeeledSupply` 沿 2B。
本文件无新定义、无新 supply Prop、无新公理、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B3

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 FKMSOdd23 无条件闭合 -/

/-- **`FKMSOdd23` 无条件**：67B1 fold-TilesG 弱化版真消费
75A1 `h23_original75` 与 74A2 `h32_original74`
（两接口原签名逐字，已无条件）。 -/
theorem fkmsOdd23_75 : SquareBatch52A.FKMSOdd23 :=
  SquareBatch67B1.fkmsOdd23_of_fold_tilesG67
    SquareBatch75A1.h23_original75
    SquareBatch74A2.h32_original74

/-! ## §2 奇缺位供给无条件闭合 -/

/-- **奇缺位供给无条件**：任意三不同素数 `a b c`、
缺位轴 `c ≠ 2` ⇒ `OddSingletonCanonicalSupply' a b c`。
路线同 75B `missing_supply75` 奇支：全奇走 13B Uyar
all-odd；一平方轴为 2、另一 `> 4` 走 13B Uyar
square-two；`{a,b} = {2,3}` 走 §1 FKMS + 52A 等价 +
13A 小包。不吃五接口。 -/
theorem oddSupply75 {a b c : ℕ} [NeZero a] [NeZero b]
    [NeZero c] (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc2 : c ≠ 2) :
    SquareBatch3C.OddSingletonCanonicalSupply' a b c := by
  intro _ _ _ _ _ _ _ S hS
  by_cases ha2 : a = 2
  · subst ha2
    by_cases hb3 : b = 3
    · subst hb3
      have hfam : SquareBatch52A.FamilyOdd23Supply :=
        (SquareBatch52A.familyOdd23Supply_iff_fkmsOdd23
          SquareBatch13A.smallPackV2Ordinary_proved).mpr
          fkmsOdd23_75
      exact (hfam c hc hc2 (Ne.symm hbc)).1
        (by norm_num) (by norm_num) hc hc2 (by norm_num)
        (Ne.symm hac) (Ne.symm hbc) S hS
    · have hb4 : 4 < b := by
        obtain ⟨k, hk⟩ := hb.odd_of_ne_two (Ne.symm hab)
        have hb2le := hb.two_le
        omega
      exact SquareBatch13B.exists_common_complement_uyar_square_two
        ha hb hc hab hac hbc (Or.inl ⟨rfl, hb4⟩) hS
  · by_cases hb2 : b = 2
    · subst hb2
      by_cases ha3 : a = 3
      · subst ha3
        have hfam : SquareBatch52A.FamilyOdd23Supply :=
          (SquareBatch52A.familyOdd23Supply_iff_fkmsOdd23
            SquareBatch13A.smallPackV2Ordinary_proved).mpr
            fkmsOdd23_75
        exact (hfam c hc hc2 (Ne.symm hac)).2
          (by norm_num) (by norm_num) hc hc2 (by norm_num)
          (Ne.symm hac) (Ne.symm hbc) S hS
      · have ha4 : 4 < a := by
          obtain ⟨k, hk⟩ := ha.odd_of_ne_two ha2
          have ha2le := ha.two_le
          omega
        exact SquareBatch13B.exists_common_complement_uyar_square_two
          ha hb hc hab hac hbc (Or.inr ⟨rfl, ha4⟩) hS
    · exact SquareBatch13B.exists_common_complement_uyar_all_odd
        ha hb hc hab hac hbc ha2 hb2 hc2 hS

/-! ## §3 periodCarry 压缩：奇轴无条件、二元轴归 hor 原签名 -/

/-- **公共补集（单实例）⇒ periodCarry 缩减形结论**：
抽取同 4C `tiles_both_of_periodP_common`。 -/
theorem periodCarry_of_common122_75
    (hcom : SquareBatch4C.CommonComplement122 p q r)
    (hp : p.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hper : PeriodP X) :
    ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
      SquareMissing.TilesWith (X.image quotP) D' ∧
      SquareBatch2A.CommonResetComplement Y C' := by
  obtain ⟨x, hx, -⟩ := hX
  have hXne : X.Nonempty := ⟨x, hx⟩
  obtain ⟨C', hC'⟩ := hcom (X.image quotP) (hXne.image quotP)
  have hCcommon : SquareBatch2A.CommonResetComplement Y C' := by
    intro s hslt
    rw [SquareBatch4C.shiftedReset_zero_eq_resetP]
    exact hC' _ (spectralPair_quotP_of_periodP hp hs hXne hper
      hslt).1
  have hquot := spectralPair_quotP_of_periodP hp hs hXne hper hp.pos
  have hslice_card : (lowSliceP Y 0).card = (X.image quotP).card :=
    hquot.2.2.2
  have hslice_ne : ((lowSliceP Y 0).image resetP).Nonempty := by
    rw [← Finset.card_pos, card_image_of_injOn
      (resetP_injOn_lowSliceP hp.pos Y 0), hslice_card]
    exact Finset.card_pos.mpr (hXne.image quotP)
  obtain ⟨D', hD'⟩ := hcom _ hslice_ne
  exact ⟨C', D', hD' _ hquot.1.symm, hCcommon⟩

/-- **公共补集族 ⇒ periodCarry 缩减形**（61B2
`exactlyOne_of_remaining61` 的 `hperiodCarry` 签名逐字）。
抽取同 4C `tiles_both_of_periodP_common`：`C'` 以商岸
`X.image quotP` 为固定岸服务一切低位片重置像，
`D'` 以第 0 片重置像为固定岸服务商岸本身。 -/
theorem periodCarry_of_common75
    (hcommon : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      SquareBatch4C.CommonComplement122 p q r) :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → PureTopP X →
      PeriodP X →
      ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
        SquareMissing.TilesWith (X.image quotP) D' ∧
        SquareBatch2A.CommonResetComplement Y C' := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX _hY _hPure hper
  exact periodCarry_of_common122_75
    (hcommon hp hq hr hpq hpr hqr) hp hs hX hper

/-- **奇轴公共补集无条件**：`p ≠ 2` 时
`CommonComplement122 p q r`（§2 奇供给 + 4C 轴轮换）。 -/
theorem common122_odd75 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp2 : p ≠ 2) :
    SquareBatch4C.CommonComplement122 p q r :=
  SquareBatch4C.common122_of_oddSupply hp hq hr hp2 hpq hpr hqr
    (oddSupply75 hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr) hp2)

/-- **periodCarry 奇轴无条件**：周期轴 `p ≠ 2` 时
periodCarry 缩减形结论无条件成立（其余前提原样）。 -/
theorem periodCarry_odd75 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp2 : p ≠ 2) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hY : FullLowStar Y) (hPure : PureTopP X)
    (hper : PeriodP X) :
    ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
      SquareMissing.TilesWith (X.image quotP) D' ∧
      SquareBatch2A.CommonResetComplement Y C' :=
  periodCarry_of_common122_75
    (common122_odd75 hp hq hr hpq hpr hqr hp2) hp hs hX hper

/-- **二元公共补集归 hor 原签名**：horEven + horOdd
（75B 五接口中两 hor 的原签名逐字，对一切不同奇素数对）
⇒ 一切不同奇素数对 `u v` 的
`BinaryCommonComplementSupply' u v`。h23/h32/hquota
已无条件（75A1/74A2/75A2），经 75B
`fkms_and_binaryCommon75` 真消费。 -/
theorem binaryCommon_of_hor75
    (horEven : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = 2 * u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y → ∀ j : ZMod 2,
            OR68 (sliceH Y j)
              (compD68 (q := u) (r := v) εq εr))
    (horOdd : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y →
          OR68 (projH Y)
            (compD68 (q := u) (r := v) εq εr)) :
    ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      SquareBatch4C.BinaryCommonComplementSupply' u v := by
  intro u v _ _ hu hv hu2 hv2 huv S hS
  exact (SquareBatch75B.fkms_and_binaryCommon75
    SquareBatch75A1.h23_original75
    SquareBatch74A2.h32_original74
    (fun a b _ _ ha hb ha2 hb2 hab =>
      SquareBatch75A2.hquota75 ha hb ha2 hb2 hab)
    horEven horOdd).2 u v hu hv hu2 hv2 huv S hS

/-- **periodCarry 归 hor 原签名**：horEven + horOdd
⇒ periodCarry 缩减形（61B2 `hperiodCarry` 签名逐字）。
奇轴 §2 无条件，二元轴经 `binaryCommon_of_hor75` +
4C `common122_two_of_binaryCommon`。 -/
theorem periodCarry_of_hor75
    (horEven : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = 2 * u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y → ∀ j : ZMod 2,
            OR68 (sliceH Y j)
              (compD68 (q := u) (r := v) εq εr))
    (horOdd : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y →
          OR68 (projH Y)
            (compD68 (q := u) (r := v) εq εr)) :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → PureTopP X →
      PeriodP X →
      ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
        SquareMissing.TilesWith (X.image quotP) D' ∧
        SquareBatch2A.CommonResetComplement Y C' := by
  apply periodCarry_of_common75
  intro p q r _ _ _ hp hq hr hpq hpr hqr
  by_cases hp2 : p = 2
  · subst hp2
    exact SquareBatch4C.common122_two_of_binaryCommon hq hr
      (fun e => hpq e.symm) (fun e => hpr e.symm) hqr
      (binaryCommon_of_hor75 horEven horOdd q r)
  · exact common122_odd75 hp hq hr hpq hpr hqr hp2


/-! ## §4 220/221 压缩到 11C 十核心 -/

/-- **220 供给归五核心11**：三比较核心 + 两小 k 网格核心
⇒ `PureFreeResidualSupply`（2B 原签名）。链真消费：
11C `grid220ComparatorSupply_of_cores11` → 5C
`gridDerivation220Supply_of_comparator`；11C→10C→9C→8C→
7C→6C 小核心链 → 5C `gridTiles220Supply_of_cores`；
4C `pureFreeResidual_of_grid_supplies`。2B 供给的型二分/
triple-only 两已证输入不需消费。 -/
theorem pureFreeResidual_of_cores75
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11) :
    SquareBatch2B.PureFreeResidualSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY
    hnoP hnoQ hnoR hres _ _
  exact SquareBatch4C.pureFreeResidual_of_grid_supplies
    (SquareBatch5C.gridDerivation220Supply_of_comparator
      (SquareBatch11C.grid220ComparatorSupply_of_cores11
        hdiv hbig hbin))
    (SquareBatch5C.gridTiles220Supply_of_cores
      (SquareBatch6C.gridTiles220InjectiveCore_of_small
        (SquareBatch7C.gridTiles220InjectiveSmallCore_of_core7
          (SquareBatch8C.gridTiles220InjectiveSmallCore7_of_core8
            (SquareBatch9C.gridTiles220InjectiveSmallCore8_of_core9
              (SquareBatch10C.gridTiles220InjectiveSmallCore9_of_core10
                (SquareBatch11C.gridTiles220InjectiveSmallCore10_of_core11
                  hinj))))))
      (SquareBatch6C.gridTiles220NonInjectiveCore_of_small
        (SquareBatch7C.gridTiles220NonInjectiveSmallCore_of_core7
          (SquareBatch8C.gridTiles220NonInjectiveSmallCore7_of_core8
            (SquareBatch9C.gridTiles220NonInjectiveSmallCore8_of_core9
              (SquareBatch10C.gridTiles220NonInjectiveSmallCore9_of_core10
                (SquareBatch11C.gridTiles220NonInjectiveSmallCore10_of_core11
                  hnoninj)))))))
    hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres

/-- **221 供给归五案核心11**：三重/一型/二型/三型/无型
五核心 ⇒ `PureFreePeeledSupply`（2B 原签名）。链真消费：
11C `peeled221CaseSupply_of_cores11` → 4C
`pureFreePeeled_of_case_supply`。2B 供给的型二分/计数
方程两已证输入不需消费。 -/
theorem pureFreePeeled_of_cores75
    (htriple : SquareBatch11C.Triple221Core11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11)
    (hnone : SquareBatch11C.NoneType221Core11) :
    SquareBatch2B.PureFreePeeledSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY
    hnoP hnoQ hnoR hpeel hcenter _ _
  exact SquareBatch4C.pureFreePeeled_of_case_supply
    (SquareBatch11C.peeled221CaseSupply_of_cores11
      htriple hone htwo hthree hnone)
    hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hpeel hcenter

/-! ## §5 exactlyOne 组装（最小卡点清单） -/

/-- **exactlyOne 组装**：horEven + horOdd（原签名）+
220/221 两供给（2B 原签名）⇒ exactlyOne 原形
（`ForwardSupplies'.exactlyOne` 字段逐字，素数前提在前）。
periodCarry 由 §3 核销，218/219 已删（61B2）。 -/
theorem exactlyOne_of_hor_supplies75
    (horEven : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = 2 * u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y → ∀ j : ZMod 2,
            OR68 (sliceH Y j)
              (compD68 (q := u) (r := v) εq εr))
    (horOdd : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y →
          OR68 (projH Y)
            (compD68 (q := u) (r := v) εq εr))
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      TilesG X ∧ TilesG Y :=
  SquareBatch61B2.exactlyOne_of_remaining61
    (periodCarry_of_hor75 horEven horOdd) h220 h221
    hp hq hr hpq hpr hqr

/-- **exactlyOne 组装（十核心版）**：horEven + horOdd
（原签名）+ 220 五核心11 + 221 五案核心11
⇒ exactlyOne 原形。当前最小卡点清单即此十二项原签名：
两 hor 接口（A 线本体）与十核心（note-220/221 本体）。 -/
theorem exactlyOne_of_hor_cores75
    (horEven : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = 2 * u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y → ∀ j : ZMod 2,
            OR68 (sliceH Y j)
              (compD68 (q := u) (r := v) εq εr))
    (horOdd : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y →
          OR68 (projH Y)
            (compD68 (q := u) (r := v) εq εr))
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (htriple : SquareBatch11C.Triple221Core11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11)
    (hnone : SquareBatch11C.NoneType221Core11)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      TilesG X ∧ TilesG Y :=
  exactlyOne_of_hor_supplies75 horEven horOdd
    (pureFreeResidual_of_cores75 hdiv hbig hbin hinj hnoninj)
    (pureFreePeeled_of_cores75 htriple hone htwo hthree hnone)
    hp hq hr hpq hpr hqr

/-! ## §6 回归例（含 2，真调用） -/

/-- 回归例：奇缺位供给在 `(2,3,5)` 无条件真调用
（`{2,3}` FKMS 支）。 -/
theorem example75b3_oddSupply_235 :
    SquareBatch3C.OddSingletonCanonicalSupply' 2 3 5 :=
  oddSupply75 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- 回归例：periodCarry 奇轴在 `(3,5,2)` 无条件真调用
（周期轴 3 奇、二元轴在 r 位）。 -/
theorem example75b3_periodCarry_352
    {X Y : Finset (Sq 3 5 2)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hPure : PureTopP X) (hper : PeriodP X) :
    ∃ C' D' : Set (ZMod 3 × ZMod (5 ^ 2) × ZMod (2 ^ 2)),
      SquareMissing.TilesWith (X.image quotP) D' ∧
      SquareBatch2A.CommonResetComplement Y C' :=
  periodCarry_odd75 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hY hPure hper

/-- 回归例：exactlyOne 十核心组装在 `(2,3,5)` 真调用
（hor 两接口 + 十核心显式假设保留，不冒充无条件）。 -/
theorem example75b3_exactlyOne_235
    (horEven : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = 2 * u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y → ∀ j : ZMod 2,
            OR68 (sliceH Y j)
              (compD68 (q := u) (r := v) εq εr))
    (horOdd : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        S.card = u * v →
        ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
          IsSpectralPair S Y →
          OR68 (projH Y)
            (compD68 (q := u) (r := v) εq εr))
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (htriple : SquareBatch11C.Triple221Core11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11)
    (hnone : SquareBatch11C.NoneType221Core11) :
    ∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      TilesG X ∧ TilesG Y :=
  exactlyOne_of_hor_cores75 horEven horOdd
    hdiv hbig hbin hinj hnoninj
    htriple hone htwo hthree hnone
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ## 残余登记（精确，不冒充闭合）

exactlyOne 原形**未无条件闭合**。最小卡点清单
（`exactlyOne_of_hor_cores75` 假设逐项）：
1. horEven / horOdd 原签名（对一切不同奇素数对）——
   A 线本体（75A3 hcond、75A4 receiver、75A5/A6
   horOdd 前后半已交付，组装未完）；periodCarry 的
   二元轴支恰归此二项，奇轴支已无条件（§3）。
2. 220 五核心11：`TilesOfSqDvd22011`（§5 二元
   `N = D²F` 入射+shear）、`TilesOfBigCube22011`
   （§§2–4 大立方 product/shear）、
   `BinaryComparator22011`（§1+§5 二元孔洞比较）、
   `GridTiles220InjectiveSmallCore11` /
   `GridTiles220NonInjectiveSmallCore11`（§§2–4 小 k
   网格铺砌）。62B3–66C1 已备数组接收器、孔洞二分、
   comparer 矩形、带符号矩导出；缺图配置供给、
   bundle/shear 谱避零逐案验算与五核心组装。
3. 221 五案核心11：`Triple221Core11`（§1 局部投影
   特征值排除）、`OneType221Core11`（§2 一型显式
   铺砌/奇旁观者）、`TwoType221Core11`（§§3–5 二型
   否决，线限制秩=迹几何步）、`ThreeType221Core11` /
   `NoneType221Core11`（§1）。64C2/65C2 已备矛盾/
   β/迹方程与 shear 打包；缺一型 Fourier 不交步、
   二型秩几何步与五案组装。
已无条件核销：FKMSOdd23（§1）、奇缺位供给（§2）、
periodCarry 奇轴（§3）；218/219 此前已删（53B/61B2）。
-/

#check @fkmsOdd23_75
#check @oddSupply75
#check @periodCarry_of_common75
#check @common122_odd75
#check @periodCarry_odd75
#check @binaryCommon_of_hor75
#check @periodCarry_of_hor75

#print axioms fkmsOdd23_75
#print axioms oddSupply75
#print axioms periodCarry_of_common75
#print axioms common122_odd75
#print axioms periodCarry_odd75
#print axioms binaryCommon_of_hor75
#print axioms periodCarry_of_hor75
#check @pureFreeResidual_of_cores75
#check @pureFreePeeled_of_cores75
#check @exactlyOne_of_hor_supplies75
#check @exactlyOne_of_hor_cores75
#check @example75b3_oddSupply_235
#check @example75b3_periodCarry_352
#check @example75b3_exactlyOne_235
#print axioms pureFreeResidual_of_cores75
#print axioms pureFreePeeled_of_cores75
#print axioms exactlyOne_of_hor_supplies75
#print axioms exactlyOne_of_hor_cores75
#print axioms example75b3_oddSupply_235
#print axioms example75b3_periodCarry_352
#print axioms example75b3_exactlyOne_235

end PaqBRC.SquareBatch75B3
