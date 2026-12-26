module

public import PaqBRC.SquareBatch75B
public import PaqBRC.SquareBatch75B2
public import PaqBRC.SquareBatch75B5
public import PaqBRC.SquareBatch75A1
public import PaqBRC.SquareBatch75A7
public import PaqBRC.SquareBatch75A8

@[expose] public section

/-!
# 三平方 batch75 线 B9：五接口全闭合后顶层组装

五接口已全部无条件闭合：`h23 = SquareBatch75A1.h23_original75`、
`h32 = SquareBatch74A2.h32_original74`、
`hquota = SquareBatch75A2.hquota75`、
`horEven = SquareBatch75A7.horEven75`、
`horOdd = SquareBatch75A8.horOdd75`（原签名逐字）。
本文件代入组装：

* §1 五接口全局形（对一切不同奇素数对 `u v`，与 75B
  `variable` 假设逐字同形）+ `fkms_and_binaryCommon75`
  无条件版。
* §2 `note222_forward75`：`SquareBatch72B4.note222_forward73`
  结论逐字、无五接口假设。
* §3 `bothFull75` 无条件（75B2 `bothFull75_of_binaryCommon`
  经 §1 二元共同补集）。
* §4 exactlyOne 残余精确形：只剩 220 五核心11 +
  221 One/Two/Three 三核心11（原签名逐字显式假设；
  Triple/None 已由 75B5 无条件，hor 两接口已无条件）
  ⇒ exactlyOne 原形；组装字面顶层
  `cyclic_spectral_iff_tiles75'`：任意三不同素数含 2，
  非空 `X ⊆ ZMod (p^2*q^2*r^2)` 普通谱伴存在 ⇔ 铺砌，
  假设恰为该八核心（逐条列明）。**不标双向全过**：
  正向仍条件于八核心；反向半边无条件（batch62）。
* §5 回归例 `(2,3,5)` 真调用。

定义对照：`Red/sliceH/projH` 沿 SquareMissing/64B1；
`OR68/compD68` 沿 68A1/68B1；`Sq/FullPrimPair` 沿
SquareBranches；`FullMarginal` 沿 SquareStar；八核心沿
SquareBatch11C 原名。本文件无新定义、无新 supply Prop、
无新公理、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B9

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70B1

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 五接口全局形（75B `variable` 假设逐字同形） -/

/-- **`hquota` 全局形**：对一切不同奇素数对 `u v`
（75B `hquota` 假设逐字），由 `SquareBatch75A2.hquota75`
无条件供给。 -/
theorem hquota_all75 : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
    u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
    ∀ S : Finset (Red u v 2), S.Nonempty →
      S.card = 2 * u * v →
      ∀ Y : Finset (Red u v 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ u * v :=
  fun u v huI hvI hu hv hu2 hv2 huv =>
    @SquareBatch75A2.hquota75 u v huI hvI hu hv hu2 hv2 huv

/-- **`horEven` 全局形**：对一切不同奇素数对 `u v`
（75B `horEven` 假设逐字），由 `SquareBatch75A7.horEven75`
无条件供给。 -/
theorem horEven_all75 : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
    u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
    ∀ S : Finset (Red u v 2), S.Nonempty →
      S.card = 2 * u * v →
      ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := u) (r := v) εq εr) :=
  fun u v huI hvI hu hv hu2 hv2 huv =>
    @SquareBatch75A7.horEven75 u v huI hvI hu hv hu2 hv2 huv

/-- **`horOdd` 全局形**：对一切不同奇素数对 `u v`
（75B `horOdd` 假设逐字），由 `SquareBatch75A8.horOdd75`
无条件供给。 -/
theorem horOdd_all75 : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
    u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
    ∀ S : Finset (Red u v 2), S.Nonempty →
      S.card = u * v →
      ∃ εq εr : Bool, ∀ Y : Finset (Red u v 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := u) (r := v) εq εr) :=
  fun u v huI hvI hu hv hu2 hv2 huv =>
    @SquareBatch75A8.horOdd75 u v huI hvI hu hv hu2 hv2 huv

/-- **`FKMSOdd23` + 二元共同补集（无条件）**：
75B `fkms_and_binaryCommon75` 五接口全部代入无条件版。 -/
theorem fkms_and_binaryCommon75' :
    SquareBatch52A.FKMSOdd23 ∧
    ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        ∃ C : Set (Red u v 2),
          ∀ Y : Finset (Red u v 2), IsSpectralPair S Y →
            TilesWith Y C :=
  SquareBatch75B.fkms_and_binaryCommon75
    SquareBatch75A1.h23_original75
    SquareBatch74A2.h32_original74
    hquota_all75 horEven_all75 horOdd_all75

/-! ## §2 note222 正向（五接口全 discharge） -/

/-- **note222 正向（batch75，五接口全闭合版）**：
`SquareBatch72B4.note222_forward73` 结论逐字，
`h23/h32/hquota/horEven/horOdd` 五槽位全部由无条件版
（75A1/74A2/75A2/75A7/75A8）discharge，无五接口假设；
仅剩 `q r` 奇不同素数前提。 -/
theorem note222_forward75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    ((SquareBatch52A.FKMSOdd23 ∧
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
            (compD68 (q := q) (r := r) εq εr)) ∧
    (∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∃ D : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
            (A₀.card = 3 ∨ A₀.card = 6) ∧
              CM65 (A₀.image embedH70) ∧
              ∀ Y : Finset (Red 2 3 p),
                IsSpectralPair S Y → ∀ j : ZMod p,
                OR68 (sliceH Y j) D ∧
                  TilesWith (sliceH Y j) ↑D) ∧
    (∀ S : Finset (Red q r 2),
      (∃ A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        CM65 (A.image embedH70) ∧ A.card = q * r ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          SquareBatch4D.IsSpectralPair₂₂ A (sliceH Y j)) →
      ∃ εq εr : Bool,
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr)) :=
  SquareBatch72B4.note222_forward73 hq hr hq2 hr2 hqr
    SquareBatch75A1.h23_original75
    SquareBatch74A2.h32_original74
    (SquareBatch75A2.hquota75 hq hr hq2 hr2 hqr)
    (SquareBatch75A7.horEven75 hq hr hq2 hr2 hqr)
    (SquareBatch75A8.horOdd75 hq hr hq2 hr2 hqr)

/-! ## §3 bothFull 无条件 -/

/-- **`bothFull` 字段本体（无条件）**：签名与
`SquareBatch3C.ForwardSupplies'.bothFull` 字段逐字一致
（任意三不同素数含 2）。75B2 `bothFull75_of_binaryCommon`
经 §1 无条件二元共同补集 discharge 唯一输入。 -/
theorem bothFull75 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      TilesG X ∧ TilesG Y :=
  SquareBatch75B2.bothFull75_of_binaryCommon
    fkms_and_binaryCommon75'.2 hp hq hr hpq hpr hqr

/-! ## §4 exactlyOne 残余精确形（八核心）+ 字面顶层 iff -/

/-- **exactlyOne 组装（八核心版，残余精确）**：
220 五核心11 + 221 One/Two/Three 三核心11（原签名逐字
显式假设）⇒ exactlyOne 原形
（`ForwardSupplies'.exactlyOne` 字段逐字，任意三不同
素数含 2）。horEven/horOdd 已无条件（§1），221
Triple/None 已无条件（75B5 `pureFreePeeled_of_three_cores75`），
220 经 75B3 `pureFreeResidual_of_cores75`，组装经 75B3
`exactlyOne_of_hor_supplies75`。 -/
theorem exactlyOne75_of_eight_cores
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      TilesG X ∧ TilesG Y :=
  SquareBatch75B3.exactlyOne_of_hor_supplies75
    horEven_all75 horOdd_all75
    (SquareBatch75B3.pureFreeResidual_of_cores75
      hdiv hbig hbin hinj hnoninj)
    (SquareBatch75B5.pureFreePeeled_of_three_cores75
      hone htwo hthree)
    hp hq hr hpq hpr hqr

/-- **字面顶层 iff（八核心版，残余精确）**：任意三不同
素数含 2，非空 `X ⊆ ZMod (p^2*q^2*r^2)`，
普通谱伴存在 ⇔ `X` 铺砌。假设恰为八核心（逐条）：
220 五核心11 `TilesOfSqDvd22011 / TilesOfBigCube22011 /
BinaryComparator22011 / GridTiles220InjectiveSmallCore11 /
GridTiles220NonInjectiveSmallCore11` + 221 三核心11
`OneType221Core11 / TwoType221Core11 / ThreeType221Core11`
（皆 SquareBatch11C 原签名）。五接口与 bothFull 已
无条件 discharge（§1/§3），反向半边无条件（batch62）；
**正向仍条件于八核心，不标双向全过**。组装经 75B
`cyclic_spectral_iff_tiles75` 真消费。 -/
theorem cyclic_spectral_iff_tiles75' (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  SquareBatch75B.cyclic_spectral_iff_tiles75
    SquareBatch75A1.h23_original75
    SquareBatch74A2.h32_original74
    hquota_all75 horEven_all75 horOdd_all75
    hp hq hr hpq hpr hqr
    (bothFull75 hp hq hr hpq hpr hqr)
    (exactlyOne75_of_eight_cores
      hdiv hbig hbin hinj hnoninj hone htwo hthree
      hp hq hr hpq hpr hqr)
    hX

/-! ## §5 回归例 (2,3,5) 真调用 -/

/-- 回归例：`note222_forward75` 在奇素数对 `(3,5)`
（`(2,3,5)` 的奇轴对）无条件真调用，取合取包前两
成分 `FKMSOdd23` 与 `Red 3 5 2` 二元共同补集。 -/
theorem example75b9_forward_35 :
    SquareBatch52A.FKMSOdd23 ∧
    ∀ S : Finset (Red 3 5 2), S.Nonempty →
      ∃ C : Set (Red 3 5 2),
        ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y →
          TilesWith Y C :=
  let h := note222_forward75 (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  ⟨h.1.1.1, h.1.1.2.1⟩

/-- 回归例：`bothFull75` 无条件版在 `(2,3,5)` 真调用
（无任何显式残余假设）。 -/
theorem example75b9_bothFull_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hXm : SquareStar.FullMarginal X)
    (hYm : SquareStar.FullMarginal Y)
    (hXF : FullPrimPair X) (hYF : FullPrimPair Y) :
    TilesG X ∧ TilesG Y :=
  bothFull75 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    X Y hs hXm hYm hXF hYF

/-- 回归例：字面顶层 iff 八核心版在 `(2,3,5)` 真调用
（八核心显式假设保留，不冒充无条件）。 -/
theorem example75b9_top_235
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11)
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles75' (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hdiv hbig hbin hinj hnoninj hone htwo hthree hX

#check @hquota_all75
#check @horEven_all75
#check @horOdd_all75
#check @fkms_and_binaryCommon75'
#check @note222_forward75
#check @bothFull75
#check @exactlyOne75_of_eight_cores
#check @cyclic_spectral_iff_tiles75'
#check @example75b9_forward_35
#check @example75b9_bothFull_235
#check @example75b9_top_235

#print axioms hquota_all75
#print axioms horEven_all75
#print axioms horOdd_all75
#print axioms fkms_and_binaryCommon75'
#print axioms note222_forward75
#print axioms bothFull75
#print axioms exactlyOne75_of_eight_cores
#print axioms cyclic_spectral_iff_tiles75'
#print axioms example75b9_forward_35
#print axioms example75b9_bothFull_235
#print axioms example75b9_top_235

/-! ## 残余登记（精确，不冒充闭合）

* 已无条件：五接口 `h23/h32/hquota/horEven/horOdd`
  （75A1/74A2/75A2/75A7/75A8）、`note222_forward75`
  全合取包、`FKMSOdd23` + 二元共同补集、`bothFull75`、
  字面反向（batch62，经 75B）。
* 顶层正向残余恰八核心（SquareBatch11C 原签名，
  `cyclic_spectral_iff_tiles75'` 假设逐条）：
  220 五核心11 — `TilesOfSqDvd22011`、
  `TilesOfBigCube22011`、`BinaryComparator22011`、
  `GridTiles220InjectiveSmallCore11`、
  `GridTiles220NonInjectiveSmallCore11`；
  221 三核心11 — `OneType221Core11`、
  `TwoType221Core11`、`ThreeType221Core11`。
  （221 `Triple221Core11/NoneType221Core11` 已由 75B5
  无条件，不在残余内。）
* 八核心本体闭合后（B4/B6/B7/B8 等线）协调代入
  `exactlyOne75_of_eight_cores` /
  `cyclic_spectral_iff_tiles75'` 即得最终无条件字面
  iff；在此之前不标双向全过。无新 supply Prop。 -/

end PaqBRC.SquareBatch75B9
