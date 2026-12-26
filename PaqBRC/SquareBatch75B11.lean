module

public import PaqBRC.SquareBatch75B8
public import PaqBRC.SquareBatch75B9

@[expose] public section

/-!
# 三平方 batch75 线 B11：七核心版字面顶层组装

75B9 字面 iff 残余八核心中 `ThreeType221Core11`
已由 75B8 `threeType221Core11_75` 无条件闭合；
本文件代入，得残余恰七核心（220 五核心11 +
221 One/Two 两核心11，原签名逐字显式假设）的
exactlyOne 与字面循环群谱⇔铺砌 iff。五接口
（h23/h32/hquota/horEven/horOdd）、bothFull、
221 Triple/None/Three 皆已无条件；反向无条件
（batch62）。**正向仍条件于七核心，不标双向
全过。** 无新定义、无新 supply Prop。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B11

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- **exactlyOne 组装（七核心版）**：220 五核心11
+ 221 One/Two 两核心11 ⇒ exactlyOne 原形
（Three 已由 75B8 discharge）。 -/
theorem exactlyOne75_of_seven_cores
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      TilesG X ∧ TilesG Y :=
  SquareBatch75B9.exactlyOne75_of_eight_cores
    hdiv hbig hbin hinj hnoninj hone htwo
    SquareBatch75B8.threeType221Core11_75
    hp hq hr hpq hpr hqr

/-- **字面顶层 iff（七核心版，batch75 最终形）**：
任意三不同素数含 2，非空
`X ⊆ ZMod (p^2*q^2*r^2)`，普通谱伴存在 ⇔
`X` 铺砌。假设恰为七核心逐条（220 五核心11 +
221 One/Two 两核心11，皆 SquareBatch11C 原签名）；
五接口、bothFull、221 Triple/None/Three 已无条件
discharge，反向半边无条件。**正向条件于七核心，
不标双向全过。** -/
theorem cyclic_spectral_iff_tiles75_seven
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  SquareBatch75B9.cyclic_spectral_iff_tiles75'
    hp hq hr hpq hpr hqr
    hdiv hbig hbin hinj hnoninj hone htwo
    SquareBatch75B8.threeType221Core11_75 hX

/-- 回归例：(2,3,5) 七核心版字面 iff 真调用
（七核心假设显式保留）。 -/
theorem example75b11_top_235
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles75_seven
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    hdiv hbig hbin hinj hnoninj hone htwo hX

/-! ## 残余登记（精确）
字面顶层正向残余恰七核心：220 五核心11
（TilesOfSqDvd22011 / TilesOfBigCube22011 /
BinaryComparator22011 /
GridTiles220InjectiveSmallCore11 /
GridTiles220NonInjectiveSmallCore11，75B4/75B10
已证子步与卡点登记）+ 221 One/Two 两核心11
（OneType221Core11 / TwoType221Core11，75B6/75B7
子步与卡点登记）。五接口、bothFull、221
Triple/None/Three、反向皆无条件。不标双向全过。
-/

#check @exactlyOne75_of_seven_cores
#check @cyclic_spectral_iff_tiles75_seven
#check @example75b11_top_235

#print axioms exactlyOne75_of_seven_cores
#print axioms cyclic_spectral_iff_tiles75_seven
#print axioms example75b11_top_235

end PaqBRC.SquareBatch75B11
