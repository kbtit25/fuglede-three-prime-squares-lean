module

public import PaqBRC.SquareBatch72B4
public import PaqBRC.SquareBatch62C2
public import PaqBRC.SquareBatch3C
public import PaqBRC.SquareBatch2C
public import PaqBRC.SquareBatch4C
public import PaqBRC.SquareBatch52A
public import PaqBRC.SquareBatch13A
public import PaqBRC.SquareBatch13B
public import PaqBRC.SquareBatch64B1
public import PaqBRC.SquareBatch68A1
public import PaqBRC.SquareBatch68B1

@[expose] public section

/-!
# 三平方 batch75 线 B：字面循环群组装桥核查 + 形式化

派单 batch75 A4 的组装核查：`SquareBatch72B4.note222_forward73`
（h45-free，结论为合取包）+ 原五接口
`h23/h32/hquota/horEven/horOdd` + batch62 无条件反向
`SquareBatch62C2.square_reverse_62`，能否推出字面循环群
`ZMod (p^2*q^2*r^2)`（任意三不同素数含 2）普通谱 ⇔ 铺砌。

## 核查结论（先行，精确）

**五接口 discharge 后，forward73 合取包本身不直接给出
`Sq p q r` 正向。** 合取包成分逐项是：
`FKMSOdd23`（Red 2 3 p / Red 3 2 p 受限 FKMS）、
`Red q r 2`（q r 奇）二元共同补集、CM mate cover、
OR⇒TilesWith、full-fibre horEven、h23/h32 common-D 片包、
CM-source horEven。没有任何成分是
`Sq p q r` 谱对 ⇒ 双岸铺砌，也没有成分覆盖
note-222 §2 bothFull（双方满阶差：215 交叉楔
`AtlasCrossPeriodRow11` 残余析取，66C2 登记未闭合）与
§3 exactlyOne（恰一侧满阶差：220/221
`PureFreeResidualSupply/PureFreePeeledSupply` 本体，
61B2 后只删 219，220/221 未闭合）两分支。
既有顶层分流 `SquareBatch3C.square_forward_of_supplies'`
吃 `ForwardSupplies' p q r` 五字段
（missingP'/missingQ'/missingR' + bothFull + exactlyOne）；
forward73 包 + 五接口恰好供给 missing 三字段
（见下），bothFull/exactlyOne 两字段不在包内、
也不由五接口推出（五接口是 Red 形 fold/quota/OR 接口，
与 Sq 满阶差分支无已证蕴含）。**这就是最小卡点：
`ForwardSupplies'.bothFull` 与 `.exactlyOne` 两字段原形。**
不假装闭合：本文件把两字段以原签名逐字显式假设呈现，
协调代入五接口无条件版后，顶层仍条件于这两字段；
两字段本体闭合（215 交叉行 + 220/221）后即得最终无条件定理。

## 本文件真证（组装链）

* §1 forward73 包提取：五接口（h23/h32 原签名逐字；
  hquota/horEven/horOdd 对一切不同奇素数对原签名逐字）
  ⇒ `FKMSOdd23` ∧ 一切不同奇素数对的
  `Red u v 2` 二元共同补集（forward73 合取包前两成分真消费）。
* §2 missing 三字段供给：任意三不同素数 `a b c`，
  `c ≠ 2 → OddSingletonCanonicalSupply' a b c` 且
  `c = 2 → BinarySingletonEndpointSupply' a b`。
  路线：全奇走 13B Uyar all-odd；一平方轴为 2、另一
  `> 4` 走 13B Uyar square-two；`{a,b} = {2,3}` 走
  FKMSOdd23 + 52A 等价 + 13A 小包（已证）；
  `c = 2` 走二元共同补集 + 4C
  `binaryEndpoint'_of_binaryCommon`。
  于是 `ForwardSupplies' p q r` 只剩 bothFull/exactlyOne
  两显式字段。
* §3 产品正向：五接口 + bothFull + exactlyOne（原形）
  ⇒ `Sq p q r` 非空真谱对双岸 `TilesG`
  （3C `square_forward_of_supplies'` 真消费）。
* §4 字面循环群：CRT 桥（2C `squareCrtPhi/Psi`、
  `isCyclicSpectralPair_square_iff`、`tiles_square_crt_iff`）
  给字面正向；字面反向无条件（62C2 `square_reverse_62`
  + CRT 桥，频率岸经 `Psi` 回提）；合成字面顶层 iff：
  非空 `X ⊆ ZMod (p^2*q^2*r^2)`，
  `(∃ Y 非空, IsCyclicSpectralPair X Y) ↔ ReflectDigit.Tiles X`，
  条件恰为五接口 + bothFull + exactlyOne 显式假设。
  普通谱定义核对：`IsCyclicSpectralPair` 即
  `IsSpectralTable (fun x y => stdAddChar (x*y))`
  （CRTBridge 原义）；`ReflectDigit.Tiles` 即
  `∃ T, ∀ z, ∃! a : X × T, a.1 + a.2 = z`（原义）；
  产品侧 `IsSpectralPair`/`TilesG`/`TilesWith` 沿原义。
* §5 回归例 (2,3,5)：顶层 iff 真调用（假设显式保留）+
  字面反向无条件真调用。

定义对照：`Red/sliceH/projH` 沿 SquareMissing/64B1；
`OR68/compD68` 沿 68A1/68B1；`Sq/FullPrimPair` 沿
SquareBranches；`FullMarginal` 沿 SquareStar；
`ForwardSupplies'/OddSingletonCanonicalSupply'/
BinarySingletonEndpointSupply'` 沿 3C；
`BinaryCommonComplementSupply'` 沿 4C；
`FKMSOdd23/FamilyOdd23Supply` 沿 52A。
本文件无新定义、无新 supply Prop、无新公理、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §0 五接口的显式假设形（原签名逐字）

`h23/h32` 与 `note222_forward73` 签名逐字相同；
`hquota/horEven/horOdd` 对一切不同奇素数对 `u v`
逐字相同（forward73 中 `q r` 的位置换成 `u v`）。
以 `variable` 束缚呈现仅为本文件内复用，
每条定理的假设展开即原签名，不打包成新 Prop 定义
（`variable` 假设在定理签名中逐条显式出现）。 -/

variable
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
  (hquota : ∀ u v : ℕ, [NeZero u] → [NeZero v] →
    u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
    ∀ S : Finset (Red u v 2), S.Nonempty →
      S.card = 2 * u * v →
      ∀ Y : Finset (Red u v 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ u * v)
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

/-! ## §1 forward73 包提取：FKMSOdd23 + 二元共同补集 -/

include h23 h32 hquota horEven horOdd in
/-- **forward73 包前两成分**：五接口 ⇒ `FKMSOdd23` ∧
一切不同奇素数对 `u v` 的 `Red u v 2` 二元共同补集
（固定非空岸有只依赖它的补集铺砌一切谱伙伴）。
真消费 `SquareBatch72B4.note222_forward73`。 -/
theorem fkms_and_binaryCommon75 :
    SquareBatch52A.FKMSOdd23 ∧
    ∀ u v : ℕ, [NeZero u] → [NeZero v] →
      u.Prime → v.Prime → u ≠ 2 → v ≠ 2 → u ≠ v →
      ∀ S : Finset (Red u v 2), S.Nonempty →
        ∃ C : Set (Red u v 2),
          ∀ Y : Finset (Red u v 2), IsSpectralPair S Y →
            TilesWith Y C := by
  have hpack := fun u v (huI : NeZero u) (hvI : NeZero v)
      (hu : u.Prime) (hv : v.Prime) (hu2 : u ≠ 2)
      (hv2 : v ≠ 2) (huv : u ≠ v) =>
    @SquareBatch72B4.note222_forward73 u v huI hvI hu hv hu2
      hv2 huv h23 h32
      (@hquota u v huI hvI hu hv hu2 hv2 huv)
      (@horEven u v huI hvI hu hv hu2 hv2 huv)
      (@horOdd u v huI hvI hu hv hu2 hv2 huv)
  refine ⟨(hpack 3 5 inferInstance inferInstance
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1.1.1, ?_⟩
  intro u v huI hvI hu hv hu2 hv2 huv
  exact (hpack u v huI hvI hu hv hu2 hv2 huv).1.1.2.1

/-! ## §2 missing 三字段供给 -/

include h23 h32 hquota horEven horOdd in
/-- **missing 供给（任意三不同素数）**：缺位轴 `c` 奇时
`OddSingletonCanonicalSupply' a b c`，`c = 2` 时
`BinarySingletonEndpointSupply' a b`。五接口经 §1 供给
FKMSOdd23 与二元共同补集；其余情形 Uyar 路由已证。 -/
theorem missing_supply75 {a b c : ℕ} [NeZero a] [NeZero b]
    [NeZero c] (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (c ≠ 2 → SquareBatch3C.OddSingletonCanonicalSupply' a b c) ∧
    (c = 2 → SquareBatch3C.BinarySingletonEndpointSupply' a b) := by
  obtain ⟨hfkms, hbin⟩ := fkms_and_binaryCommon75 h23 h32
    hquota horEven horOdd
  constructor
  · intro hc2
    intro _ _ _ _ _ _ _ S hS
    by_cases ha2 : a = 2
    · subst ha2
      by_cases hb3 : b = 3
      · subst hb3
        have hfam : SquareBatch52A.FamilyOdd23Supply :=
          (SquareBatch52A.familyOdd23Supply_iff_fkmsOdd23
            SquareBatch13A.smallPackV2Ordinary_proved).mpr hfkms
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
              SquareBatch13A.smallPackV2Ordinary_proved).mpr hfkms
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
  · intro hc2
    subst hc2
    have ha2 : a ≠ 2 := hac
    have hb2 : b ≠ 2 := hbc
    apply SquareBatch4C.binaryEndpoint'_of_binaryCommon
    intro _ _ _ _ _ S hS
    exact hbin a b ha hb ha2 hb2 hab S hS

include h23 h32 hquota horEven horOdd in
/-- **`ForwardSupplies' p q r` 组装**：missing 三字段由
§2 供给；bothFull/exactlyOne 两字段原签名逐字显式假设
（最小卡点，见文件头）。 -/
theorem forwardSupplies75 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hBothFull :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        FullPrimPair X → FullPrimPair Y →
        TilesG X ∧ TilesG Y)
    (hExactlyOne :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
        (¬ FullPrimPair X ∧ FullPrimPair Y) →
        TilesG X ∧ TilesG Y) :
    SquareBatch3C.ForwardSupplies' p q r where
  missingP' := missing_supply75 h23 h32 hquota horEven horOdd
    hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr)
  missingQ' := missing_supply75 h23 h32 hquota horEven horOdd
    hp hr hq hpr hpq (Ne.symm hqr)
  missingR' := missing_supply75 h23 h32 hquota horEven horOdd
    hp hq hr hpq hpr hqr
  bothFull := hBothFull
  exactlyOne := hExactlyOne

/-! ## §3 产品正向 -/

include h23 h32 hquota horEven horOdd in
/-- **产品正向（条件形，残余精确）**：五接口 +
bothFull + exactlyOne（原形）⇒ `Sq p q r` 非空真谱对
双岸铺砌。 -/
theorem square_forward75 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hBothFull :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        FullPrimPair X → FullPrimPair Y →
        TilesG X ∧ TilesG Y)
    (hExactlyOne :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
        (¬ FullPrimPair X ∧ FullPrimPair Y) →
        TilesG X ∧ TilesG Y)
    {X Y : Finset (Sq p q r)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y) :
    TilesG X ∧ TilesG Y :=
  SquareBatch3C.square_forward_of_supplies' hp hq hr hpq hpr hqr
    (forwardSupplies75 h23 h32 hquota horEven horOdd
      hp hq hr hpq hpr hqr hBothFull hExactlyOne) hX hs

/-! ## §4 字面循环群正向 / 反向 / iff -/

include h23 h32 hquota horEven horOdd in
/-- **字面正向（条件形）**：五接口 + bothFull +
exactlyOne ⇒ 字面 `ZMod (p^2*q^2*r^2)` 非空普通谱对
双岸铺砌（原 `Y` 本身）。CRT 桥真消费。 -/
theorem cyclic_forward75 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hBothFull :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        FullPrimPair X → FullPrimPair Y →
        TilesG X ∧ TilesG Y)
    (hExactlyOne :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
        (¬ FullPrimPair X ∧ FullPrimPair Y) →
        TilesG X ∧ TilesG Y)
    {X Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty)
    (hs : CRTBridge.IsCyclicSpectralPair X Y) :
    ReflectDigit.Tiles X ∧ ReflectDigit.Tiles Y :=
  SquareBatch2C.cyclic_tiles_of_product_tiles hp hq hr hpq hpr hqr
    (fun X' Y' hX' hs' =>
      square_forward75 h23 h32 hquota horEven horOdd
        hp hq hr hpq hpr hqr hBothFull hExactlyOne hX' hs')
    hX hs

/-- **字面反向（无条件）**：任意三不同素数含 2，
`X ⊆ ZMod (p^2*q^2*r^2)` 非空铺砌 ⇒ 存在非空普通谱伴
`Y`。62C2 `square_reverse_62` + CRT 桥真消费。 -/
theorem cyclic_reverse75 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) (hTiles : ReflectDigit.Tiles X) :
    ∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y := by
  classical
  haveI : NeZero (p ^ 2 * q ^ 2 * r ^ 2) :=
    ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (NeZero.ne p))
      (pow_ne_zero 2 (NeZero.ne q)))
      (pow_ne_zero 2 (NeZero.ne r))⟩
  set Φ := SquareBatch2C.squareCrtPhi hp hq hr hpq hpr hqr
  set Ψ := SquareBatch2C.squareCrtPsi hp hq hr hpq hpr hqr
  have hTilesSq : TilesG (X.image Φ) :=
    (SquareBatch2C.tiles_square_crt_iff hp hq hr hpq hpr hqr).mp
      hTiles
  obtain ⟨Y', hY', hs'⟩ := SquareBatch62C2.square_reverse_62
    hp hq hr hpq hpr hqr (hX.image Φ) hTilesSq
  refine ⟨Y'.image Ψ.symm, hY'.image _, ?_⟩
  apply (SquareBatch2C.isCyclicSpectralPair_square_iff
    hp hq hr hpq hpr hqr).mpr
  have himg : (Y'.image Ψ.symm).image Ψ = Y' := by
    rw [Finset.image_image]
    simp only [Function.comp_def, AddEquiv.apply_symm_apply]
    exact Finset.image_id'
  rwa [himg]

include h23 h32 hquota horEven horOdd in
/-- **字面顶层 iff（条件形，残余精确）**：任意三不同
素数含 2，非空 `X ⊆ ZMod (p^2*q^2*r^2)`，
普通谱伴存在 ⇔ `X` 铺砌。条件恰为五接口原签名 +
bothFull/exactlyOne 两字段原形（最小卡点）；
反向半边无条件。 -/
theorem cyclic_spectral_iff_tiles75 (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hBothFull :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        FullPrimPair X → FullPrimPair Y →
        TilesG X ∧ TilesG Y)
    (hExactlyOne :
      ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
        (¬ FullPrimPair X ∧ FullPrimPair Y) →
        TilesG X ∧ TilesG Y)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X := by
  constructor
  · rintro ⟨Y, -, hs⟩
    exact (cyclic_forward75 h23 h32 hquota horEven horOdd
      hp hq hr hpq hpr hqr hBothFull hExactlyOne hX hs).1
  · intro hTiles
    exact cyclic_reverse75 hp hq hr hpq hpr hqr hX hTiles

/-! ## §5 回归例 (2,3,5) -/

include h23 h32 hquota horEven horOdd in
/-- 回归例：字面顶层 iff 在 `(2,3,5)` 真调用
（五接口 + bothFull/exactlyOne 显式假设保留）。 -/
theorem example75_top_235
    (hBothFull :
      ∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        FullPrimPair X → FullPrimPair Y →
        TilesG X ∧ TilesG Y)
    (hExactlyOne :
      ∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
        SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
        (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
        (¬ FullPrimPair X ∧ FullPrimPair Y) →
        TilesG X ∧ TilesG Y)
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles75 h23 h32 hquota horEven horOdd
    Nat.prime_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hBothFull hExactlyOne hX

/-- 回归例：字面反向在 `(2,3,5)` 无条件真调用。 -/
theorem example75_reverse_235
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) (hTiles : ReflectDigit.Tiles X) :
    ∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y :=
  cyclic_reverse75 Nat.prime_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hX hTiles

#check @fkms_and_binaryCommon75
#check @missing_supply75
#check @forwardSupplies75
#check @square_forward75
#check @cyclic_forward75
#check @cyclic_reverse75
#check @cyclic_spectral_iff_tiles75
#check @example75_top_235
#check @example75_reverse_235

#print axioms fkms_and_binaryCommon75
#print axioms missing_supply75
#print axioms forwardSupplies75
#print axioms square_forward75
#print axioms cyclic_forward75
#print axioms cyclic_reverse75
#print axioms cyclic_spectral_iff_tiles75
#print axioms example75_top_235
#print axioms example75_reverse_235

end PaqBRC.SquareBatch75B
