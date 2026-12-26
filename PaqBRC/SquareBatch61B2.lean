module

public import PaqBRC.SquareBatch60B2

@[expose] public section

/-!
# 三平方 batch61 项 61B2：219 单点核心 + cubeCore11 总表接合

派单：batch61 61B2（基线 batch60 `b9e3e17`）。原核心
`SquareBatch11C.Modal219CubeCore11` 已由 60B2
`modal219CubeCore11` 真证，本批不重做，实消费进原 Modal219
组装链；219 singleton 原硬核
`SquareBatch11C.Modal219SingletonCore11` 此前已由 53B
`modal219SingletonCore11_53`（附件本体）真证并 routing 至
`SquareBatch5C.Planar219SingletonCore`（`planar219SingletonCore53`），
故单点支无剩余本体，本批只做两支的实际总表接合：

1. **cube 支逐级 routing**：60B2 `modal219CubeCore11` 经
   11C→10C→9C→8C→7C 各级原缩减定理核销至
   `SquareBatch6C.Modal219CubeCore`，再经 6C
   `planar219CubeCore_of_modal`（幂等矛盾真调用）得
   `SquareBatch5C.Planar219CubeCore`。
2. **219 原供给闭合**：5C `planar219Supply_of_cores` 真消费
   cube 支（本批）与 singleton 支（53B）得
   `SquareBatch4C.Planar219Supply`；4C
   `pureFreeCenterless_of_planar_supply` 给出原总表字段
   `SquareBatch2B.PureFreeCenterlessSupply` 无条件成立
   （其型恰二元/立方界/三对型三项额外输入不需消费，
   平面供给在更少假设下已给 `False`）。
3. **总表删项证据**：54A `exactlyOneSupplies'_of_remaining54`
   原吃 `h219 : PureFreeCenterlessSupply`；本批以 2 的无条件
   供给真填该字段，得只剩 periodCarry/220/221 三输入的
   `ExactlyOneSupplies'` 组装，并经 4A 原组装给 exactlyOne /
   中心化两岸铺砌的同形结论。原顶层 supply 清单中 219
   （CubeCore 与 SingletonCore 两支）至此实际移除。

不改原命题/定义、不加假设、无新造 supply Prop。顶层正反
仍条件（periodCarry/220/221 及 S3/反向等不在本项），
不标三平方过 Lean。
-/

namespace PaqBRC.SquareBatch61B2

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. cube 支逐级 routing（60B2 本体真消费） -/

/-- routing 一级：60B2 `modal219CubeCore11` ⇒ core10
（11C 原缩减真调用）。 -/
theorem modal219CubeCore10_61 :
    PaqBRC.SquareBatch10C.Modal219CubeCore10 :=
  PaqBRC.SquareBatch11C.modal219CubeCore10_of_core11
    PaqBRC.SquareBatch60B2.modal219CubeCore11

/-- routing：core10 ⇒ core9（10C 原缩减真调用）。 -/
theorem modal219CubeCore9_61 :
    PaqBRC.SquareBatch9C.Modal219CubeCore9 :=
  PaqBRC.SquareBatch10C.modal219CubeCore9_of_core10
    modal219CubeCore10_61

/-- routing：core9 ⇒ core8（9C 原缩减真调用）。 -/
theorem modal219CubeCore8_61 :
    PaqBRC.SquareBatch8C.Modal219CubeCore8 :=
  PaqBRC.SquareBatch9C.modal219CubeCore8_of_core9
    modal219CubeCore9_61

/-- routing：core8 ⇒ core7（8C 原缩减真调用）。 -/
theorem modal219CubeCore7_61 :
    PaqBRC.SquareBatch7C.Modal219CubeCore7 :=
  PaqBRC.SquareBatch8C.modal219CubeCore7_of_core8
    modal219CubeCore8_61

/-- routing 终点一：6C 立方模态核心无条件核销。 -/
theorem modal219CubeCore61 :
    PaqBRC.SquareBatch6C.Modal219CubeCore :=
  PaqBRC.SquareBatch7C.modal219CubeCore_of_core7
    modal219CubeCore7_61

/-- routing 终点二：5C 平面立方核心无条件核销
（6C `planar219CubeCore_of_modal` 真调用，幂等矛盾在内）。 -/
theorem planar219CubeCore61 :
    PaqBRC.SquareBatch5C.Planar219CubeCore :=
  PaqBRC.SquareBatch6C.planar219CubeCore_of_modal
    modal219CubeCore61

/-! ## 2. 219 原供给闭合（cube 本批 + singleton 53B） -/

/-- **219 平面供给无条件闭合**：5C `planar219Supply_of_cores`
真消费本批 cube 支与 53B singleton 支
（`planar219SingletonCore53`，原 core 本体
`modal219SingletonCore11_53` 的 routing 终点）。 -/
theorem planar219Supply61 :
    PaqBRC.SquareBatch4C.Planar219Supply :=
  PaqBRC.SquareBatch5C.planar219Supply_of_cores
    planar219CubeCore61
    PaqBRC.SquareBatch53B.planar219SingletonCore53

/-- **219 总表字段无条件核销**：原
`SquareBatch2B.PureFreeCenterlessSupply`（exactlyOne 总表
219 字段的缩减形）由 4C `pureFreeCenterless_of_planar_supply`
真消费 `planar219Supply61` 给出；原签名三项已证分类输入
（型恰二元/公共轴立方界/三对型不全）原样保留在类型中，
不需消费——平面供给在更少假设下已得 `False`。 -/
theorem pureFreeCenterlessSupply61 :
    PaqBRC.SquareBatch2B.PureFreeCenterlessSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR _htype _hcubeBound _hnotAll
  exact PaqBRC.SquareBatch4C.pureFreeCenterless_of_planar_supply
    planar219Supply61 hp hq hr hpq hpr hqr hs hX hY hcenter
    hnoP hnoQ hnoR

/-! ## 3. 总表删项：exactlyOne 组装不再吃 219 输入 -/

/-- **exactlyOne 缩减供给组装（219 已删）**：54A
`exactlyOneSupplies'_of_remaining54` 的 `h219` 字段由本批
无条件 `pureFreeCenterlessSupply61` 真填；剩余输入恰为
periodCarry 商侧补集、220、221 三项（218 已由 53B 填，
219 已由本批填）。 -/
theorem exactlyOneSupplies'_of_remaining61
    (hperiodCarry :
      ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
        p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
        ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
        FullPrimPair X → FullLowStar Y → PureTopP X →
        PeriodP X →
        ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
          SquareMissing.TilesWith (X.image quotP) D' ∧
          SquareBatch2A.CommonResetComplement Y C')
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply) :
    SquareBatch4A.ExactlyOneSupplies' :=
  PaqBRC.SquareBatch54A.exactlyOneSupplies'_of_remaining54
    hperiodCarry pureFreeCenterlessSupply61 h220 h221

/-- **exactlyOne 组装（219 已删）**：签名与 4A
`exactlyOne_of_supplies'` 一致，供给只剩 periodCarry/220/221。 -/
theorem exactlyOne_of_remaining61
    (hperiodCarry :
      ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
        p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
        ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
        FullPrimPair X → FullLowStar Y → PureTopP X →
        PeriodP X →
        ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
          SquareMissing.TilesWith (X.image quotP) D' ∧
          SquareBatch2A.CommonResetComplement Y C')
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  PaqBRC.SquareBatch4A.exactlyOne_of_supplies'
    (exactlyOneSupplies'_of_remaining61 hperiodCarry h220 h221)
    hp hq hr hpq hpr hqr

/-- **中心化两岸铺砌组装（219 已删）**：签名与 4A
`tiles_both_of_centered'` 一致，供给只剩 periodCarry/220/221。 -/
theorem tiles_both_of_centered61
    (hperiodCarry :
      ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
        p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
        ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
        FullPrimPair X → FullLowStar Y → PureTopP X →
        PeriodP X →
        ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
          SquareMissing.TilesWith (X.image quotP) D' ∧
          SquareBatch2A.CommonResetComplement Y C')
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  PaqBRC.SquareBatch4A.tiles_both_of_centered'
    (exactlyOneSupplies'_of_remaining61 hperiodCarry h220 h221)
    hp hq hr hpq hpr hqr hs hX hY

/-! ## 4. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2`）：219 总表字段在原素数 `(2,3,5)` 的
真实例化（素数/相异前提由 `norm_num` 给出，供给本体为
本批证明项的真调用；其余原前提原样保留在类型中）。 -/
def pureFreeCenterlessAt235 :=
  @pureFreeCenterlessSupply61 2 3 5 _ _ _
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- 本批核销打包：cube routing 两终点 + 219 平面供给 +
219 总表字段。顶层仍依赖 periodCarry/220/221 等其余供给，
不标过 Lean。 -/
theorem batch61B2_package :
    PaqBRC.SquareBatch6C.Modal219CubeCore ∧
    PaqBRC.SquareBatch5C.Planar219CubeCore ∧
    PaqBRC.SquareBatch4C.Planar219Supply ∧
    PaqBRC.SquareBatch2B.PureFreeCenterlessSupply :=
  ⟨modal219CubeCore61, planar219CubeCore61, planar219Supply61,
   pureFreeCenterlessSupply61⟩

#check @modal219CubeCore10_61
#check @modal219CubeCore61
#check @planar219CubeCore61
#check @planar219Supply61
#check @pureFreeCenterlessSupply61
#check @exactlyOneSupplies'_of_remaining61
#check @exactlyOne_of_remaining61
#check @tiles_both_of_centered61
#check @pureFreeCenterlessAt235
#check @batch61B2_package

#print axioms modal219CubeCore10_61
#print axioms modal219CubeCore9_61
#print axioms modal219CubeCore8_61
#print axioms modal219CubeCore7_61
#print axioms modal219CubeCore61
#print axioms planar219CubeCore61
#print axioms planar219Supply61
#print axioms pureFreeCenterlessSupply61
#print axioms exactlyOneSupplies'_of_remaining61
#print axioms exactlyOne_of_remaining61
#print axioms tiles_both_of_centered61
#print axioms pureFreeCenterlessAt235
#print axioms batch61B2_package

end PaqBRC.SquareBatch61B2
