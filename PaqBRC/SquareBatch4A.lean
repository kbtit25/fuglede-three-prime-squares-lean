module

public import PaqBRC.SquareBatch2A
public import PaqBRC.SquareBatch2B
public import PaqBRC.SquareBatch3B

@[expose] public section

/-!
# 三平方支线第四批 A 路：模块化迁移 + exactlyOne 供给核销

纸稿：`~/workspace/fuglede_square/纸稿/note-217.md` … `note-221.md`、
`note-216.md` §3（周期提回）、`note-222.md` §3（恰一侧满阶差分支图）。
输入：`PaqBRC.SquareBatch2A`（`period_fold_tiles` 周期折叠提回）、
`PaqBRC.SquareBatch2B`（217/218 全剥离周期本体、218 残余与
219/220/221 条件组装；本批由根目录移入模块树）、
`PaqBRC.SquareBatch3B`（`ExactlyOneSupplies` 六项与
`exactlyOne_of_supplies` 组装）。环境恒为
`Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，`p q r` 两两
不同素数（允许 2）；不添大小门槛、点数假设。门槛目录不动不写；
分支图 `BRANCH_MAP_SQUARE.md` 只读，集成时统一更新。

## 六项逐项核销（`SquareBatch3B.ExactlyOneSupplies`）

1. **`purePeriod` 已消**：`purePeriod_proved` 由 2B 已证
   `periodP_of_centerless_star_pureTopP`（note-217，中心空）与
   `periodP_of_peeled_center`（note-218 全剥离）按中心二分拼成，
   签名与 3B 字段字面一致（`FullPrimPair X` 假设两支均不需要，
   原样保留在签名中）。
2. **`residual218` 未消**：2B 与 3B 的 `Residual218Supply` 字面
   一致（`residual218Supply_iff`），两处均为未证供给（218 残余
   中位引理本体），无可导出者；原样保留在缩减结构中。
3. **`periodCarry` 未消、已缩减**：提回本体已在 2A 闭合
   （`period_fold_tiles`：商岸补集 + 公共重置补集 ⇒ 原两岸铺砌），
   故缩减结构只要求商侧供给
   `∃ C' D', TilesWith (X.image quotP) D' ∧ CommonResetComplement Y C'`
   （指数 `(1,2,2)` 商谱对的铺砌/公共补集，216 §3 / 207 典范或
   二元小包），不再要求整条周期提回。
4. **`pureFreeCenterless`（219）未消、已缩减**：改用 2B
   `PureFreeCenterlessSupply`——已证的型恰二元、公共轴立方界、
   三对型不全出现作为输入假设喂入（`pureFree_centerless_conditional`
   已真证组装），剩余仅平面匹配投影不可能本体。
5. **`pureFreeResidual`（220）未消、已缩减**：改用 2B
   `PureFreeResidualSupply`——型二分与 triple-only 已证输入喂入
   （`pureFree_residual_conditional`），剩余仅正则网格 /
   product-shear 铺砌本体（含二元 `N = D^2 F` 例外）。
6. **`pureFreePeeled`（221）未消、已缩减**：改用 2B
   `PureFreePeeledSupply`——型二分与三对型计数方程已证输入喂入
   （`pureFree_peeled_conditional`），剩余仅一型铺砌 / 二型否决本体。

## 本文件产物

* `purePeriod_proved`：六项中第一项无条件导出。
* `ExactlyOneSupplies'`：缩减版供给结构（五项，见上 2–6）。
* `exactlyOneSupplies_of_supplies'`：缩减供给 ⇒ 3B 原六项供给。
* `exactlyOne_of_supplies'` / `tiles_both_of_centered'`：组装入口，
  签名与 3B `exactlyOne_of_supplies` 一致（供给换为缩减版）。
* 含 2 真调用例：`ex_purePeriod_235`（`p=2` 实例化 purePeriod
  导出）、`ex_exactlyOne_235`（`p=2` 经缩减组装入口）。

五项缩减供给未证前不标 exactlyOne 无条件闭合、不标三平方正向
过 Lean。下一站：218 残余中位引理、`(1,2,2)` 商公共补集供给、
219 平面匹配投影、220 正则网格、221 一型/二型本体，任一闭合后
在本文件同法核销对应字段。
-/

namespace PaqBRC.SquareBatch4A

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. `purePeriod` 核销（note-217 + note-218 全剥离） -/

/-- **`ExactlyOneSupplies.purePeriod` 已消**：中心空走 note-217
（`SquareBatch2B.periodP_of_centerless_star_pureTopP`），中心全
剥离走 note-218（`SquareBatch2B.periodP_of_peeled_center`）。
签名与 `SquareBatch3B.ExactlyOneSupplies.purePeriod` 字段字面一致。 -/
theorem purePeriod_proved :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → PureTopP X →
      (centerCube Y).card = 0 ∨ LineUnion (centerCube Y) →
      PeriodP X := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs _hX hY hPure hcenter
  rcases hcenter with h0 | hpeel
  · exact SquareBatch2B.periodP_of_centerless_star_pureTopP
      hp hq hr hpq hpr hqr hs hY hPure h0
  · exact SquareBatch2B.periodP_of_peeled_center
      hp hq hr hpq hpr hqr hs hY hPure hpeel

/-! ## 2. `residual218` 核查：2B 与 3B 签名一致、本体未证 -/

/-- 2B 与 3B 的 218 残余供给是同一命题（字面一致）；两处均为
未证供给，本批无可导出者，原样保留。 -/
theorem residual218Supply_iff :
    SquareBatch2B.Residual218Supply ↔
      SquareBatch3B.Residual218Supply :=
  Iff.rfl

/-! ## 3. 缩减版供给结构（五项） -/

/-- **exactlyOne 缩减供给清单**：`purePeriod` 已由
`purePeriod_proved` 消去；其余五项中 `residual218` 原样，
`periodCarry` 缩为商侧补集供给（提回已在 2A 闭合），
219/220/221 缩为带已证分类输入的 2B 供给（条件组装已在
2B 闭合）。 -/
structure ExactlyOneSupplies' : Prop where
  /-- 218 残余中位引理本体（与 3B 字段同一命题，未证）。 -/
  residual218 : SquareBatch2B.Residual218Supply
  /-- 周期商侧供给（216 §3 缩减版）：整 p 周期 + 满阶差 +
  完整星形 ⇒ 商岸 `X.image quotP` 有补集且同一 `C'` 服务一切
  低位片重置像。提回本体见 `SquareBatch2A.period_fold_tiles`。 -/
  periodCarry :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
      p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → PureTopP X → PeriodP X →
      ∃ C' D' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
        SquareMissing.TilesWith (X.image quotP) D' ∧
        SquareBatch2A.CommonResetComplement Y C'
  /-- 219 本体（缩减版）：型恰二元 / 公共轴立方界 / 三对型
  不全出现已由 2B 证并喂入，剩余平面匹配投影不可能。 -/
  pureFreeCenterless : SquareBatch2B.PureFreeCenterlessSupply
  /-- 220 本体（缩减版）：型二分 / triple-only 已由 2B 证并
  喂入，剩余正则网格 / product-shear 铺砌。 -/
  pureFreeResidual : SquareBatch2B.PureFreeResidualSupply
  /-- 221 本体（缩减版）：型二分 / 三对型计数方程已由 2B 证
  并喂入，剩余一型铺砌 / 二型否决。 -/
  pureFreePeeled : SquareBatch2B.PureFreePeeledSupply

/-! ## 4. 缩减供给 ⇒ 原六项供给 ⇒ exactlyOne 组装 -/

/-- **缩减供给导出原六项供给**：`purePeriod` 用已证导出，
`residual218` 字面搬运，`periodCarry` 经 2A 周期折叠提回，
219/220/221 经 2B 条件组装（已证分类输入在组装内喂入）。 -/
theorem exactlyOneSupplies_of_supplies' (hsup : ExactlyOneSupplies') :
    SquareBatch3B.ExactlyOneSupplies where
  purePeriod := purePeriod_proved
  residual218 := residual218Supply_iff.mp hsup.residual218
  periodCarry := by
    intro p q r _ _ _ hp _hq _hr hpq hpr hqr X Y hs hX hY hPure hper
    obtain ⟨C', D', hD, hC⟩ :=
      hsup.periodCarry hp _hq _hr hpq hpr hqr hs hX hY hPure hper
    exact SquareBatch2A.period_fold_tiles hp hper hD hC
  pureFreeCenterless := by
    intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
      hnoP hnoQ hnoR
    exact SquareBatch2B.pureFree_centerless_conditional
      hsup.pureFreeCenterless hp hq hr hpq hpr hqr hs hX hY hcenter
      hnoP hnoQ hnoR
  pureFreeResidual := by
    intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY
      hnoP hnoQ hnoR hres
    exact SquareBatch2B.pureFree_residual_conditional
      hsup.pureFreeResidual hp hq hr hpq hpr hqr hs hX hY
      hnoP hnoQ hnoR hres
  pureFreePeeled := by
    intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY
      hnoP hnoQ hnoR hpeel hcenter
    exact SquareBatch2B.pureFree_peeled_conditional
      hsup.pureFreePeeled hp hq hr hpq hpr hqr hs hX hY
      hnoP hnoQ hnoR hpeel hcenter

/-- **exactlyOne 缩减组装**：签名与
`SquareBatch2D.ForwardSupplies.exactlyOne` 字段一致（经 3B
`exactlyOne_of_supplies`），供给只剩缩减版五项。
五项未证前不标无条件闭合。 -/
theorem exactlyOne_of_supplies' (hsup : ExactlyOneSupplies')
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  SquareBatch3B.exactlyOne_of_supplies
    (exactlyOneSupplies_of_supplies' hsup) hp hq hr hpq hpr hqr

/-- 中心化恰一侧组装（缩减供给版）：`X` 满阶差、`Y` 中心 0
完整星形 ⇒ 原两边铺砌。 -/
theorem tiles_both_of_centered' (hsup : ExactlyOneSupplies')
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  SquareBatch3B.tiles_both_of_centered
    (exactlyOneSupplies_of_supplies' hsup) hp hq hr hpq hpr hqr hs hX hY

/-! ## 5. 含 2 真调用例（`Sq 2 3 5`）

无满足完整星形 + 纯顶的小谱对可作端到端例子（同 2B 说明），
故两例分别真调用本文件新证的 purePeriod 导出与缩减组装入口
在 `p = 2` 的实例化，不冒充端到端谱对验收。 -/

/-- 例 1（含 2）：`purePeriod_proved` 在 `(2,3,5)` 的真调用——
中心空 / 全剥离二分均给出整 2 周期。 -/
theorem ex_purePeriod_235 :
    ∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
      FullPrimPair X → FullLowStar Y → PureTopP X →
      (centerCube Y).card = 0 ∨ LineUnion (centerCube Y) →
      PeriodP X := by
  intro X Y
  exact purePeriod_proved (p := 2) (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

/-- 例 2（含 2）：缩减组装入口 `exactlyOne_of_supplies'` 在
`(2,3,5)` 的真调用（供给为显式参数，未证项不冒充）。 -/
theorem ex_exactlyOne_235 (hsup : ExactlyOneSupplies') :
    ∀ X Y : Finset (Sq 2 3 5), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  exactlyOne_of_supplies' hsup (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

/-! ## 6. 验收 -/

#check @purePeriod_proved
#check @residual218Supply_iff
#check @ExactlyOneSupplies'
#check @exactlyOneSupplies_of_supplies'
#check @exactlyOne_of_supplies'
#check @tiles_both_of_centered'
#check @ex_purePeriod_235
#check @ex_exactlyOne_235

#print axioms purePeriod_proved
#print axioms residual218Supply_iff
#print axioms exactlyOneSupplies_of_supplies'
#print axioms exactlyOne_of_supplies'
#print axioms tiles_both_of_centered'
#print axioms ex_purePeriod_235
#print axioms ex_exactlyOne_235

end PaqBRC.SquareBatch4A
