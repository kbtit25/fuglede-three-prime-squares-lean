module

public import PaqBRC.SquareBatch75B11

@[expose] public section

/-!
# 三平方 batch76 线 B5：字面组装（直替版）+ 七核心审计

派单 batch76 B5。开工时（2026-12-26）`PaqBRC/SquareBatch76*.lean`
尚无 A/B 线文件落盘，故本文件先交付**直替版组装骨架**：
以 direct original branch 命题为显式假设的替代 wrapper
+ 混合接线（任一侧先交付即可接）+ 残余七核心精确清单。
**不把条件结果标无条件**；无条件字面 iff 须等 A/B 线
核心定理（或直接分支定理）就绪后由协调接线代入。

## Paper-to-Lean crosswalk（审计，2026-12-26）

字面顶层现状：`SquareBatch75B11.cyclic_spectral_iff_tiles75_seven`
条件于七核心（皆 `SquareBatch11C` 原签名，逐字未改）：
220 五核心11 + 221 One/Two 两核心11。五接口
（h23/h32/hquota/horEven/horOdd）、bothFull、221
Triple/None/Three、反向半边（batch62）皆已无条件。

七核心原签名审计（定义处行号 = SquareBatch11C.lean）：
1. `TilesOfBigCube22011`（:1136）：∀ 不同素数 p q r
   （含 2）、谱对 X Y、`FullPrimPair X`、`FullLowStar Y`、
   三轴非纯顶、中心残余 L/R 分解、∃ 立方 ≥ q、
   ¬(5≤q ∧ q 最大)、立方界、q 情形析取、见证立方
   （q ≤ card ≤ cubeBound，5≤q ⇒ planar/triple）、
   ResidualData + 立方基数析取、Extra11 数据包
   ⇒ `TilesG X ∧ TilesG Y`。纸稿 note-220 §§1–4
   （最大轴 regular-grid + §§2–3 injective-layer +
   §4 noninjective/素数平方整除）。batch76 线 A1/A2/A3/A4。
2. `TilesOfSqDvd22011`（:1184）：同前置 + `q^2 ∣ X.card`、
   ¬(5≤q ∧ q 最大 ∧ p,r≠2)、p/r 整除、立方界、
   八支基数情形析取（q=2/q=3/最小轴 prq²∣N/中间轴
   每立方 =q/横向一轴为 2 的四支）、ResidualData +
   (q=2 ⇒ pr·4∣N) 等、Extra11 ⇒ 双边 TilesG。
   纸稿 note-220 §5（二元 N=D²F 例外）+ 非二元网格归约。
   batch76 线 A3/A4（与 A5 二元支相邻）。
3. `BinaryComparator22011`（:1258）：同前置（L R 显式
   ∀）+ `q = 2`、四支孔洞/大立方/¬PureTopQ 配置析取、
   (PureTopP Y ∧ PureTopR Y ∧ p∣N ∧ r∣N ∧ p≠2 ∧ r≠2)、
   Extra11 ⇒ 双边 TilesG ∨ 例外支（PureTopQ Y + 孔洞
   配置 + 每立方 < q）。纸稿 note-220 §1 二元例外 +
   §5 shear。batch76 线 A5。
4. `GridTiles220InjectiveSmallCore11`（:1359）：同前置 +
   ∀ k>0、每立方恰 k、¬两素数同整除 k、单射层
   （∀ b<q ∃ j<q tableW = 立方基数）、k ≤ min p r、
   X.card = k·pqr、立方内 topP/topR 单射 + topQ 常数、
   k=p/r 满像、ResidualData + k 情形 (1/p/r/2≤k<min)
   + 像基数、Extra11 ⇒ (k=1 ⇒ TilesG Y) ∧
   (2≤k ⇒ 双边 TilesG)。纸稿 note-220 §§2–3。
   batch76 线 A1/A2。
5. `GridTiles220NonInjectiveSmallCore11`（:1443）：
   同前置 + ∀ k>0、每立方恰 k、¬两素数同整除 k、
   非单射层（¬tableW 恒等 + 见证 b）、X.card = k·pqr、
   k ≤ cubeBound、ResidualData + tableW ≠ k 见证、
   Extra11 ⇒ 同 4 结论。纸稿 note-220 §§3–4。
   batch76 线 A3/A4。
6. `OneType221Core11`（:1578）：`Peeled221Hyps` +
   ¬TripleType + 恰一对型析取、基数二项形、立方界、
   min ≤ 中心基数、三平面结构析取、CenterLineData +
   三 mask 恒等析取、Extra11 ⇒ 双边 TilesG。
   纸稿 note-221 §2。batch76 线 B1/B2。
7. `TwoType221Core11`（:1690）：`Peeled221Hyps` +
   ¬TripleType + 恰二对型析取、基数三项形、立方界
   析取、立方界、三轴序析取、三公共轴结构析取、
   CenterLineData + Uniform 三轴 + mask 恒等对析取、
   Extra11 ⇒ False。纸稿 note-221 §§3–5。
   batch76 线 B3/B4。

75 线已证子步 / 卡点（各文件文末登记，审计摘要）：
* 75B4（220 五核心）：已证网格两核心 X 侧显式铺砌
  （k=1、单射层 k=p/r ⇒ TilesG X）、二元例外支组装。
  卡点：comparer 谱导出 product 图、bundle 对齐、
  1<k<min p r 排除、Y 侧 shear、二元 Δ 对存在性与
  ψ 三案 Fourier 避零、大立方/q²∣N 支网格归约组装。
* 75B10（220 §2 comparer）：已证 comparer 矩形系数
  识别、横向分离、product 图集层（topP/topR 像独立性）
  + 镜像。卡点：横向比较点对存在性/无比较支质量计数、
  立方内配对 bundle 对齐（Y_P/Y_R mixed moment）、
  中间 k 排除与 Y 侧 shear。`GridTiles220InjectiveSmallCore11`
  本体未闭合。
* 75B6（221 One）：已证 PQ 向几何步（每立方大小 =E、
  中心 E 质量零）、nonfull QMQ 整数性（E=2,m∈{2,3}）、
  L 算术、full 支 L 四情形接线。卡点：PR/QR 循环搬运
  与 hcase/hstruct 对齐、S 二素数 Fourier minor 秩步、
  nonfull 真实 M 导出与删除坐标桥、full 支 z(f,d)
  识别与 shear 谱避零。`OneType221Core11` 本体未闭合。
* 75B7（221 Two，公共 P 轴支）：已证 palette 分类、
  offblock/零和湮灭、线限制幂等与迹公式、最小/最大/
  中间三情形算术。卡点：满立方强制、跨型耦合消失
  （互素分圆域交）、同型零和边 palette 限制、线限制
  秩数据（Fourier minor）、三情形几何输入导出、
  hcase/hstruct 对齐与 Q/R 公共轴循环搬运。
  `TwoType221Core11` 本体未闭合。

## 直替入口（direct original branch）

派单允许 A/B 线证更强/直接的原分支命题绕过 legacy
核心 wrapper。既有直接分支命题恰为 2B 两供给（历史
定义，未改、非新造）：
* note-220 直接分支：`SquareBatch2B.PureFreeResidualSupply`
  （纯顶-free、正中心残余 ⇒ 双边 TilesG；五核心11
  经 75B3 `pureFreeResidual_of_cores75` 供给之）；
* note-221 直接分支：`SquareBatch2B.PureFreePeeledSupply`
  （纯顶-free、中心全剥离 ⇒ 双边 TilesG；One/Two/Three
  三核心11 经 75B5 `pureFreePeeled_of_three_cores75`
  供给之，Triple/None 已无条件、Three 由 75B8 无条件）。
本文件以此二命题为显式假设产出直替版 exactlyOne 与
字面 iff，并备两条混合接线（220 核心 + 221 直替；
220 直替 + 221 One/Two 核心），任一侧先交付即可接。
假设签名精确登记于各定理；**全部为条件结果**。
无新定义、无新 supply Prop、无 sorry/新公理。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76B5

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 exactlyOne 直替版（direct branch 假设） -/

/-- **exactlyOne 直替版**：note-220 直接分支
`PureFreeResidualSupply` + note-221 直接分支
`PureFreePeeledSupply`（皆 2B 原签名）⇒ exactlyOne
原形（任意三不同素数含 2）。horEven/horOdd 已无条件
（75B9 全局形），组装经 75B3
`exactlyOne_of_hor_supplies75`。条件于两直接分支，
不标无条件。 -/
theorem exactlyOne76_of_direct_branches
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (FullPrimPair X ∧ ¬ FullPrimPair Y) ∨
      (¬ FullPrimPair X ∧ FullPrimPair Y) →
      TilesG X ∧ TilesG Y :=
  SquareBatch75B3.exactlyOne_of_hor_supplies75
    SquareBatch75B9.horEven_all75 SquareBatch75B9.horOdd_all75
    h220 h221 hp hq hr hpq hpr hqr

/-! ## §2 字面顶层 iff 直替版 -/

/-- **字面顶层 iff 直替版（batch76 B5 骨架）**：任意
三不同素数含 2，非空 `X ⊆ ZMod (p^2*q^2*r^2)`，
普通谱伴存在 ⇔ `X` 铺砌。假设恰为两 direct original
branch 命题（220 `PureFreeResidualSupply` + 221
`PureFreePeeledSupply`，2B 原签名逐字）；五接口、
bothFull 已无条件 discharge（75B9），反向半边无条件
（batch62）。**正向条件于两直接分支，不标双向全过。**
A/B 线若证得此二命题（或七核心，见 §3 混合接线与
75B11），代入即得无条件字面 iff（仅 prime/distinct/
nonempty）。 -/
theorem cyclic_spectral_iff_tiles76_direct
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  SquareBatch75B.cyclic_spectral_iff_tiles75
    SquareBatch75A1.h23_original75
    SquareBatch74A2.h32_original74
    SquareBatch75B9.hquota_all75
    SquareBatch75B9.horEven_all75
    SquareBatch75B9.horOdd_all75
    hp hq hr hpq hpr hqr
    (SquareBatch75B9.bothFull75 hp hq hr hpq hpr hqr)
    (exactlyOne76_of_direct_branches h220 h221
      hp hq hr hpq hpr hqr)
    hX

/-! ## §3 混合接线（任一侧先交付即可接） -/

/-- **字面 iff 混合版 A**：220 五核心11（原签名逐条）
+ 221 直接分支 `PureFreePeeledSupply` ⇒ 字面 iff。
220 侧经 75B3 `pureFreeResidual_of_cores75` 供给直接
分支，再走 §2。A 线以核心形交付、B 线以直接分支形
交付时用此接线。条件结果，不标无条件。 -/
theorem cyclic_spectral_iff_tiles76_220cores_221direct
    (hdiv : SquareBatch11C.TilesOfSqDvd22011)
    (hbig : SquareBatch11C.TilesOfBigCube22011)
    (hbin : SquareBatch11C.BinaryComparator22011)
    (hinj : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (h221 : SquareBatch2B.PureFreePeeledSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles76_direct
    (SquareBatch75B3.pureFreeResidual_of_cores75
      hdiv hbig hbin hinj hnoninj)
    h221 hp hq hr hpq hpr hqr hX

/-- **字面 iff 混合版 B**：220 直接分支
`PureFreeResidualSupply` + 221 One/Two 两核心11
（原签名逐条；Three 由 75B8 无条件 discharge）
⇒ 字面 iff。221 侧经 75B5
`pureFreePeeled_of_three_cores75` 供给直接分支，
再走 §2。A 线以直接分支形交付、B 线以核心形
交付时用此接线。条件结果，不标无条件。 -/
theorem cyclic_spectral_iff_tiles76_220direct_221cores
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles76_direct h220
    (SquareBatch75B5.pureFreePeeled_of_three_cores75
      hone htwo SquareBatch75B8.threeType221Core11_75)
    hp hq hr hpq hpr hqr hX

/-! ## §4 路线一致性：七核心经直替路线复得 75B11 结论 -/

/-- **七核心经直替路线**：七核心11（原签名逐条）经
75B3/75B5 供给两直接分支、再走 §2，结论与 75B11
`cyclic_spectral_iff_tiles75_seven` 逐字同形——直替
路线不弱化、不强化终局陈述。条件于七核心。 -/
theorem cyclic_spectral_iff_tiles76_seven_via_direct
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
  cyclic_spectral_iff_tiles76_220cores_221direct
    hdiv hbig hbin hinj hnoninj
    (SquareBatch75B5.pureFreePeeled_of_three_cores75
      hone htwo SquareBatch75B8.threeType221Core11_75)
    hp hq hr hpq hpr hqr hX

/-! ## §5 回归例 (2,3,5) 真调用 -/

/-- 回归例：直替版字面 iff 在 `(2,3,5)` 真调用
（两直接分支假设显式保留，不冒充无条件）。 -/
theorem example76b5_direct_235
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (h221 : SquareBatch2B.PureFreePeeledSupply)
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles76_direct h220 h221
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX

/-- 回归例：混合版 B 在 `(2,3,5)` 真调用
（220 直替 + 221 One/Two 核心假设显式保留）。 -/
theorem example76b5_mixedB_235
    (h220 : SquareBatch2B.PureFreeResidualSupply)
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    {X : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))}
    (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2)),
      Y.Nonempty ∧ CRTBridge.IsCyclicSpectralPair X Y) ↔
    ReflectDigit.Tiles X :=
  cyclic_spectral_iff_tiles76_220direct_221cores
    h220 hone htwo
    Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX

/-! ## 残余登记（精确，接线状态）

开工时 A/B 线 76 文件未落盘（其后 76B2/76C1 落盘，
B2 明示 `OneType221Core11` 本体未闭合、C1 为通用
工具线），无核心定理可代入；
本文件交付直替骨架，**字面 iff 仍条件**，残余恰为
下列任一等价组（协调在各线交付后接线）：

路线 I（legacy 核心形，75B11 已备 wrapper）：
220 五核心11 `TilesOfSqDvd22011 / TilesOfBigCube22011 /
BinaryComparator22011 / GridTiles220InjectiveSmallCore11 /
GridTiles220NonInjectiveSmallCore11`（线 A1–A5）+
221 两核心11 `OneType221Core11 / TwoType221Core11`
（线 B1/B2、B3/B4），皆 SquareBatch11C 原签名；
代入 `SquareBatch75B11.cyclic_spectral_iff_tiles75_seven`
即无条件（仅 prime/distinct/nonempty），(2,3,5)
回归为 75B11 `example75b11_top_235` 去假设版。

路线 II（direct original branch 形，本文件 §2）：
`SquareBatch2B.PureFreeResidualSupply`（note-220 直接
分支，线 A）+ `SquareBatch2B.PureFreePeeledSupply`
（note-221 直接分支，线 B）；代入
`cyclic_spectral_iff_tiles76_direct` 即无条件，
(2,3,5) 回归为 `example76b5_direct_235` 去假设版。

混合形（§3）：一侧核心、一侧直替亦可接
（`..._220cores_221direct` / `..._220direct_221cores`）。
§4 已验七核心经直替路线结论与 75B11 逐字同形，
路线选择不改变终局陈述。五接口、bothFull、221
Triple/None/Three、反向皆无条件，不在残余内。
不标双向全过。
-/

#check @SquareBatch2B.PureFreeResidualSupply
#check @SquareBatch2B.PureFreePeeledSupply
#check @exactlyOne76_of_direct_branches
#check @cyclic_spectral_iff_tiles76_direct
#check @cyclic_spectral_iff_tiles76_220cores_221direct
#check @cyclic_spectral_iff_tiles76_220direct_221cores
#check @cyclic_spectral_iff_tiles76_seven_via_direct
#check @example76b5_direct_235
#check @example76b5_mixedB_235

#print axioms exactlyOne76_of_direct_branches
#print axioms cyclic_spectral_iff_tiles76_direct
#print axioms cyclic_spectral_iff_tiles76_220cores_221direct
#print axioms cyclic_spectral_iff_tiles76_220direct_221cores
#print axioms cyclic_spectral_iff_tiles76_seven_via_direct
#print axioms example76b5_direct_235
#print axioms example76b5_mixedB_235

end PaqBRC.SquareBatch76B5
