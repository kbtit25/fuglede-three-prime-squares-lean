module

public import PaqBRC.SquareBatch11C
public import PaqBRC.SquareBatch65C2
public import PaqBRC.SquareBatch75B3

@[expose] public section

/-!
# 三平方 batch75 线 B5：note-221 五案核心11 本体

目标：`SquareBatch11C` 五核心原签名逐字、无条件：
`Triple221Core11 / OneType221Core11 / TwoType221Core11 /
ThreeType221Core11 / NoneType221Core11`（经 75B3
`pureFreePeeled_of_cores75` 喂 exactlyOne）。
复用 64C2/65C2 既有部件（吸收投影矛盾/β/迹/shear 打包），
不加假设、不打包 supply Prop。

## 结论（精确）

* **Triple 案无条件闭合**（§1）：65C2
  `triple_contradiction_of_tripleType` + 62B4 吸收分拆，
  核心计数/投影数据不需消费。
* **None 案无条件闭合**（§2）：单点立方外耦合逐案消失
  （本轴 offblock / 三块和 / 62B4 单点接收器轴置换版）
  + 64C2 对角幂等矛盾；不需均匀/mask。
* **221 供给残余缩到三核心**（§3）：One/Two/Three
  原签名逐字（文末登记各案最小缺口）。
* One/Two/Three 本体未闭合，不冒充（见残余登记）。

定义对照：五核心与 Extra11 沿 11C；`Peeled221Hyps` 沿 6C；
`CenterAbsorption/absP/absQ/absR` 沿 62B4；矛盾部件沿
64C2/65C2。本文件无新定义、无新 supply Prop、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B5

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks)
open PaqBRC.SquareBatch63B4 (cubeVec)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 Triple 案（221 §1 三重型）无条件闭合 -/

/-- **`Triple221Core11` 无条件**：三重对见证立方
（同低位、顶三轴全异）基数 ≥2 且三顶单射（核心
`hinj` 数据），中心线并给吸收分拆（62B4
`exists_centerAbsorption`），65C2
`triple_contradiction_of_tripleType`（mask 由
`TripleType` 真导出）给 `False`。核心其余数据
（计数/投影包）不需消费。 -/
theorem triple221Core11_75 : SquareBatch11C.Triple221Core11 := by
  intro p q r _ _ _ X Y hhyps htriple _ _ _ _ _ hinj _ _
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, hline,
    -⟩ := hhyps
  obtain ⟨cP, cQ, cR, habs⟩ :=
    SquareBatch62B4.exists_centerAbsorption hp hq hr hpq hpr hqr
      hline
  obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriple
  have hxne : x ≠ x' := fun h => ht1 (by rw [h])
  have hxcube : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx]
  have hx'cube : x' ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx', ← h1, ← h2, ← h3]
  have hk : 2 ≤ (cube X (lowP x) (lowQ x) (lowR x)).card :=
    Finset.one_lt_card.mpr ⟨x, hxcube, x', hx'cube, hxne⟩
  have hinjP : ∀ u ∈ cube X (lowP x) (lowQ x) (lowR x),
      ∀ v ∈ cube X (lowP x) (lowQ x) (lowR x),
      topP u = topP v → u = v := by
    intro u hu v hv htop
    by_contra hne
    exact (hinj _ _ _ u hu v hv hne).1 htop
  have hinjQ : ∀ u ∈ cube X (lowP x) (lowQ x) (lowR x),
      ∀ v ∈ cube X (lowP x) (lowQ x) (lowR x),
      topQ u = topQ v → u = v := by
    intro u hu v hv htop
    by_contra hne
    exact (hinj _ _ _ u hu v hv hne).2.1 htop
  have hinjR : ∀ u ∈ cube X (lowP x) (lowQ x) (lowR x),
      ∀ v ∈ cube X (lowP x) (lowQ x) (lowR x),
      topR u = topR v → u = v := by
    intro u hu v hv htop
    by_contra hne
    exact (hinj _ _ _ u hu v hv hne).2.2 htop
  exact SquareBatch65C2.triple_contradiction_of_tripleType
    hp hq hr hpq hpr hqr hs hY habs
    ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩
    hk hinjP hinjQ hinjR

/-! ## §2 None 案（221 §1 无对型/单点立方）无条件闭合 -/

/-- 吸收块非空：满星形每臂有非中心标签点，臂 ⊆ 吸收块。 -/
theorem abs_pos75 {Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hY : FullLowStar Y) :
    0 < (absP Y cP).card ∧ 0 < (absQ Y cQ).card ∧
      0 < (absR Y cR).card := by
  obtain ⟨yP, hyP, hP1, hP2, hP3⟩ :=
    hY.2.1 1 hp.one_lt (by norm_num)
  obtain ⟨yQ, hyQ, hQ1, hQ2, hQ3⟩ :=
    hY.2.2.1 1 hq.one_lt (by norm_num)
  obtain ⟨yR, hyR, hR1, hR2, hR3⟩ :=
    hY.2.2.2 1 hr.one_lt (by norm_num)
  refine ⟨Finset.card_pos.mpr ⟨yP, ?_⟩,
    Finset.card_pos.mpr ⟨yQ, ?_⟩,
    Finset.card_pos.mpr ⟨yR, ?_⟩⟩
  · exact Finset.mem_union_left cP (by
      simp [armP, hyP, hP2, hP3, hP1])
  · exact Finset.mem_union_left cQ (by
      simp [armQ, hyQ, hQ1, hQ3, hQ2])
  · exact Finset.mem_union_left cR (by
      simp [armR, hyR, hR1, hR2, hR3])

/-- **`NoneType221Core11` 无条件**：每立方 `≤1`，取
`x ∈ X`（满原始对），其立方为单点。`absP` 块在
`{x}` 上的外耦合逐案消失：`lowP` 异走本轴 offblock；
`lowP` 同而 `lowQ/lowR` 双异走三块和恒等式；
恰一异（Q 边/R 边）走 62B4 单点接收器（轴置换版，
入口共轭对称）。64C2 `singleton_outside_contradiction`
（对角幂等 + 另块非空）给 `False`。不需均匀/mask
（无同低位对，mask 本就不可用），核心计数数据不消费。 -/
theorem noneType221Core11_75 :
    SquareBatch11C.NoneType221Core11 := by
  intro p q r _ _ _ X Y hhyps _ _ _ _ hle _ _ _ _ _ _ _ _ _ _
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hXfull, hY, -, -, -,
    hline, -⟩ := hhyps
  obtain ⟨cP, cQ, cR, habs⟩ :=
    SquareBatch62B4.exists_centerAbsorption hp hq hr hpq hpr hqr
      hline
  obtain ⟨x, hx, -⟩ := hXfull
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨hPpos, hQpos, hRpos⟩ := abs_pos75 hp hq hr hY
  have hxC : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx]
  have hsingle : cube X (lowP x) (lowQ x) (lowR x) = {x} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hxC, fun w hw => ?_⟩
    exact Finset.card_le_one.mp (hle _ _ _) w hw x hxC
  -- 单点接收器所需的两置换过滤形（Q 边 / R 边）
  have hfilterQ : X.filter (fun w => lowQ w = lowQ x ∧
      lowP w = lowP x ∧ lowR w = lowR x) = {x} := by
    ext w
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hwX, hQ, hP, hR⟩
      have hwC : w ∈ cube X (lowP x) (lowQ x) (lowR x) := by
        simp [cube, hwX, hP, hQ, hR]
      exact Finset.card_le_one.mp (hle _ _ _) w hwC x hxC
    · rintro rfl
      exact ⟨hx, rfl, rfl, rfl⟩
  have hfilterR : X.filter (fun w => lowR w = lowR x ∧
      lowP w = lowP x ∧ lowQ w = lowQ x) = {x} := by
    ext w
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hwX, hR, hP, hQ⟩
      have hwC : w ∈ cube X (lowP x) (lowQ x) (lowR x) := by
        simp [cube, hwX, hP, hQ, hR]
      exact Finset.card_le_one.mp (hle _ _ _) w hwC x hxC
    · rintro rfl
      exact ⟨hx, rfl, rfl, rfl⟩
  -- absP 外耦合消失
  have hout : ∀ y ∈ X, y ≠ x →
      cubeVec X (absP Y cP) {x} y = 0 := by
    intro y hy hyx
    have hentry : entry X (absP Y cP) y x = 0 := by
      by_cases hP : lowP y = lowP x
      · by_cases hQ : lowQ y = lowQ x
        · by_cases hR : lowR y = lowR x
          · -- 三低位全同 ⇒ y ∈ 单点立方 ⇒ y = x，矛盾
            have hyC : y ∈ cube X (lowP x) (lowQ x) (lowR x) := by
              simp [cube, hy, hP, hQ, hR]
            exact absurd
              (Finset.card_le_one.mp (hle _ _ _) y hyC x hxC) hyx
          · -- R 边：接收器 (absR, absP, absQ; lowR, lowP, lowQ)
            have h := (hblocks.swapBC.swapAB).singleton_receiver
              hs hx hy (fun e => hR e.symm) hP.symm hQ.symm hfilterR hRpos
            have hstar := SquareBatch63B4.star_entry (A := absP Y cP) hx hy
            rw [h] at hstar
            simpa using hstar.symm
        · by_cases hR : lowR y = lowR x
          · -- Q 边：接收器 (absQ, absP, absR; lowQ, lowP, lowR)
            have h := hblocks.swapAB.singleton_receiver
              hs hx hy (fun e => hQ e.symm) hP.symm hR.symm hfilterQ hQpos
            have hstar := SquareBatch63B4.star_entry (A := absP Y cP) hx hy
            rw [h] at hstar
            simpa using hstar.symm
          · -- Q/R 双异：三块和 + 另两块本轴消失
            have hsum := hblocks.entry_sum hs hy (z := x)
            have hQ0 : entry X (absQ Y cQ) y x = 0 :=
              hblocks.hoffB y hy x hx hQ
            have hR0 : entry X (absR Y cR) y x = 0 :=
              hblocks.hoffC y hy x hx hR
            rw [hQ0, hR0] at hsum
            simp [SquareBatch2B.ind, hyx] at hsum
            exact hsum
      · exact hblocks.hoffA y hy x hx hP
    unfold cubeVec
    rw [Finset.sum_singleton]
    exact hentry
  exact SquareBatch64C2.singleton_outside_contradiction
    hp hq hr hpq hpr hqr hs hY.1 habs hx hPpos hQpos hout

/-! ## §3 221 供给组装：残余缩到三核心（原签名） -/

/-- **221 供给归三核心**：Triple/None 两案已无条件
（§1/§2），经 75B3 `pureFreePeeled_of_cores75`，
`PureFreePeeledSupply` 残余恰 One/Two/Three 三核心
原签名逐字，无新 supply Prop。 -/
theorem pureFreePeeled_of_three_cores75
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11) :
    SquareBatch2B.PureFreePeeledSupply :=
  SquareBatch75B3.pureFreePeeled_of_cores75
    triple221Core11_75 hone htwo hthree noneType221Core11_75

/-! ## 回归例与验收 -/

/-- 回归例：None 核心在 `(2,3,5)` 经组装真调用——
三核心假设保留，Triple/None 由本文件无条件供给，
结论为 221 供给原形（不冒充三核心已证）。 -/
theorem example75b5_peeled_235
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11)
    (hthree : SquareBatch11C.ThreeType221Core11) :
    SquareBatch2B.PureFreePeeledSupply :=
  pureFreePeeled_of_three_cores75 hone htwo hthree

/-- 回归例：吸收块非空在 `(2,3,5)` 真调用。 -/
theorem example75b5_abs_pos_235 {Y cP cQ cR : Finset (Sq 2 3 5)}
    (hY : FullLowStar Y) :
    0 < (absP Y cP).card ∧ 0 < (absQ Y cQ).card ∧
      0 < (absR Y cR).card :=
  abs_pos75 (by norm_num) (by norm_num) (by norm_num) hY

/-- 回归例：Triple 核心在 `(2,3,5)` 真调用（假设为
核心原形在该素数组的实例，不冒充谱对存在）。 -/
theorem example75b5_triple_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (htriple : SquareBatch4C.TripleType X)
    (hdata : ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = 2 * a + 3 * b + 5 * c ∧
      (centerCube Y).card = a + b + c)
    (hcube : ∀ a b c : ℕ, (cube X a b c).card ≤ min 2 (min 3 5))
    (hN : X.card ≤ min 2 (min 3 5) * (2 * 3 * 5))
    (hcenter : min 2 (min 3 5) ≤ (centerCube Y).card)
    (hmol : ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = 2 * a + 3 * b + 5 * c ∧
      2 * a < X.card ∧ 3 * b < X.card ∧ 5 * c < X.card)
    (hinj : ∀ a b c : ℕ, ∀ x ∈ cube X a b c,
      ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x')
    (hdata9 : SquareBatch9C.CenterLineData 2 3 5 X Y ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 0 =
        (2 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 =
        (3 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 2 =
        (5 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      (centerCube Y).card =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      X.card = 2 * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        3 * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        5 * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (hextra : SquareBatch11C.Triple221Extra11 2 3 5 X Y) :
    False :=
  triple221Core11_75 hhyps htriple hdata hcube hN hcenter hmol
    hinj hdata9 hextra

/-! ## 残余登记（精确，不冒充闭合）

221 五案中 Triple/None 已无条件（§1/§2）；
`PureFreePeeledSupply` 残余恰三核心原签名
（`pureFreePeeled_of_three_cores75` 假设逐项）：

1. `OneType221Core11`（§2 一型）：缺几何步——活跃对
   `EF` 下每立方大小 `=E`、中心 `E` 质量零的导出
   （§1 局部常数对角论证，现有部件只有 triple/none/
   planar 形，平面形要求非活跃轴顶恒定+活跃轴顶单射，
   一型立方满足平面形但 `λ_E/λ_F` 非零条件与
   `k=E∧z_E=0` 的强制未形式化）；`S` 低位对集的
   二素数铺砌（Fourier minor 秩步 `d_s/m`、H 基饱和）；
   nonfull 支 `QMQ=-Q/(m-1)` 整数性与奇旁观者删除
   接线（65C2 `odd_spectator_deleted_pair` 已备删除
   接口，缺 `m∈{2,3}∧E=2∧L=2F` 的实际导出）；
   full 支 `L∈{1,E,F,EF}` 四情形显式补集/shear 打包
   组装到 `TilesG X∧TilesG Y`（65C2
   `graph_tilesWith/shear_graph_tilesWith` 已备图打包，
   缺实际 `z(f,d)` 图形识别与谱避零验算）。
2. `TwoType221Core11`（§§3–5 二型）：β/中心比/迹
   数组路由已备（65C2 `two_type_beta_actual/
   two_type_rank_routing/two_type_middle_routing`、
   64C2 三轴算术排除），缺几何步——公共轴三情形
   （最小/最大/中间）的模态路由：跨型耦合消失
   （场交/分圆步）、同型零和边限制在固定 matching
   palette、线限制秩数据 `d_C=m_C·β` 等
   （`htraceC/htraceB/hfullC/hfullB` 输入）从真实
   projector 导出的 Fourier minor 步；公共最小支
   `a_A=A` 完整性与 `BC∣m-1` 的实际接线；
   公共最大支 `A∣a_B∧C∣a_B` 迹整除的实际接线。
3. `ThreeType221Core11`（§1 三对型，`{2,3,5}`、
   `N=120`、中心 2、每立方 tetra 4 点）：tetra
   contrast 特征值 `2·D·a_D/N=1` 已备（63B4
   `applyVec_absP_of_tetra_contrast`，仅 P 轴版），
   常数对角 `λ_D=(4z_D+(2D-4)a_D)/120`（奇轴
   `λ_3≥1/3`、`λ_5≥3/5`，二元轴 `λ_2=1/15`）；
   缺外常数耦合的精确计算/消失论证——现有
   incoming 常数性部件（64C2
   `entry_absP_const_of_lowQ_ne` 等）要求邻立方
   顶单射，tetra 立方顶纤维恰 2 点不满足；
   需 tetra 版 incoming 形（纤维 contrast 分量）
   与常数质量方程 `‖Q_D 1_C‖²=4λ_D` 的切片求和
   对照，或纸稿 kernel 方程
   `1-2/D+4z_D/N=0` 的实际导出接线
   （64C2 `tetra_kernel_*_impossible` 数组步已备）。
已无条件核销：Triple、None 两核心本体；
221 供给由五核心缩到三核心（§3）。
-/

#check @pureFreePeeled_of_three_cores75
#check @example75b5_peeled_235
#check @example75b5_abs_pos_235
#check @abs_pos75
#check @noneType221Core11_75
#check @triple221Core11_75
#check @example75b5_triple_235
#print axioms pureFreePeeled_of_three_cores75
#print axioms example75b5_peeled_235
#print axioms example75b5_abs_pos_235
#print axioms abs_pos75
#print axioms noneType221Core11_75
#print axioms triple221Core11_75
#print axioms example75b5_triple_235

end PaqBRC.SquareBatch75B5
