module

public import PaqBRC.SquareBatch8C

@[expose] public section

/-!
# 三平方支线第九批 C 路：219 / 220 / 221 核心攻坚缩减

纸稿：`~/workspace/fuglede_square/纸稿/note-219.md`、`note-220.md`、
`note-221.md`。分支图 `BRANCH_MAP_SQUARE.md` 第八批节 C 路剩余
12 核心（`SquareBatch8C` 的 `Modal219Cube/SingletonCore8`、
`TilesOfBigCube2208` / `TilesOfSqDvd2208` / `BinaryComparator2208`、
`GridTiles220Injective/NonInjectiveSmallCore8`、221 五案
`Triple/OneType/TwoType/ThreeType/NoneType221Core8`）。
门槛线不动不写；已有文件不改，只新建本文件。

## 本文件结果（无损失缩减，逐核心加可派生数据）

1. **通用数据真证**（§1）：残余循环模型 ⇒ 奇轴纯顶 + 奇素数
   整除 `N`（`ResidualData`）；全剥离中心（`LineUnion` + 非空）
   ⇒ 中心含字面顶线、该轴在 `Y` 有纯顶比较、该素数整除 `N`、
   中心顶矩为零（`CenterLineData`，221 §1 吸收中心线的入口）；
   对型出现 ⇒ 对应两臂均匀 `armTot = (ℓ-1)·aCount`（mask）；
   三重型 ⇒ 三臂全均匀；星形分解中心公式；全单点立方 ⇒
   低位单射；平面立方基数界；单射顶位像基数。
2. **219 两核心**（§2）：立方核心带无三重型、活跃两臂均匀公式、
   mask 分子界 `ℓ·a_ℓ < N`、见证立方平面界；单点核心带
   无三重型、低位单射、aCount 正性与臂界。剩余本体 =
   219 §2 offblock 消失 / §3 直线分量对角（模态支撑构造），
   纸稿缺步在 Lean 侧是臂投影 offblock 的相对分圆分离，
   现有 `proj` 基础设施只有幂等与块组合律。
3. **220 三比较 + 两小 k 核心**（§3）：三比较核心带
   `ResidualData`；`q²∣N` 核心带 `q=2 ⇒ 4pr∣N` 合并整除与
   二元参数 `t>0`；二元比较带 `PureTopP/R Y` 与 `p,r∣N`；
   单射层小 k 带 `k=1∨k=p∨k=r∨2≤k<min p r` 四分与每立方
   顶 `p`/`r` 像基数恰 `k`；非单射层带见证切片
   `tableW ≠ k` 形。剩余本体 = 220 §§2–5 product 图/shear
   铺砌与二元 `N=D²F` 特征二入射，Lean 侧缺相对
   `Φ_D` 分离与图册组装。
4. **221 五案核心**（§4）：五案全带 `CenterLineData`；
   三重型带三臂均匀 + 中心 `=a₀+a₁+a₂` + `N` 的 aCount 形；
   恰一对型带中心公式 `center+armTot_ inactive = a_i+a_j`
   （故 inactive 臂 `< a_i+a_j`，221 §2 的计数约束）；
   恰二对型带三臂均匀 + 中心公式
   `center+(ℓ-1)a_ℓ = a_i+a_j`（公共轴序位三分的计数面）；
   三对型带 aCount 精确值六置换 `(30,20,12)` 置换与中心
   二元线基数恰 2；无对型带低位单射与 aCount 界。
   剩余本体 = 221 §1 局部投影核、§2 一型显式铺砌、
   §§3–5 二型模态路由否决。

无 sorry / 占位 / 改命题；剩余核心均为显式 `Prop` 且
`core9 ⇒ core8` 真证。含 2 真调用例见文末。
构建：`lake build PaqBRC.SquareBatch9C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch9C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 通用可派生数据 -/

/-- 残余数据：奇轴在 `Y` 有纯顶比较且该素数整除 `N`
（220 §1 残余循环模型的纯顶标记）。 -/
def ResidualData (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  (p ≠ 2 → PureTopP Y ∧ p ∣ X.card) ∧
  (q ≠ 2 → PureTopQ Y ∧ q ∣ X.card) ∧
  (r ≠ 2 → PureTopR Y ∧ r ∣ X.card)

/-- 残余循环模型存在性 ⇒ `ResidualData`。 -/
theorem residualData_of_residual (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) :
    ResidualData p q r X Y := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, -, hRne⟩ := hres
  obtain ⟨hP, hQ, hR'⟩ := SquareBatch7C.pureTop_odd_of_residual hp hq
    hr hpq hpr hqr hs hX hL hR hdisj hunion hline hfree hRne
  obtain ⟨hdP, hdQ, hdR⟩ := SquareBatch7C.dvd_card_odd_of_residual hp
    hq hr hpq hpr hqr hs hX hL hR hdisj hunion hline hfree hRne
  exact ⟨fun h => ⟨hP h, hdP h⟩, fun h => ⟨hQ h, hdQ h⟩,
    fun h => ⟨hR' h, hdR h⟩⟩

/-- 中心线数据：全剥离非空中心含字面顶线、该轴纯顶、
该素数整除 `N`、中心顶矩零（221 §1）。 -/
def CenterLineData (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  (∃ ℓ : Finset (Sq p q r), ℓ ⊆ centerCube Y ∧ IsTopLine ℓ ∧
    (ℓ.card = p ∨ ℓ.card = q ∨ ℓ.card = r)) ∧
  (PureTopP Y ∨ PureTopQ Y ∨ PureTopR Y) ∧
  (p ∣ X.card ∨ q ∣ X.card ∨ r ∣ X.card) ∧
  topMoment (centerCube Y) = 0

/-- 字面 `p` 线含于 `Y` ⇒ `PureTopP Y`。 -/
theorem pureTopP_of_lineP_subset (hp : p.Prime)
    {Y : Finset (Sq p q r)} {x : Sq p q r}
    (hsub : lineP x ⊆ Y) : PureTopP Y := by
  refine ⟨shiftTopP x 0, hsub (mem_image.mpr ⟨0, mem_range.mpr hp.pos,
    rfl⟩), shiftTopP x 1, hsub (mem_image.mpr ⟨1,
    mem_range.mpr hp.one_lt, rfl⟩), rfl,
    by rw [lowP_shiftTopP hp.pos x hp.pos,
      lowP_shiftTopP hp.pos x hp.one_lt],
    by rw [topP_shiftTopP hp.pos x hp.pos,
      topP_shiftTopP hp.pos x hp.one_lt]; norm_num⟩

/-- 字面 `q` 线含于 `Y` ⇒ `PureTopQ Y`。 -/
theorem pureTopQ_of_lineQ_subset (hq : q.Prime)
    {Y : Finset (Sq p q r)} {x : Sq p q r}
    (hsub : lineQ x ⊆ Y) : PureTopQ Y := by
  refine ⟨shiftTopQ x 0, hsub (mem_image.mpr ⟨0, mem_range.mpr hq.pos,
    rfl⟩), shiftTopQ x 1, hsub (mem_image.mpr ⟨1,
    mem_range.mpr hq.one_lt, rfl⟩), rfl, rfl,
    by rw [lowQ_shiftTopQ hq.pos x hq.pos,
      lowQ_shiftTopQ hq.pos x hq.one_lt],
    by rw [topQ_shiftTopQ hq.pos x hq.pos,
      topQ_shiftTopQ hq.pos x hq.one_lt]; norm_num⟩

/-- 字面 `r` 线含于 `Y` ⇒ `PureTopR Y`。 -/
theorem pureTopR_of_lineR_subset (hr : r.Prime)
    {Y : Finset (Sq p q r)} {x : Sq p q r}
    (hsub : lineR x ⊆ Y) : PureTopR Y := by
  refine ⟨shiftTopR x 0, hsub (mem_image.mpr ⟨0, mem_range.mpr hr.pos,
    rfl⟩), shiftTopR x 1, hsub (mem_image.mpr ⟨1,
    mem_range.mpr hr.one_lt, rfl⟩), rfl, rfl,
    by rw [lowR_shiftTopR hr.pos x hr.pos,
      lowR_shiftTopR hr.pos x hr.one_lt],
    by rw [topR_shiftTopR hr.pos x hr.pos,
      topR_shiftTopR hr.pos x hr.one_lt]; norm_num⟩

/-- 全剥离非空中心 ⇒ `CenterLineData`。 -/
theorem centerLineData_of_peeled (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hline : LineUnion (centerCube Y))
    (hcenterpos : 0 < (centerCube Y).card) :
    CenterLineData p q r X Y := by
  have hline' := hline
  obtain ⟨lines, hlines, -, hSeq⟩ := hline
  obtain ⟨z, hz⟩ := card_pos.mp hcenterpos
  rw [hSeq] at hz
  obtain ⟨ℓ, hℓlines, hzℓ⟩ := mem_biUnion.mp hz
  have hℓsub : ℓ ⊆ centerCube Y := by
    rw [hSeq]
    exact subset_biUnion_of_mem id hℓlines
  have hℓY : ℓ ⊆ Y :=
    fun w hw => (mem_filter.mp (hℓsub hw)).1
  have hℓline : IsTopLine ℓ := hlines ℓ hℓlines
  have hcard : ℓ.card = p ∨ ℓ.card = q ∨ ℓ.card = r := by
    rcases hℓline with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl (card_lineP hp.pos x)
    · exact Or.inr (Or.inl (card_lineQ hq.pos x))
    · exact Or.inr (Or.inr (card_lineR hr.pos x))
  have hpure : PureTopP Y ∨ PureTopQ Y ∨ PureTopR Y := by
    rcases hℓline with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl (pureTopP_of_lineP_subset hp hℓY)
    · exact Or.inr (Or.inl (pureTopQ_of_lineQ_subset hq hℓY))
    · exact Or.inr (Or.inr (pureTopR_of_lineR_subset hr hℓY))
  have hdvd : p ∣ X.card ∨ q ∣ X.card ∨ r ∣ X.card := by
    rcases hpure with h | h | h
    · refine Or.inl ?_
      have hd := dvd_card_of_pureTopP hp hs.symm h
      rwa [← hs.card_eq] at hd
    · refine Or.inr (Or.inl ?_)
      have hd := dvd_card_of_pureTopQ hq hs.symm h
      rwa [← hs.card_eq] at hd
    · refine Or.inr (Or.inr ?_)
      have hd := dvd_card_of_pureTopR hr hs.symm h
      rwa [← hs.card_eq] at hd
  exact ⟨⟨ℓ, hℓsub, hℓline, hcard⟩, hpure, hdvd,
    topMoment_lineUnion hp hq hr hline'⟩

/-- 221 共同假设 ⇒ `CenterLineData`。 -/
theorem centerLineData_of_hyps
    {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y) :
    CenterLineData p q r X Y := by
  obtain ⟨hp, hq, hr, -, -, -, hs, -, -, -, -, -, hline,
    hcenterpos⟩ := hhyps
  exact centerLineData_of_peeled hp hq hr hs hline hcenterpos

/-- 均匀臂计数：`armTot = (ℓ-1)·aCount`（三轴版）。 -/
theorem armTot_eq_of_uniform {Y : Finset (Sq p q r)} :
    (SquareStar.Uniform (Y.image SquareStar.ePt) 0 →
      SquareStar.armTot (Y.image SquareStar.ePt) 0 =
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
    (SquareStar.Uniform (Y.image SquareStar.ePt) 1 →
      SquareStar.armTot (Y.image SquareStar.ePt) 1 =
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
    (SquareStar.Uniform (Y.image SquareStar.ePt) 2 →
      SquareStar.armTot (Y.image SquareStar.ePt) 2 =
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := SquareStar.armTot_uniform h
      simpa using this

/-- 对型 `{0,1}` ⇒ 臂 0、1 均匀（mask）。 -/
theorem uniform01_of_pairType01 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (h01 : SquareBatch4C.PairType01 X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 1 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h01
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, -⟩ := SquareBatch2B.mask_sq hp hq hr hpq hpr hqr
    hs hY hx hx' hne h1 h2 h3
  exact ⟨huni 0 (by rw [hS]; decide), huni 1 (by rw [hS]; decide)⟩

/-- 对型 `{0,2}` ⇒ 臂 0、2 均匀。 -/
theorem uniform02_of_pairType02 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (h02 : SquareBatch4C.PairType02 X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 2 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h02
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, -⟩ := SquareBatch2B.mask_sq hp hq hr hpq hpr hqr
    hs hY hx hx' hne h1 h2 h3
  exact ⟨huni 0 (by rw [hS]; decide), huni 2 (by rw [hS]; decide)⟩

/-- 对型 `{1,2}` ⇒ 臂 1、2 均匀。 -/
theorem uniform12_of_pairType12 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (h12 : SquareBatch4C.PairType12 X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 2 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h12
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    exact absurd hS (by decide)
  obtain ⟨-, huni, -⟩ := SquareBatch2B.mask_sq hp hq hr hpq hpr hqr
    hs hY hx hx' hne h1 h2 h3
  exact ⟨huni 1 (by rw [hS]; decide), huni 2 (by rw [hS]; decide)⟩

/-- 三重型 ⇒ 三臂全均匀。 -/
theorem uniform_all_of_triple (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (htriple : SquareBatch4C.TripleType X) :
    SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
    SquareStar.Uniform (Y.image SquareStar.ePt) 2 := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriple
  have hne : x ≠ x' := fun e => ht1 (by rw [e])
  obtain ⟨-, huni, -⟩ := SquareBatch2B.mask_sq hp hq hr hpq hpr hqr
    hs hY hx hx' hne h1 h2 h3
  refine ⟨huni 0 ?_, huni 1 ?_, huni 2 ?_⟩ <;>
    simp [SquareBatch2B.mem_topDiffSet, ht1, ht2, ht3]

/-- 星形分解（中心立方基数形）：`Y.card = center + 三臂`。 -/
theorem card_partition_center {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) :
    Y.card = (centerCube Y).card +
      SquareStar.armTot (Y.image SquareStar.ePt) 0 +
      SquareStar.armTot (Y.image SquareStar.ePt) 1 +
      SquareStar.armTot (Y.image SquareStar.ePt) 2 := by
  have h := SquareBatch2B.card_partition_sq hY
  rwa [SquareBatch2B.centerCount_image_ePt] at h

/-- 全单点立方 ⇒ 低位三元组在 `X` 上单射。 -/
theorem low_inj_of_cube_le_one {X : Finset (Sq p q r)}
    (hle : ∀ a b c : ℕ, (cube X a b c).card ≤ 1) :
    ∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' → x = x' := by
  intro x hx x' hx' h1 h2 h3
  by_contra hne
  have hsub : {x, x'} ⊆ cube X (lowP x) (lowQ x) (lowR x) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩
    · exact mem_filter.mpr ⟨hx', h1.symm, h2.symm, h3.symm⟩
  have h2le : 2 ≤ (cube X (lowP x) (lowQ x) (lowR x)).card := by
    rw [← card_pair hne]
    exact card_le_card hsub
  have := hle (lowP x) (lowQ x) (lowR x)
  omega

/-- 平面立方基数 ≤ 某轴素数。 -/
theorem planarCube_card_le (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {C : Finset (Sq p q r)}
    (hC : SquareBatch4C.PlanarCube C) :
    C.card ≤ p ∨ C.card ≤ q ∨ C.card ≤ r := by
  have key : ∀ {f : Sq p q r → ℕ} {ℓ : ℕ},
      (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → f x ≠ f x') →
      (∀ x ∈ C, f x < ℓ) → C.card ≤ ℓ := by
    intro f ℓ hinj hlt
    classical
    calc C.card = (C.image f).card :=
          (card_image_of_injOn (fun x hx x' hx' hEq => by
            by_contra hne
            exact hinj x hx x' hx' hne hEq)).symm
      _ ≤ (range ℓ).card := card_le_card (fun v hv => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
          exact mem_range.mpr (hlt x hx))
      _ = ℓ := card_range ℓ
  rcases hC with ⟨hinj, -⟩ | ⟨hinj, -⟩ | ⟨hinj, -⟩
  · exact Or.inl (key hinj (fun x _ => topP_lt hp.pos x))
  · exact Or.inr (Or.inl (key hinj (fun x _ => topQ_lt hq.pos x)))
  · exact Or.inr (Or.inr (key hinj (fun x _ => topR_lt hr.pos x)))

/-- 立方顶位单射 ⇒ 像基数 = 立方基数。 -/
theorem cube_image_card_eq_of_inj {X : Finset (Sq p q r)}
    {a b c : ℕ} {f : Sq p q r → ℕ}
    (hinj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      f x ≠ f x') :
    ((cube X a b c).image f).card = (cube X a b c).card :=
  card_image_of_injOn (fun x hx x' hx' hEq => by
    by_contra hne
    exact hinj x hx x' hx' hne hEq)

/-- 互素整除合并：`u∣N, v∣N, Coprime u v ⇒ u*v∣N`。 -/
theorem mul_dvd_of_coprime_dvd {u v N : ℕ} (hcop : Nat.Coprime u v)
    (hu : u ∣ N) (hv : v ∣ N) : u * v ∣ N :=
  hcop.mul_dvd_of_dvd_of_dvd hu hv


/-! ## 2. 219 模态核心带数据缩减 -/

/-- **219 立方模态核心（第九批带数据版，未证）**：在 8C 核心
假设外带无三重型、活跃两臂均匀公式、mask 分子界与见证
立方平面界；剩余本体 = 219 §2 offblock 消失 + 局部压缩
特征向量（Lean 缺相对分圆 offblock 分离）。 -/
def Modal219CubeCore9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    (∃ a b c : ℕ, 2 ≤ (cube X a b c).card) →
    (SquareBatch4C.PairType01 X ∨ SquareBatch4C.PairType02 X ∨
      SquareBatch4C.PairType12 X) →
    ((X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        SquareStar.armTot (Y.image SquareStar.ePt) 2) ∨
     (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        SquareStar.armTot (Y.image SquareStar.ePt) 1) ∨
     (X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        SquareStar.armTot (Y.image SquareStar.ePt) 0)) →
    ((¬ SquareBatch4C.PairType12 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
      (cube X a b c).card ≤ p) ∨
    (¬ SquareBatch4C.PairType02 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topQ x ≠ topQ x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
      (cube X a b c).card ≤ q) ∨
    (¬ SquareBatch4C.PairType01 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x')) ∧
      (cube X a b c).card ≤ r)) →
    (¬ SquareBatch4C.TripleType X ∧
     ((SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 0 =
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 1 =
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∨
      (SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 0 =
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 2 =
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∨
      (SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 1 =
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
       SquareStar.armTot (Y.image SquareStar.ePt) 2 =
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∧
     ((p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
       q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card) ∨
      (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
       r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card) ∨
      (q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
       r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card)) ∧
     ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
       (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
       SquareBatch4C.PlanarCube (cube X a b c)) →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带数据核心9 ⇒ 8C 立方模态核心。 -/
theorem modal219CubeCore8_of_core9 (hcore : Modal219CubeCore9) :
    SquareBatch8C.Modal219CubeCore8 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hcube hpair hdata hcommon
  have ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  obtain ⟨harm0, harm1, harm2⟩ := armTot_eq_of_uniform (Y := Y)
  have huni : (SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
        SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 =
          (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 =
          (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∨
      (SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
        SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 0 =
          (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 =
          (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∨
      (SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
        SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 1 =
          (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        SquareStar.armTot (Y.image SquareStar.ePt) 2 =
          (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2) := by
    rcases hpair with h01 | h02 | h12
    · obtain ⟨hu0, hu1⟩ := uniform01_of_pairType01 hp hq hr hpq hpr
        hqr hs hY h01
      exact Or.inl ⟨hu0, hu1, harm0 hu0, harm1 hu1⟩
    · obtain ⟨hu0, hu2⟩ := uniform02_of_pairType02 hp hq hr hpq hpr
        hqr hs hY h02
      exact Or.inr (Or.inl ⟨hu0, hu2, harm0 hu0, harm2 hu2⟩)
    · obtain ⟨hu1, hu2⟩ := uniform12_of_pairType12 hp hq hr hpq hpr
        hqr hs hY h12
      exact Or.inr (Or.inr ⟨hu1, hu2, harm1 hu1, harm2 hu2⟩)
  have hmol : (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
        X.card ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card) ∨
      (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card) ∨
      (q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card) := by
    have h1 : 0 < p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
      Nat.mul_pos hp.pos ha0
    have h2 : 0 < q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
      Nat.mul_pos hq.pos ha1
    have h3 : 0 < r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
      Nat.mul_pos hr.pos ha2
    rcases hdata with ⟨hN, -⟩ | ⟨hN, -⟩ | ⟨hN, -⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  obtain ⟨a, b, c, hge⟩ := hcube
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar ⟨a, b, c, hge⟩ hpair hdata hcommon
    ⟨SquareBatch6C.not_triple_of_centerless hp hq hr hpq hpr hqr hs
      hY hcenter, huni, hmol, a, b, c, hge,
      SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq hpr hqr hs hY
        hnoP hnoQ hnoR a b c, hplanar a b c⟩

/-- **219 单点模态核心（第九批带数据版，未证）**：带无三重型、
低位单射与 aCount 正性/臂界；剩余本体 = 219 §3 直线分量
对角标量特征向量。 -/
def Modal219SingletonCore9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 1) →
    ¬ SquareBatch4C.PairType01 X → ¬ SquareBatch4C.PairType02 X →
    ¬ SquareBatch4C.PairType12 X → X.card ≤ p * q * r →
    Y.card = SquareStar.armTot (Y.image SquareStar.ePt) 0 +
      SquareStar.armTot (Y.image SquareStar.ePt) 1 +
      SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    p - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 0 →
    q - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 1 →
    r - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    (p - 1) + (q - 1) + (r - 1) ≤ X.card →
    (X.card < p * q * r ∨ SquareMissing.TilesG X) →
    (¬ SquareBatch4C.TripleType X ∧
     (∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
       lowR x = lowR x' → x = x') ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 2) →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带数据核心9 ⇒ 8C 单点模态核心。 -/
theorem modal219SingletonCore8_of_core9
    (hcore : Modal219SingletonCore9) :
    SquareBatch8C.Modal219SingletonCore8 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hle h01 h02 h12 hNle hpart harm0 harm1
    harm2 hNlower htiles
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hle h01 h02 h12 hNle hpart harm0 harm1 harm2 hNlower
    htiles
    ⟨SquareBatch6C.not_triple_of_centerless hp hq hr hpq hpr hqr hs
      hY hcenter, low_inj_of_cube_le_one hle,
      SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
      SquareBatch2B.aCount_pos_sq hp hq hr hY 1,
      SquareBatch2B.aCount_pos_sq hp hq hr hY 2,
      SquareBatch2B.aCount_le_armTot hp hq hr 0,
      SquareBatch2B.aCount_le_armTot hp hq hr 1,
      SquareBatch2B.aCount_le_armTot hp hq hr 2⟩

/-! ## 3. 220 比较与小 k 网格核心带数据缩减 -/

/-- **220 大立方核心（第九批带数据版，未证）**：带
`ResidualData` 与每立方基数 `≤` 某轴素数或 `≤ 4`；
剩余本体 = 220 §§2–4 product 图/shear。 -/
def TilesOfBigCube2209 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    ¬ (∀ a b c, (cube X a b c).card < q) →
    ¬ (5 ≤ q ∧ p < q ∧ r < q) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    (q = 2 ∨ q = 3 ∨ (5 ≤ q ∧ (q < p ∨ q < r))) →
    (∃ a b c : ℕ, q ≤ (cube X a b c).card ∧
      (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
      (5 ≤ q → SquareBatch4C.PlanarCube (cube X a b c) ∨
        SquareBatch4C.TripleType X)) →
    (ResidualData p q r X Y ∧
     ∀ a b c : ℕ, (cube X a b c).card ≤ p ∨ (cube X a b c).card ≤ q ∨
       (cube X a b c).card ≤ r ∨ (cube X a b c).card ≤ 4) →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据核心9 ⇒ 8C 大立方核心。 -/
theorem tilesOfBigCube2208_of_core9 (hcore : TilesOfBigCube2209) :
    SquareBatch8C.TilesOfBigCube2208 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hbig hnotlarge hbound hqcase hwit
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hbig
    hnotlarge hbound hqcase hwit
    ⟨residualData_of_residual hp hq hr hpq hpr hqr hs hX hres,
      fun a b c => ?_⟩
  have h := SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq hpr hqr
    hs hY hnoP hnoQ hnoR a b c
  unfold SquareBatch7C.cubeBound at h
  omega

/-- **220 `q² ∣ N` 核心（第九批带数据版，未证）**：带
`ResidualData`、`q = 2 ⇒ 4pr ∣ N` 合并整除与二元参数
正性；剩余本体 = 220 §5 二元 `N = D²F` 特征二入射 +
shear 铺砌。 -/
def TilesOfSqDvd2209 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    q ^ 2 ∣ X.card →
    ¬ (5 ≤ q ∧ p < q ∧ r < q ∧ p ≠ 2 ∧ r ≠ 2) →
    (p ≠ 2 → p ∣ X.card) → (r ≠ 2 → r ∣ X.card) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    (q = 2 ∨ q = 3 ∨
     (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ q < p ∧ q < r ∧
       p * r * q ^ 2 ∣ X.card) ∨
     (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ ((p < q ∧ q < r) ∨ (r < q ∧ q < p)) ∧
       X.card = p * r * q ^ 2 ∧
       ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = q) ∨
     (5 ≤ q ∧ p = 2 ∧ r < q ∧ ∃ t : ℕ, X.card = r * q ^ 2 * t ∧
       q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
     (5 ≤ q ∧ r = 2 ∧ p < q ∧ ∃ t : ℕ, X.card = p * q ^ 2 * t ∧
       q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
     (5 ≤ q ∧ p = 2 ∧ q < r ∧ ∃ t : ℕ, t ≤ 2 ∧
       X.card = r * q ^ 2 * t ∧
       (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
         (cube X a b c).card = q)) ∨
     (5 ≤ q ∧ r = 2 ∧ q < p ∧ ∃ t : ℕ, t ≤ 2 ∧
       X.card = p * q ^ 2 * t ∧
       (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
         (cube X a b c).card = q))) →
    (ResidualData p q r X Y ∧
     (q = 2 → p * r * 4 ∣ X.card) ∧
     (∀ t : ℕ, X.card = r * q ^ 2 * t → 0 < t) ∧
     (∀ t : ℕ, X.card = p * q ^ 2 * t → 0 < t)) →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据核心9 ⇒ 8C `q² ∣ N` 核心。 -/
theorem tilesOfSqDvd2208_of_core9 (hcore : TilesOfSqDvd2209) :
    SquareBatch8C.TilesOfSqDvd2208 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hqdvd hnotlarge hpdvd hrdvd hbound hcase
  have hX' := hX
  obtain ⟨x0, hx0, -⟩ := hX'
  have hNpos : 0 < X.card := card_pos.mpr ⟨x0, hx0⟩
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres
    hqdvd hnotlarge hpdvd hrdvd hbound hcase
    ⟨residualData_of_residual hp hq hr hpq hpr hqr hs hX hres,
      fun hq2 => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
    have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
    have h4 : 4 ∣ X.card := by
      obtain ⟨t, ht⟩ := hqdvd
      exact ⟨t, by rw [ht, hq2]; norm_num⟩
    have hcop : Nat.Coprime (p * r) 4 := by
      have h1 : Nat.Coprime p (2 ^ 2) :=
        Nat.Coprime.pow_right 2
          ((Nat.coprime_primes hp (by norm_num)).mpr hp2)
      have h2 : Nat.Coprime r (2 ^ 2) :=
        Nat.Coprime.pow_right 2
          ((Nat.coprime_primes hr (by norm_num)).mpr hr2)
      have h := Nat.Coprime.mul_left h1 h2
      norm_num at h ⊢
      exact h
    have hpr_dvd : p * r ∣ X.card :=
      mul_dvd_of_coprime_dvd ((Nat.coprime_primes hp hr).mpr hpr)
        (hpdvd hp2) (hrdvd hr2)
    exact mul_dvd_of_coprime_dvd hcop hpr_dvd h4
  · rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      simp only [mul_zero] at ht
      omega
    · exact htpos
  · rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      simp only [mul_zero] at ht
      omega
    · exact htpos

/-- **220 二元比较核心（第九批带数据版，未证）**：带
`PureTopP/R Y`、`p,r ∣ N` 与 `p,r ≠ 2`；剩余本体 =
220 §1 二元例外孔洞比较 + §5 shear。 -/
def BinaryComparator2209 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y →
      R ⊆ centerCube Y → Disjoint L R → L ∪ R = centerCube Y →
      LineUnion L → (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
      topMoment R = 0 → R.Nonempty →
    q = 2 →
    (((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
        ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∧
      (∃ y ∈ Y, ∃ z ∈ Y, y.1 = z.1 ∧ y.2.2 = z.2.2 ∧
        lowQ y ≠ lowQ z) ∧
      p ∣ X.card ∧ r ∣ X.card ∧ (PureTopQ Y → 4 ∣ X.card)) ∨
     ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
        topP y = topP y' ∧ topR y = topR y') ∧
      ∃ u v : ℕ,
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          topP y = u ∧ topR y = v) ∧
        (∀ z ∈ R, topP z ≠ u ∨ topR z ≠ v) ∧
        (∀ z ∈ R, topP z = u ∨ topR z = v)) ∨
     (¬ (∀ a b c, (cube X a b c).card < q) ∧
      ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
        (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
        (SquareBatch4C.PairType01 X ∨ SquareBatch4C.PairType02 X ∨
         SquareBatch4C.PairType12 X ∨
         SquareBatch4C.TripleType X)) ∨
     (¬ PureTopQ Y ∧
      ((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∨
       (∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧ zM ∈ Y ∧
          lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
          lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
          lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
          topP y ≠ topP zP ∧ topR y = topR zP ∧
          topR y ≠ topR zR ∧ topP y = topP zR ∧
          topP y ≠ topP zM ∧ topR y ≠ topR zM) ∨
       ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
          topP y = topP y' ∧ topR y = topR y'))))) →
    (PureTopP Y ∧ PureTopR Y ∧ p ∣ X.card ∧ r ∣ X.card ∧
      p ≠ 2 ∧ r ≠ 2) →
    (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      (PureTopQ Y ∧ X.Nonempty ∧
        (∀ a b c, (cube X a b c).card < q) ∧
        ∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧ zM ∈ Y ∧
          lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
          lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
          lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
          topP y ≠ topP zP ∧ topR y = topR zP ∧
          topR y ≠ topR zR ∧ topP y = topP zR ∧
          topP y ≠ topP zM ∧ topR y ≠ topR zM)

/-- 带数据核心9 ⇒ 8C 二元比较核心。 -/
theorem binaryComparator2208_of_core9
    (hcore : BinaryComparator2209) :
    SquareBatch8C.BinaryComparator2208 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    L R hL hR hdisj hunion hline hfree htop hRne hq2 hdisj8
  have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
  have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
  obtain ⟨hresP, -, hresR⟩ := residualData_of_residual hp hq hr hpq
    hpr hqr hs hX ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop,
      hRne⟩
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL hR
    hdisj hunion hline hfree htop hRne hq2 hdisj8
    ⟨(hresP hp2).1, (hresR hr2).1, (hresP hp2).2, (hresR hr2).2,
      hp2, hr2⟩

/-- **220 单射层小 k 核心（第九批带数据版，未证）**：带
`ResidualData`、`k` 四分与每立方顶像基数恰 `k`；
剩余本体 = 220 §§2–4 product 图/shear（`k ≥ 2`）。 -/
def GridTiles220InjectiveSmallCore9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    ∀ k : ℕ, 0 < k →
    (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) →
    ¬ (p ∣ k ∧ q ∣ k) → ¬ (p ∣ k ∧ r ∣ k) → ¬ (q ∣ k ∧ r ∣ k) →
    (∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card) →
    k ≤ min p r →
    X.card = k * (p * q * r) →
    (∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topQ x = topQ x')) →
    (k = p → ∀ a < p, ∀ b < q, ∀ c < r, ∀ t < p,
      ∃ x ∈ cube X a b c, topP x = t) →
    (k = r → ∀ a < p, ∀ b < q, ∀ c < r, ∀ t < r,
      ∃ x ∈ cube X a b c, topR x = t) →
    (ResidualData p q r X Y ∧
     (k = 1 ∨ k = p ∨ k = r ∨ (2 ≤ k ∧ k < min p r)) ∧
     ∀ a < p, ∀ b < q, ∀ c < r,
       ((cube X a b c).image topP).card = k ∧
       ((cube X a b c).image topR).card = k) →
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 带数据核心9 ⇒ 8C 单射层小 k 核心。 -/
theorem gridTiles220InjectiveSmallCore8_of_core9
    (hcore : GridTiles220InjectiveSmallCore9) :
    SquareBatch8C.GridTiles220InjectiveSmallCore8 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres k hk hgrid hd1 hd2 hd3 hinj hkmin hN hstruct hsurjP hsurjR
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k hk
    hgrid hd1 hd2 hd3 hinj hkmin hN hstruct hsurjP hsurjR
    ⟨residualData_of_residual hp hq hr hpq hpr hqr hs hX hres,
      by omega, fun a ha b hb c hc => ?_⟩
  constructor
  · rw [cube_image_card_eq_of_inj (hstruct a b c).1,
      hgrid a ha b hb c hc]
  · rw [cube_image_card_eq_of_inj (hstruct a b c).2.1,
      hgrid a ha b hb c hc]

/-- **220 非单射层小 k 核心（第九批带数据版，未证）**：带
`ResidualData` 与见证切片 `tableW ≠ k` 形；剩余本体同上。 -/
def GridTiles220NonInjectiveSmallCore9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    ∀ k : ℕ, 0 < k →
    (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) →
    ¬ (p ∣ k ∧ q ∣ k) → ¬ (p ∣ k ∧ r ∣ k) → ¬ (q ∣ k ∧ r ∣ k) →
    ¬ (∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card) →
    (∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
      SquareBatch5C.tableW X b j a c ≠ (cube X a b c).card) →
    X.card = k * (p * q * r) →
    k ≤ SquareBatch7C.cubeBound p q r →
    (ResidualData p q r X Y ∧
     ∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
       SquareBatch5C.tableW X b j a c ≠ (k : ℤ)) →
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 带数据核心9 ⇒ 8C 非单射层小 k 核心。 -/
theorem gridTiles220NonInjectiveSmallCore8_of_core9
    (hcore : GridTiles220NonInjectiveSmallCore9) :
    SquareBatch8C.GridTiles220NonInjectiveSmallCore8 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres k hk hgrid hd1 hd2 hd3 hinj hwit hN hkB
  obtain ⟨b, hb, hwit'⟩ := hwit
  refine hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k hk
    hgrid hd1 hd2 hd3 hinj ⟨b, hb, hwit'⟩ hN hkB
    ⟨residualData_of_residual hp hq hr hpq hpr hqr hs hX hres,
      b, hb, fun j hj => ?_⟩
  obtain ⟨a, ha, c, hc, hne⟩ := hwit' j hj
  exact ⟨a, ha, c, hc, by rwa [hgrid a ha b hb c hc] at hne⟩

/-- **220 比较供给（第九批组装）**：三带数据核心9 ⇒
`Grid220ComparatorSupply`（经 8C 组装）。 -/
theorem grid220ComparatorSupply_of_cores9
    (hdiv : TilesOfSqDvd2209) (hbig : TilesOfBigCube2209)
    (hbin : BinaryComparator2209) :
    SquareBatch5C.Grid220ComparatorSupply :=
  SquareBatch8C.grid220ComparatorSupply_of_cores8
    (tilesOfSqDvd2208_of_core9 hdiv)
    (tilesOfBigCube2208_of_core9 hbig)
    (binaryComparator2208_of_core9 hbin)


/-! ## 4. 221 五案核心带数据缩减 -/

/-- **221 三重型核心（第九批带数据版，未证）**：带
`CenterLineData`、三臂均匀公式、中心 `= a₀+a₁+a₂` 与
`N` 的 aCount 形；剩余本体 = 221 §1 局部投影特征值排除。 -/
def Triple221Core9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    SquareBatch4C.TripleType X →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = p * a + q * b + r * c ∧
      (centerCube Y).card = a + b + c) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ min p (min q r)) →
    X.card ≤ min p (min q r) * (p * q * r) →
    min p (min q r) ≤ (centerCube Y).card →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = p * a + q * b + r * c ∧
      p * a < X.card ∧ q * b < X.card ∧ r * c < X.card) →
    (∀ a b c : ℕ, ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x ≠ topR x') →
    (CenterLineData p q r X Y ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
     SquareStar.armTot (Y.image SquareStar.ePt) 0 =
       (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
     SquareStar.armTot (Y.image SquareStar.ePt) 1 =
       (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
     SquareStar.armTot (Y.image SquareStar.ePt) 2 =
       (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     (centerCube Y).card =
       SquareStar.aCount (Y.image SquareStar.ePt) 0 +
       SquareStar.aCount (Y.image SquareStar.ePt) 1 +
       SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
       q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
       r * SquareStar.aCount (Y.image SquareStar.ePt) 2) →
    False

/-- 带数据核心9 ⇒ 8C 三重型核心。 -/
theorem triple221Core8_of_core9 (hcore : Triple221Core9) :
    SquareBatch8C.Triple221Core8 := by
  intro p q r _ _ _ X Y hhyps htriple hdata hcube hN hcenter hmol
    hinj
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hline, hcenterpos⟩ := hhyps
  obtain ⟨hu0, hu1, hu2⟩ := uniform_all_of_triple hp hq hr hpq hpr
    hqr hs hY htriple
  obtain ⟨harm0, harm1, harm2⟩ := armTot_eq_of_uniform (Y := Y)
  have hpart := card_partition_center hY
  have htriple' := htriple
  obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriple'
  obtain ⟨hNmask, -, -, -, hcentmask⟩ :=
    SquareBatch2B.triple_mask_data hp hq hr hpq hpr hqr hs hY hx hx'
      h1 h2 h3 ht1 ht2 ht3
  have hN' : X.card =
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    have hcard := hs.card_eq
    omega
  have hcent : (centerCube Y).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rwa [SquareBatch2B.centerCount_image_ePt] at hcentmask
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hline, hcenterpos⟩ htriple hdata hcube hN hcenter hmol
    hinj
    ⟨centerLineData_of_peeled hp hq hr hs hline hcenterpos, hu0, hu1,
      hu2, harm0 hu0, harm1 hu1, harm2 hu2, hcent, hN'⟩

/-- **221 恰一对型核心（第九批带数据版，未证）**：带
`CenterLineData` 与中心公式 `center + armTot_inactive =
a_i + a_j`（inactive 臂严格小于活跃 aCount 和）；
剩余本体 = 221 §2 一型显式铺砌/奇旁观者降阶。 -/
def OneType221Core9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    ((SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∨
     (¬ SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∨
     (¬ SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        SquareBatch4C.PairType12 X)) →
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (X.card = p * a + q * b ∨ X.card = p * a + r * b ∨
        X.card = q * a + r * b)) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    min p (min q r) ≤ (centerCube Y).card →
    ((X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) ∨
     (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
            topQ x = topQ x') ∧
        (cube X a b c).card ≤ min p r) ∨
     (X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
            topP x = topP x') ∧
        (cube X a b c).card ≤ min q r)) →
    (CenterLineData p q r X Y ∧
     (((centerCube Y).card +
         SquareStar.armTot (Y.image SquareStar.ePt) 2 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 1) ∨
      ((centerCube Y).card +
         SquareStar.armTot (Y.image SquareStar.ePt) 1 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2) ∨
      ((centerCube Y).card +
         SquareStar.armTot (Y.image SquareStar.ePt) 0 =
         SquareStar.aCount (Y.image SquareStar.ePt) 1 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
       SquareStar.Uniform (Y.image SquareStar.ePt) 2))) →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据核心9 ⇒ 8C 恰一对型核心。 -/
theorem oneType221Core8_of_core9 (hcore : OneType221Core9) :
    SquareBatch8C.OneType221Core8 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hbound hcenter
    hstruct
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hline, hcenterpos⟩ := hhyps
  obtain ⟨harm0, harm1, harm2⟩ := armTot_eq_of_uniform (Y := Y)
  have hpart := card_partition_center hY
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have k0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareStar.mul_eq_add_sub_one_mul hp.pos
  have k1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareStar.mul_eq_add_sub_one_mul hq.pos
  have k2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareStar.mul_eq_add_sub_one_mul hr.pos
  refine hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hline, hcenterpos⟩ hnotriple hcase hdata hbound hcenter
    hstruct
    ⟨centerLineData_of_peeled hp hq hr hs hline hcenterpos, ?_⟩
  rcases hcase with ⟨h01, -, -⟩ | ⟨-, h02, -⟩ | ⟨-, -, h12⟩
  · obtain ⟨hu0, hu1⟩ := uniform01_of_pairType01 hp hq hr hpq hpr
      hqr hs hY h01
    have hN := (SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr
      hqr hs hY).1 h01
    refine Or.inl ⟨?_, hu0, hu1⟩
    have e0 := harm0 hu0
    have e1 := harm1 hu1
    omega
  · obtain ⟨hu0, hu2⟩ := uniform02_of_pairType02 hp hq hr hpq hpr
      hqr hs hY h02
    have hN := (SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr
      hqr hs hY).2.1 h02
    refine Or.inr (Or.inl ⟨?_, hu0, hu2⟩)
    have e0 := harm0 hu0
    have e2 := harm2 hu2
    omega
  · obtain ⟨hu1, hu2⟩ := uniform12_of_pairType12 hp hq hr hpq hpr
      hqr hs hY h12
    have hN := (SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr
      hqr hs hY).2.2 h12
    refine Or.inr (Or.inr ⟨?_, hu1, hu2⟩)
    have e1 := harm1 hu1
    have e2 := harm2 hu2
    omega

/-- **221 恰二对型核心（第九批带数据版，未证）**：带
`CenterLineData`、三臂均匀与中心公式
`center + (ℓ-1)·a_ℓ = a_i + a_j`（公共轴对侧）；
剩余本体 = 221 §§3–5 二型模态路由否决（公共最小/最大/
中间轴）。 -/
def TwoType221Core9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    ((SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∨
     (SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        SquareBatch4C.PairType12 X) ∨
     (¬ SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
        SquareBatch4C.PairType12 X)) →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      ((X.card = p * a + q * b ∧ X.card = p * a + r * c) ∨
       (X.card = p * a + q * b ∧ X.card = q * b + r * c) ∨
       (X.card = p * a + r * c ∧ X.card = q * b + r * c))) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 4 ∨
      (cube X a b c).card ≤ min p q ∨
      (cube X a b c).card ≤ min p r ∨
      (cube X a b c).card ≤ min q r) →
    X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) →
    ((p < q ∧ p < r) ∨ (q < p ∧ p < r) ∨ (r < p ∧ p < q) ∨
      (q < p ∧ r < p)) ∧
    ((q < p ∧ q < r) ∨ (p < q ∧ q < r) ∨ (r < q ∧ q < p) ∨
      (p < q ∧ r < q)) ∧
    ((r < p ∧ r < q) ∨ (p < r ∧ r < q) ∨ (q < r ∧ r < p) ∨
      (p < r ∧ q < r)) →
    (((∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = r * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = q * t ∧
        X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          q * r * t ∧
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
        q * r * t < X.card) ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x') ∧
        ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topQ x = topQ x') ∨
         (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topR x = topR x')) ∧
        (cube X a b c).card ≤ p) ∨
    ((∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = r * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = p * t ∧
        X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          p * r * t ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
        p * r * t < X.card) ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topQ x ≠ topQ x') ∧
        ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topP x = topP x') ∨
         (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topR x = topR x')) ∧
        (cube X a b c).card ≤ q) ∨
    ((∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = q * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = p * t ∧
        X.card = r * SquareStar.aCount (Y.image SquareStar.ePt) 2 +
          p * q * t ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
        p * q * t < X.card) ∧
      ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topR x ≠ topR x') ∧
        ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topP x = topP x') ∨
         (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
            topQ x = topQ x')) ∧
        (cube X a b c).card ≤ r)) →
    (CenterLineData p q r X Y ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
     ((((centerCube Y).card +
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
       ((centerCube Y).card +
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∨
      (((centerCube Y).card +
         (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
       ((centerCube Y).card +
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
         SquareStar.aCount (Y.image SquareStar.ePt) 1 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2)) ∨
      (((centerCube Y).card +
         (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
         SquareStar.aCount (Y.image SquareStar.ePt) 0 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
       ((centerCube Y).card +
         (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
         SquareStar.aCount (Y.image SquareStar.ePt) 1 +
         SquareStar.aCount (Y.image SquareStar.ePt) 2)))) →
    False

/-- 带数据核心9 ⇒ 8C 恰二对型核心。 -/
theorem twoType221Core8_of_core9 (hcore : TwoType221Core9) :
    SquareBatch8C.TwoType221Core8 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hcube hbound
    horder hstruct
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hline, hcenterpos⟩ := hhyps
  obtain ⟨harm0, harm1, harm2⟩ := armTot_eq_of_uniform (Y := Y)
  have hpart := card_partition_center hY
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have k0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareStar.mul_eq_add_sub_one_mul hp.pos
  have k1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareStar.mul_eq_add_sub_one_mul hq.pos
  have k2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareStar.mul_eq_add_sub_one_mul hr.pos
  obtain ⟨hm01, hm02, hm12⟩ :=
    SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY
  have huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 2 := by
    rcases hcase with ⟨h01, h02, -⟩ | ⟨h01, -, h12⟩ | ⟨-, h02, h12⟩
    · obtain ⟨hu0, hu1⟩ := uniform01_of_pairType01 hp hq hr hpq hpr
        hqr hs hY h01
      obtain ⟨-, hu2⟩ := uniform02_of_pairType02 hp hq hr hpq hpr hqr
        hs hY h02
      exact ⟨hu0, hu1, hu2⟩
    · obtain ⟨hu0, hu1⟩ := uniform01_of_pairType01 hp hq hr hpq hpr
        hqr hs hY h01
      obtain ⟨-, hu2⟩ := uniform12_of_pairType12 hp hq hr hpq hpr hqr
        hs hY h12
      exact ⟨hu0, hu1, hu2⟩
    · obtain ⟨hu0, hu2⟩ := uniform02_of_pairType02 hp hq hr hpq hpr
        hqr hs hY h02
      obtain ⟨hu1, -⟩ := uniform12_of_pairType12 hp hq hr hpq hpr hqr
        hs hY h12
      exact ⟨hu0, hu1, hu2⟩
  obtain ⟨hu0, hu1, hu2⟩ := huni
  have e0 := harm0 hu0
  have e1 := harm1 hu1
  have e2 := harm2 hu2
  refine hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hline, hcenterpos⟩ hnotriple hcase hdata hcube hbound
    horder hstruct
    ⟨centerLineData_of_peeled hp hq hr hs hline hcenterpos, hu0, hu1,
      hu2, ?_⟩
  rcases hcase with ⟨h01, h02, -⟩ | ⟨h01, -, h12⟩ | ⟨-, h02, h12⟩
  · have hN1 := hm01 h01
    have hN2 := hm02 h02
    exact Or.inl ⟨by omega, by omega⟩
  · have hN1 := hm01 h01
    have hN2 := hm12 h12
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · have hN1 := hm02 h02
    have hN2 := hm12 h12
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- **221 三对型核心（第九批带数据版，未证）**：带
`CenterLineData`、三臂均匀、aCount 精确值六置换与中心
二元线基数恰 2；剩余本体 = 221 §1 四面体投影排除。 -/
def ThreeType221Core9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    SquareBatch4C.PairType01 X → SquareBatch4C.PairType02 X →
    SquareBatch4C.PairType12 X →
    ((p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 2 ∧ q = 5 ∧ r = 3) ∨
     (p = 3 ∧ q = 2 ∧ r = 5) ∨ (p = 3 ∧ q = 5 ∧ r = 2) ∨
     (p = 5 ∧ q = 2 ∧ r = 3) ∨ (p = 5 ∧ q = 3 ∧ r = 2)) →
    X.card = 120 → (centerCube Y).card = 2 →
    (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 4) →
    (∃ ℓ : Finset (Sq p q r), IsTopLine ℓ ∧ ℓ = centerCube Y ∧
      (p = 2 ∨ q = 2 ∨ r = 2)) →
    (∀ a < p, ∀ b < q, ∀ c < r,
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∧
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∧
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) →
    p * SquareStar.aCount (Y.image SquareStar.ePt) 0 = 60 →
    q * SquareStar.aCount (Y.image SquareStar.ePt) 1 = 60 →
    r * SquareStar.aCount (Y.image SquareStar.ePt) 2 = 60 →
    (∀ a b c : ℕ, ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' →
      (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
      (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
      (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x')) →
    (CenterLineData p q r X Y ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
     SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
     ((p = 2 ∧ q = 3 ∧ r = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
      (p = 2 ∧ q = 5 ∧ r = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
      (p = 3 ∧ q = 2 ∧ r = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
      (p = 3 ∧ q = 5 ∧ r = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30) ∨
      (p = 5 ∧ q = 2 ∧ r = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
      (p = 5 ∧ q = 3 ∧ r = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30)) ∧
     ∃ ℓ : Finset (Sq p q r), ℓ ⊆ centerCube Y ∧ IsTopLine ℓ ∧
       ℓ.card = 2) →
    False

/-- 带数据核心9 ⇒ 8C 三对型核心。 -/
theorem threeType221Core8_of_core9 (hcore : ThreeType221Core9) :
    SquareBatch8C.ThreeType221Core8 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hperm hN
    hcenter2 hcube4 hline hconst ha0 ha1 ha2 hdiff
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hlineU, hcenterpos⟩ := hhyps
  obtain ⟨hu0, hu1⟩ := uniform01_of_pairType01 hp hq hr hpq hpr hqr
    hs hY h01
  obtain ⟨-, hu2⟩ := uniform02_of_pairType02 hp hq hr hpq hpr hqr hs
    hY h02
  have hvals : (p = 2 ∧ q = 3 ∧ r = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
      (p = 2 ∧ q = 5 ∧ r = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
      (p = 3 ∧ q = 2 ∧ r = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
      (p = 3 ∧ q = 5 ∧ r = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30) ∨
      (p = 5 ∧ q = 2 ∧ r = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
      (p = 5 ∧ q = 3 ∧ r = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30) := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, by omega,
        by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, by omega,
        by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega,
        by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
        by omega, by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl,
        by omega, by omega, by omega⟩))))
  obtain ⟨ℓ, hℓline, hℓeq, -⟩ := hline
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hlineU, hcenterpos⟩ hnotriple h01 h02 h12 hperm hN
    hcenter2 hcube4 ⟨ℓ, hℓline, hℓeq, by
      rcases hperm with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩ |
        ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)⟩ hconst ha0 ha1 ha2 hdiff
    ⟨centerLineData_of_peeled hp hq hr hs hlineU hcenterpos, hu0,
      hu1, hu2, hvals, ℓ, by rw [hℓeq], hℓline, by
        rw [hℓeq]; exact hcenter2⟩

/-- **221 无对型核心（第九批带数据版，未证）**：带
`CenterLineData`、低位单射与 aCount 正性/臂界；
剩余本体 = 221 §1 局部投影核（单点立方）。 -/
def NoneType221Core9 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, SquareBatch6C.Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    ¬ SquareBatch4C.PairType01 X → ¬ SquareBatch4C.PairType02 X →
    ¬ SquareBatch4C.PairType12 X →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 1) →
    X.card ≤ p * q * r →
    Y.card = (centerCube Y).card +
      SquareStar.armTot (Y.image SquareStar.ePt) 0 +
      SquareStar.armTot (Y.image SquareStar.ePt) 1 +
      SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    min p (min q r) ≤ (centerCube Y).card →
    p - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 0 →
    q - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 1 →
    r - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 2 →
    min p (min q r) + ((p - 1) + (q - 1) + (r - 1)) ≤ X.card →
    (X.card < p * q * r ∨ SquareMissing.TilesG X) →
    (CenterLineData p q r X Y ∧
     (∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
       lowR x = lowR x' → x = x') ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
     0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
     SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤
       SquareStar.armTot (Y.image SquareStar.ePt) 2) →
    False

/-- 带数据核心9 ⇒ 8C 无对型核心。 -/
theorem noneType221Core8_of_core9 (hcore : NoneType221Core9) :
    SquareBatch8C.NoneType221Core8 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hle hNle hpart
    hcenter harm0 harm1 harm2 hNlower htiles
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hline, hcenterpos⟩ := hhyps
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hline, hcenterpos⟩ hnotriple h01 h02 h12 hle hNle hpart
    hcenter harm0 harm1 harm2 hNlower htiles
    ⟨centerLineData_of_peeled hp hq hr hs hline hcenterpos,
      low_inj_of_cube_le_one hle,
      SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
      SquareBatch2B.aCount_pos_sq hp hq hr hY 1,
      SquareBatch2B.aCount_pos_sq hp hq hr hY 2,
      SquareBatch2B.aCount_le_armTot hp hq hr 0,
      SquareBatch2B.aCount_le_armTot hp hq hr 1,
      SquareBatch2B.aCount_le_armTot hp hq hr 2⟩

/-- **221 五案供给（第九批组装）**：五带数据核心9 ⇒
`Peeled221CaseSupply`（经 8C 组装）。 -/
theorem peeled221CaseSupply_of_cores9
    (htriple : Triple221Core9) (hone : OneType221Core9)
    (htwo : TwoType221Core9) (hthree : ThreeType221Core9)
    (hnone : NoneType221Core9) :
    SquareBatch4C.Peeled221CaseSupply :=
  SquareBatch8C.peeled221CaseSupply_of_cores8
    (triple221Core8_of_core9 htriple)
    (oneType221Core8_of_core9 hone)
    (twoType221Core8_of_core9 htwo)
    (threeType221Core8_of_core9 hthree)
    (noneType221Core8_of_core9 hnone)

/-! ## 5. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 残余数据真调用，奇轴 3、5
纯顶与整除。 -/
theorem example_residualData_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hres : ∃ L R : Finset (Sq 2 3 5), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) :
    (PureTopQ Y ∧ 3 ∣ X.card) ∧ (PureTopR Y ∧ 5 ∣ X.card) := by
  obtain ⟨-, hQ, hR⟩ := residualData_of_residual (p := 2) (q := 3)
    (r := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hres
  exact ⟨hQ (by norm_num), hR (by norm_num)⟩

/-- 例二（含 2）：`Sq 3 5 2` 全剥离中心线数据真调用，
中心含顶线且某素数整除 `N`。 -/
theorem example_centerLineData_352 {X Y : Finset (Sq 3 5 2)}
    (hs : IsSpectralPair X Y) (hline : LineUnion (centerCube Y))
    (hcenterpos : 0 < (centerCube Y).card) :
    (∃ ℓ : Finset (Sq 3 5 2), ℓ ⊆ centerCube Y ∧ IsTopLine ℓ ∧
      (ℓ.card = 3 ∨ ℓ.card = 5 ∨ ℓ.card = 2)) ∧
    (3 ∣ X.card ∨ 5 ∣ X.card ∨ 2 ∣ X.card) := by
  obtain ⟨hℓ, -, hdvd, -⟩ := centerLineData_of_peeled (p := 3)
    (q := 5) (r := 2) (by norm_num) (by norm_num) (by norm_num) hs
    hline hcenterpos
  exact ⟨hℓ, hdvd⟩

/-- 例三（含 2）：`Sq 2 3 5` 对型 `{0,1}` 两臂均匀公式
真调用。 -/
theorem example_uniform01_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h01 : SquareBatch4C.PairType01 X) :
    SquareStar.armTot (Y.image SquareStar.ePt) 0 =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      SquareStar.armTot (Y.image SquareStar.ePt) 1 =
        2 * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  obtain ⟨hu0, hu1⟩ := uniform01_of_pairType01 (p := 2) (q := 3)
    (r := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hY h01
  obtain ⟨harm0, harm1, -⟩ := armTot_eq_of_uniform (Y := Y)
  constructor
  · have h := harm0 hu0
    simpa using h
  · have h := harm1 hu1
    simpa using h

#check @residualData_of_residual
#check @centerLineData_of_peeled
#check @uniform01_of_pairType01
#check @modal219CubeCore8_of_core9
#check @modal219SingletonCore8_of_core9
#check @tilesOfBigCube2208_of_core9
#check @tilesOfSqDvd2208_of_core9
#check @binaryComparator2208_of_core9
#check @grid220ComparatorSupply_of_cores9
#check @gridTiles220InjectiveSmallCore8_of_core9
#check @gridTiles220NonInjectiveSmallCore8_of_core9
#check @peeled221CaseSupply_of_cores9
#check @example_residualData_235
#check @example_centerLineData_352
#check @example_uniform01_235

#print axioms residualData_of_residual
#print axioms pureTopP_of_lineP_subset
#print axioms pureTopQ_of_lineQ_subset
#print axioms pureTopR_of_lineR_subset
#print axioms centerLineData_of_peeled
#print axioms centerLineData_of_hyps
#print axioms armTot_eq_of_uniform
#print axioms uniform01_of_pairType01
#print axioms uniform02_of_pairType02
#print axioms uniform12_of_pairType12
#print axioms uniform_all_of_triple
#print axioms card_partition_center
#print axioms low_inj_of_cube_le_one
#print axioms planarCube_card_le
#print axioms cube_image_card_eq_of_inj
#print axioms mul_dvd_of_coprime_dvd
#print axioms modal219CubeCore8_of_core9
#print axioms modal219SingletonCore8_of_core9
#print axioms tilesOfBigCube2208_of_core9
#print axioms tilesOfSqDvd2208_of_core9
#print axioms binaryComparator2208_of_core9
#print axioms gridTiles220InjectiveSmallCore8_of_core9
#print axioms gridTiles220NonInjectiveSmallCore8_of_core9
#print axioms grid220ComparatorSupply_of_cores9
#print axioms triple221Core8_of_core9
#print axioms oneType221Core8_of_core9
#print axioms twoType221Core8_of_core9
#print axioms threeType221Core8_of_core9
#print axioms noneType221Core8_of_core9
#print axioms peeled221CaseSupply_of_cores9
#print axioms example_residualData_235
#print axioms example_centerLineData_352
#print axioms example_uniform01_235

end PaqBRC.SquareBatch9C
