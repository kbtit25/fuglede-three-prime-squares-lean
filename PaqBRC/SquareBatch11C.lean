module

public import PaqBRC.SquareBatch10C

@[expose] public section

/-!
# 三平方支线第十一批 C 路：219 / 220 / 221 核心攻坚缩减

纸稿：`~/workspace/fuglede_square/纸稿/note-219.md`、`note-220.md`、
`note-221.md`。分支图 `BRANCH_MAP_SQUARE.md` 第十批节 C 路剩余
12 核心（`SquareBatch10C` 的 `Modal219Cube/SingletonCore10`、
`TilesOfBigCube22010` / `TilesOfSqDvd22010` /
`BinaryComparator22010`、`GridTiles220Injective/NonInjectiveSmallCore10`、
221 五案 `Triple/OneType/TwoType/ThreeType/NoneType221Core10`）。
门槛线不动不写；已有文件不改，只新建本文件。

## 本文件结果（无损失缩减，逐核心加可派生数据）

无一核心本体在本批闭合。本批真证的新结构层（219 §2 / 221
模态路由的投影基础设施 + 220 计数层）：

1. **投影分拆与 offblock**（§1）：星形 `Y` 分拆为中心立方
   与三臂的无交并（`star_partition`），故源块投影满足
   `P_center + P_armP + P_armQ + P_armR = I`（行空间上，
   `proj_partition_of_lowStar`）；中心空时三臂投影和为恒等
   （219 §2「sum I uses empty center」，
   `proj_arm_sum_of_centerless`）。臂投影在同低位立方内沿
   本轴顶位常数（`proj_armP/Q/R_eq_of_top_eq`，核只依赖
   本轴坐标）；offblock 入口消失：低位本轴不同 ⇒
   `P_arm (ind {x'}) x = 0`（`proj_armP/Q/R_ind_eq_zero`，
   219 §2 offblock 消失的入口形）。点由低位+顶位三元组
   决定（`eq_of_low_top`）。
2. **立方计数**（§1）：立方基数三重求和 `= N`
   （`sum_cube_card`），平均立方双向存在
   （`exists_cube_card_ge/le_average`），`N < pqr` ⇒ 空立方
   存在；低位切片基数 = 立方行和（`sliceQ_card_eq_sum_cube`
   等三轴）；`tableW` 全表和 `= N`；中间素数时
   `cubeBound = q`（`cubeBound_eq_of_middle`）；二元孔洞界：
   孔洞形下 `armQ` 至多 2 点（`armQ_card_le_two_of_hole`）、
   中心残余十字界 `|R| ≤ q(p+r)`（`card_le_of_cross`）；
   四面体立方每轴顶纤维恰 2 点
   （`fiber_card_eq_two_of_tetra`）。
3. **219 两核心**（§2）：带投影分拆恒等式、offblock 消失、
   臂常数性、平均立方；立方核心另带见证立方顶像基数
   `= 立方基数`（公共轴单射）；单点核心另带空立方条件形。
4. **220 比较/小 k 核心**（§3）：五核心全带统一立方界
   `∀ cube ≤ cubeBound`（7C 本体）与平均立方；大立方带
   中间素数时见证立方恰 `q` 点；`q²∣N` 带 `q=2 ⇒ 4∣N`、
   中间奇型每立方恰 `q` 点的抽取形；二元比较带孔洞界
   `armTot₁ ≤ 2` 与残余十字界；小 k 两核心带三轴切片
   基数 `= (另两素数积)·k` 与 `tableW` 全表和，单射层另带
   顶 q 标签函数形与 `p∣k ⇒ k=p`、`r∣k ⇒ k=r`，非单射层
   另带每立方 `tableW` 正项存在。
5. **221 五案核心**（§4）：五案全带投影分拆恒等式、
   offblock 消失、臂常数性、平均立方；三重型另带
   `N < (p+q+r)·center`；恰一对型另带活跃轴顶像基数
   `= 立方基数` 三分；恰二对型另带与公共轴对齐的
   `center < a_common ∧ t < a_common ∧ ℓ·center < N` 三分；
   三对型另带每立方三轴顶纤维恰 2 点；无对型另带空立方
   条件形。

无 sorry / 占位 / 改命题；剩余核心均为显式 `Prop` 且
`core11 ⇒ core10` 真证。含 2 真调用例见文末。
构建：`lake build PaqBRC.SquareBatch11C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch11C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 通用结构层：投影分拆 / offblock / 立方计数 -/

/-- 点由低位与顶位三元组决定。 -/
theorem eq_of_low_top {x x' : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') (t1 : topP x = topP x')
    (t2 : topQ x = topQ x') (t3 : topR x = topR x') :
    x = x' := by
  apply Prod.ext
  · rw [coordP_eq_cast x, coordP_eq_cast x', h1, t1]
  apply Prod.ext
  · rw [coordQ_eq_cast x, coordQ_eq_cast x', h2, t2]
  · rw [coordR_eq_cast x, coordR_eq_cast x', h3, t3]

/-- 星形分拆：`Y = centerCube ∪ armP ∪ armQ ∪ armR`
（低位星形下每点恰属一类）。 -/
theorem star_partition {Y : Finset (Sq p q r)} (hY : LowStar Y) :
    centerCube Y ∪ armP Y ∪ armQ Y ∪ armR Y = Y := by
  ext y
  unfold centerCube cube armP armQ armR
  simp only [mem_union, mem_filter]
  constructor
  · rintro (((⟨hy, -⟩ | ⟨hy, -⟩) | ⟨hy, -⟩) | ⟨hy, -⟩)
    · exact hy
    · exact hy
    · exact hy
    · exact hy
  · intro hy
    rcases hY y hy with ⟨hP, hQ⟩ | ⟨hP, hR⟩ | ⟨hQ, hR⟩
    · by_cases hR : lowR y = 0
      · exact Or.inl (Or.inl (Or.inl ⟨hy, hP, hQ, hR⟩))
      · exact Or.inr ⟨hy, hP, hQ, hR⟩
    · by_cases hQ : lowQ y = 0
      · exact Or.inl (Or.inl (Or.inl ⟨hy, hP, hQ, hR⟩))
      · exact Or.inl (Or.inr ⟨hy, hP, hR, hQ⟩)
    · by_cases hP : lowP y = 0
      · exact Or.inl (Or.inl (Or.inl ⟨hy, hP, hQ, hR⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hy, hQ, hR, hP⟩))

/-- 中心立方与三臂无交。 -/
theorem disjoint_center_armP {Y : Finset (Sq p q r)} :
    Disjoint (centerCube Y) (armP Y) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact (mem_filter.mp hy').2.2.2 (mem_filter.mp hy).2.1

theorem disjoint_center_armQ {Y : Finset (Sq p q r)} :
    Disjoint (centerCube Y) (armQ Y) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact (mem_filter.mp hy').2.2.2 (mem_filter.mp hy).2.2.1

theorem disjoint_center_armR {Y : Finset (Sq p q r)} :
    Disjoint (centerCube Y) (armR Y) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact (mem_filter.mp hy').2.2.2 (mem_filter.mp hy).2.2.2

/-- **投影分拆恒等式**：星形 `Y` 下
`P_center + P_armP + P_armQ + P_armR = I`（行空间 `X` 上）。
219 §2 / 221 模态路由的投影和入口。 -/
theorem proj_partition_of_lowStar {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (w : Sq p q r → ℂ) {x : Sq p q r} (hx : x ∈ X) :
    SquareBatch2B.proj X (centerCube Y) w x +
      SquareBatch2B.proj X (armP Y) w x +
      SquareBatch2B.proj X (armQ Y) w x +
      SquareBatch2B.proj X (armR Y) w x = w x := by
  have hdisj1 : Disjoint (centerCube Y ∪ armP Y ∪ armQ Y)
      (armR Y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    rcases mem_union.mp hy with hy | hy
    · rcases mem_union.mp hy with hy | hy
      · exact (Finset.disjoint_left.mp disjoint_center_armR) hy hy'
      · exact (Finset.disjoint_left.mp
          SquareBatch2B.disjoint_armP_armR) hy hy'
    · exact (Finset.disjoint_left.mp
        SquareBatch2B.disjoint_armQ_armR) hy hy'
  have hdisj2 : Disjoint (centerCube Y ∪ armP Y) (armQ Y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    rcases mem_union.mp hy with hy | hy
    · exact (Finset.disjoint_left.mp disjoint_center_armQ) hy hy'
    · exact (Finset.disjoint_left.mp
        SquareBatch2B.disjoint_armP_armQ) hy hy'
  have h := SquareBatch2B.proj_Y hs w hx
  rw [← star_partition hY,
    SquareBatch2B.proj_union hdisj1,
    SquareBatch2B.proj_union hdisj2,
    SquareBatch2B.proj_union disjoint_center_armP] at h
  exact h

/-- **中心空时三臂投影和为恒等**（219 §2「sum I uses
empty center」）。 -/
theorem proj_arm_sum_of_centerless {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (w : Sq p q r → ℂ) {x : Sq p q r} (hx : x ∈ X) :
    SquareBatch2B.proj X (armP Y) w x +
      SquareBatch2B.proj X (armQ Y) w x +
      SquareBatch2B.proj X (armR Y) w x = w x := by
  have hempty : centerCube Y = ∅ := card_eq_zero.mp hcenter
  have h := proj_partition_of_lowStar hs hY w hx
  rw [hempty] at h
  simp only [SquareBatch2B.proj, Finset.sum_empty, mul_zero,
    zero_add] at h
  exact h

/-- p 臂核在同低位、顶 p 相同两点相等（2B armQ/armR 版的
p 轴对应物）。 -/
theorem productChar_eq_of_armP {x x' y : Sq p q r}
    (hyQ : lowQ y = 0) (hyR : lowR y = 0)
    (hxP : lowP x = lowP x') (hxQ : lowQ x = lowQ x')
    (hxR : lowR x = lowR x') (htP : topP x = topP x') :
    productChar x y = productChar x' y := by
  unfold productChar
  have hP : x.1 = x'.1 := by
    rw [coordP_eq_cast x, coordP_eq_cast x', hxP, htP]
  rw [hP, SquareBatch2B.factorQ_eq_of_lowQ_zero hyQ hxQ,
    SquareBatch2B.factorR_eq_of_lowR_zero hyR hxR]

/-- 臂投影常数性：同低位立方内本轴顶位相同 ⇒ 本臂投影
相等（219 §2 入射范围只依赖本轴顶标签）。 -/
theorem proj_armP_eq_of_topP_eq {X Y : Finset (Sq p q r)}
    (w : Sq p q r → ℂ) {x x' : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') (t1 : topP x = topP x') :
    SquareBatch2B.proj X (armP Y) w x =
      SquareBatch2B.proj X (armP Y) w x' :=
  SquareBatch2B.proj_eq_of_char_eq (fun y hy =>
    productChar_eq_of_armP (mem_filter.mp hy).2.1
      (mem_filter.mp hy).2.2.1 h1 h2 h3 t1)

theorem proj_armQ_eq_of_topQ_eq {X Y : Finset (Sq p q r)}
    (w : Sq p q r → ℂ) {x x' : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') (t2 : topQ x = topQ x') :
    SquareBatch2B.proj X (armQ Y) w x =
      SquareBatch2B.proj X (armQ Y) w x' :=
  SquareBatch2B.proj_eq_of_char_eq (fun y hy =>
    SquareBatch2B.productChar_eq_of_armQ (mem_filter.mp hy).2.1
      (mem_filter.mp hy).2.2.1 h1 h2 h3 t2)

theorem proj_armR_eq_of_topR_eq {X Y : Finset (Sq p q r)}
    (w : Sq p q r → ℂ) {x x' : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') (t3 : topR x = topR x') :
    SquareBatch2B.proj X (armR Y) w x =
      SquareBatch2B.proj X (armR Y) w x' :=
  SquareBatch2B.proj_eq_of_char_eq (fun y hy =>
    SquareBatch2B.productChar_eq_of_armR (mem_filter.mp hy).2.1
      (mem_filter.mp hy).2.2.1 h1 h2 h3 t3)

/-- 中心投影在同低位立方内常数。 -/
theorem proj_center_eq_of_low_eq {X Y : Finset (Sq p q r)}
    (w : Sq p q r → ℂ) {x x' : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') :
    SquareBatch2B.proj X (centerCube Y) w x =
      SquareBatch2B.proj X (centerCube Y) w x' :=
  SquareBatch2B.proj_eq_of_char_eq (fun y hy =>
    SquareBatch2B.productChar_eq_of_center
      (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2.1
      (mem_filter.mp hy).2.2.2 h1 h2 h3)

/-- offblock 入口消失的通用形：核和为零 ⇒ 单点指示的
臂投影为零。 -/
theorem proj_ind_singleton_eq_zero_of_kernel_zero
    {X A : Finset (Sq p q r)} {x x' : Sq p q r} (hx' : x' ∈ X)
    (hkernel : ∑ y ∈ A, productChar x y *
      star (productChar x' y) = 0) :
    SquareBatch2B.proj X A (SquareBatch2B.ind {x'}) x = 0 := by
  classical
  unfold SquareBatch2B.proj
  have hinner : ∀ y ∈ A,
      (∑ z ∈ X, star (productChar z y) *
        SquareBatch2B.ind {x'} z) = star (productChar x' y) := by
    intro y _
    rw [Finset.sum_eq_single x']
    · simp [SquareBatch2B.ind]
    · intro z _ hz
      simp [SquareBatch2B.ind, hz]
    · intro h
      exact absurd hx' h
  rw [sum_congr rfl (fun y hy => by rw [hinner y hy]), hkernel,
    mul_zero]

/-- **offblock 消失（p 臂）**：低位 p 不同 ⇒ p 臂投影的
`(x, x')` 入口为零（219 §2 offblock 消失入口形）。 -/
theorem proj_armP_ind_eq_zero (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : LowStar Y) {x x' : Sq p q r} (hx : x ∈ X)
    (hx' : x' ∈ X) (hlow : lowP x ≠ lowP x') :
    SquareBatch2B.proj X (armP Y) (SquareBatch2B.ind {x'}) x = 0 :=
  proj_ind_singleton_eq_zero_of_kernel_zero hx'
    (SquareBatch2B.kernel_armP_zero hp hq hr hpq hpr hs hY hx hx'
      hlow)

theorem proj_armQ_ind_eq_zero (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : LowStar Y) {x x' : Sq p q r} (hx : x ∈ X)
    (hx' : x' ∈ X) (hlow : lowQ x ≠ lowQ x') :
    SquareBatch2B.proj X (armQ Y) (SquareBatch2B.ind {x'}) x = 0 :=
  proj_ind_singleton_eq_zero_of_kernel_zero hx'
    (SquareBatch2B.kernel_armQ_zero hp hq hr hpq hqr hs hY hx hx'
      hlow)

theorem proj_armR_ind_eq_zero (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : LowStar Y) {x x' : Sq p q r} (hx : x ∈ X)
    (hx' : x' ∈ X) (hlow : lowR x ≠ lowR x') :
    SquareBatch2B.proj X (armR Y) (SquareBatch2B.ind {x'}) x = 0 :=
  proj_ind_singleton_eq_zero_of_kernel_zero hx'
    (SquareBatch2B.kernel_armR_zero hp hq hr hpr hqr hs hY hx hx'
      hlow)

/-- 立方基数三重求和 `= N`。 -/
theorem sum_cube_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X : Finset (Sq p q r)} :
    ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
      (cube X a b c).card = X.card := by
  classical
  have h := card_eq_sum_card_fiberwise (s := X)
    (t := range p ×ˢ range q ×ˢ range r)
    (f := fun x => (lowP x, lowQ x, lowR x))
    (fun x _ => mem_product.mpr
      ⟨mem_range.mpr (lowP_lt hp.pos x),
        mem_product.mpr ⟨mem_range.mpr (lowQ_lt hq.pos x),
          mem_range.mpr (lowR_lt hr.pos x)⟩⟩)
  rw [h, sum_product]
  apply sum_congr rfl
  intro a _
  rw [sum_product]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  congr 1

/-- 平均立方（大）：存在立方 `N ≤ pqr·|cube|`。 -/
theorem exists_cube_card_ge_average (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} :
    ∃ a < p, ∃ b < q, ∃ c < r,
      X.card ≤ p * q * r * (cube X a b c).card := by
  by_contra hcon
  push Not at hcon
  have hsum := sum_cube_card hp hq hr (X := X)
  have hlt : ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
        p * q * r * (cube X a b c).card <
      ∑ _a ∈ range p, ∑ _b ∈ range q, ∑ _c ∈ range r, X.card := by
    apply sum_lt_sum_of_nonempty
    · exact ⟨0, mem_range.mpr hp.pos⟩
    · intro a ha
      apply sum_lt_sum_of_nonempty
      · exact ⟨0, mem_range.mpr hq.pos⟩
      · intro b hb
        apply sum_lt_sum_of_nonempty
        · exact ⟨0, mem_range.mpr hr.pos⟩
        · intro c hc
          exact hcon a (mem_range.mp ha) b (mem_range.mp hb) c
            (mem_range.mp hc)
  simp only [sum_const, card_range, smul_eq_mul] at hlt
  have hmul : p * q * r * X.card =
      p * (q * (r * X.card)) := by ring
  have hleft : ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
        p * q * r * (cube X a b c).card =
      p * q * r * X.card := by
    rw [← hsum, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
  rw [hleft, hmul] at hlt
  exact lt_irrefl _ hlt

/-- 平均立方（小）：存在立方 `pqr·|cube| ≤ N`。 -/
theorem exists_cube_card_le_average (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} :
    ∃ a < p, ∃ b < q, ∃ c < r,
      p * q * r * (cube X a b c).card ≤ X.card := by
  by_contra hcon
  push Not at hcon
  have hsum := sum_cube_card hp hq hr (X := X)
  have hlt : ∑ _a ∈ range p, ∑ _b ∈ range q, ∑ _c ∈ range r,
        X.card <
      ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
        p * q * r * (cube X a b c).card := by
    apply sum_lt_sum_of_nonempty
    · exact ⟨0, mem_range.mpr hp.pos⟩
    · intro a ha
      apply sum_lt_sum_of_nonempty
      · exact ⟨0, mem_range.mpr hq.pos⟩
      · intro b hb
        apply sum_lt_sum_of_nonempty
        · exact ⟨0, mem_range.mpr hr.pos⟩
        · intro c hc
          exact hcon a (mem_range.mp ha) b (mem_range.mp hb) c
            (mem_range.mp hc)
  simp only [sum_const, card_range, smul_eq_mul] at hlt
  have hmul : p * q * r * X.card =
      p * (q * (r * X.card)) := by ring
  have hright : ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
        p * q * r * (cube X a b c).card =
      p * q * r * X.card := by
    rw [← hsum, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
  rw [hright, hmul] at hlt
  exact lt_irrefl _ hlt

/-- `N < pqr` ⇒ 空立方存在。 -/
theorem exists_empty_cube_of_card_lt (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)}
    (hN : X.card < p * q * r) :
    ∃ a < p, ∃ b < q, ∃ c < r, cube X a b c = ∅ := by
  obtain ⟨a, ha, b, hb, c, hc, hle⟩ :=
    exists_cube_card_le_average hp hq hr (X := X)
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  have hpos : 0 < p * q * r :=
    Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hcard : (cube X a b c).card = 0 := by
    by_contra hne
    have hge : p * q * r * 1 ≤
        p * q * r * (cube X a b c).card :=
      Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hne)
    omega
  exact card_eq_zero.mp hcard

/-- 低位 q 切片基数 = 立方行和。 -/
theorem sliceQ_card_eq_sum_cube (hp : p.Prime) (hr : r.Prime)
    {X : Finset (Sq p q r)} (b : ℕ) :
    (X.filter fun x => lowQ x = b).card =
      ∑ a ∈ range p, ∑ c ∈ range r, (cube X a b c).card := by
  classical
  have h := card_eq_sum_card_fiberwise
    (s := X.filter fun x => lowQ x = b)
    (t := range p ×ˢ range r)
    (f := fun x => (lowP x, lowR x))
    (fun x _ => mem_product.mpr
      ⟨mem_range.mpr (lowP_lt hp.pos x),
        mem_range.mpr (lowR_lt hr.pos x)⟩)
  rw [h, sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  congr 1
  ext x
  simp only [mem_filter, cube, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hQ⟩, hP, hR⟩
    exact ⟨hx, hP, hQ, hR⟩
  · rintro ⟨hx, hP, hQ, hR⟩
    exact ⟨⟨hx, hQ⟩, hP, hR⟩

theorem sliceP_card_eq_sum_cube (hq : q.Prime) (hr : r.Prime)
    {X : Finset (Sq p q r)} (a : ℕ) :
    (X.filter fun x => lowP x = a).card =
      ∑ b ∈ range q, ∑ c ∈ range r, (cube X a b c).card := by
  classical
  have h := card_eq_sum_card_fiberwise
    (s := X.filter fun x => lowP x = a)
    (t := range q ×ˢ range r)
    (f := fun x => (lowQ x, lowR x))
    (fun x _ => mem_product.mpr
      ⟨mem_range.mpr (lowQ_lt hq.pos x),
        mem_range.mpr (lowR_lt hr.pos x)⟩)
  rw [h, sum_product]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  congr 1
  ext x
  simp only [mem_filter, cube, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hP⟩, hQ, hR⟩
    exact ⟨hx, hP, hQ, hR⟩
  · rintro ⟨hx, hP, hQ, hR⟩
    exact ⟨⟨hx, hP⟩, hQ, hR⟩

theorem sliceR_card_eq_sum_cube (hp : p.Prime) (hq : q.Prime)
    {X : Finset (Sq p q r)} (c : ℕ) :
    (X.filter fun x => lowR x = c).card =
      ∑ a ∈ range p, ∑ b ∈ range q, (cube X a b c).card := by
  classical
  have h := card_eq_sum_card_fiberwise
    (s := X.filter fun x => lowR x = c)
    (t := range p ×ˢ range q)
    (f := fun x => (lowP x, lowQ x))
    (fun x _ => mem_product.mpr
      ⟨mem_range.mpr (lowP_lt hp.pos x),
        mem_range.mpr (lowQ_lt hq.pos x)⟩)
  rw [h, sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  congr 1
  ext x
  simp only [mem_filter, cube, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hR⟩, hP, hQ⟩
    exact ⟨hx, hP, hQ, hR⟩
  · rintro ⟨hx, hP, hQ, hR⟩
    exact ⟨⟨hx, hR⟩, hP, hQ⟩

/-- `tableW` 全表和 `= N`。 -/
theorem sum_tableW_total (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} :
    ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
      ∑ j ∈ range q, SquareBatch5C.tableW X b j a c =
      (X.card : ℤ) := by
  have h : ∀ a ∈ range p, ∀ b ∈ range q, ∀ c ∈ range r,
      (∑ j ∈ range q, SquareBatch5C.tableW X b j a c) =
        ((cube X a b c).card : ℤ) :=
    fun a _ b _ c _ => SquareBatch10C.sum_tableW_eq_cube_card hq a b c
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb =>
    sum_congr rfl (fun c hc => h a ha b hb c hc)))]
  have hcast := congrArg (fun n : ℕ => (n : ℤ))
    (sum_cube_card hp hq hr (X := X))
  simpa only [Nat.cast_sum] using hcast

/-- 中间素数（`q ≥ 5`）时 `cubeBound = q`。 -/
theorem cubeBound_eq_of_middle {p q r : ℕ} (hq5 : 5 ≤ q)
    (hmid : (p < q ∧ q < r) ∨ (r < q ∧ q < p)) :
    SquareBatch7C.cubeBound p q r = q := by
  unfold SquareBatch7C.cubeBound
  rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [min_eq_left h1.le, min_eq_left (h1.trans h2).le,
      min_eq_left h2.le, max_eq_right h1.le, max_eq_right h1.le,
      max_eq_right (by omega)]
  · rw [min_eq_right h2.le, min_eq_right (h1.trans h2).le,
      min_eq_right h1.le, max_eq_left le_rfl, max_eq_left h1.le,
      max_eq_right (by omega)]

/-- 二元孔洞界：`q = 2` 且 q 臂点顶 p/r 坐标恒为
`(u, v)` 时 `armQ` 至多 2 点（220 §1 孔洞形）。 -/
theorem armQ_card_le_two_of_hole (hq2 : q = 2)
    {Y : Finset (Sq p q r)} {u v : ℕ}
    (hhole : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
      topP y = u ∧ topR y = v) :
    (armQ Y).card ≤ 2 := by
  classical
  have hle := card_le_card_of_injOn (s := armQ Y) (t := range 2)
    (f := topQ)
    (fun y _ => mem_range.mpr (by
      have := topQ_lt (by omega : 0 < q) y
      omega))
    (fun y hy y' hy' htop => by
      obtain ⟨hyY, hP, hR, hQ⟩ := mem_filter.mp hy
      obtain ⟨hy'Y, hP', hR', hQ'⟩ := mem_filter.mp hy'
      obtain ⟨hu, hv⟩ := hhole y hyY hP hQ hR
      obtain ⟨hu', hv'⟩ := hhole y' hy'Y hP' hQ' hR'
      have hlowQ : lowQ y = lowQ y' := by
        have h1 : lowQ y < 2 := by
          have := lowQ_lt (by omega : 0 < q) y
          omega
        have h2 : lowQ y' < 2 := by
          have := lowQ_lt (by omega : 0 < q) y'
          omega
        omega
      exact eq_of_low_top (by rw [hP, hP']) hlowQ (by rw [hR, hR'])
        (by rw [hu, hu']) htop (by rw [hv, hv']))
  simpa using hle

/-- 中心十字界：低位全零且顶 p/r 坐标落在十字
`topP = u ∨ topR = v` 的点集基数 `≤ q(p+r)`
（220 §1 孔洞残余形）。 -/
theorem card_le_of_cross (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {S : Finset (Sq p q r)} {u v : ℕ}
    (hlow : ∀ y ∈ S, lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = 0)
    (hcross : ∀ y ∈ S, topP y = u ∨ topR y = v) :
    S.card ≤ q * (p + r) := by
  classical
  have hle := card_le_card_of_injOn (s := S)
    (t := (range p ×ˢ range q ×ˢ {v}) ∪
      ({u} ×ˢ range q ×ˢ range r))
    (f := fun y => (topP y, topQ y, topR y))
    (fun y hy => by
      rcases hcross y hy with h | h
      · exact mem_union_right _ (mem_product.mpr
          ⟨mem_singleton.mpr h, mem_product.mpr
            ⟨mem_range.mpr (topQ_lt hq.pos y),
              mem_range.mpr (topR_lt hr.pos y)⟩⟩)
      · exact mem_union_left _ (mem_product.mpr
          ⟨mem_range.mpr (topP_lt hp.pos y), mem_product.mpr
            ⟨mem_range.mpr (topQ_lt hq.pos y),
              mem_singleton.mpr h⟩⟩))
    (fun y hy y' hy' htop => by
      obtain ⟨hP, hQ, hR⟩ := hlow y hy
      obtain ⟨hP', hQ', hR'⟩ := hlow y' hy'
      simp only [Prod.mk.injEq] at htop
      exact eq_of_low_top (by rw [hP, hP']) (by rw [hQ, hQ'])
        (by rw [hR, hR']) htop.1 htop.2.1 htop.2.2)
  refine le_trans hle ?_
  refine le_trans (card_union_le _ _) ?_
  simp only [card_product, card_range, card_singleton]
  have : p * (q * 1) + 1 * (q * r) = q * (p + r) := by ring
  omega

/-- 四面体立方顶纤维恰 2 点：4 点两两恰差两顶坐标、
三轴顶像各恰 2 值（10C `ThreeType221Extra10` 数据）时，
每轴每纤维恰 2 点（221 §1 三对型立方结构）。 -/
theorem fiber_card_eq_two_of_tetra {C : Finset (Sq p q r)}
    (hcard : C.card = 4)
    (hdiff : ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' →
      (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
      (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
      (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x'))
    (himageP : (C.image topP).card = 2)
    (himageQ : (C.image topQ).card = 2)
    (himageR : (C.image topR).card = 2) :
    (∀ t ∈ C.image topP, (C.filter fun x => topP x = t).card = 2) ∧
    (∀ t ∈ C.image topQ, (C.filter fun x => topQ x = t).card = 2) ∧
    (∀ t ∈ C.image topR, (C.filter fun x => topR x = t).card = 2) := by
  classical
  -- 通用：像恰 2 值、纤维内另轴单射 ⇒ 每纤维恰 2 点
  have hgen : ∀ (f g : Sq p q r → ℕ), (C.image f).card = 2 →
      (C.image g).card = 2 →
      (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → f x = f x' → g x ≠ g x') →
      ∀ t ∈ C.image f, (C.filter fun x => f x = t).card = 2 := by
    intro f g hf hg hinj t ht
    -- 纤维界 ≤ 2：g 在纤维上单射，像含于 g 像
    have hfiber_le : ∀ s : ℕ,
        (C.filter fun x => f x = s).card ≤ 2 := by
      intro s
      have hle := card_le_card_of_injOn
        (s := C.filter fun x => f x = s) (t := C.image g) (f := g)
        (fun x hx => mem_image.mpr ⟨x, (mem_filter.mp hx).1, rfl⟩)
        (fun x hx x' hx' hg' => by
          by_contra hne
          exact hinj x (mem_filter.mp hx).1 x'
            (mem_filter.mp hx').1 hne
            ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
            hg')
      omega
    -- 像 = {t, t'}，C 分拆为两纤维
    obtain ⟨t', ht'⟩ : ∃ t' ∈ C.image f, t' ≠ t := by
      by_contra hcon
      push Not at hcon
      have hsub : C.image f ⊆ {t} :=
        fun s hs => mem_singleton.mpr (hcon s hs)
      have := card_le_card hsub
      simp at this
      omega
    have himage : C.image f = {t, t'} := by
      apply eq_of_subset_of_card_le
      · intro s hs
        by_cases hst : s = t
        · rw [hst]; exact mem_insert_self _ _
        · have : s = t' := by
            by_contra hne
            have hsub : ({t, t', s} : Finset ℕ) ⊆ C.image f := by
              intro u hu
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact ht
              · exact ht'.1
              · exact hs
            have hcard3 := card_le_card hsub
            rw [hf] at hcard3
            have h3 : ({t, t', s} : Finset ℕ).card = 3 := by
              rw [card_insert_of_notMem (by
                simp only [mem_insert, mem_singleton]
                push Not
                exact ⟨fun e => ht'.2 e.symm, fun e => hst e.symm⟩),
                card_insert_of_notMem (by
                  simp only [mem_singleton]
                  exact fun e => hne e.symm),
                card_singleton]
            omega
          rw [this]
          exact mem_insert_of_mem (mem_singleton_self _)
      · rw [hf, card_insert_of_notMem (by
          simp only [mem_singleton]
          exact fun e => ht'.2 e.symm), card_singleton]
    have hpart : (C.filter fun x => f x = t).card +
        (C.filter fun x => f x = t').card = 4 := by
      have hunion : (C.filter fun x => f x = t) ∪
          (C.filter fun x => f x = t') = C := by
        ext x
        simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
        · intro hx
          have hfx : f x ∈ C.image f := mem_image.mpr ⟨x, hx, rfl⟩
          rw [himage] at hfx
          simp only [mem_insert, mem_singleton] at hfx
          rcases hfx with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
      have hdisj : Disjoint (C.filter fun x => f x = t)
          (C.filter fun x => f x = t') := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact ht'.2 ((mem_filter.mp hx').2.symm.trans
          (mem_filter.mp hx).2)
      have h := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, hcard] at h
      exact h
    have h1 := hfiber_le t
    have h2 := hfiber_le t'
    omega
  refine ⟨hgen topP topQ himageP himageQ ?_,
    hgen topQ topR himageQ himageR ?_,
    hgen topR topP himageR himageP ?_⟩
  · intro x hx x' hx' hne hf
    rcases hdiff x hx x' hx' hne with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ |
      ⟨h1, -, -⟩
    · exact absurd hf h1
    · exact absurd hf h1
    · exact h1
  · intro x hx x' hx' hne hf
    rcases hdiff x hx x' hx' hne with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ |
      ⟨h2, -, -⟩
    · exact absurd hf h2
    · exact h2
    · exact absurd hf h2
  · intro x hx x' hx' hne hf
    rcases hdiff x hx x' hx' hne with ⟨h3, -, -⟩ | ⟨-, h3, -⟩ |
      ⟨-, h3, -⟩
    · exact h3
    · exact absurd hf h3
    · exact absurd hf h3


/-! ## 2. 第十一批数据包（`Extra11`） -/

/-- 投影数据包：分拆恒等式 + offblock 消失 + 臂/中心常数性
（219 §2 / 221 模态路由基础设施）。 -/
def ProjData11 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  (∀ w : Sq p q r → ℂ, ∀ x ∈ X,
    SquareBatch2B.proj X (centerCube Y) w x +
      SquareBatch2B.proj X (armP Y) w x +
      SquareBatch2B.proj X (armQ Y) w x +
      SquareBatch2B.proj X (armR Y) w x = w x) ∧
  (∀ x ∈ X, ∀ x' ∈ X, lowP x ≠ lowP x' →
    SquareBatch2B.proj X (armP Y) (SquareBatch2B.ind {x'}) x = 0) ∧
  (∀ x ∈ X, ∀ x' ∈ X, lowQ x ≠ lowQ x' →
    SquareBatch2B.proj X (armQ Y) (SquareBatch2B.ind {x'}) x = 0) ∧
  (∀ x ∈ X, ∀ x' ∈ X, lowR x ≠ lowR x' →
    SquareBatch2B.proj X (armR Y) (SquareBatch2B.ind {x'}) x = 0) ∧
  (∀ w : Sq p q r → ℂ, ∀ x x' : Sq p q r,
    lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
    topP x = topP x' →
    SquareBatch2B.proj X (armP Y) w x =
      SquareBatch2B.proj X (armP Y) w x') ∧
  (∀ w : Sq p q r → ℂ, ∀ x x' : Sq p q r,
    lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
    topQ x = topQ x' →
    SquareBatch2B.proj X (armQ Y) w x =
      SquareBatch2B.proj X (armQ Y) w x') ∧
  (∀ w : Sq p q r → ℂ, ∀ x x' : Sq p q r,
    lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
    topR x = topR x' →
    SquareBatch2B.proj X (armR Y) w x =
      SquareBatch2B.proj X (armR Y) w x') ∧
  (∀ w : Sq p q r → ℂ, ∀ x x' : Sq p q r,
    lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
    SquareBatch2B.proj X (centerCube Y) w x =
      SquareBatch2B.proj X (centerCube Y) w x')

/-- 星形谱对 ⇒ 投影数据包。 -/
theorem projData11_of_hyps (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : LowStar Y) : ProjData11 p q r X Y :=
  ⟨fun w x hx => proj_partition_of_lowStar hs hY w hx,
   fun x hx x' hx' hlow =>
     proj_armP_ind_eq_zero hp hq hr hpq hpr hs hY hx hx' hlow,
   fun x hx x' hx' hlow =>
     proj_armQ_ind_eq_zero hp hq hr hpq hqr hs hY hx hx' hlow,
   fun x hx x' hx' hlow =>
     proj_armR_ind_eq_zero hp hq hr hpr hqr hs hY hx hx' hlow,
   fun w x x' h1 h2 h3 t1 => proj_armP_eq_of_topP_eq w h1 h2 h3 t1,
   fun w x x' h1 h2 h3 t2 => proj_armQ_eq_of_topQ_eq w h1 h2 h3 t2,
   fun w x x' h1 h2 h3 t3 => proj_armR_eq_of_topR_eq w h1 h2 h3 t3,
   fun w x x' h1 h2 h3 => proj_center_eq_of_low_eq w h1 h2 h3⟩

/-- 平均立方数据包（大/小立方双向存在）。 -/
def AverageData11 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X : Finset (Sq p q r)) : Prop :=
  (∃ a < p, ∃ b < q, ∃ c < r,
    X.card ≤ p * q * r * (cube X a b c).card) ∧
  (∃ a < p, ∃ b < q, ∃ c < r,
    p * q * r * (cube X a b c).card ≤ X.card)

theorem averageData11_of_primes (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} :
    AverageData11 p q r X :=
  ⟨exists_cube_card_ge_average hp hq hr,
   exists_cube_card_le_average hp hq hr⟩

/-- 统一立方界数据包（220 纯顶-free）。 -/
def CubeBoundData11 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X : Finset (Sq p q r)) : Prop :=
  ∀ a b c : ℕ, (cube X a b c).card ≤
    SquareBatch7C.cubeBound p q r

theorem cubeBoundData11_of_hyps (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hnoP : ¬ PureTopP X)
    (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X) :
    CubeBoundData11 p q r X :=
  fun a b c => SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq
    hpr hqr hs hY hnoP hnoQ hnoR a b c

/-- 两两顶位不同 ⇒ 顶位单射（像基数 = 立方基数用）。 -/
theorem injOn_of_pairwise_ne {s : Finset (Sq p q r)}
    {f : Sq p q r → ℕ}
    (h : ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' → f x ≠ f x') :
    Set.InjOn f s :=
  fun x hx x' hx' hfx => by
    by_contra hne
    exact h x hx x' hx' hne hfx

/-- 网格三轴切片基数（每立方恰 `k` 点时）。 -/
theorem slice_cards_of_grid (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) :
    (∀ b < q, (X.filter fun x => lowQ x = b).card = p * r * k) ∧
    (∀ a < p, (X.filter fun x => lowP x = a).card = q * r * k) ∧
    (∀ c < r, (X.filter fun x => lowR x = c).card = p * q * k) := by
  refine ⟨fun b hb => ?_, fun a ha => ?_, fun c hc => ?_⟩
  · rw [sliceQ_card_eq_sum_cube hp hr b,
      sum_congr rfl (fun a ha => sum_congr rfl (fun c hc =>
        hgrid a (mem_range.mp ha) b hb c (mem_range.mp hc)))]
    simp [sum_const, card_range, smul_eq_mul, mul_assoc]
  · rw [sliceP_card_eq_sum_cube hq hr a,
      sum_congr rfl (fun b hb => sum_congr rfl (fun c hc =>
        hgrid a ha b (mem_range.mp hb) c (mem_range.mp hc)))]
    simp [sum_const, card_range, smul_eq_mul, mul_assoc]
  · rw [sliceR_card_eq_sum_cube hp hq c,
      sum_congr rfl (fun a ha => sum_congr rfl (fun b hb =>
        hgrid a (mem_range.mp ha) b (mem_range.mp hb) c hc))]
    simp [sum_const, card_range, smul_eq_mul, mul_assoc]

/-- 219 立方核心第十一批数据。 -/
def Modal219CubeExtra11 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.Modal219CubeExtra10 p q r X Y ∧
  ProjData11 p q r X Y ∧ AverageData11 p q r X ∧
  ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
    (((cube X a b c).image topP).card = (cube X a b c).card ∨
     ((cube X a b c).image topQ).card = (cube X a b c).card ∨
     ((cube X a b c).image topR).card = (cube X a b c).card)

/-- 219 单点核心第十一批数据。 -/
def Modal219SingletonExtra11 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.Modal219SingletonExtra10 p q r X Y ∧
  ProjData11 p q r X Y ∧ AverageData11 p q r X ∧
  (X.card < p * q * r →
    ∃ a < p, ∃ b < q, ∃ c < r, cube X a b c = ∅)

/-- 220 大立方核心第十一批数据。 -/
def TilesOfBigCube220Extra11 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.TilesOfBigCube220Extra10 p q r X Y ∧
  CubeBoundData11 p q r X ∧ AverageData11 p q r X ∧
  (5 ≤ q → (p < q ∧ q < r) ∨ (r < q ∧ q < p) →
    ∃ a b c : ℕ, (cube X a b c).card = q ∧
      (SquareBatch4C.PlanarCube (cube X a b c) ∨
       SquareBatch4C.TripleType X))

/-- 220 `q² ∣ N` 核心第十一批数据。 -/
def TilesOfSqDvd220Extra11 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.TilesOfSqDvd220Extra10 p q r X Y ∧
  CubeBoundData11 p q r X ∧ AverageData11 p q r X ∧
  (q = 2 → 4 ∣ X.card) ∧
  ((5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧
      ((p < q ∧ q < r) ∨ (r < q ∧ q < p))) →
    X.card = p * r * q ^ 2 ∧
    ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = q)

/-- 220 二元比较核心第十一批数据（带残余 `R`）。 -/
def BinaryComparator220Extra11 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y R : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.BinaryComparator220Extra10 p q r X Y ∧
  CubeBoundData11 p q r X ∧ AverageData11 p q r X ∧
  (∀ u v : ℕ,
    (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
      topP y = u ∧ topR y = v) →
    SquareStar.armTot (Y.image SquareStar.ePt) 1 ≤ 2) ∧
  (∀ u v : ℕ, (∀ z ∈ R, topP z = u ∨ topR z = v) →
    R.card ≤ 2 * (p + r))

/-- 220 单射层小 k 核心第十一批数据。 -/
def GridTiles220InjectiveSmallExtra11 (p q r : ℕ) [NeZero p]
    [NeZero q] [NeZero r] (X Y : Finset (Sq p q r)) (k : ℕ) :
    Prop :=
  SquareBatch10C.GridTiles220InjectiveSmallExtra10 p q r X Y k ∧
  CubeBoundData11 p q r X ∧
  ((∀ b < q, (X.filter fun x => lowQ x = b).card = p * r * k) ∧
   (∀ a < p, (X.filter fun x => lowP x = a).card = q * r * k) ∧
   (∀ c < r, (X.filter fun x => lowR x = c).card = p * q * k)) ∧
  (∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
    ∑ j ∈ range q, SquareBatch5C.tableW X b j a c =
    (X.card : ℤ)) ∧
  (∃ j : ℕ → ℕ, ∀ b < q, j b < q ∧
    ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j b) ∧
  (p ∣ k → k = p) ∧ (r ∣ k → k = r)

/-- 220 非单射层小 k 核心第十一批数据。 -/
def GridTiles220NonInjectiveSmallExtra11 (p q r : ℕ) [NeZero p]
    [NeZero q] [NeZero r] (X Y : Finset (Sq p q r)) (k : ℕ) :
    Prop :=
  SquareBatch10C.GridTiles220NonInjectiveSmallExtra10 p q r X Y k ∧
  CubeBoundData11 p q r X ∧
  ((∀ b < q, (X.filter fun x => lowQ x = b).card = p * r * k) ∧
   (∀ a < p, (X.filter fun x => lowP x = a).card = q * r * k) ∧
   (∀ c < r, (X.filter fun x => lowR x = c).card = p * q * k)) ∧
  (∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
    ∑ j ∈ range q, SquareBatch5C.tableW X b j a c =
    (X.card : ℤ)) ∧
  (∀ a < p, ∀ b < q, ∀ c < r, ∃ j < q,
    0 < SquareBatch5C.tableW X b j a c)

/-- 221 三重型核心第十一批数据。 -/
def Triple221Extra11 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.Triple221Extra10 p q r X Y ∧
  ProjData11 p q r X Y ∧ AverageData11 p q r X ∧
  X.card < (p + q + r) * (centerCube Y).card

/-- 221 恰一对型核心第十一批数据。 -/
def OneType221Extra11 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.OneType221Extra10 p q r X Y ∧
  ProjData11 p q r X Y ∧ AverageData11 p q r X ∧
  ((∀ a b c : ℕ,
      ((cube X a b c).image topP).card = (cube X a b c).card ∧
      ((cube X a b c).image topQ).card = (cube X a b c).card) ∨
   (∀ a b c : ℕ,
      ((cube X a b c).image topP).card = (cube X a b c).card ∧
      ((cube X a b c).image topR).card = (cube X a b c).card) ∨
   (∀ a b c : ℕ,
      ((cube X a b c).image topQ).card = (cube X a b c).card ∧
      ((cube X a b c).image topR).card = (cube X a b c).card))

/-- 221 恰二对型核心第十一批数据（与公共轴对齐的中心界）。 -/
def TwoType221Extra11 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.TwoType221Extra10 p q r X Y ∧
  ProjData11 p q r X Y ∧ AverageData11 p q r X ∧
  ((∃ t : ℕ, 0 < t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 = r * t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 2 = q * t ∧
      (centerCube Y).card <
        SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      t < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      p * (centerCube Y).card < X.card) ∨
   (∃ t : ℕ, 0 < t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = r * t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 2 = p * t ∧
      (centerCube Y).card <
        SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      t < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      q * (centerCube Y).card < X.card) ∨
   (∃ t : ℕ, 0 < t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = q * t ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 = p * t ∧
      (centerCube Y).card <
        SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      t < SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      r * (centerCube Y).card < X.card))

/-- 221 三对型核心第十一批数据（每立方顶纤维恰 2 点）。 -/
def ThreeType221Extra11 (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.ThreeType221Extra10 p q r X Y ∧
  ProjData11 p q r X Y ∧ AverageData11 p q r X ∧
  ∀ a < p, ∀ b < q, ∀ c < r,
    (∀ t ∈ (cube X a b c).image topP,
      ((cube X a b c).filter fun x => topP x = t).card = 2) ∧
    (∀ t ∈ (cube X a b c).image topQ,
      ((cube X a b c).filter fun x => topQ x = t).card = 2) ∧
    (∀ t ∈ (cube X a b c).image topR,
      ((cube X a b c).filter fun x => topR x = t).card = 2)

/-- 221 无对型核心第十一批数据。 -/
def NoneType221Extra11 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  SquareBatch10C.NoneType221Extra10 p q r X Y ∧
  ProjData11 p q r X Y ∧ AverageData11 p q r X ∧
  (X.card < p * q * r →
    ∃ a < p, ∃ b < q, ∃ c < r, cube X a b c = ∅)


/-! ## 3. 219 模态核心带数据缩减 -/

/-- **219 立方模态核心（第十一批带数据版，未证）**：带投影数据包与见证立方顶像基数；剩余本体 = 219 §2 offblock 消失 + 局部压缩特征向量。 -/
def Modal219CubeCore11 : Prop :=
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
    Modal219CubeExtra11 p q r X Y →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x


/-- 带数据核心11 ⇒ 10C 立方模态核心。 -/
theorem modal219CubeCore10_of_core11 (hcore : Modal219CubeCore11) :
    SquareBatch10C.Modal219CubeCore10 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hcube hpair hdata hcommon hdata9 hextra
  have hwit : ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
      (((cube X a b c).image topP).card = (cube X a b c).card ∨
       ((cube X a b c).image topQ).card = (cube X a b c).card ∨
       ((cube X a b c).image topR).card = (cube X a b c).card) := by
    obtain ⟨a, b, c, hge, -⟩ := hextra.2.2
    refine ⟨a, b, c, hge, ?_⟩
    rcases hcommon with ⟨-, hcom⟩ | ⟨-, hcom⟩ | ⟨-, hcom⟩
    · exact Or.inl (card_image_of_injOn
        (injOn_of_pairwise_ne (hcom a b c).1))
    · exact Or.inr (Or.inl (card_image_of_injOn
        (injOn_of_pairwise_ne (hcom a b c).1)))
    · exact Or.inr (Or.inr (card_image_of_injOn
        (injOn_of_pairwise_ne (hcom a b c).1)))
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hcube hpair hdata hcommon hdata9
    ⟨hextra, projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1,
     averageData11_of_primes hp hq hr, hwit⟩

/-- **219 单点模态核心（第十一批带数据版，未证）**：带投影数据包与空立方条件形；剩余本体 = 219 §3 直线分量对角标量特征向量。 -/
def Modal219SingletonCore11 : Prop :=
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
    Modal219SingletonExtra11 p q r X Y →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x


/-- 带数据核心11 ⇒ 10C 单点模态核心。 -/
theorem modal219SingletonCore10_of_core11
    (hcore : Modal219SingletonCore11) :
    SquareBatch10C.Modal219SingletonCore10 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hle h01 h02 h12 hNle hpart harmlo0
    harmlo1 harmlo2 hNlower htiles hdata9 hextra
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hle h01 h02 h12 hNle hpart harmlo0 harmlo1 harmlo2
    hNlower htiles hdata9
    ⟨hextra, projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1,
     averageData11_of_primes hp hq hr,
     fun hNlt => exists_empty_cube_of_card_lt hp hq hr hNlt⟩


/-! ## 4. 220 比较与小 k 网格核心带数据缩减 -/

/-- **220 大立方核心（第十一批带数据版，未证）**：带统一立方界与中间素数见证立方恰 `q` 点；剩余本体 = 220 §§2–4 product 图/shear。 -/
def TilesOfBigCube22011 : Prop :=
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
    (SquareBatch9C.ResidualData p q r X Y ∧
     ∀ a b c : ℕ, (cube X a b c).card ≤ p ∨ (cube X a b c).card ≤ q ∨
       (cube X a b c).card ≤ r ∨ (cube X a b c).card ≤ 4) →
    TilesOfBigCube220Extra11 p q r X Y →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y


/-- 带数据核心11 ⇒ 10C 大立方核心。 -/
theorem tilesOfBigCube22010_of_core11
    (hcore : TilesOfBigCube22011) :
    SquareBatch10C.TilesOfBigCube22010 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres hbig hnotlarge hbound hqcase hwit hdata9 hextra
  have hmid : 5 ≤ q → (p < q ∧ q < r) ∨ (r < q ∧ q < p) →
      ∃ a b c : ℕ, (cube X a b c).card = q ∧
        (SquareBatch4C.PlanarCube (cube X a b c) ∨
         SquareBatch4C.TripleType X) := by
    intro h5 horder
    obtain ⟨a, b, c, hqle, hboundle, hplanar'⟩ := hwit
    refine ⟨a, b, c, ?_, hplanar' h5⟩
    rw [cubeBound_eq_of_middle h5 horder] at hboundle
    omega
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres
    hbig hnotlarge hbound hqcase hwit hdata9
    ⟨hextra,
     cubeBoundData11_of_hyps hp hq hr hpq hpr hqr hs hY hnoP hnoQ
       hnoR,
     averageData11_of_primes hp hq hr, hmid⟩

/-- **220 `q² ∣ N` 核心（第十一批带数据版，未证）**：带统一立方界、`q=2 ⇒ 4∣N` 与中间奇型抽取形；剩余本体 = 220 §5 二元特征二入射 + shear 铺砌。 -/
def TilesOfSqDvd22011 : Prop :=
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
    (SquareBatch9C.ResidualData p q r X Y ∧
     (q = 2 → p * r * 4 ∣ X.card) ∧
     (∀ t : ℕ, X.card = r * q ^ 2 * t → 0 < t) ∧
     (∀ t : ℕ, X.card = p * q ^ 2 * t → 0 < t)) →
    TilesOfSqDvd220Extra11 p q r X Y →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y


/-- 带数据核心11 ⇒ 10C `q² ∣ N` 核心。 -/
theorem tilesOfSqDvd22010_of_core11 (hcore : TilesOfSqDvd22011) :
    SquareBatch10C.TilesOfSqDvd22010 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres hqdvd hnotlarge hpdvd hrdvd hbound hcase hdata9
    hextra
  have hq2four : q = 2 → 4 ∣ X.card := by
    intro h
    subst h
    simpa using hqdvd
  have hmiddle : (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧
        ((p < q ∧ q < r) ∨ (r < q ∧ q < p))) →
      X.card = p * r * q ^ 2 ∧
      ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = q := by
    rintro ⟨h5, hp2, hr2, horder⟩
    rcases hcase with h | h | ⟨-, -, -, h1, h2, -⟩ |
      ⟨-, -, -, -, hN, hcube⟩ | ⟨-, h2, -, -⟩ | ⟨-, h2, -, -⟩ |
      ⟨-, h2, -, -⟩ | ⟨-, h2, -, -⟩
    · omega
    · omega
    · rcases horder with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · exact ⟨hN, hcube⟩
    · exact absurd h2 hp2
    · exact absurd h2 hr2
    · exact absurd h2 hp2
    · exact absurd h2 hr2
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres
    hqdvd hnotlarge hpdvd hrdvd hbound hcase hdata9
    ⟨hextra,
     cubeBoundData11_of_hyps hp hq hr hpq hpr hqr hs hY hnoP hnoQ
       hnoR,
     averageData11_of_primes hp hq hr, hq2four, hmiddle⟩

/-- **220 二元比较核心（第十一批带数据版，未证）**：带孔洞界 `armTot₁ ≤ 2` 与残余十字界；剩余本体 = 220 §1 二元例外孔洞比较 + §5 shear。 -/
def BinaryComparator22011 : Prop :=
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
    BinaryComparator220Extra11 p q r X Y R →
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


/-- 带数据核心11 ⇒ 10C 二元比较核心。 -/
theorem binaryComparator22010_of_core11
    (hcore : BinaryComparator22011) :
    SquareBatch10C.BinaryComparator22010 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR L R hL hR hdisj hunion hline hfree htop hRne hq2 hdisj8
    hdata9 hextra
  have hholeArm : ∀ u v : ℕ,
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        topP y = u ∧ topR y = v) →
      SquareStar.armTot (Y.image SquareStar.ePt) 1 ≤ 2 := by
    intro u v hhole
    rw [SquareBatch2B.armTot_image_ePt_one]
    exact armQ_card_le_two_of_hole hq2 hhole
  have hcrossR : ∀ u v : ℕ,
      (∀ z ∈ R, topP z = u ∨ topR z = v) →
      R.card ≤ 2 * (p + r) := by
    intro u v hcross
    have hle := card_le_of_cross hp hq hr (S := R) (u := u)
      (v := v)
      (fun z hz => by
        have hzC := hR hz
        exact ⟨(mem_filter.mp hzC).2.1, (mem_filter.mp hzC).2.2.1,
          (mem_filter.mp hzC).2.2.2⟩) hcross
    exact le_trans hle (by rw [hq2])
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL
    hR hdisj hunion hline hfree htop hRne hq2 hdisj8 hdata9
    ⟨hextra,
     cubeBoundData11_of_hyps hp hq hr hpq hpr hqr hs hY hnoP hnoQ
       hnoR,
     averageData11_of_primes hp hq hr, hholeArm, hcrossR⟩

/-- **220 单射层小 k 核心（第十一批带数据版，未证）**：带三轴切片基数、`tableW` 全表和与顶 q 标签函数形；剩余本体 = 220 §§2–4 product 图/shear（`k ≥ 2`）。 -/
def GridTiles220InjectiveSmallCore11 : Prop :=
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
    (SquareBatch9C.ResidualData p q r X Y ∧
     (k = 1 ∨ k = p ∨ k = r ∨ (2 ≤ k ∧ k < min p r)) ∧
     ∀ a < p, ∀ b < q, ∀ c < r,
       ((cube X a b c).image topP).card = k ∧
       ((cube X a b c).image topR).card = k) →
    GridTiles220InjectiveSmallExtra11 p q r X Y k →
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)


/-- 带数据核心11 ⇒ 10C 单射层小 k 核心。 -/
theorem gridTiles220InjectiveSmallCore10_of_core11
    (hcore : GridTiles220InjectiveSmallCore11) :
    SquareBatch10C.GridTiles220InjectiveSmallCore10 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres k hk hgrid hd1 hd2 hd3 hinj hkmin hN hstruct
    hsurjP hsurjR hdata9 hextra
  have hextra' := hextra
  obtain ⟨-, -, -, hjexists, -⟩ := hextra'
  choose j hj using hjexists
  have hdvdP : p ∣ k → k = p := by
    rintro ⟨t, rfl⟩
    have hkmin' : p * t ≤ p := le_trans hkmin (min_le_left p r)
    rcases t with _ | _ | t
    · simp at hk
    · simp
    · have hge : p * 2 ≤ p * (t + 2) :=
        Nat.mul_le_mul_left p (by omega)
      have hkmin'' : p * (t + 2) ≤ p := hkmin'
      have hp2 := hp.two_le
      omega
  have hdvdR : r ∣ k → k = r := by
    rintro ⟨t, rfl⟩
    have hkmin' : r * t ≤ r := le_trans hkmin (min_le_right p r)
    rcases t with _ | _ | t
    · simp at hk
    · simp
    · have hge : r * 2 ≤ r * (t + 2) :=
        Nat.mul_le_mul_left r (by omega)
      have hkmin'' : r * (t + 2) ≤ r := hkmin'
      have hr2 := hr.two_le
      omega
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k
    hk hgrid hd1 hd2 hd3 hinj hkmin hN hstruct hsurjP hsurjR
    hdata9
    ⟨hextra,
     cubeBoundData11_of_hyps hp hq hr hpq hpr hqr hs hY hnoP hnoQ
       hnoR,
     slice_cards_of_grid hp hq hr hgrid,
     sum_tableW_total hp hq hr,
     ⟨fun b => if hb : b < q then j b hb else 0,
      fun b hb => by
        simp only [dif_pos hb]
        exact hj b hb⟩, hdvdP, hdvdR⟩

/-- **220 非单射层小 k 核心（第十一批带数据版，未证）**：带三轴切片基数、`tableW` 全表和与每立方正项存在；剩余本体同上。 -/
def GridTiles220NonInjectiveSmallCore11 : Prop :=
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
    (SquareBatch9C.ResidualData p q r X Y ∧
     ∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
       SquareBatch5C.tableW X b j a c ≠ (k : ℤ)) →
    GridTiles220NonInjectiveSmallExtra11 p q r X Y k →
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)


/-- 带数据核心11 ⇒ 10C 非单射层小 k 核心。 -/
theorem gridTiles220NonInjectiveSmallCore10_of_core11
    (hcore : GridTiles220NonInjectiveSmallCore11) :
    SquareBatch10C.GridTiles220NonInjectiveSmallCore10 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres k hk hgrid hd1 hd2 hd3 hinj hwit hN hkB hdata9
    hextra
  have hpos : ∀ a < p, ∀ b < q, ∀ c < r, ∃ j < q,
      0 < SquareBatch5C.tableW X b j a c := by
    intro a ha b hb c hc
    by_contra hcon
    push Not at hcon
    have hsum := hextra.2.2.2.2 a ha b hb c hc
    have hnonpos :
        ∑ j ∈ range q, SquareBatch5C.tableW X b j a c ≤ 0 :=
      sum_nonpos (fun j hj => hcon j (mem_range.mp hj))
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    omega
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k
    hk hgrid hd1 hd2 hd3 hinj hwit hN hkB hdata9
    ⟨hextra,
     cubeBoundData11_of_hyps hp hq hr hpq hpr hqr hs hY hnoP hnoQ
       hnoR,
     slice_cards_of_grid hp hq hr hgrid,
     sum_tableW_total hp hq hr, hpos⟩

/-- **220 比较供给（第十一批组装）**：三带数据核心11 ⇒
`Grid220ComparatorSupply`（经 10C 组装）。 -/
theorem grid220ComparatorSupply_of_cores11
    (hdiv : TilesOfSqDvd22011) (hbig : TilesOfBigCube22011)
    (hbin : BinaryComparator22011) :
    SquareBatch5C.Grid220ComparatorSupply :=
  SquareBatch10C.grid220ComparatorSupply_of_cores10
    (tilesOfSqDvd22010_of_core11 hdiv)
    (tilesOfBigCube22010_of_core11 hbig)
    (binaryComparator22010_of_core11 hbin)


/-! ## 5. 221 五案核心带数据缩减 -/

/-- **221 三重型核心（第十一批带数据版，未证）**：带投影数据包与 `N < (p+q+r)·center`；剩余本体 = 221 §1 局部投影特征值排除。 -/
def Triple221Core11 : Prop :=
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
    (SquareBatch9C.CenterLineData p q r X Y ∧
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
    Triple221Extra11 p q r X Y →
    False


/-- 带数据核心11 ⇒ 10C 三重型核心。 -/
theorem triple221Core10_of_core11 (hcore : Triple221Core11) :
    SquareBatch10C.Triple221Core10 := by
  intro p q r _ _ _ X Y hhyps htriple hdata hcube hN hcenter hmol
    hinj hdata9 hextra
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -, -⟩ :=
    hhyps'
  have hNlt : X.card < (p + q + r) * (centerCube Y).card := by
    obtain ⟨-, -, -, -, -, -, -, hcent, hNform⟩ := hdata9
    obtain ⟨-, -, -, -, ha0, ha1, ha2⟩ := hextra
    have h1 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
        p * (centerCube Y).card :=
      (Nat.mul_lt_mul_left hp.pos).mpr ha0
    have h2 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 <
        q * (centerCube Y).card :=
      (Nat.mul_lt_mul_left hq.pos).mpr ha1
    have h3 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 <
        r * (centerCube Y).card :=
      (Nat.mul_lt_mul_left hr.pos).mpr ha2
    have hexp : (p + q + r) * (centerCube Y).card =
        p * (centerCube Y).card + q * (centerCube Y).card +
          r * (centerCube Y).card := by ring
    omega
  exact hcore hhyps htriple hdata hcube hN hcenter hmol hinj
    hdata9
    ⟨hextra, projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1,
     averageData11_of_primes hp hq hr, hNlt⟩

/-- **221 恰一对型核心（第十一批带数据版，未证）**：带投影数据包与活跃轴顶像基数三分；剩余本体 = 221 §2 一型显式铺砌/奇旁观者降阶。 -/
def OneType221Core11 : Prop :=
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
    (SquareBatch9C.CenterLineData p q r X Y ∧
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
    OneType221Extra11 p q r X Y →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y


/-- 带数据核心11 ⇒ 10C 恰一对型核心。 -/
theorem oneType221Core10_of_core11 (hcore : OneType221Core11) :
    SquareBatch10C.OneType221Core10 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hbound hcenter
    hstruct hdata9 hextra
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -, -⟩ :=
    hhyps'
  have himage :
      (∀ a b c : ℕ,
        ((cube X a b c).image topP).card = (cube X a b c).card ∧
        ((cube X a b c).image topQ).card = (cube X a b c).card) ∨
      (∀ a b c : ℕ,
        ((cube X a b c).image topP).card = (cube X a b c).card ∧
        ((cube X a b c).image topR).card = (cube X a b c).card) ∨
      (∀ a b c : ℕ,
        ((cube X a b c).image topQ).card = (cube X a b c).card ∧
        ((cube X a b c).image topR).card = (cube X a b c).card) := by
    rcases hstruct with ⟨-, -, -, hst⟩ | ⟨-, -, -, hst⟩ |
      ⟨-, -, -, hst⟩
    · exact Or.inl (fun a b c =>
        ⟨card_image_of_injOn (injOn_of_pairwise_ne
          (fun x hx x' hx' hne =>
            ((hst a b c).1 x hx x' hx' hne).1)),
         card_image_of_injOn (injOn_of_pairwise_ne
          (fun x hx x' hx' hne =>
            ((hst a b c).1 x hx x' hx' hne).2.1))⟩)
    · exact Or.inr (Or.inl (fun a b c =>
        ⟨card_image_of_injOn (injOn_of_pairwise_ne
          (fun x hx x' hx' hne =>
            ((hst a b c).1 x hx x' hx' hne).1)),
         card_image_of_injOn (injOn_of_pairwise_ne
          (fun x hx x' hx' hne =>
            ((hst a b c).1 x hx x' hx' hne).2.1))⟩))
    · exact Or.inr (Or.inr (fun a b c =>
        ⟨card_image_of_injOn (injOn_of_pairwise_ne
          (fun x hx x' hx' hne =>
            ((hst a b c).1 x hx x' hx' hne).1)),
         card_image_of_injOn (injOn_of_pairwise_ne
          (fun x hx x' hx' hne =>
            ((hst a b c).1 x hx x' hx' hne).2.1))⟩))
  exact hcore hhyps hnotriple hcase hdata hbound hcenter hstruct
    hdata9
    ⟨hextra, projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1,
     averageData11_of_primes hp hq hr, himage⟩

/-- **221 恰二对型核心（第十一批带数据版，未证）**：带投影数据包与公共轴对齐中心界；剩余本体 = 221 §§3–5 二型模态路由否决。 -/
def TwoType221Core11 : Prop :=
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
    (SquareBatch9C.CenterLineData p q r X Y ∧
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
    TwoType221Extra11 p q r X Y →
    False


/-- 带数据核心11 ⇒ 10C 恰二对型核心。 -/
theorem twoType221Core10_of_core11 (hcore : TwoType221Core11) :
    SquareBatch10C.TwoType221Core10 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hcube hbound
    horder hstruct hdata9 hextra
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -,
    hcenterpos⟩ := hhyps'
  have hdata9' := hdata9
  obtain ⟨-, hu0, hu1, hu2, -⟩ := hdata9'
  obtain ⟨harm0, harm1, harm2⟩ :=
    SquareBatch9C.armTot_eq_of_uniform (Y := Y)
  have e0 := harm0 hu0
  have e1 := harm1 hu1
  have e2 := harm2 hu2
  have hpart := SquareBatch9C.card_partition_center hY
  have hYcard : Y.card = X.card := hs.card_eq.symm
  have hexp0 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareStar.mul_eq_add_sub_one_mul hp.pos
  have hexp1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareStar.mul_eq_add_sub_one_mul hq.pos
  have hexp2 : r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareStar.mul_eq_add_sub_one_mul hr.pos
  have haligned :
      (∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = r * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = q * t ∧
        (centerCube Y).card <
          SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        t < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        p * (centerCube Y).card < X.card) ∨
      (∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = r * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = p * t ∧
        (centerCube Y).card <
          SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        t < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        q * (centerCube Y).card < X.card) ∨
      (∃ t : ℕ, 0 < t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = q * t ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = p * t ∧
        (centerCube Y).card <
          SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        t < SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        r * (centerCube Y).card < X.card) := by
    rcases hstruct with ⟨⟨t, ht, ha1, ha2, hN, -, -⟩, -⟩ |
      ⟨⟨t, ht, ha0, ha2, hN, -, -⟩, -⟩ |
      ⟨⟨t, ht, ha0, ha1, hN, -, -⟩, -⟩
    · have hform : (centerCube Y).card + q * r * t =
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            (q + r) * t := by
        have hmul1 :
            q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
            q * r * t := by rw [ha1]; ring
        have hmul2 :
            r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
            q * r * t := by rw [ha2]; ring
        have hsum : (q + r) * t = q * t + r * t := by ring
        omega
      have hlt : (q + r) * t < q * r * t :=
        (Nat.mul_lt_mul_right ht).mpr
          (SquareBatch10C.prime_add_lt_mul hq hr hqr)
      have hcenterlt : (centerCube Y).card <
          SquareStar.aCount (Y.image SquareStar.ePt) 0 := by omega
      have htlt : t <
          SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
        have hqr1 : q + r + 1 ≤ q * r :=
          SquareBatch10C.prime_add_lt_mul hq hr hqr
        have hmul : (q + r) * t + t ≤ q * r * t := by
          have h := Nat.mul_le_mul_right t hqr1
          have heq : (q + r + 1) * t = (q + r) * t + t := by ring
          omega
        omega
      have hplt : p * (centerCube Y).card < X.card := by
        have h1 : p * (centerCube Y).card <
            p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
          (Nat.mul_lt_mul_left hp.pos).mpr hcenterlt
        have hpos : 0 < q * r * t :=
          Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) ht
        omega
      exact Or.inl ⟨t, ht, ha1, ha2, hcenterlt, htlt, hplt⟩
    · have hform : (centerCube Y).card + p * r * t =
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
            (p + r) * t := by
        have hmul0 :
            p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
            p * r * t := by rw [ha0]; ring
        have hmul2 :
            r * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
            p * r * t := by rw [ha2]; ring
        have hsum : (p + r) * t = p * t + r * t := by ring
        omega
      have hlt : (p + r) * t < p * r * t :=
        (Nat.mul_lt_mul_right ht).mpr
          (SquareBatch10C.prime_add_lt_mul hp hr hpr)
      have hcenterlt : (centerCube Y).card <
          SquareStar.aCount (Y.image SquareStar.ePt) 1 := by omega
      have htlt : t <
          SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
        have hpr1 : p + r + 1 ≤ p * r :=
          SquareBatch10C.prime_add_lt_mul hp hr hpr
        have hmul : (p + r) * t + t ≤ p * r * t := by
          have h := Nat.mul_le_mul_right t hpr1
          have heq : (p + r + 1) * t = (p + r) * t + t := by ring
          omega
        omega
      have hqlt : q * (centerCube Y).card < X.card := by
        have h1 : q * (centerCube Y).card <
            q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
          (Nat.mul_lt_mul_left hq.pos).mpr hcenterlt
        have hpos : 0 < p * r * t :=
          Nat.mul_pos (Nat.mul_pos hp.pos hr.pos) ht
        omega
      exact Or.inr (Or.inl ⟨t, ht, ha0, ha2, hcenterlt, htlt,
        hqlt⟩)
    · have hform : (centerCube Y).card + p * q * t =
          SquareStar.aCount (Y.image SquareStar.ePt) 2 +
            (p + q) * t := by
        have hmul0 :
            p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
            p * q * t := by rw [ha0]; ring
        have hmul1 :
            q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
            p * q * t := by rw [ha1]; ring
        have hsum : (p + q) * t = p * t + q * t := by ring
        omega
      have hlt : (p + q) * t < p * q * t :=
        (Nat.mul_lt_mul_right ht).mpr
          (SquareBatch10C.prime_add_lt_mul hp hq hpq)
      have hcenterlt : (centerCube Y).card <
          SquareStar.aCount (Y.image SquareStar.ePt) 2 := by omega
      have htlt : t <
          SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
        have hpq1 : p + q + 1 ≤ p * q :=
          SquareBatch10C.prime_add_lt_mul hp hq hpq
        have hmul : (p + q) * t + t ≤ p * q * t := by
          have h := Nat.mul_le_mul_right t hpq1
          have heq : (p + q + 1) * t = (p + q) * t + t := by ring
          omega
        omega
      have hrlt : r * (centerCube Y).card < X.card := by
        have h1 : r * (centerCube Y).card <
            r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
          (Nat.mul_lt_mul_left hr.pos).mpr hcenterlt
        have hpos : 0 < p * q * t :=
          Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) ht
        omega
      exact Or.inr (Or.inr ⟨t, ht, ha0, ha1, hcenterlt, htlt,
        hrlt⟩)
  exact hcore hhyps hnotriple hcase hdata hcube hbound horder
    hstruct hdata9
    ⟨hextra, projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1,
     averageData11_of_primes hp hq hr, haligned⟩

/-- **221 三对型核心（第十一批带数据版，未证）**：带投影数据包与每立方顶纤维恰 2 点；剩余本体 = 221 §1 四面体投影排除。 -/
def ThreeType221Core11 : Prop :=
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
    (SquareBatch9C.CenterLineData p q r X Y ∧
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
    ThreeType221Extra11 p q r X Y →
    False


/-- 带数据核心11 ⇒ 10C 三对型核心。 -/
theorem threeType221Core10_of_core11 (hcore : ThreeType221Core11) :
    SquareBatch10C.ThreeType221Core10 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hperm hN
    hcenter2 hcube4 hline hconst ha0 ha1 ha2 hdiff hdata9 hextra
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -, -⟩ :=
    hhyps'
  have hfiber : ∀ a < p, ∀ b < q, ∀ c < r,
      (∀ t ∈ (cube X a b c).image topP,
        ((cube X a b c).filter fun x => topP x = t).card = 2) ∧
      (∀ t ∈ (cube X a b c).image topQ,
        ((cube X a b c).filter fun x => topQ x = t).card = 2) ∧
      (∀ t ∈ (cube X a b c).image topR,
        ((cube X a b c).filter fun x => topR x = t).card = 2) := by
    intro a ha b hb c hc
    obtain ⟨-, -, himage⟩ := hextra
    exact fiber_card_eq_two_of_tetra (hcube4 a ha b hb c hc)
      (fun x hx x' hx' hne => hdiff a b c x hx x' hx' hne)
      (himage a ha b hb c hc).1 (himage a ha b hb c hc).2.1
      (himage a ha b hb c hc).2.2
  exact hcore hhyps hnotriple h01 h02 h12 hperm hN hcenter2
    hcube4 hline hconst ha0 ha1 ha2 hdiff hdata9
    ⟨hextra, projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1,
     averageData11_of_primes hp hq hr, hfiber⟩

/-- **221 无对型核心（第十一批带数据版，未证）**：带投影数据包与空立方条件形；剩余本体 = 221 §1 局部投影核（单点立方）。 -/
def NoneType221Core11 : Prop :=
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
    (SquareBatch9C.CenterLineData p q r X Y ∧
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
    NoneType221Extra11 p q r X Y →
    False


/-- 带数据核心11 ⇒ 10C 无对型核心。 -/
theorem noneType221Core10_of_core11 (hcore : NoneType221Core11) :
    SquareBatch10C.NoneType221Core10 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hle hNle hpart
    hcenter harmlo0 harmlo1 harmlo2 hNlower htiles hdata9 hextra
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -, -⟩ :=
    hhyps'
  exact hcore hhyps hnotriple h01 h02 h12 hle hNle hpart hcenter
    harmlo0 harmlo1 harmlo2 hNlower htiles hdata9
    ⟨hextra, projData11_of_hyps hp hq hr hpq hpr hqr hs hY.1,
     averageData11_of_primes hp hq hr,
     fun hNlt => exists_empty_cube_of_card_lt hp hq hr hNlt⟩

/-- **221 五案供给（第十一批组装）**：五带数据核心11 ⇒
`Peeled221CaseSupply`（经 10C 组装）。 -/
theorem peeled221CaseSupply_of_cores11
    (htriple : Triple221Core11) (hone : OneType221Core11)
    (htwo : TwoType221Core11) (hthree : ThreeType221Core11)
    (hnone : NoneType221Core11) :
    SquareBatch4C.Peeled221CaseSupply :=
  SquareBatch10C.peeled221CaseSupply_of_cores10
    (triple221Core10_of_core11 htriple)
    (oneType221Core10_of_core11 hone)
    (twoType221Core10_of_core11 htwo)
    (threeType221Core10_of_core11 hthree)
    (noneType221Core10_of_core11 hnone)

/-! ## 6. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 中心空星形三臂投影和为恒等
真调用（219 §2）。 -/
theorem example_proj_arm_sum_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (w : Sq 2 3 5 → ℂ) {x : Sq 2 3 5} (hx : x ∈ X) :
    SquareBatch2B.proj X (armP Y) w x +
      SquareBatch2B.proj X (armQ Y) w x +
      SquareBatch2B.proj X (armR Y) w x = w x :=
  proj_arm_sum_of_centerless hs hY.1 hcenter w hx

/-- 例二（含 2）：`Sq 3 2 5` 二元孔洞形下 q 臂至多 2 点
真调用（220 §1）。 -/
theorem example_armQ_hole_325 {Y : Finset (Sq 3 2 5)} {u v : ℕ}
    (hhole : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
      topP y = u ∧ topR y = v) :
    SquareStar.armTot (Y.image SquareStar.ePt) 1 ≤ 2 := by
  rw [SquareBatch2B.armTot_image_ePt_one]
  exact armQ_card_le_two_of_hole rfl hhole

/-- 例三（含 2）：`Sq 2 3 5` 平均立方真调用。 -/
theorem example_average_cube_235 {X : Finset (Sq 2 3 5)} :
    (∃ a < 2, ∃ b < 3, ∃ c < 5,
      X.card ≤ 2 * 3 * 5 * (cube X a b c).card) ∧
    (∃ a < 2, ∃ b < 3, ∃ c < 5,
      2 * 3 * 5 * (cube X a b c).card ≤ X.card) :=
  averageData11_of_primes (by norm_num) (by norm_num)
    (by norm_num)

#check @eq_of_low_top
#check @star_partition
#check @proj_partition_of_lowStar
#check @proj_arm_sum_of_centerless
#check @proj_armP_eq_of_topP_eq
#check @proj_armP_ind_eq_zero
#check @sum_cube_card
#check @exists_cube_card_ge_average
#check @exists_cube_card_le_average
#check @exists_empty_cube_of_card_lt
#check @sliceQ_card_eq_sum_cube
#check @sum_tableW_total
#check @cubeBound_eq_of_middle
#check @armQ_card_le_two_of_hole
#check @card_le_of_cross
#check @fiber_card_eq_two_of_tetra
#check @projData11_of_hyps
#check @slice_cards_of_grid
#check @modal219CubeCore10_of_core11
#check @modal219SingletonCore10_of_core11
#check @tilesOfBigCube22010_of_core11
#check @tilesOfSqDvd22010_of_core11
#check @binaryComparator22010_of_core11
#check @grid220ComparatorSupply_of_cores11
#check @gridTiles220InjectiveSmallCore10_of_core11
#check @gridTiles220NonInjectiveSmallCore10_of_core11
#check @peeled221CaseSupply_of_cores11
#check @example_proj_arm_sum_235
#check @example_armQ_hole_325
#check @example_average_cube_235

#print axioms eq_of_low_top
#print axioms star_partition
#print axioms proj_partition_of_lowStar
#print axioms proj_arm_sum_of_centerless
#print axioms productChar_eq_of_armP
#print axioms proj_armP_eq_of_topP_eq
#print axioms proj_armQ_eq_of_topQ_eq
#print axioms proj_armR_eq_of_topR_eq
#print axioms proj_center_eq_of_low_eq
#print axioms proj_armP_ind_eq_zero
#print axioms proj_armQ_ind_eq_zero
#print axioms proj_armR_ind_eq_zero
#print axioms sum_cube_card
#print axioms exists_cube_card_ge_average
#print axioms exists_cube_card_le_average
#print axioms exists_empty_cube_of_card_lt
#print axioms sliceQ_card_eq_sum_cube
#print axioms sliceP_card_eq_sum_cube
#print axioms sliceR_card_eq_sum_cube
#print axioms sum_tableW_total
#print axioms cubeBound_eq_of_middle
#print axioms armQ_card_le_two_of_hole
#print axioms card_le_of_cross
#print axioms fiber_card_eq_two_of_tetra
#print axioms projData11_of_hyps
#print axioms averageData11_of_primes
#print axioms cubeBoundData11_of_hyps
#print axioms injOn_of_pairwise_ne
#print axioms slice_cards_of_grid
#print axioms modal219CubeCore10_of_core11
#print axioms modal219SingletonCore10_of_core11
#print axioms tilesOfBigCube22010_of_core11
#print axioms tilesOfSqDvd22010_of_core11
#print axioms binaryComparator22010_of_core11
#print axioms gridTiles220InjectiveSmallCore10_of_core11
#print axioms gridTiles220NonInjectiveSmallCore10_of_core11
#print axioms grid220ComparatorSupply_of_cores11
#print axioms triple221Core10_of_core11
#print axioms oneType221Core10_of_core11
#print axioms twoType221Core10_of_core11
#print axioms threeType221Core10_of_core11
#print axioms noneType221Core10_of_core11
#print axioms peeled221CaseSupply_of_cores11
#print axioms example_proj_arm_sum_235
#print axioms example_armQ_hole_325
#print axioms example_average_cube_235


end PaqBRC.SquareBatch11C
