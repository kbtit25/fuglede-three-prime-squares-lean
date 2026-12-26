module

public import PaqBRC.SquareBatch75B5
public import PaqBRC.SquareBatch63B4
public import PaqBRC.SquareBatch64C2

@[expose] public section

/-!
# 三平方 batch75 线 B7：note-221 TwoType221Core11 本体

目标原签名 `SquareBatch11C.TwoType221Core11`（§§3–5
二型，公共轴最小/最大/中间三情形）。75B5 残余：
β/中心比/迹数组路由已备（65C2），缺模态路由几何步。

本文件真证子步（公共 P 轴对齐支，即对型 `01+02`；
Q/R 公共轴的循环搬运登记为残余，不冒充）：
1. 立方 palette 分类：公共轴顶单射 + 一侧顶常数 +
   `¬PureTopP` ⇒ 每立方或 `≤1` 点，或恰一型
   （PQ 型：顶 R 常数、顶 Q 单射；PR 型镜像）。
2. 对型见证立方型识别（01 见证立方为 PQ 型等）。
3. 吸收块 ≥2 轴 offblock 消失与常数向量路由。
4. 零和向量被 inactive 块湮灭（模态路由一向）。
5. 线限制入口矩阵幂等（off-line 耦合消失时）与迹公式。
6. §§3/4/5 算术接线：最小支 `qr∣m−1` 导出、最大支
   整除排除、中间支归到 `(3,2,5)∧β=1/2`。

未闭合：`TwoType221Core11` 本体。最小卡点见文末登记。
无新定义（除本文件局部记号外）、无 supply Prop、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B7

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks)
open PaqBRC.SquareBatch63B4 (cubeVec applyVec)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 立方 palette 分类（公共 P 轴） -/

/-- 立方内两点低位全同（`cube` 成员展开）。 -/
theorem lows_eq_of_mem_cube {X : Finset (Sq p q r)} {a b c : ℕ}
    {u v : Sq p q r} (hu : u ∈ cube X a b c)
    (hv : v ∈ cube X a b c) :
    u ∈ X ∧ v ∈ X ∧ lowP u = lowP v ∧ lowQ u = lowQ v ∧
      lowR u = lowR v := by
  simp only [cube, mem_filter] at hu hv
  exact ⟨hu.1, hv.1, hu.2.1.trans hv.2.1.symm,
    hu.2.2.1.trans hv.2.2.1.symm, hu.2.2.2.trans hv.2.2.2.symm⟩

/-- **palette 分类**：公共 P 轴结构（顶 P 单射、
顶 Q 常数或顶 R 常数）+ 无纯 P 顶比较时，每立方
或至多一点，或恰为 PQ 型（顶 R 常数、顶 Q 单射）
或 PR 型（顶 Q 常数、顶 R 单射）。关键：顶 R 常数
立方内两点若顶 Q 亦同，则其余坐标全同、顶 P 异
（单射），即纯 P 顶比较，排除；故顶 Q 单射。
单点立方两型皆平凡成立，归入 `≤1` 支登记。 -/
theorem cube_palette_classify {X : Finset (Sq p q r)}
    (hpure : ¬ PureTopP X) {a b c : ℕ}
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hconst : (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∨
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v)) :
    (cube X a b c).card ≤ 1 ∨
    ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v)) ∨
    ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v)) := by
  by_cases hk : (cube X a b c).card ≤ 1
  · exact Or.inl hk
  rcases hconst with hQ | hR
  · right; right
    refine ⟨hQ, fun u hu v hv htopR => ?_⟩
    by_contra hne
    obtain ⟨huX, hvX, hP, hQlow, hRlow⟩ :=
      lows_eq_of_mem_cube hu hv
    have htopP : topP u ≠ topP v :=
      fun h => hne (hinjP u hu v hv h)
    apply hpure
    refine ⟨u, huX, v, hvX, ?_, hP, htopP⟩
    apply Prod.ext
    · rw [coordQ_eq_cast u, coordQ_eq_cast v, hQlow, hQ u hu v hv]
    · rw [coordR_eq_cast u, coordR_eq_cast v, hRlow, htopR]
  · right; left
    refine ⟨hR, fun u hu v hv htopQ => ?_⟩
    by_contra hne
    obtain ⟨huX, hvX, hP, hQlow, hRlow⟩ :=
      lows_eq_of_mem_cube hu hv
    have htopP : topP u ≠ topP v :=
      fun h => hne (hinjP u hu v hv h)
    apply hpure
    refine ⟨u, huX, v, hvX, ?_, hP, htopP⟩
    apply Prod.ext
    · rw [coordQ_eq_cast u, coordQ_eq_cast v, hQlow, htopQ]
    · rw [coordR_eq_cast u, coordR_eq_cast v, hRlow, hR u hu v hv]

/-- 型立方大小界：PQ 型 `≤ min p q`、PR 型 `≤ min p r`
（两活跃顶皆单射，顶像落在 `range` 内）。 -/
theorem card_cube_le_min_of_palette {X : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) {a b c : ℕ}
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hconst : (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∨
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    (hpure : ¬ PureTopP X) :
    (cube X a b c).card ≤ 1 ∨
      (cube X a b c).card ≤ min p q ∨
      (cube X a b c).card ≤ min p r := by
  rcases cube_palette_classify hpure hinjP hconst with h | ⟨-, hQ⟩ |
    ⟨-, hR⟩
  · exact Or.inl h
  · right; left
    exact le_min
      (SquareBatch63B4.card_cube_le_of_topP_inj hp hinjP)
      (SquareBatch63B4.card_cube_le_of_topQ_inj hq hQ)
  · right; right
    exact le_min
      (SquareBatch63B4.card_cube_le_of_topP_inj hp hinjP)
      (SquareBatch64C2.card_cube_le_of_topR_inj hr hR)

/-- 对型 `01` 见证立方为 PQ 型且大小 `≥2`：
见证对顶 P/Q 皆异、顶 R 同，故分类的 `≤1` 与
PR 型（顶 Q 常数）两支皆排除。 -/
theorem pair01_witness_cube_palette {X : Finset (Sq p q r)}
    (hpure : ¬ PureTopP X)
    (h01 : SquareBatch4C.PairType01 X)
    (hshape : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topQ u = topQ v) ∨
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v)) ∧
      (cube X a b c).card ≤ p) :
    ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h01
  have htop : topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
      topR x = topR x' := by
    have h0 : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    have h1' : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    have h2' : (2 : Fin 3) ∉ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rw [SquareBatch2B.mem_topDiffSet] at h0 h1' h2'
    refine ⟨by simpa using h0, by simpa using h1', ?_⟩
    by_contra hne
    exact h2' (by simpa using hne)
  have hxC : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx]
  have hx'C : x' ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx', ← h1, ← h2, ← h3]
  have hxne : x ≠ x' := fun h => htop.1 (by rw [h])
  have hk : 2 ≤ (cube X (lowP x) (lowQ x) (lowR x)).card :=
    Finset.one_lt_card.mpr ⟨x, hxC, x', hx'C, hxne⟩
  obtain ⟨hinjP, hconst, -⟩ := hshape (lowP x) (lowQ x) (lowR x)
  rcases cube_palette_classify hpure hinjP hconst with h | h | h
  · omega
  · exact ⟨_, _, _, hk, h.1, h.2⟩
  · exact absurd (h.1 x hxC x' hx'C) htop.2.1


/-- 对型 `02` 见证立方为 PR 型且大小 `≥2`（镜像）。 -/
theorem pair02_witness_cube_palette {X : Finset (Sq p q r)}
    (hpure : ¬ PureTopP X)
    (h02 : SquareBatch4C.PairType02 X)
    (hshape : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topQ u = topQ v) ∨
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v)) ∧
      (cube X a b c).card ≤ p) :
    ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h02
  have htop : topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
      topQ x = topQ x' := by
    have h0 : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    have h2' : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    have h1' : (1 : Fin 3) ∉ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rw [SquareBatch2B.mem_topDiffSet] at h0 h1' h2'
    refine ⟨by simpa using h0, by simpa using h2', ?_⟩
    by_contra hne
    exact h1' (by simpa using hne)
  have hxC : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx]
  have hx'C : x' ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx', ← h1, ← h2, ← h3]
  have hxne : x ≠ x' := fun h => htop.1 (by rw [h])
  have hk : 2 ≤ (cube X (lowP x) (lowQ x) (lowR x)).card :=
    Finset.one_lt_card.mpr ⟨x, hxC, x', hx'C, hxne⟩
  obtain ⟨hinjP, hconst, -⟩ := hshape (lowP x) (lowQ x) (lowR x)
  rcases cube_palette_classify hpure hinjP hconst with h | h | h
  · omega
  · exact absurd (h.1 x hxC x' hx'C) htop.2.1
  · exact ⟨_, _, _, hk, h.1, h.2⟩

/-! ## §2 吸收块 offblock 与常数向量路由 -/

/-- **≥2 轴 offblock 三块包**（§1）：两点任两低位
不同时，对面吸收块入口为零；三低位全异时三块皆零。
即常数/零和模态至多沿单轴边耦合的入口形。 -/
theorem entry_abs_eq_zero_of_two_lows_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hblocks : AbsBlocks X Y (absP Y cP) (absQ Y cQ)
      (absR Y cR) lowP lowQ lowR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) :
    (lowQ x ≠ lowQ z → lowR x ≠ lowR z →
      entry X (absP Y cP) x z = 0) ∧
    (lowP x ≠ lowP z → lowR x ≠ lowR z →
      entry X (absQ Y cQ) x z = 0) ∧
    (lowP x ≠ lowP z → lowQ x ≠ lowQ z →
      entry X (absR Y cR) x z = 0) := by
  refine ⟨fun hQ hR => SquareBatch63B4.entry_A_eq_zero_of_gh_ne
      hs hblocks hx hz hQ hR,
    fun hP hR => hblocks.entry_B_eq_zero_of_fh_ne hs hx hz hP hR,
    fun hP hQ => SquareBatch63B4.entry_C_eq_zero_of_fg_ne
      hs hblocks hx hz hP hQ⟩

/-- **常数向量路由**：立方 `C = cube X a b c` 的常数
向量在与 `C` 两低位皆异的点处，三块分量中对面块
为零；特别 `x` 与 `C` 三低位全异时三块分量皆零
（常数耦合至多沿单轴邻区）。 -/
theorem cubeVec_eq_zero_of_two_lows_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hblocks : AbsBlocks X Y (absP Y cP) (absQ Y cQ)
      (absR Y cR) lowP lowQ lowR)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ X) :
    (lowQ x ≠ b → lowR x ≠ c →
      cubeVec X (absP Y cP) (cube X a b c) x = 0) ∧
    (lowP x ≠ a → lowR x ≠ c →
      cubeVec X (absQ Y cQ) (cube X a b c) x = 0) ∧
    (lowP x ≠ a → lowQ x ≠ b →
      cubeVec X (absR Y cR) (cube X a b c) x = 0) := by
  have hentry : ∀ z ∈ X, (lowQ x ≠ lowQ z → lowR x ≠ lowR z →
        entry X (absP Y cP) x z = 0) ∧
      (lowP x ≠ lowP z → lowR x ≠ lowR z →
        entry X (absQ Y cQ) x z = 0) ∧
      (lowP x ≠ lowP z → lowQ x ≠ lowQ z →
        entry X (absR Y cR) x z = 0) :=
    fun z hz => entry_abs_eq_zero_of_two_lows_ne hs hblocks hx hz
  refine ⟨fun hQ hR => ?_, fun hP hR => ?_, fun hP hQ => ?_⟩ <;>
    unfold cubeVec <;> apply Finset.sum_eq_zero <;>
    intro z hz
  · simp only [cube, mem_filter] at hz
    exact (hentry z hz.1).1 (by rw [hz.2.2.1]; exact hQ)
      (by rw [hz.2.2.2]; exact hR)
  · simp only [cube, mem_filter] at hz
    exact (hentry z hz.1).2.1 (by rw [hz.2.1]; exact hP)
      (by rw [hz.2.2.2]; exact hR)
  · simp only [cube, mem_filter] at hz
    exact (hentry z hz.1).2.2 (by rw [hz.2.1]; exact hP)
      (by rw [hz.2.2.1]; exact hQ)

/-! ## §3 零和模态被 inactive 块湮灭 -/

/-- **PQ 型立方零和被 `Q_R` 湮灭**（§§3–5 模态路由
一向）：`w` 支在顶 R 常数立方内且零和，则对一切
`y`，`(Q_R w)(y) = 0`。因 `entry absR y z` 对
`z ∈ C` 恒定（mode-axis R + Hermitian）。镜像：
PR 型立方零和被 `Q_Q` 湮灭。故同型零和边只能经
活跃块、跨型零和耦合的 inactive 分量恒零。 -/
theorem applyVec_absR_eq_zero_of_zero_sum_cube
    {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcR : cR ⊆ centerCube Y)
    {a b c : ℕ} {w : Sq p q r → ℂ} {y : Sq p q r}
    (hy : y ∈ X)
    (hsupp : ∀ z ∈ X, z ∉ cube X a b c → w z = 0)
    (hsum : ∑ z ∈ cube X a b c, w z = 0)
    (hconst : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v) :
    applyVec X (absR Y cR) w y = 0 := by
  by_cases hC : (cube X a b c).Nonempty
  · obtain ⟨z0, hz0⟩ := hC
    obtain ⟨hz0X, -, -, -⟩ := lows_eq_of_mem_cube hz0 hz0
    apply SquareBatch64C2.applyVec_eq_zero_of_entry_const
      (Finset.filter_subset _ _) hsupp hsum
      (t := entry X (absR Y cR) y z0)
    intro z hz
    obtain ⟨hzX, -, hzP, hzQ, hzR⟩ := lows_eq_of_mem_cube hz hz0
    have h1 : entry X (absR Y cR) z y =
        entry X (absR Y cR) z0 y :=
      SquareBatch62B4.entry_absR_eq_of_cube_topR_eq hp hq hr
        hpq hpr hqr hs hY hcR hzP hzQ hzR (hconst z hz z0 hz0)
    have h2 := SquareBatch58B2.entry_hermitian (A := absR Y cR) hy hzX
    have h3 := SquareBatch58B2.entry_hermitian (A := absR Y cR) hy hz0X
    have h4 := congrArg star h1
    rw [← h2, ← h3, star_star, star_star] at h4
    exact h4
  · -- 立方空：w 在 X 上恒零
    unfold applyVec
    apply Finset.sum_eq_zero
    intro z hz
    rw [hsupp z hz (fun hzC => hC ⟨z, hzC⟩), mul_zero]

/-- **PR 型立方零和被 `Q_Q` 湮灭**（镜像）。 -/
theorem applyVec_absQ_eq_zero_of_zero_sum_cube
    {X Y cQ : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcQ : cQ ⊆ centerCube Y)
    {a b c : ℕ} {w : Sq p q r → ℂ} {y : Sq p q r}
    (hy : y ∈ X)
    (hsupp : ∀ z ∈ X, z ∉ cube X a b c → w z = 0)
    (hsum : ∑ z ∈ cube X a b c, w z = 0)
    (hconst : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v) :
    applyVec X (absQ Y cQ) w y = 0 := by
  by_cases hC : (cube X a b c).Nonempty
  · obtain ⟨z0, hz0⟩ := hC
    obtain ⟨hz0X, -, -, -⟩ := lows_eq_of_mem_cube hz0 hz0
    apply SquareBatch64C2.applyVec_eq_zero_of_entry_const
      (Finset.filter_subset _ _) hsupp hsum
      (t := entry X (absQ Y cQ) y z0)
    intro z hz
    obtain ⟨hzX, -, hzP, hzQ, hzR⟩ := lows_eq_of_mem_cube hz hz0
    have h1 : entry X (absQ Y cQ) z y =
        entry X (absQ Y cQ) z0 y :=
      SquareBatch62B4.entry_absQ_eq_of_cube_topQ_eq hp hq hr
        hpq hpr hqr hs hY hcQ hzP hzQ hzR (hconst z hz z0 hz0)
    have h2 := SquareBatch58B2.entry_hermitian (A := absQ Y cQ) hy hzX
    have h3 := SquareBatch58B2.entry_hermitian (A := absQ Y cQ) hy hz0X
    have h4 := congrArg star h1
    rw [← h2, ← h3, star_star, star_star] at h4
    exact h4
  · unfold applyVec
    apply Finset.sum_eq_zero
    intro z hz
    rw [hsupp z hz (fun hzC => hC ⟨z, hzC⟩), mul_zero]

/-! ## §4 线限制投影：幂等与迹（秩数据输入形） -/

/-- **线限制幂等**：源块 `A ⊆ Y` 的入口矩阵限制在
`S ⊆ X` 上，若 off-line 耦合消失
（`x ∈ S, z ∈ X ∖ S ⇒ entry A x z = 0`），则限制
矩阵幂等：`∑_{w∈S} entry A x w · entry A w z =
entry A x z`（`x, z ∈ S`）。这是「线限制为投影、
秩 = 迹」中幂等一半的入口形；off-line 消失本身
（跨型 + palette 限制）为登记残余。 -/
theorem entry_restrict_idempotent {X Y A S : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y)
    (hS : S ⊆ X)
    (hoff : ∀ x ∈ S, ∀ z ∈ X, z ∉ S → entry X A x z = 0)
    {x z : Sq p q r} (hx : x ∈ S) (hz : z ∈ S) :
    ∑ w ∈ S, entry X A x w * entry X A w z =
      entry X A x z := by
  have htotal := SquareBatch58B2.entry_comp hs hX hA hA x (hS hz)
  rw [Finset.inter_self] at htotal
  rw [← htotal]
  apply Finset.sum_subset hS
  intro w hwX hwS
  rw [hoff x hx w hwX hwS, zero_mul]

/-- **线限制迹**：`∑_{x∈S} entry A x x = |S|·|A|/N`
（65C2 `sum_entry_diag` 的线形重述，供秩方程
`d = m·β` 的迹侧消费；秩 = 迹的线性代数步与
`|S| = m·(活跃素数)` 的满立方步为登记残余）。 -/
theorem entry_restrict_trace {X A S : Finset (Sq p q r)}
    (hS : S ⊆ X) :
    ∑ x ∈ S, entry X A x x =
      (S.card : ℂ) * A.card / X.card :=
  SquareBatch65C2.sum_entry_diag hS

/-! ## §5 §§3–5 算术接线（公共 P 轴） -/

/-- **§3 公共最小支算术收尾**：公共轴 `p` 最小，
几何步供给 `a₀ = p`（`d_B=d_C=1` 完整性）与
`N = p²·m`、`2 ≤ m ≤ min q r` 时，mask 方程
`N = p·a₀ + q·a₁ = p·a₀ + r·a₂` 给
`q·a₁ = r·a₂ = p²(m−1)`，互素性给 `q ∣ m−1`、
`r ∣ m−1`，故 `qr ∣ m−1`，与 `m ≤ min q r` 矛盾
（64C2 `two_type_smallest_impossible`）。
`a₀ = p` 与 `N = p²m` 的几何导出为登记残余。 -/
theorem two_type_smallest_arith {a0 a1 a2 N m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hmaskQ : N = p * a0 + q * a1)
    (hmaskR : N = p * a0 + r * a2)
    (ha0 : a0 = p) (hN : N = p ^ 2 * m)
    (hm2 : 2 ≤ m) (hmq : m ≤ q) (hmr : m ≤ r) :
    False := by
  have hqeq : q * a1 = p ^ 2 * (m - 1) := by
    have h : p ^ 2 * m = p * p + q * a1 := by
      rw [← hN, hmaskQ, ha0]
    have hpp : p * p = p ^ 2 := by ring
    have hm1 : p ^ 2 * m = p ^ 2 * (m - 1) + p ^ 2 := by
      have h2 : p ^ 2 * (m - 1) + p ^ 2 = p ^ 2 * ((m - 1) + 1) := by
        ring
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h2
      exact h2.symm
    omega
  have hreq : r * a2 = p ^ 2 * (m - 1) := by
    have h : p ^ 2 * m = p * p + r * a2 := by
      rw [← hN, hmaskR, ha0]
    have hpp : p * p = p ^ 2 := by ring
    have hm1 : p ^ 2 * m = p ^ 2 * (m - 1) + p ^ 2 := by
      have h2 : p ^ 2 * (m - 1) + p ^ 2 = p ^ 2 * ((m - 1) + 1) := by
        ring
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h2
      exact h2.symm
    omega
  have hdvdq : q ∣ m - 1 := by
    have h1 : q ∣ p ^ 2 * (m - 1) := ⟨a1, by rw [hqeq]⟩
    have hcop : Nat.Coprime q (p ^ 2) :=
      Nat.Coprime.pow_right 2
        ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
    exact (Nat.Coprime.dvd_mul_left hcop).mp h1
  have hdvdr : r ∣ m - 1 := by
    have h1 : r ∣ p ^ 2 * (m - 1) := ⟨a2, by rw [hreq]⟩
    have hcop : Nat.Coprime r (p ^ 2) :=
      Nat.Coprime.pow_right 2
        ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
    exact (Nat.Coprime.dvd_mul_left hcop).mp h1
  have hcopqr : Nat.Coprime q r :=
    (Nat.coprime_primes hq hr).mpr hqr
  exact SquareBatch64C2.two_type_smallest_impossible hq hr hm2
    hmq hmr (hcopqr.mul_dvd_of_dvd_of_dvd hdvdq hdvdr)

/-- **§§4–5 公共最大支算术收尾**：公共轴 `p` 最大、
`q < r` 时，几何步供给 `p ∣ a₁`（整 `Q_B` 迹在
`p` 低位片上整数）、`r ∣ a₁`（mask）、`a₁ ≤ p·q`
（`d=1` 纤维界）即矛盾（64C2
`two_type_largest_impossible`）。三输入的几何导出
为登记残余；`r < q` 镜像同理（交换角色）。 -/
theorem two_type_largest_arith {a1 : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (ha1 : 0 < a1) (hdvdP : p ∣ a1) (hdvdR : r ∣ a1)
    (hle : a1 ≤ p * q) (hqr : q < r) :
    False :=
  SquareBatch64C2.two_type_largest_impossible hp hr hpr ha1
    hdvdP hdvdR hle hqr

/-- 中间支素数三元组强制：`q < p < r` 皆素数且
`1/p + 1/q + 1/r > 1`（中心比正）⇒ `(p,q,r)=(3,2,5)`。
`q ≥ 3` 时三倒数和 `≤ 1/3+1/5+1/7 < 1`；`q=2,p≥5`
时 `≤ 1/5+1/2+1/7 < 1`；`q=2,p=3,r≥7` 时
`≤ 1/3+1/2+1/7 < 1`。 -/
theorem middle_primes_eq_325 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqp : q < p) (hpr : p < r)
    (hsum : (1 : ℚ) < 1 / p + 1 / q + 1 / r) :
    p = 3 ∧ q = 2 ∧ r = 5 := by
  have hq2 : q = 2 := by
    by_contra hne
    have hq3 : 3 ≤ q := by
      have := hq.two_le; omega
    obtain ⟨kq, hkq⟩ := hq.odd_of_ne_two hne
    obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (fun h => by omega)
    obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (fun h => by omega)
    have hp5 : 5 ≤ p := by omega
    have hr7 : 7 ≤ r := by omega
    have e1 : (1 : ℚ) / p ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp5)
    have e2 : (1 : ℚ) / q ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq3)
    have e3 : (1 : ℚ) / r ≤ 1 / 7 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr7)
    linarith
  have hp3 : p = 3 := by
    by_contra hne
    obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (fun h => by omega)
    obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (fun h => by omega)
    have hp5 : 5 ≤ p := by omega
    have hr7 : 7 ≤ r := by omega
    have e1 : (1 : ℚ) / p ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp5)
    have e3 : (1 : ℚ) / r ≤ 1 / 7 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr7)
    rw [hq2] at hsum
    norm_num at hsum
    rw [one_div] at e1 e3
    linarith
  have hr5 : r = 5 := by
    by_contra hne
    obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (fun h => by omega)
    have hr7 : 7 ≤ r := by omega
    have e3 : (1 : ℚ) / r ≤ 1 / 7 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr7)
    rw [hq2, hp3] at hsum
    norm_num at hsum
    rw [one_div] at e3
    linarith
  exact ⟨hp3, hq2, hr5⟩

/-- **§5 公共中间支路由收尾**：`q < p < r`（公共轴
`p` 中间、对型 `01+02`），迹方程与满线输入
（`htrace/hfull`，几何残余）经 65C2
`two_type_middle_routing` 给二分；`β = 1/q` 支在
`q ≥ 3` 时中心比为负排除（65C2
`two_type_center_neg_excluded`，素数间隙
`p ≥ q+2, r ≥ q+4`），`q = 2` 时 `β = 1/2`。
故必 `β = 1/2`，中心比恒等式给
`1/p + 1/q + 1/r > 1`，素数三元组强制
`(p,q,r) = (3,2,5)` 且中心 `= N/60`。
残余：迹/满线几何输入 + 中心为 `r` 线并
（中心 `≥ r = 5`）与 `N ≤ 90` 的对照。 -/
theorem two_type_middle_arith {X Y : Finset (Sq p q r)}
    {mB mC dB dC : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hqp : q < p) (hpr' : p < r)
    (hmB : 0 < mB) (hmC : 0 < mC)
    (hmBle : mB ≤ q) (hmCle : mC ≤ r)
    (hdB : 0 < dB) (hdC : 0 < dC)
    (heqC : (dC : ℚ) = mC *
      (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card))
    (heqB : (dB : ℚ) = mB * (1 -
      (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card)))
    (hfullC : 2 ≤ dC → mC = r)
    (hfullB : 2 ≤ dB → mB = q)
    (hcenterpos : 0 < (centerCube Y).card) :
    p = 3 ∧ q = 2 ∧ r = 5 ∧
      ((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
          X.card = 1 / 2 ∧
      (centerCube Y).card * 60 = X.card := by
  obtain ⟨hβeq, hβ0, hβ1, -, hcenter⟩ :=
    SquareBatch65C2.two_type_beta_actual hp hq hr hpq hpr hqr
      hs hY h01 h02
  set β : ℚ :=
    ((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
      X.card with hβdef
  have hβ : β = 1 / 2 := by
    rcases SquareBatch65C2.two_type_middle_routing hp hq hr hpq
        hpr hqr hs hY h01 h02 hq hr (hqp.trans hpr')
        hmB hmC hmBle hmCle hdB hdC heqC heqB hfullC hfullB with
      ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · -- β = 1/q 支
      by_cases hq2 : q = 2
      · rw [hβdef, h, hq2]; norm_num
      · exfalso
        have hq3 : 3 ≤ q := by
          have := hq.two_le; omega
        obtain ⟨kq, hkq⟩ := hq.odd_of_ne_two hq2
        obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (fun h => by omega)
        obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (fun h => by omega)
        have hp' : q + 2 ≤ p := by omega
        have hr' : q + 4 ≤ r := by omega
        -- mask/star 形供中心比负支
        obtain ⟨huni0, huni1, harmP, harmQ, hcard01⟩ :=
          SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
            hs hY h01
        obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h02
        have hne : x ≠ x' := by
          intro hxx
          rw [hxx] at hS
          have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
            ext i
            simp [SquareBatch2B.mem_topDiffSet]
          rw [hempty] at hS
          exact absurd hS (by decide)
        obtain ⟨-, huni, hcard⟩ :=
          SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx'
            hne h1 h2 h3
        rw [hS] at huni hcard
        have huni2 := huni 2 (by simp)
        have harmR : (armR Y).card =
            (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
          rw [← SquareBatch2B.armTot_image_ePt_two,
            SquareStar.armTot_uniform huni2]
          simp
        have hcard02 : X.card =
            p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
          rw [hs.card_eq, hcard]
          simp [Finset.sum_pair (by norm_num : (0 : Fin 3) ≠ 2)]
        have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
        have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
        have ha2 := SquareBatch2B.aCount_pos_sq hp hq hr hY 2
        have hpart := SquareBatch2B.card_partition_sq hY
        rw [SquareBatch2B.centerCount_image_ePt,
          SquareBatch2B.armTot_image_ePt_zero,
          SquareBatch2B.armTot_image_ePt_one,
          SquareBatch2B.armTot_image_ePt_two, harmP, harmQ,
          harmR] at hpart
        have hstar : X.card = (centerCube Y).card +
            (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
            (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
          rw [hs.card_eq]; exact hpart
        have hβq : (q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℚ) /
            X.card = 1 / q := by
          push_cast
          push_cast at h
          convert h using 2
        exact SquareBatch65C2.two_type_center_neg_excluded
          hp.pos hq3 hr.pos ha0 ha1 ha2 hcard01 hcard02 hstar
          hβq hp' hr'
  -- β = 1/2 ⇒ 中心比正 ⇒ 倒数和 > 1
  have hNpos : (0 : ℚ) < X.card := by
    have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
    obtain ⟨-, -, -, -, hcard01⟩ :=
      SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
        hs hY h01
    have : 0 < X.card := by
      rw [hcard01]
      exact Nat.add_pos_left (Nat.mul_pos hp.pos ha0) _
    exact_mod_cast this
  have hcenterposQ : (0 : ℚ) < (centerCube Y).card := by
    exact_mod_cast hcenterpos
  have hsum : (1 : ℚ) < 1 / p + 1 / q + 1 / r := by
    have hpos : (0 : ℚ) < (centerCube Y).card / X.card :=
      div_pos hcenterposQ hNpos
    rw [hcenter, hβ] at hpos
    have hpq' : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have hqq' : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have hrq' : (0 : ℚ) < r := by exact_mod_cast hr.pos
    have heq : (1 - (1 : ℚ) / 2) / p + (1 / 2) / q + (1 / 2) / r -
        1 / 2 = (1 / 2) * (1 / p + 1 / q + 1 / r - 1) := by
      field_simp
      ring
    rw [heq] at hpos
    linarith
  obtain ⟨hp3, hq2, hr5⟩ := middle_primes_eq_325 hp hq hr hqp hpr' hsum
  refine ⟨hp3, hq2, hr5, hβ, ?_⟩
  have h60 : ((centerCube Y).card : ℚ) / X.card = 1 / 60 := by
    rw [hcenter, hβ, hp3, hq2, hr5]
    norm_num
  have hNne : (X.card : ℚ) ≠ 0 := hNpos.ne'
  field_simp at h60
  have h60' : ((centerCube Y).card * 60 : ℕ) = X.card := by
    have h : (((centerCube Y).card * 60 : ℕ) : ℚ) = X.card := by
      push_cast
      linarith [h60]
    exact_mod_cast h
  exact h60'


/-- 立方大小一致界 ⇒ `N ≤ k·pqr`（立方分拆求和）。 -/
theorem card_le_of_cube_le {X : Finset (Sq p q r)} {k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hk : ∀ a b c : ℕ, (cube X a b c).card ≤ k) :
    X.card ≤ k * (p * q * r) := by
  rw [← SquareBatch11C.sum_cube_card hp hq hr (X := X)]
  calc ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
        (cube X a b c).card
      ≤ ∑ _a ∈ range p, ∑ _b ∈ range q, ∑ _c ∈ range r, k :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => hk a b c
    _ = k * (p * q * r) := by
        simp [Finset.sum_const, Finset.card_range]
        ring

/-- **§5 中间支收紧到中心恰 1**：在
`two_type_middle_arith` 输入外加核心结构立方界
`∀ a b c, (cube X a b c).card ≤ p`（核心 `hstruct`
公共 P 支），得 `(p,q,r)=(3,2,5)`、`N ≤ 3·30=90`、
中心 `·60 = N`、中心正 ⇒ 中心 `=1`、`N=60`。
纸稿收尾只需中心为 `r` 线并（中心 `≥ r = 5`），
与中心 `=1` 矛盾——该线向数据为最小残余之一。 -/
theorem two_type_middle_center_eq_one {X Y : Finset (Sq p q r)}
    {mB mC dB dC : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hqp : q < p) (hpr' : p < r)
    (hmB : 0 < mB) (hmC : 0 < mC)
    (hmBle : mB ≤ q) (hmCle : mC ≤ r)
    (hdB : 0 < dB) (hdC : 0 < dC)
    (heqC : (dC : ℚ) = mC *
      (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card))
    (heqB : (dB : ℚ) = mB * (1 -
      (((q * SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) : ℚ) /
        X.card)))
    (hfullC : 2 ≤ dC → mC = r)
    (hfullB : 2 ≤ dB → mB = q)
    (hcenterpos : 0 < (centerCube Y).card)
    (hcube : ∀ a b c : ℕ, (cube X a b c).card ≤ p) :
    p = 3 ∧ q = 2 ∧ r = 5 ∧ (centerCube Y).card = 1 ∧
      X.card = 60 := by
  obtain ⟨hp3, hq2, hr5, -, h60⟩ :=
    two_type_middle_arith hp hq hr hpq hpr hqr hs hY h01 h02
      hqp hpr' hmB hmC hmBle hmCle hdB hdC heqC heqB hfullC
      hfullB hcenterpos
  have hNle : X.card ≤ 90 := by
    have h := card_le_of_cube_le hp hq hr hcube
    have hnum : p * (p * q * r) = 90 := by
      rw [hp3, hq2, hr5]
    omega
  have hc1 : (centerCube Y).card = 1 := by omega
  refine ⟨hp3, hq2, hr5, hc1, by omega⟩

/-! ## 残余登记（精确，不冒充闭合）

`TwoType221Core11` 本体**未闭合**。本文件已真证
（公共 P 轴对齐支，即对型 `01+02` 与核心 `hstruct`
第一支对齐时）：
* palette 分类与两对型见证立方型识别（§1）；
* ≥2 轴 offblock、常数向量单轴路由（§2）；
* 型立方零和被 inactive 块湮灭（§3）；
* 线限制入口矩阵幂等（off-line 消失时）与迹公式（§4）；
* §3 最小支：`a₀=p ∧ N=p²m ∧ 2≤m≤min q r` ⇒ 矛盾；
  §§4–5 最大支：`p∣a₁ ∧ r∣a₁ ∧ a₁≤pq ∧ q<r` ⇒ 矛盾；
  §5 中间支：迹/满线输入 ⇒ `(3,2,5)∧β=1/2∧`
  中心 `=1∧N=60`（§5）。

最小卡点（逐项，皆为真实几何步，无一已证）：
1. **§1 满立方强制**：每非空立方大小 = 较小活跃
   素数且该轴中心线质量为零（63B4 平面形只给
   同向平面最大立方版；二型立方两型混杂，平面
   假设不成立）。由此才有线长 `m`、满顶 palette、
   中心线轴向（最小支中心全 `p` 线、最大支全
   `p` 线、中间支全 `r` 线，中心 `≥ r`）。
2. **跨型耦合消失**（§5 场交/分圆）：PQ 型常数与
   PR 型零和沿 `q` 边的 `Q_p/Q_r` 块为常数矩阵
   故零。现有部件只有 ≥2 轴 offblock（§2）与
   inactive 湮灭（§3）；单轴边跨型块的 Fourier
   系数在互素分圆域交中的论证未形式化。
3. **同型零和边 palette 限制**（§§4–5）：同型两
   立方零和边非零 ⇒ 有序 matching profile 相同
   （`B=2` 无序 palette 交换版）。需入口 Fourier
   展开按顶位差分离三源块系数 + 场独立性。
4. **线限制秩数据**：源标签子投影（`armQ` 按
   `lowQ=s` 分块）在同 profile 线上 off-line 消失
   （依赖 2+3）、限制为投影（§4 已备幂等形）、
   秩 = 迹（线性代数步未备）、秩 = 真实源顶标签
   数 `d`（Fourier minor / 列等距步）、满线
   `d≥2 ⇒ m=` 活跃素数（`hfull`）。迹方程
   `d_C=m_C·β` 等的数值侧已备（65C2 + §4）。
5. **三情形几何输入导出**：最小支 `a₀=p∧N=p²m`
   （`d_B=d_C=1` 完整性 + 原始比较）；最大支
   `p∣a₁`（整块迹在 `p` 低位片整数，需常数/零和
   路由全版）、`r∣a₁`（mask 可导）、`a₁≤pq`
   （`d=1` 纤维单 `r` 坐标）；中间支中心 `≥r`
   （依赖 1 的中心线轴向）。
6. **对齐与循环搬运**：核心 `hcase/hstruct` 三支
   对齐（公共轴与对型支一致）未证；公共 Q/R 轴
   两支的本文件全部结论需轴置换搬运（65C2
   `two_type_beta_actual` 亦只有 P 支）。
-/

/-! ## 回归例与验收 -/

/-- 回归例：中间支素数强制在 `(3,2,5)` 真调用。 -/
theorem example75b7_middle_325 :
    (3 : ℕ) = 3 ∧ (2 : ℕ) = 2 ∧ (5 : ℕ) = 5 :=
  middle_primes_eq_325 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- 回归例：公共最小支算术在 `(2,3,5)` 真调用
（输入为几何残余形，不冒充已导出）。 -/
theorem example75b7_smallest_235 {a0 a1 a2 N m : ℕ}
    (hmaskQ : N = 2 * a0 + 3 * a1)
    (hmaskR : N = 2 * a0 + 5 * a2)
    (ha0 : a0 = 2) (hN : N = 2 ^ 2 * m)
    (hm2 : 2 ≤ m) (hmq : m ≤ 3) (hmr : m ≤ 5) :
    False :=
  two_type_smallest_arith (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hmaskQ hmaskR ha0 hN hm2 hmq hmr

/-- 回归例：palette 分类在 `(2,3,5)` 真调用。 -/
theorem example75b7_palette_235 {X : Finset (Sq 2 3 5)}
    (hpure : ¬ PureTopP X) {a b c : ℕ}
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hconst : (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∨
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v)) :
    (cube X a b c).card ≤ 1 ∨
    ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v)) ∨
    ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v)) :=
  cube_palette_classify hpure hinjP hconst

#check @cube_palette_classify
#check @pair01_witness_cube_palette
#check @pair02_witness_cube_palette
#check @entry_abs_eq_zero_of_two_lows_ne
#check @cubeVec_eq_zero_of_two_lows_ne
#check @applyVec_absR_eq_zero_of_zero_sum_cube
#check @applyVec_absQ_eq_zero_of_zero_sum_cube
#check @entry_restrict_idempotent
#check @two_type_smallest_arith
#check @two_type_largest_arith
#check @middle_primes_eq_325
#check @two_type_middle_arith
#check @card_le_of_cube_le
#check @two_type_middle_center_eq_one
#print axioms cube_palette_classify
#print axioms card_cube_le_min_of_palette
#print axioms pair01_witness_cube_palette
#print axioms pair02_witness_cube_palette
#print axioms entry_abs_eq_zero_of_two_lows_ne
#print axioms cubeVec_eq_zero_of_two_lows_ne
#print axioms applyVec_absR_eq_zero_of_zero_sum_cube
#print axioms applyVec_absQ_eq_zero_of_zero_sum_cube
#print axioms entry_restrict_idempotent
#print axioms entry_restrict_trace
#print axioms two_type_smallest_arith
#print axioms two_type_largest_arith
#print axioms middle_primes_eq_325
#print axioms two_type_middle_arith
#print axioms card_le_of_cube_le
#print axioms two_type_middle_center_eq_one
#print axioms example75b7_middle_325
#print axioms example75b7_smallest_235
#print axioms example75b7_palette_235

end PaqBRC.SquareBatch75B7
