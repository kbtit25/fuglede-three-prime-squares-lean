module

public import PaqBRC.SquareBatch7C

@[expose] public section

/-!
# 三平方支线第八批 C 路：219 / 220 / 221 攻坚缩减

纸稿：`~/workspace/fuglede_square/纸稿/note-219.md`、`note-220.md`、
`note-221.md`。分支图 `BRANCH_MAP_SQUARE.md` 第七批节 C 路剩余：
`Modal219CubeCore7` / `Modal219SingletonCore7`、
`TilesOfBigCube2207` / `TilesOfSqDvd2207` / `BinaryComparator2207`、
`GridTiles220InjectiveSmallCore7` /
`GridTiles220NonInjectiveSmallCore7`、221 五案核心
（`Triple/OneType/TwoType/ThreeType/NoneType221Core7`）。
门槛线不动不写；已有文件不改，只新建本文件。

## 本文件结果

1. **219 公共轴平面匹配**（§1）：无中心 + 纯顶-free ⇒ 三对型
   不全出现（2B 已证），缺席型决定**全局**公共轴：每立方在
   公共轴顶位单射、另一轴顶位恒定、基数 `≤` 公共素数
   （219 §1 的全局形，强于逐立方 `PlanarCube`）。模态立方核心
   缩到带公共轴数据的 `Modal219CubeCore8`；单点核心带臂下界
   `ℓ-1 ≤ armTot`、`N ≥ (p-1)+(q-1)+(r-1)` 与
   `N = pqr ⇒ X` 显式铺砌数据。模态支撑本体（offblock 消失）
   仍未证。
2. **220 比较剩余支精细化**（§2）：大立方支带见证立方
   `q ≤ |cube| ≤ cubeBound`、`q = 2 ∨ q = 3 ∨ q` 非最大、
   `q ≥ 5` 时见证立方平面。`q² ∣ N` 支按 `q` 序位/二元性
   分五型：`q = 2`、`q = 3`、奇轴 `q` 最小、奇轴 `q` 中间
   （**精确** `N = prq²` 且每立方恰 `q` 点）、二元例外
   （`N = rq²t`/`pq²t` 型与 `t` 界；二元中间型 `t ≤ 2`，
   `t = 2` 时每立方恰 `q` 点）。二元比较支：内投影 ⇒
   `PureTopQ Y ∧ 2pr ∣ N`；无纯顶 `q` 支带比较点组/例外孔洞
   二分；大立方支带对型/三重型见证。
3. **220 小 `k ≥ 2` 网格**（§3）：单射层带每立方顶 `p`、顶 `r`
   单射 + 顶 `q` 逐切片恒定 + `N = kpqr` + `k = p`/`k = r`
   时顶位满射；非单射层带 `k ≤ cubeBound` + `N = kpqr`。
   `k = 1` 只剩 `Y` 侧（7C 已证 `X` 显式铺砌）。
4. **221 五案带结构/算术数据缩减**（§4）：三重型带
   `pa,qb,rc < N`（特征值分子界）与每立方三顶单射；恰一对型
   带活跃轴对平面匹配 + 立方 `≤ min` 活跃素数 + mask 分子界；
   恰二对型带公共轴平面匹配 + 立方 `≤` 公共素数 +
   共素数参数化（如 `qb = rc ⇒ ∃t>0, b = rt ∧ c = qt`）；
   三对型带 `pa₀ = qa₁ = ra₂ = 60` 与每立方两两恰差两轴；
   无对型带臂下界、`N ≥ min + (p-1)+(q-1)+(r-1)` 与
   `N = pqr ⇒ X` 显式铺砌数据。

无 sorry / 占位 / 改命题；剩余核心均为显式 `Prop` 且蕴含真证。
含 2 真调用例见文末。构建：`lake build PaqBRC.SquareBatch8C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch8C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 219 公共轴平面匹配与模态核心缩减

219 §1：无中心 ⇒ 无三重型、三对型不全出现；缺席型
`{1,2}`/`{0,2}`/`{0,1}` 分别给出全局公共轴 `p`/`q`/`r`：
每立方公共轴顶位单射、另一轴顶位恒定（平面匹配），
基数不超过公共素数。 -/

/-- 无中心纯顶-free：同立方异点顶位恰差两轴。 -/
theorem cube_diffTwo_of_centerless (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {a b c : ℕ} {x x' : Sq p q r}
    (hx : x ∈ cube X a b c) (hx' : x' ∈ cube X a b c) (hne : x ≠ x') :
    (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
    (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
    (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x') := by
  rcases SquareBatch6C.cube_top_diff_cases hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hx hx' hne with h | htriple
  · exact h
  · obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    exact absurd ⟨x, hxX, x', hx'X, by rw [hx1, hx'1],
      by rw [hx2, hx'2], by rw [hx3, hx'3],
      htriple.1, htriple.2.1, htriple.2.2⟩
      (SquareBatch6C.not_triple_of_centerless hp hq hr hpq hpr hqr hs
        hY hcenter)

/-- 缺席型 `{1,2}` ⇒ 每立方公共轴 `p` 平面匹配、基数 `≤ p`。 -/
theorem commonP_planar_of_not12 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x') ∧
    ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∨
     (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
    (cube X a b c).card ≤ p := by
  obtain ⟨hinj, hconst⟩ := SquareBatch4C.planar_of_absent
    (C := cube X a b c) (f := topP) (g := topQ) (h := topR)
    (fun x hx x' hx' hne => cube_diffTwo_of_centerless hp hq hr hpq
      hpr hqr hs hY hcenter hnoP hnoQ hnoR hx hx' hne)
    (by
      rintro ⟨x, hx, x', hx', hQ, hR, hP⟩
      apply hnot12
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
  refine ⟨hinj, hconst, SquareBatch7C.card_cube_le_of_injOn hinj
    (fun x _ => topP_lt hp.pos x)⟩

/-- 缺席型 `{0,2}` ⇒ 每立方公共轴 `q` 平面匹配、基数 `≤ q`。 -/
theorem commonQ_planar_of_not02 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnot02 : ¬ SquareBatch4C.PairType02 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topQ x ≠ topQ x') ∧
    ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
     (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
    (cube X a b c).card ≤ q := by
  obtain ⟨hinj, hconst⟩ := SquareBatch4C.planar_of_absent
    (C := cube X a b c) (f := topQ) (g := topP) (h := topR)
    (fun x hx x' hx' hne => by
      rcases cube_diffTwo_of_centerless hp hq hr hpq hpr hqr hs hY
          hcenter hnoP hnoQ hnoR hx hx' hne with
        ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h3, h1⟩))
    (by
      rintro ⟨x, hx, x', hx', hP, hR, hQ⟩
      apply hnot02
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
  refine ⟨hinj, hconst, SquareBatch7C.card_cube_le_of_injOn hinj
    (fun x _ => topQ_lt hq.pos x)⟩

/-- 缺席型 `{0,1}` ⇒ 每立方公共轴 `r` 平面匹配、基数 `≤ r`。 -/
theorem commonR_planar_of_not01 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnot01 : ¬ SquareBatch4C.PairType01 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topR x ≠ topR x') ∧
    ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
     (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x')) ∧
    (cube X a b c).card ≤ r := by
  obtain ⟨hinj, hconst⟩ := SquareBatch4C.planar_of_absent
    (C := cube X a b c) (f := topR) (g := topP) (h := topQ)
    (fun x hx x' hx' hne => by
      rcases cube_diffTwo_of_centerless hp hq hr hpq hpr hqr hs hY
          hcenter hnoP hnoQ hnoR hx hx' hne with
        ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h3, h1, h2⟩
      · exact Or.inr (Or.inl ⟨h3, h2, h1⟩))
    (by
      rintro ⟨x, hx, x', hx', hP, hQ, hR⟩
      apply hnot01
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
  refine ⟨hinj, hconst, SquareBatch7C.card_cube_le_of_injOn hinj
    (fun x _ => topR_lt hr.pos x)⟩

/-- **219 全局公共轴**：无中心纯顶-free ⇒ 某轴为全局公共轴，
每立方在该轴顶位单射、另一轴恒定、基数 `≤` 该素数。 -/
theorem centerless_common_axis (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X) :
    (¬ SquareBatch4C.PairType12 X ∧ ∀ a b c : ℕ,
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
      (cube X a b c).card ≤ r) := by
  by_cases h12 : SquareBatch4C.PairType12 X
  · by_cases h02 : SquareBatch4C.PairType02 X
    · have hnot01 : ¬ SquareBatch4C.PairType01 X := fun h01 =>
        SquareBatch2B.centerless_not_all_pair_types hp hq hr hpq hpr
          hqr hs hY hcenter h01 h02 h12
      exact Or.inr (Or.inr ⟨hnot01, fun a b c =>
        commonR_planar_of_not01 hp hq hr hpq hpr hqr hs hY hcenter
          hnoP hnoQ hnoR hnot01 a b c⟩)
    · exact Or.inr (Or.inl ⟨h02, fun a b c =>
        commonQ_planar_of_not02 hp hq hr hpq hpr hqr hs hY hcenter
          hnoP hnoQ hnoR h02 a b c⟩)
  · exact Or.inl ⟨h12, fun a b c =>
      commonP_planar_of_not12 hp hq hr hpq hpr hqr hs hY hcenter
        hnoP hnoQ hnoR h12 a b c⟩

/-- 满射计数下界：`f` 在 `S` 上取遍 `[0,ℓ) \ {0}` ⇒
`ℓ - 1 ≤ |S|`。 -/
theorem sub_one_le_card_of_surj {ι : Type*} {S : Finset ι} {f : ι → ℕ}
    {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hsurj : ∀ a < ℓ, a ≠ 0 → ∃ x ∈ S, f x = a)
    (hlt : ∀ x ∈ S, f x < ℓ) :
    ℓ - 1 ≤ S.card := by
  classical
  have himg : (range ℓ).erase 0 ⊆ S.image f := by
    intro a ha
    rw [mem_erase, mem_range] at ha
    obtain ⟨x, hxS, hfx⟩ := hsurj a ha.2 ha.1
    exact mem_image.mpr ⟨x, hxS, hfx⟩
  have h1 : ((range ℓ).erase 0).card ≤ (S.image f).card :=
    card_le_card himg
  have h2 : (S.image f).card ≤ S.card := card_image_le
  rw [card_erase_of_mem (mem_range.mpr hℓ), card_range] at h1
  omega

/-- 臂下界：完整星形每臂 `armTot ≥ ℓ - 1`。 -/
theorem armTot_lower_bounds (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {Y : Finset (Sq p q r)} (hY : FullLowStar Y) :
    p - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 0 ∧
    q - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 1 ∧
    r - 1 ≤ SquareStar.armTot (Y.image SquareStar.ePt) 2 := by
  obtain ⟨-, hP, hQ, hR⟩ := hY
  refine ⟨?_, ?_, ?_⟩
  · rw [SquareBatch2B.armTot_image_ePt_zero]
    apply sub_one_le_card_of_surj hp.pos _ (fun y hy =>
      lowP_lt hp.pos y)
    intro a ha ha0
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := hP a ha ha0
    exact ⟨y, mem_filter.mpr ⟨hy, hy2, hy3, by rw [hy1]; exact ha0⟩,
      hy1⟩
  · rw [SquareBatch2B.armTot_image_ePt_one]
    apply sub_one_le_card_of_surj hq.pos _ (fun y hy =>
      lowQ_lt hq.pos y)
    intro b hb hb0
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := hQ b hb hb0
    exact ⟨y, mem_filter.mpr ⟨hy, hy1, hy3, by rw [hy2]; exact hb0⟩,
      hy2⟩
  · rw [SquareBatch2B.armTot_image_ePt_two]
    apply sub_one_le_card_of_surj hr.pos _ (fun y hy =>
      lowR_lt hr.pos y)
    intro c hc hc0
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := hR c hc hc0
    exact ⟨y, mem_filter.mpr ⟨hy, hy1, hy2, by rw [hy3]; exact hc0⟩,
      hy3⟩


/-- 三重指示求和：单点指示在低位网格上求和为 `1`。 -/
theorem sum_indicator_cube {a b c : ℕ} (ha : a < p) (hb : b < q)
    (hc : c < r) :
    (∑ a' ∈ range p, ∑ b' ∈ range q, ∑ c' ∈ range r,
      (if a' = a ∧ b' = b ∧ c' = c then 1 else 0)) = 1 := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · rw [if_pos ⟨rfl, rfl, rfl⟩]
      · intro c' _ hc'ne
        rw [if_neg (fun h => hc'ne h.2.2)]
      · intro hc_not
        exact absurd (mem_range.mpr hc) hc_not
    · intro b' _ hb'ne
      apply Finset.sum_eq_zero
      intro c' _
      rw [if_neg (fun h => hb'ne h.2.1)]
    · intro hb_not
      exact absurd (mem_range.mpr hb) hb_not
  · intro a' _ ha'ne
    apply Finset.sum_eq_zero
    intro b' _
    apply Finset.sum_eq_zero
    intro c' _
    rw [if_neg (fun h => ha'ne h.1)]
  · intro ha_not
    exact absurd (mem_range.mpr ha) ha_not

/-- 全单点立方 + `N = pqr` ⇒ 每立方恰一点。 -/
theorem cube_eq_one_of_singleton_card_eq {X : Finset (Sq p q r)}
    (hle : ∀ a b c : ℕ, (cube X a b c).card ≤ 1)
    (hN : X.card = p * q * r) :
    ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1 := by
  intro a ha b hb c hc
  by_contra hne
  have hlt : (cube X a b c).card < 1 := by
    have := hle a b c
    omega
  have hsum := SquareBatch6C.card_eq_sum_cube X
  have hsplit : (∑ a' ∈ range p, ∑ b' ∈ range q, ∑ c' ∈ range r,
        (cube X a' b' c').card) + 1 ≤
      ∑ _a' ∈ range p, ∑ _b' ∈ range q, ∑ _c' ∈ range r, 1 := by
    have hterm : ∀ a' ∈ range p, ∀ b' ∈ range q, ∀ c' ∈ range r,
        (cube X a' b' c').card +
          (if a' = a ∧ b' = b ∧ c' = c then 1 else 0) ≤ 1 := by
      intro a' _ b' _ c' _
      by_cases hcond : a' = a ∧ b' = b ∧ c' = c
      · obtain ⟨rfl, rfl, rfl⟩ := hcond
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        omega
      · rw [if_neg hcond, add_zero]
        exact hle a' b' c'
    calc (∑ a' ∈ range p, ∑ b' ∈ range q, ∑ c' ∈ range r,
            (cube X a' b' c').card) + 1
        = ∑ a' ∈ range p, ∑ b' ∈ range q, ∑ c' ∈ range r,
            ((cube X a' b' c').card +
              (if a' = a ∧ b' = b ∧ c' = c then 1 else 0)) := by
          simp only [Finset.sum_add_distrib]
          rw [sum_indicator_cube ha hb hc]
      _ ≤ ∑ _a' ∈ range p, ∑ _b' ∈ range q, ∑ _c' ∈ range r, 1 :=
          sum_le_sum (fun a' ha' => sum_le_sum (fun b' hb' =>
            sum_le_sum (fun c' hc' => hterm a' ha' b' hb' c' hc')))
  have hconst : (∑ _a' ∈ range p, ∑ _b' ∈ range q, ∑ _c' ∈ range r,
      1) = p * q * r := by
    simp only [Finset.sum_const, card_range, smul_eq_mul, mul_one]
    ring
  omega

/-- **219 立方模态核心（第八批带公共轴数据版，未证）**：
在 7C 核心假设外带全局公共轴平面匹配数据；剩余本体 =
219 §2 offblock 消失 + 局部压缩特征向量。 -/
def Modal219CubeCore8 : Prop :=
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
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带公共轴数据核心 ⇒ 7C 立方模态核心。 -/
theorem modal219CubeCore7_of_core8 (hcore : Modal219CubeCore8) :
    SquareBatch7C.Modal219CubeCore7 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hcube hpair hdata
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hcube hpair hdata
    (centerless_common_axis hp hq hr hpq hpr hqr hs hY hcenter hnoP
      hnoQ hnoR)

/-- **219 单点模态核心（第八批带数据版，未证）**：带臂下界、
`N` 下界与 `N = pqr` 时 `X` 显式铺砌数据；剩余本体 =
219 §3 直线分量对角标量特征向量。 -/
def Modal219SingletonCore8 : Prop :=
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
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 带数据核心 ⇒ 7C 单点模态核心。 -/
theorem modal219SingletonCore7_of_core8
    (hcore : Modal219SingletonCore8) :
    SquareBatch7C.Modal219SingletonCore7 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hle h01 h02 h12 hNle hpart
  obtain ⟨harm0, harm1, harm2⟩ := armTot_lower_bounds hp hq hr hY
  have hNlower : (p - 1) + (q - 1) + (r - 1) ≤ X.card := by
    have hYcard : Y.card = X.card := hs.card_eq.symm
    omega
  have htiles : X.card < p * q * r ∨ SquareMissing.TilesG X := by
    by_cases hEq : X.card = p * q * r
    · exact Or.inr (SquareBatch7C.tilesG_of_grid_one
        (cube_eq_one_of_singleton_card_eq hle hEq))
    · exact Or.inl (lt_of_le_of_ne hNle hEq)
  exact hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
    hplanar hle h01 h02 h12 hNle hpart harm0 harm1 harm2 hNlower
    htiles

/-! ## 2. 220 比较剩余支精细化

220 §1：`q` 最大且 `≥ 5` 支 7C 已真空关闭。剩余支按
`q` 序位与二元性精细化：大立方见证、中间轴精确计数、
二元例外参数化、二元孔洞内投影的纯满比较。 -/

/-- 素数三分：`2`、`3` 或 `≥ 5`。 -/
theorem prime_eq_two_or_three_or_ge_five {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ = 2 ∨ ℓ = 3 ∨ 5 ≤ ℓ := by
  rcases lt_or_ge ℓ 5 with h | h
  · have h2 := hℓ.two_le
    interval_cases ℓ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · norm_num at hℓ
  · exact Or.inr (Or.inr h)

/-- 每立方 `≤ k` 且 `N = k·pqr` ⇒ 每立方恰 `k`。 -/
theorem cube_eq_of_le_card_eq {X : Finset (Sq p q r)} {k : ℕ}
    (hle : ∀ a b c : ℕ, (cube X a b c).card ≤ k)
    (hN : X.card = k * (p * q * r)) :
    ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k := by
  intro a ha b hb c hc
  by_contra hne
  have hlt : (cube X a b c).card < k := lt_of_le_of_ne (hle a b c) hne
  have hsum := SquareBatch6C.card_eq_sum_cube X
  have hsplit : (∑ a' ∈ range p, ∑ b' ∈ range q, ∑ c' ∈ range r,
        (cube X a' b' c').card) + 1 ≤
      ∑ _a' ∈ range p, ∑ _b' ∈ range q, ∑ _c' ∈ range r, k := by
    have hterm : ∀ a' ∈ range p, ∀ b' ∈ range q, ∀ c' ∈ range r,
        (cube X a' b' c').card +
          (if a' = a ∧ b' = b ∧ c' = c then 1 else 0) ≤ k := by
      intro a' _ b' _ c' _
      by_cases hcond : a' = a ∧ b' = b ∧ c' = c
      · obtain ⟨rfl, rfl, rfl⟩ := hcond
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        omega
      · rw [if_neg hcond, add_zero]
        exact hle a' b' c'
    calc (∑ a' ∈ range p, ∑ b' ∈ range q, ∑ c' ∈ range r,
            (cube X a' b' c').card) + 1
        = ∑ a' ∈ range p, ∑ b' ∈ range q, ∑ c' ∈ range r,
            ((cube X a' b' c').card +
              (if a' = a ∧ b' = b ∧ c' = c then 1 else 0)) := by
          simp only [Finset.sum_add_distrib]
          rw [sum_indicator_cube ha hb hc]
      _ ≤ ∑ _a' ∈ range p, ∑ _b' ∈ range q, ∑ _c' ∈ range r, k :=
          sum_le_sum (fun a' ha' => sum_le_sum (fun b' hb' =>
            sum_le_sum (fun c' hc' => hterm a' ha' b' hb' c' hc')))
  have hconst : (∑ _a' ∈ range p, ∑ _b' ∈ range q, ∑ _c' ∈ range r,
      k) = k * (p * q * r) := by
    simp only [Finset.sum_const, card_range, smul_eq_mul]
    ring
  omega

/-- 立方 `≥ 2` + 纯顶-free ⇒ 某对型或三重型出现。 -/
theorem pair_or_triple_of_cube_ge_two (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {a b c : ℕ} (hcube : 2 ≤ (cube X a b c).card) :
    SquareBatch4C.PairType01 X ∨ SquareBatch4C.PairType02 X ∨
    SquareBatch4C.PairType12 X ∨ SquareBatch4C.TripleType X := by
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp hcube
  obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
  have hlow : lowP x = lowP x' ∧ lowQ x = lowQ x' ∧ lowR x = lowR x' :=
    ⟨by rw [hx1, hx'1], by rw [hx2, hx'2], by rw [hx3, hx'3]⟩
  rcases SquareBatch6C.cube_top_diff_cases hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hx hx' hne with hdiff | htriple
  · rcases hdiff with ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
    · have h1' : topP x ≠ topP x' := h1
      have h2' : topQ x ≠ topQ x' := h2
      have h3' : topR x = topR x' := h3
      exact Or.inl ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, by
        ext i
        fin_cases i <;>
          simp [SquareBatch2B.mem_topDiffSet, h1', h2', h3']⟩
    · have h1' : topP x ≠ topP x' := h1
      have h2' : topQ x = topQ x' := h2
      have h3' : topR x ≠ topR x' := h3
      exact Or.inr (Or.inl ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1,
        hlow.2.2, by
          ext i
          fin_cases i <;>
            simp [SquareBatch2B.mem_topDiffSet, h1', h2', h3']⟩)
    · have h1' : topP x = topP x' := h1
      have h2' : topQ x ≠ topQ x' := h2
      have h3' : topR x ≠ topR x' := h3
      exact Or.inr (Or.inr (Or.inl ⟨x, hxX, x', hx'X, hlow.1,
        hlow.2.1, hlow.2.2, by
          ext i
          fin_cases i <;>
            simp [SquareBatch2B.mem_topDiffSet, h1', h2', h3']⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1,
      hlow.2.2, htriple.1, htriple.2.1, htriple.2.2⟩))

/-- **220 大立方核心（第八批精细版，未证）**：带见证立方
`q ≤ |cube| ≤ cubeBound`、`q` 非最大（或 `q ∈ {2,3}`）、
`q ≥ 5` 时见证立方平面或三重型数据。 -/
def TilesOfBigCube2208 : Prop :=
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 精细版 ⇒ 7C 大立方核心。 -/
theorem tilesOfBigCube2207_of_core8 (hcore : TilesOfBigCube2208) :
    SquareBatch7C.TilesOfBigCube2207 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hbig hnotlarge hbound
  have hqcase : q = 2 ∨ q = 3 ∨ (5 ≤ q ∧ (q < p ∨ q < r)) := by
    rcases prime_eq_two_or_three_or_ge_five hq with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      by_contra hcon
      push_neg at hcon
      exact hnotlarge ⟨h, lt_of_le_of_ne hcon.1 hpq,
        lt_of_le_of_ne hcon.2 (Ne.symm hqr)⟩
  obtain ⟨a, b, c, hge⟩ : ∃ a b c, q ≤ (cube X a b c).card := by
    by_contra hcon
    push_neg at hcon
    exact hbig (fun a b c => hcon a b c)
  have hle : (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r :=
    SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR a b c
  have hplanar : 5 ≤ q → SquareBatch4C.PlanarCube (cube X a b c) ∨
      SquareBatch4C.TripleType X := by
    intro hq5
    by_cases htriple : SquareBatch4C.TripleType X
    · exact Or.inr htriple
    · have hnotriple : ∀ x ∈ X, ∀ x' ∈ X,
          lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
          ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x ≠ topR x') :=
        fun x hx x' hx' hl1 hl2 hl3 ht =>
          htriple ⟨x, hx, x', hx', hl1, hl2, hl3, ht.1, ht.2.1, ht.2.2⟩
      rcases SquareBatch6C.cube_planar_or_card_le_four hp hq hr hpq
          hpr hqr hs hY hnoP hnoQ hnoR hnotriple a b c with h | h
      · exact Or.inl h
      · omega
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hbig
    hnotlarge hbound hqcase ⟨a, b, c, hge, hle, hplanar⟩

/-- 奇轴整除 + `q² ∣ N` ⇒ `prq² ∣ N`。 -/
theorem pr_sq_dvd_of_odd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {N : ℕ}
    (hpdvd : p ∣ N) (hrdvd : r ∣ N) (hqdvd : q ^ 2 ∣ N) :
    p * r * q ^ 2 ∣ N := by
  have hcop1 : Nat.Coprime (p * r) (q ^ 2) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp hq).mpr hpq))
      (Nat.Coprime.pow_right 2
        ((Nat.coprime_primes hr hq).mpr (fun e => hqr e.symm)))
  have hpr_dvd : p * r ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes hp hr).mpr hpr) hpdvd hrdvd
  exact hcop1.mul_dvd_of_dvd_of_dvd hpr_dvd hqdvd

/-- **220 `q² ∣ N` 核心（第八批精细版，未证）**：按 `q`
序位/二元性分五型；奇轴中间型精确 `N = prq²`、每立方
恰 `q` 点，二元中间型 `t ≤ 2`。 -/
def TilesOfSqDvd2208 : Prop :=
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 精细版 ⇒ 7C `q² ∣ N` 核心。 -/
theorem tilesOfSqDvd2207_of_core8 (hcore : TilesOfSqDvd2208) :
    SquareBatch7C.TilesOfSqDvd2207 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hqdvd hnotlarge hpdvd hrdvd hbound
  have hXcopy := hX
  obtain ⟨x0, hx0, -⟩ := hXcopy
  have hNpos : 0 < X.card := card_pos.mpr ⟨x0, hx0⟩
  have hcase : q = 2 ∨ q = 3 ∨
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
          (cube X a b c).card = q)) := by
    rcases prime_eq_two_or_three_or_ge_five hq with hq2 | hq3 | hq5
    · exact Or.inl hq2
    · exact Or.inr (Or.inl hq3)
    by_cases hp2 : p = 2
    · have hr2 : r ≠ 2 := fun e => hpr (by rw [hp2, e])
      have hdvd : r * q ^ 2 ∣ X.card := by
        have hcop : Nat.Coprime r (q ^ 2) :=
          Nat.Coprime.pow_right 2
            ((Nat.coprime_primes hr hq).mpr (fun e => hqr e.symm))
        exact hcop.mul_dvd_of_dvd_of_dvd (hrdvd hr2) hqdvd
      obtain ⟨t, ht⟩ := hdvd
      rcases lt_or_gt_of_ne hqr with hqr' | hrq
      · -- q < r：二元中间型，cubeBound = q
        have hB : SquareBatch7C.cubeBound p q r = q := by
          unfold SquareBatch7C.cubeBound
          omega
        have ht2 : t ≤ 2 := by
          have hmul : r * q ^ 2 * t ≤ r * q ^ 2 * 2 := by
            calc r * q ^ 2 * t = X.card := ht.symm
              _ ≤ SquareBatch7C.cubeBound p q r * (p * q * r) := hbound
              _ = r * q ^ 2 * 2 := by rw [hB, hp2]; ring
          exact Nat.le_of_mul_le_mul_left hmul
            (Nat.mul_pos hr.pos (pow_pos hq.pos 2))
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hq5, hp2, hqr', t, ht2, ht, ?_⟩))))))
        intro ht2eq
        apply cube_eq_of_le_card_eq (k := q)
        · intro a b c
          have h := SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq
            hpr hqr hs hY hnoP hnoQ hnoR a b c
          rwa [hB] at h
        · rw [ht, ht2eq, hp2]; ring
      · -- r < q：二元最大型
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hq5, hp2, hrq, t, ht, ?_⟩))))
        have hmul : q * r * (q * t) ≤
            q * r * (2 * SquareBatch7C.cubeBound p q r) := by
          calc q * r * (q * t) = X.card := by rw [ht]; ring
            _ ≤ SquareBatch7C.cubeBound p q r * (p * q * r) := hbound
            _ = q * r * (2 * SquareBatch7C.cubeBound p q r) := by
                rw [hp2]; ring
        exact Nat.le_of_mul_le_mul_left hmul
          (Nat.mul_pos hq.pos hr.pos)
    by_cases hr2 : r = 2
    · have hdvd : p * q ^ 2 ∣ X.card := by
        have hcop : Nat.Coprime p (q ^ 2) :=
          Nat.Coprime.pow_right 2
            ((Nat.coprime_primes hp hq).mpr hpq)
        exact hcop.mul_dvd_of_dvd_of_dvd (hpdvd hp2) hqdvd
      obtain ⟨t, ht⟩ := hdvd
      rcases lt_or_gt_of_ne (Ne.symm hpq) with hqp | hpq'
      · -- q < p：二元中间型（r = 2）
        have hB : SquareBatch7C.cubeBound p q r = q := by
          unfold SquareBatch7C.cubeBound
          omega
        have ht2 : t ≤ 2 := by
          have hmul : p * q ^ 2 * t ≤ p * q ^ 2 * 2 := by
            calc p * q ^ 2 * t = X.card := ht.symm
              _ ≤ SquareBatch7C.cubeBound p q r * (p * q * r) := hbound
              _ = p * q ^ 2 * 2 := by rw [hB, hr2]; ring
          exact Nat.le_of_mul_le_mul_left hmul
            (Nat.mul_pos hp.pos (pow_pos hq.pos 2))
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨hq5, hr2, hqp, t, ht2, ht, ?_⟩))))))
        intro ht2eq
        apply cube_eq_of_le_card_eq (k := q)
        · intro a b c
          have h := SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq
            hpr hqr hs hY hnoP hnoQ hnoR a b c
          rwa [hB] at h
        · rw [ht, ht2eq, hr2]; ring
      · -- p < q：二元最大型（r = 2）
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hq5, hr2, hpq', t, ht, ?_⟩)))))
        have hmul : q * p * (q * t) ≤
            q * p * (2 * SquareBatch7C.cubeBound p q r) := by
          calc q * p * (q * t) = X.card := by rw [ht]; ring
            _ ≤ SquareBatch7C.cubeBound p q r * (p * q * r) := hbound
            _ = q * p * (2 * SquareBatch7C.cubeBound p q r) := by
                rw [hr2]; ring
        exact Nat.le_of_mul_le_mul_left hmul
          (Nat.mul_pos hq.pos hp.pos)
    · -- p, r 皆奇
      have hdvd : p * r * q ^ 2 ∣ X.card :=
        pr_sq_dvd_of_odd hp hq hr hpq hpr hqr (hpdvd hp2) (hrdvd hr2)
          hqdvd
      rcases lt_or_gt_of_ne hpq with hpq' | hqp <;>
        rcases lt_or_gt_of_ne hqr with hrq | hqr'
      · -- p < q < r：中间型精确
        have hB : SquareBatch7C.cubeBound p q r = q := by
          unfold SquareBatch7C.cubeBound
          omega
        have hN : X.card = p * r * q ^ 2 := by
          apply le_antisymm _ (Nat.le_of_dvd hNpos hdvd)
          calc X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) :=
                hbound
            _ = p * r * q ^ 2 := by rw [hB]; ring
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hq5, hp2, hr2, Or.inl ⟨hpq', hrq⟩, hN,
            cube_eq_of_le_card_eq (k := q)
              (fun a b c => by
                have h := SquareBatch7C.cube_card_le_cubeBound hp hq
                  hr hpq hpr hqr hs hY hnoP hnoQ hnoR a b c
                rwa [hB] at h)
              (by rw [hN]; ring)⟩)))
      · -- p < q, r < q：奇轴最大型，与假设矛盾
        exact absurd ⟨hq5, hpq', hqr', hp2, hr2⟩ hnotlarge
      · -- q 最小
        exact Or.inr (Or.inr (Or.inl
          ⟨hq5, hp2, hr2, hqp, hrq, hdvd⟩))
      · -- r < q < p：中间型精确
        have hB : SquareBatch7C.cubeBound p q r = q := by
          unfold SquareBatch7C.cubeBound
          omega
        have hN : X.card = p * r * q ^ 2 := by
          apply le_antisymm _ (Nat.le_of_dvd hNpos hdvd)
          calc X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r) :=
                hbound
            _ = p * r * q ^ 2 := by rw [hB]; ring
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hq5, hp2, hr2, Or.inr ⟨hqr', hqp⟩, hN,
            cube_eq_of_le_card_eq (k := q)
              (fun a b c => by
                have h := SquareBatch7C.cube_card_le_cubeBound hp hq
                  hr hpq hpr hqr hs hY hnoP hnoQ hnoR a b c
                rwa [hB] at h)
              (by rw [hN]; ring)⟩)))
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hqdvd
    hnotlarge hpdvd hrdvd hbound hcase

/-- 内投影 ⇒ 纯满 `q` 比较对（其余坐标全同、低位 `q` 不同）。 -/
theorem pureFullQ_of_inside (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X Y : Finset (Sq p q r)}
    {R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hinside : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
      ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) :
    ∃ y ∈ Y, ∃ z ∈ Y, y.1 = z.1 ∧ y.2.2 = z.2.2 ∧
      lowQ y ≠ lowQ z := by
  obtain ⟨y, hy, hyP, hyQ, hyR, z, hzRmem, hzP, hzRtop⟩ := hinside
  have hzY : z ∈ Y := (mem_filter.mp (hR hzRmem)).1
  obtain ⟨-, hzlow⟩ := mem_filter.mp (hR hzRmem)
  refine ⟨y, hy, z, hzY, ?_, ?_, ?_⟩
  · rw [coordP_eq_cast y, coordP_eq_cast z, hyP, hzlow.1, ← hzP]
  · rw [coordR_eq_cast y, coordR_eq_cast z, hyR, hzlow.2.2, ← hzRtop]
  · rw [hzlow.2.1]
    exact hyQ

/-- **220 二元比较核心（第八批精细版，未证）**：内投影带
纯满 `q` 比较 + 奇轴整除 + （纯顶 `q` ⇒ `4 ∣ N`）；例外
孔洞带唯一臂顶标签的十字形；大立方带对型/三重型见证；
无纯顶 `q` 带孔洞三分。 -/
def BinaryComparator2208 : Prop :=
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

/-- 精细版 ⇒ 7C 二元比较核心。 -/
theorem binaryComparator2207_of_core8 (hcore : BinaryComparator2208) :
    SquareBatch7C.BinaryComparator2207 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    L R hL hR hdisj hunion hline hfree htop hRne hq2 hdisj7
  have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
  have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
  obtain ⟨hpdvd, -, hrdvd⟩ := SquareBatch7C.dvd_card_odd_of_residual
    hp hq hr hpq hpr hqr hs hX hL hR hdisj hunion hline hfree hRne
  have hinside_data : (∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧
        lowR y = 0 ∧ ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) →
      (∃ y ∈ Y, ∃ z ∈ Y, y.1 = z.1 ∧ y.2.2 = z.2.2 ∧
        lowQ y ≠ lowQ z) ∧ p ∣ X.card ∧ r ∣ X.card ∧
        (PureTopQ Y → 4 ∣ X.card) := by
    intro hinside
    obtain ⟨y, hy, z, hz, h1, h2, hlow⟩ :=
      pureFullQ_of_inside (X := X) hp hq hr hR hinside
    refine ⟨⟨y, hy, z, hz, h1, h2, hlow⟩, hpdvd hp2, hrdvd hr2,
      fun hPure => ?_⟩
    have h := SquareBatch5C.sq_dvd_card_of_pureTopQ_fullQ hq hs hPure
      hy hz h1 h2 hlow
    rw [show q ^ 2 = 4 by simp [hq2]] at h
    exact h
  have hexc_data : ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 →
        lowR y = 0 → ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
        topP y = topP y' ∧ topR y = topR y')) →
      ∃ u v : ℕ,
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          topP y = u ∧ topR y = v) ∧
        (∀ z ∈ R, topP z ≠ u ∨ topR z ≠ v) ∧
        (∀ z ∈ R, topP z = u ∨ topR z = v) := by
    rintro ⟨h1, h2, h3⟩
    obtain ⟨y0, hy0, hy0P, hy0Q, hy0R⟩ := hY.2.2.1 1 (by omega)
      (by norm_num)
    have hy0Q' : lowQ y0 ≠ 0 := by rw [hy0Q]; norm_num
    refine ⟨topP y0, topR y0, fun y hy hyP hyQ hyR =>
      h3 y hy hyP hyQ hyR y0 hy0 hy0P hy0Q' hy0R,
      fun z hz => h1 y0 hy0 hy0P hy0Q' hy0R z hz,
      fun z hz => h2 y0 hy0 hy0P hy0Q' hy0R z hz⟩
  apply hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR L R hL hR
    hdisj hunion hline hfree htop hRne hq2
  rcases hdisj7 with hinside | hexc | hbig | hnoPure
  · exact Or.inl ⟨hinside, hinside_data hinside⟩
  · exact Or.inr (Or.inl ⟨hexc.1, hexc.2.1, hexc.2.2,
      hexc_data hexc⟩)
  · obtain ⟨a, b, c, hge⟩ : ∃ a b c, 2 ≤ (cube X a b c).card := by
      by_contra hcon
      push_neg at hcon
      apply hbig
      intro a b c
      have hlt := hcon a b c
      omega
    exact Or.inr (Or.inr (Or.inl ⟨hbig, a, b, c, hge,
      SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq hpr hqr hs hY
        hnoP hnoQ hnoR a b c,
      pair_or_triple_of_cube_ge_two hp hq hr hpq hpr hqr hs hY hnoP
        hnoQ hnoR hge⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hnoPure,
      SquareBatch7C.binary220_hole_trichotomy hp hq hr hpq hpr hqr hs
        hX hL hR hdisj hunion hline hfree hRne hq2⟩))

/-- **220 比较供给（第八批组装）**：三精细核心 ⇒
`Grid220ComparatorSupply`（经 7C 组装）。 -/
theorem grid220ComparatorSupply_of_cores8
    (hdiv : TilesOfSqDvd2208) (hbig : TilesOfBigCube2208)
    (hbin : BinaryComparator2208) :
    SquareBatch5C.Grid220ComparatorSupply :=
  SquareBatch7C.grid220ComparatorSupply_of_cores7
    (tilesOfSqDvd2207_of_core8 hdiv) (tilesOfBigCube2207_of_core8 hbig)
    (binaryComparator2207_of_core8 hbin)

/-! ## 3. 220 小 k 网格：单射层结构与非单射层界

220 §2：单射层（顶 `q` 逐低位切片恒定）+ 无纯顶 `p`/`r`
⇒ 每立方顶 `p`、顶 `r` 皆单射（平面匹配，活跃轴 `p,r`），
`k ≤ min p r`（7C）；`k = p`/`k = r` 时相应顶位满射。
非单射层：`k ≤ cubeBound`。两层均带 `N = kpqr`。 -/

/-- 单射层 + 无纯顶 `p`/`r` ⇒ 每立方顶 `p`、顶 `r` 单射、
顶 `q` 恒定。 -/
theorem grid_cube_inj_of_injective (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    (hinj : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card)
    (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x') ∧
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topR x ≠ topR x') ∧
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') := by
  have htopQconst := SquareBatch6C.topQ_const_of_injective_layer hinj
  have htopQ : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      topQ x = topQ x' := by
    intro x hx x' hx'
    obtain ⟨hxX, -, hx2, -⟩ := mem_filter.mp hx
    obtain ⟨hx'X, -, hx'2, -⟩ := mem_filter.mp hx'
    by_cases hb : b < q
    · obtain ⟨j, -, hj⟩ := htopQconst b hb
      rw [hj x hxX hx2, hj x' hx'X hx'2]
    · -- b ≥ q 时立方为空（lowQ < q）
      exfalso
      exact hb (hx2 ▸ lowQ_lt hq.pos x)
  have htopP_inj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topP x ≠ topP x' := by
    intro x hx x' hx' hne htopP
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have htopQ' : topQ x = topQ x' := htopQ x hx x' hx'
    have htopR : topR x ≠ topR x' := by
      intro htopR
      exact hne (eq_of_low_top (by rw [hx1, hx'1]) htopP
        (by rw [hx2, hx'2]) htopQ' (by rw [hx3, hx'3]) htopR)
    exact hnoR ⟨x, hxX, x', hx'X,
      by rw [coordP_eq_cast x, coordP_eq_cast x', hx1, hx'1, htopP],
      by rw [coordQ_eq_cast x, coordQ_eq_cast x', hx2, hx'2, htopQ'],
      by rw [hx3, hx'3], htopR⟩
  have htopR_inj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topR x ≠ topR x' := by
    intro x hx x' hx' hne htopR
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have htopQ' : topQ x = topQ x' := htopQ x hx x' hx'
    have htopP : topP x ≠ topP x' := by
      intro htopP
      exact hne (eq_of_low_top (by rw [hx1, hx'1]) htopP
        (by rw [hx2, hx'2]) htopQ' (by rw [hx3, hx'3]) htopR)
    exact hnoP ⟨x, hxX, x', hx'X,
      by apply Prod.ext
         · rw [coordQ_eq_cast x, coordQ_eq_cast x', hx2, hx'2, htopQ']
         · rw [coordR_eq_cast x, coordR_eq_cast x', hx3, hx'3, htopR],
      by rw [hx1, hx'1], htopP⟩
  exact ⟨htopP_inj, htopR_inj, htopQ⟩

/-- 立方顶位单射 + 基数 = 轴素数 ⇒ 顶位满射。 -/
theorem top_surj_of_cube_card_eq {X : Finset (Sq p q r)}
    {a b c ℓ : ℕ} {f : Sq p q r → ℕ}
    (hinj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      f x ≠ f x')
    (hlt : ∀ x ∈ cube X a b c, f x < ℓ)
    (hcard : (cube X a b c).card = ℓ) :
    ∀ t < ℓ, ∃ x ∈ cube X a b c, f x = t := by
  classical
  intro t ht
  have himg_card : ((cube X a b c).image f).card = ℓ := by
    rw [card_image_of_injOn (fun x hx x' hx' hEq => by
      by_contra hne
      exact hinj x hx x' hx' hne hEq), hcard]
  have hsub : (cube X a b c).image f ⊆ range ℓ := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (hlt x hx)
  have heq : (cube X a b c).image f = range ℓ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, card_range])
  have htmem : t ∈ (cube X a b c).image f := by
    rw [heq]
    exact mem_range.mpr ht
  obtain ⟨x, hx, hfx⟩ := mem_image.mp htmem
  exact ⟨x, hx, hfx⟩

/-- **220 单射层小 k 核心（第八批精细版，未证）**：带每立方
平面匹配结构、`N = kpqr`、`k = p`/`k = r` 顶位满射数据；
`k = 1` 只剩 `Y` 侧，`k ≥ 2` 双岸 product 图/shear 本体。 -/
def GridTiles220InjectiveSmallCore8 : Prop :=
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
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 精细版 ⇒ 7C 单射层小 k 核心。 -/
theorem gridTiles220InjectiveSmallCore7_of_core8
    (hcore : GridTiles220InjectiveSmallCore8) :
    SquareBatch7C.GridTiles220InjectiveSmallCore7 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres k hk hgrid hd1 hd2 hd3 hinj hkmin
  have hstruct := fun a b c =>
    grid_cube_inj_of_injective hp hq hr hnoP hnoR hinj a b c
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k hk
    hgrid hd1 hd2 hd3 hinj hkmin
    (SquareBatch6C.card_eq_of_regularGrid hgrid) hstruct
    (fun hkp a ha b hb c hc t ht =>
      top_surj_of_cube_card_eq (hstruct a b c).1
        (fun x _ => topP_lt hp.pos x)
        (by rw [hgrid a ha b hb c hc, hkp]) t ht)
    (fun hkr a ha b hb c hc t ht =>
      top_surj_of_cube_card_eq (hstruct a b c).2.1
        (fun x _ => topR_lt hr.pos x)
        (by rw [hgrid a ha b hb c hc, hkr]) t ht)

/-- **220 非单射层小 k 核心（第八批精细版，未证）**：带
`N = kpqr`、`k ≤ cubeBound` 与非单射见证切片数据；
`k = 1` 只剩 `Y` 侧。 -/
def GridTiles220NonInjectiveSmallCore8 : Prop :=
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
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- 精细版 ⇒ 7C 非单射层小 k 核心。 -/
theorem gridTiles220NonInjectiveSmallCore7_of_core8
    (hcore : GridTiles220NonInjectiveSmallCore8) :
    SquareBatch7C.GridTiles220NonInjectiveSmallCore7 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres k hk hgrid hd1 hd2 hd3 hinj hwit
  have hkB : k ≤ SquareBatch7C.cubeBound p q r := by
    have h := SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq hpr
      hqr hs hY hnoP hnoQ hnoR 0 0 0
    rwa [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h
  exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k hk
    hgrid hd1 hd2 hd3 hinj hwit
    (SquareBatch6C.card_eq_of_regularGrid hgrid) hkB

/-! ## 4. 221 五案：结构与算术数据缩减

221 §1：三重型每立方三顶单射、mask 分子 `pa,qb,rc < N`
（局部压缩特征值 `ℓa_ℓ/N ∈ (0,1)` 的分子界）；三对型
`pa₀ = qa₁ = ra₂ = 60`、每立方两两恰差两轴。§§2–5：
恰一对型每立方活跃轴对匹配、基数 `≤ min` 活跃素数；
恰二对型公共轴平面匹配、基数 `≤` 公共素数、mask 方程
共素数参数化。无对型带臂下界与 `N = pqr ⇒ X` 铺砌。 -/

/-- 无三重型纯顶-free：同立方异点顶位恰差两轴。 -/
theorem cube_diffTwo_of_no_triple (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    {a b c : ℕ} {x x' : Sq p q r}
    (hx : x ∈ cube X a b c) (hx' : x' ∈ cube X a b c) (hne : x ≠ x') :
    (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
    (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
    (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x') := by
  rcases SquareBatch6C.cube_top_diff_cases hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hx hx' hne with h | htriple
  · exact h
  · obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    exact absurd ⟨x, hxX, x', hx'X, by rw [hx1, hx'1],
      by rw [hx2, hx'2], by rw [hx3, hx'3],
      htriple.1, htriple.2.1, htriple.2.2⟩ hnotriple

/-- 共素数参数化：`u·b = v·c`（`u,v` 不同素数）⇒
`∃t, b = v·t ∧ c = u·t`。 -/
theorem eq_mul_of_prime_eq_mul {u v b c : ℕ} (hu : u.Prime)
    (hv : v.Prime) (huv : u ≠ v) (h : u * b = v * c) :
    ∃ t : ℕ, b = v * t ∧ c = u * t := by
  have hdvd : u ∣ v * c := ⟨b, by rw [← h]⟩
  have huc : u ∣ c := by
    rcases (Nat.Prime.dvd_mul hu).mp hdvd with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu hv).mp h1) huv
    · exact h1
  obtain ⟨t, ht⟩ := huc
  refine ⟨t, ?_, ht⟩
  apply Nat.mul_left_cancel hu.pos
  calc u * b = v * c := h
    _ = u * (v * t) := by rw [ht]; ring

/-- 三重型每立方三顶位皆单射。 -/
theorem triple221_cube_inj (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (htriple : SquareBatch4C.TripleType X)
    (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x') := by
  intro x hx x' hx' hne
  obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
  exact SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY htriple
    hxX hx'X hne (by rw [hx1, hx'1]) (by rw [hx2, hx'2])
    (by rw [hx3, hx'3])

/-- 恰一对型 `{0,1}`：每立方顶 `p`、顶 `q` 单射、顶 `r`
恒定、基数 `≤ min p q`。 -/
theorem oneType01_cube_structure (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hnot02 : ¬ SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∧
    (cube X a b c).card ≤ min p q := by
  have hdiff : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x' := by
    intro x hx x' hx' hne
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hlow : lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' :=
      ⟨by rw [hx1, hx'1], by rw [hx2, hx'2], by rw [hx3, hx'3]⟩
    rcases cube_diffTwo_of_no_triple hp hq hr hpq hpr hqr hs hY hnoP
        hnoQ hnoR hnotriple hx hx' hne with
      h | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
    · exact h
    · exact absurd ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, by
        ext i
        fin_cases i <;>
          simp [SquareBatch2B.mem_topDiffSet, h1, h2, h3]⟩ hnot02
    · exact absurd ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, by
        ext i
        fin_cases i <;>
          simp [SquareBatch2B.mem_topDiffSet, h1, h2, h3]⟩ hnot12
  refine ⟨hdiff, le_min
    (SquareBatch7C.card_cube_le_of_injOn
      (fun x hx x' hx' hne => (hdiff x hx x' hx' hne).1)
      (fun x _ => topP_lt hp.pos x))
    (SquareBatch7C.card_cube_le_of_injOn
      (fun x hx x' hx' hne => (hdiff x hx x' hx' hne).2.1)
      (fun x _ => topQ_lt hq.pos x))⟩

/-- 恰一对型 `{0,2}`：每立方顶 `p`、顶 `r` 单射、顶 `q`
恒定、基数 `≤ min p r`。 -/
theorem oneType02_cube_structure (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hnot01 : ¬ SquareBatch4C.PairType01 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∧
    (cube X a b c).card ≤ min p r := by
  have hdiff : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x' := by
    intro x hx x' hx' hne
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hlow : lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' :=
      ⟨by rw [hx1, hx'1], by rw [hx2, hx'2], by rw [hx3, hx'3]⟩
    rcases cube_diffTwo_of_no_triple hp hq hr hpq hpr hqr hs hY hnoP
        hnoQ hnoR hnotriple hx hx' hne with
      ⟨h1, h2, h3⟩ | h | ⟨h2, h3, h1⟩
    · exact absurd ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, by
        ext i
        fin_cases i <;>
          simp [SquareBatch2B.mem_topDiffSet, h1, h2, h3]⟩ hnot01
    · exact h
    · exact absurd ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, by
        ext i
        fin_cases i <;>
          simp [SquareBatch2B.mem_topDiffSet, h1, h2, h3]⟩ hnot12
  refine ⟨hdiff, le_min
    (SquareBatch7C.card_cube_le_of_injOn
      (fun x hx x' hx' hne => (hdiff x hx x' hx' hne).1)
      (fun x _ => topP_lt hp.pos x))
    (SquareBatch7C.card_cube_le_of_injOn
      (fun x hx x' hx' hne => (hdiff x hx x' hx' hne).2.1)
      (fun x _ => topR_lt hr.pos x))⟩

/-- 恰一对型 `{1,2}`：每立方顶 `q`、顶 `r` 单射、顶 `p`
恒定、基数 `≤ min q r`。 -/
theorem oneType12_cube_structure (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hnot01 : ¬ SquareBatch4C.PairType01 X)
    (hnot02 : ¬ SquareBatch4C.PairType02 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x') ∧
    (cube X a b c).card ≤ min q r := by
  have hdiff : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x' := by
    intro x hx x' hx' hne
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hlow : lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' :=
      ⟨by rw [hx1, hx'1], by rw [hx2, hx'2], by rw [hx3, hx'3]⟩
    rcases cube_diffTwo_of_no_triple hp hq hr hpq hpr hqr hs hY hnoP
        hnoQ hnoR hnotriple hx hx' hne with
      ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | h
    · exact absurd ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, by
        ext i
        fin_cases i <;>
          simp [SquareBatch2B.mem_topDiffSet, h1, h2, h3]⟩ hnot01
    · exact absurd ⟨x, hxX, x', hx'X, hlow.1, hlow.2.1, hlow.2.2, by
        ext i
        fin_cases i <;>
          simp [SquareBatch2B.mem_topDiffSet, h1, h2, h3]⟩ hnot02
    · exact h
  refine ⟨hdiff, le_min
    (SquareBatch7C.card_cube_le_of_injOn
      (fun x hx x' hx' hne => (hdiff x hx x' hx' hne).1)
      (fun x _ => topQ_lt hq.pos x))
    (SquareBatch7C.card_cube_le_of_injOn
      (fun x hx x' hx' hne => (hdiff x hx x' hx' hne).2.1)
      (fun x _ => topR_lt hr.pos x))⟩

/-- 缺席型 `{1,2}` + 无三重型 ⇒ 公共轴 `p` 平面匹配。 -/
theorem commonP_planar_of_not12_noTriple (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x') ∧
    ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∨
     (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
    (cube X a b c).card ≤ p := by
  obtain ⟨hinj, hconst⟩ := SquareBatch4C.planar_of_absent
    (C := cube X a b c) (f := topP) (g := topQ) (h := topR)
    (fun x hx x' hx' hne => cube_diffTwo_of_no_triple hp hq hr hpq
      hpr hqr hs hY hnoP hnoQ hnoR hnotriple hx hx' hne)
    (by
      rintro ⟨x, hx, x', hx', hQ, hR, hP⟩
      apply hnot12
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
  refine ⟨hinj, hconst, SquareBatch7C.card_cube_le_of_injOn hinj
    (fun x _ => topP_lt hp.pos x)⟩

/-- 缺席型 `{0,2}` + 无三重型 ⇒ 公共轴 `q` 平面匹配。 -/
theorem commonQ_planar_of_not02_noTriple (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hnot02 : ¬ SquareBatch4C.PairType02 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topQ x ≠ topQ x') ∧
    ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
     (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
    (cube X a b c).card ≤ q := by
  obtain ⟨hinj, hconst⟩ := SquareBatch4C.planar_of_absent
    (C := cube X a b c) (f := topQ) (g := topP) (h := topR)
    (fun x hx x' hx' hne => by
      rcases cube_diffTwo_of_no_triple hp hq hr hpq hpr hqr hs hY
          hnoP hnoQ hnoR hnotriple hx hx' hne with
        ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h3, h1⟩))
    (by
      rintro ⟨x, hx, x', hx', hP, hR, hQ⟩
      apply hnot02
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
  refine ⟨hinj, hconst, SquareBatch7C.card_cube_le_of_injOn hinj
    (fun x _ => topQ_lt hq.pos x)⟩

/-- 缺席型 `{0,1}` + 无三重型 ⇒ 公共轴 `r` 平面匹配。 -/
theorem commonR_planar_of_not01_noTriple (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hnot01 : ¬ SquareBatch4C.PairType01 X) (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topR x ≠ topR x') ∧
    ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
     (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x')) ∧
    (cube X a b c).card ≤ r := by
  obtain ⟨hinj, hconst⟩ := SquareBatch4C.planar_of_absent
    (C := cube X a b c) (f := topR) (g := topP) (h := topQ)
    (fun x hx x' hx' hne => by
      rcases cube_diffTwo_of_no_triple hp hq hr hpq hpr hqr hs hY
          hnoP hnoQ hnoR hnotriple hx hx' hne with
        ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h3, h1, h2⟩
      · exact Or.inr (Or.inl ⟨h3, h2, h1⟩))
    (by
      rintro ⟨x, hx, x', hx', hP, hQ, hR⟩
      apply hnot01
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
  refine ⟨hinj, hconst, SquareBatch7C.card_cube_le_of_injOn hinj
    (fun x _ => topR_lt hr.pos x)⟩

/-- **221 三重型核心（第八批带数据版，未证）**：带 mask
分子界 `pa,qb,rc < N` 与每立方三顶单射。 -/
def Triple221Core8 : Prop :=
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
        topR x ≠ topR x') → False

/-- 带数据版 ⇒ 7C 三重型核心。 -/
theorem triple221Core7_of_core8 (hcore : Triple221Core8) :
    SquareBatch7C.Triple221Core7 := by
  intro p q r _ _ _ X Y hhyps htriple hdata hcube hN hcenter
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenterpos⟩ := hhyps
  obtain ⟨a, b, c, ha, hb, hc, hN', hcent⟩ := hdata
  have hpa : p * a < X.card := by
    rw [hN']
    have h1 : 0 < q * b := Nat.mul_pos hq.pos hb
    have h2 : 0 < r * c := Nat.mul_pos hr.pos hc
    omega
  have hqb : q * b < X.card := by
    rw [hN']
    have h1 : 0 < p * a := Nat.mul_pos hp.pos ha
    have h2 : 0 < r * c := Nat.mul_pos hr.pos hc
    omega
  have hrc : r * c < X.card := by
    rw [hN']
    have h1 : 0 < p * a := Nat.mul_pos hp.pos ha
    have h2 : 0 < q * b := Nat.mul_pos hq.pos hb
    omega
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hpeel, hcenterpos⟩ htriple ⟨a, b, c, ha, hb, hc, hN', hcent⟩
    hcube hN hcenter ⟨a, b, c, ha, hb, hc, hN', hpa, hqb, hrc⟩
    (fun a b c => triple221_cube_inj hp hq hr hpq hpr hqr hs hY
      htriple a b c)

/-- **221 恰一对型核心（第八批带数据版，未证）**：带活跃轴
对平面匹配、立方 `≤ min` 活跃素数、aCount mask 分子界。 -/
def OneType221Core8 : Prop :=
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 带数据版 ⇒ 7C 恰一对型核心。 -/
theorem oneType221Core7_of_core8 (hcore : OneType221Core8) :
    SquareBatch7C.OneType221Core7 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hbound hcenter
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenterpos⟩ := hhyps
  obtain ⟨hm01, hm02, hm12⟩ :=
    SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY
  have ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  refine hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hpeel, hcenterpos⟩ hnotriple hcase hdata hbound hcenter ?_
  rcases hcase with ⟨h01, hnot02, hnot12⟩ | ⟨hnot01, h02, hnot12⟩ |
    ⟨hnot01, hnot02, h12⟩
  · have hN := hm01 h01
    have h1 : 0 < p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
      Nat.mul_pos hp.pos ha0
    have h2 : 0 < q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
      Nat.mul_pos hq.pos ha1
    refine Or.inl ⟨hN, by rw [hN]; omega, by rw [hN]; omega,
      fun a b c =>
        oneType01_cube_structure hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hnotriple hnot02 hnot12 a b c⟩
  · have hN := hm02 h02
    have h1 : 0 < p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
      Nat.mul_pos hp.pos ha0
    have h2 : 0 < r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
      Nat.mul_pos hr.pos ha2
    refine Or.inr (Or.inl ⟨hN, by rw [hN]; omega, by rw [hN]; omega,
      fun a b c =>
        oneType02_cube_structure hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hnotriple hnot01 hnot12 a b c⟩)
  · have hN := hm12 h12
    have h1 : 0 < q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
      Nat.mul_pos hq.pos ha1
    have h2 : 0 < r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
      Nat.mul_pos hr.pos ha2
    refine Or.inr (Or.inr ⟨hN, by rw [hN]; omega, by rw [hN]; omega,
      fun a b c =>
        oneType12_cube_structure hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hnotriple hnot01 hnot02 a b c⟩)

/-- **221 恰二对型核心（第八批带数据版，未证）**：带公共轴
平面匹配、立方 `≤` 公共素数、mask 共素数参数化与分子界。 -/
def TwoType221Core8 : Prop :=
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
    ((∃ t : ℕ, 0 < t ∧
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
        (cube X a b c).card ≤ r) → False

/-- 带数据版 ⇒ 7C 恰二对型核心。 -/
theorem twoType221Core7_of_core8 (hcore : TwoType221Core8) :
    SquareBatch7C.TwoType221Core7 := by
  intro p q r _ _ _ X Y hhyps hnotriple hcase hdata hcube hbound
    horder
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenterpos⟩ := hhyps
  obtain ⟨hm01, hm02, hm12⟩ :=
    SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY
  have ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2
  refine hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hpeel, hcenterpos⟩ hnotriple hcase hdata hcube hbound
    horder ?_
  rcases hcase with ⟨h01, h02, hnot12⟩ | ⟨h01, hnot02, h12⟩ |
    ⟨hnot01, h02, h12⟩
  · -- 公共轴 p：q·a₁ = r·a₂
    have hN1 := hm01 h01
    have hN2 := hm02 h02
    have heq : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by omega
    obtain ⟨t, ht1, ht2⟩ := eq_mul_of_prime_eq_mul hq hr hqr heq
    have htpos : 0 < t := by
      by_contra hcon
      push_neg at hcon
      interval_cases t
      simp at ht1
      omega
    refine Or.inl ⟨⟨t, htpos, ht1, ht2, ?_, ?_, ?_⟩, fun a b c =>
      commonP_planar_of_not12_noTriple hp hq hr hpq hpr hqr hs hY
        hnoP hnoQ hnoR hnotriple hnot12 a b c⟩
    · rw [hN1, ht1]; ring
    · rw [hN1]
      have h1 : 0 < q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
        Nat.mul_pos hq.pos ha1
      omega
    · have h1 : q * r * t =
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
        rw [ht1]; ring
      rw [h1, hN1]
      have h2 : 0 < p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
        Nat.mul_pos hp.pos ha0
      omega
  · -- 公共轴 q：p·a₀ = r·a₂
    have hN1 := hm01 h01
    have hN2 := hm12 h12
    have heq : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by omega
    obtain ⟨t, ht0, ht2⟩ := eq_mul_of_prime_eq_mul hp hr hpr heq
    have htpos : 0 < t := by
      by_contra hcon
      push_neg at hcon
      interval_cases t
      simp at ht0
      omega
    refine Or.inr (Or.inl ⟨⟨t, htpos, ht0, ht2, ?_, ?_, ?_⟩,
      fun a b c =>
        commonQ_planar_of_not02_noTriple hp hq hr hpq hpr hqr hs hY
          hnoP hnoQ hnoR hnotriple hnot02 a b c⟩)
    · rw [hN1, ht0]; ring
    · rw [hN1]
      have h1 : 0 < p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
        Nat.mul_pos hp.pos ha0
      omega
    · have h1 : p * r * t =
          p * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
        rw [ht0]; ring
      rw [h1, hN1]
      have h2 : 0 < q * SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
        Nat.mul_pos hq.pos ha1
      omega
  · -- 公共轴 r：p·a₀ = q·a₁
    have hN1 := hm02 h02
    have hN2 := hm12 h12
    have heq : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by omega
    obtain ⟨t, ht0, ht1⟩ := eq_mul_of_prime_eq_mul hp hq hpq heq
    have htpos : 0 < t := by
      by_contra hcon
      push_neg at hcon
      interval_cases t
      simp at ht0
      omega
    refine Or.inr (Or.inr ⟨⟨t, htpos, ht0, ht1, ?_, ?_, ?_⟩,
      fun a b c =>
        commonR_planar_of_not01_noTriple hp hq hr hpq hpr hqr hs hY
          hnoP hnoQ hnoR hnotriple hnot01 a b c⟩)
    · rw [hN1, ht0]; ring
    · rw [hN1]
      have h1 : 0 < p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
        Nat.mul_pos hp.pos ha0
      omega
    · have h1 : p * q * t =
          p * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
        rw [ht0]; ring
      rw [h1, hN1]
      have h2 : 0 < r * SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
        Nat.mul_pos hr.pos ha2
      omega

/-- **221 三对型核心（第八批带数据版，未证）**：带
`pa₀ = qa₁ = ra₂ = 60` 与每立方两两恰差两轴。 -/
def ThreeType221Core8 : Prop :=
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
    False

/-- 带数据版 ⇒ 7C 三对型核心。 -/
theorem threeType221Core7_of_core8 (hcore : ThreeType221Core8) :
    SquareBatch7C.ThreeType221Core7 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hperm hN
    hcenter2 hcube4 hline hconst
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenterpos⟩ := hhyps
  obtain ⟨hm01, hm02, hm12⟩ :=
    SquareBatch6C.pairType_mask_aCount hp hq hr hpq hpr hqr hs hY
  have h1 := hm01 h01
  have h2 := hm02 h02
  have h3 := hm12 h12
  refine hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hpeel, hcenterpos⟩ hnotriple h01 h02 h12 hperm hN hcenter2
    hcube4 hline hconst (by omega) (by omega) (by omega)
    (fun a b c x hx x' hx' hne =>
      cube_diffTwo_of_no_triple hp hq hr hpq hpr hqr hs hY hnoP hnoQ
        hnoR hnotriple hx hx' hne)

/-- **221 无对型核心（第八批带数据版，未证）**：带臂下界、
`N` 下界与 `N = pqr ⇒ X` 显式铺砌数据。 -/
def NoneType221Core8 : Prop :=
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
    (X.card < p * q * r ∨ SquareMissing.TilesG X) → False

/-- 带数据版 ⇒ 7C 无对型核心。 -/
theorem noneType221Core7_of_core8 (hcore : NoneType221Core8) :
    SquareBatch7C.NoneType221Core7 := by
  intro p q r _ _ _ X Y hhyps hnotriple h01 h02 h12 hle hNle hpart
    hcenter
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR,
    hpeel, hcenterpos⟩ := hhyps
  obtain ⟨harm0, harm1, harm2⟩ := armTot_lower_bounds hp hq hr hY
  have hNlower : min p (min q r) + ((p - 1) + (q - 1) + (r - 1)) ≤
      X.card := by
    have hYcard : Y.card = X.card := hs.card_eq.symm
    omega
  have htiles : X.card < p * q * r ∨ SquareMissing.TilesG X := by
    by_cases hEq : X.card = p * q * r
    · exact Or.inr (SquareBatch7C.tilesG_of_grid_one
        (cube_eq_one_of_singleton_card_eq hle hEq))
    · exact Or.inl (lt_of_le_of_ne hNle hEq)
  exact hcore ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hpeel, hcenterpos⟩ hnotriple h01 h02 h12 hle hNle hpart
    hcenter harm0 harm1 harm2 hNlower htiles

/-- **221 五案供给（第八批组装）**：五带数据核心 ⇒
`Peeled221CaseSupply`（经 7C 组装）。 -/
theorem peeled221CaseSupply_of_cores8
    (htriple : Triple221Core8) (hone : OneType221Core8)
    (htwo : TwoType221Core8) (hthree : ThreeType221Core8)
    (hnone : NoneType221Core8) :
    SquareBatch4C.Peeled221CaseSupply :=
  SquareBatch7C.peeled221CaseSupply_of_cores7
    (triple221Core7_of_core8 htriple) (oneType221Core7_of_core8 hone)
    (twoType221Core7_of_core8 htwo) (threeType221Core7_of_core8 hthree)
    (noneType221Core7_of_core8 hnone)

/-! ## 5. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 无中心纯顶-free 全局公共轴
真调用。 -/
theorem example_common_axis_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X) :
    (¬ SquareBatch4C.PairType12 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
      (cube X a b c).card ≤ 2) ∨
    (¬ SquareBatch4C.PairType02 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topQ x ≠ topQ x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topR x = topR x')) ∧
      (cube X a b c).card ≤ 3) ∨
    (¬ SquareBatch4C.PairType01 X ∧ ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      ((∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topP x = topP x') ∨
       (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x')) ∧
      (cube X a b c).card ≤ 5) :=
  centerless_common_axis (p := 2) (q := 3) (r := 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hY hcenter hnoP hnoQ hnoR

/-- 例二（含 2）：`Sq 3 5 2` 恰一对型 `{0,1}` 立方结构
真调用，每立方基数 `≤ 3`。 -/
theorem example_oneType01_352 {X Y : Finset (Sq 3 5 2)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (hnot02 : ¬ SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) (a b c : ℕ) :
    (cube X a b c).card ≤ 3 :=
  (oneType01_cube_structure (p := 3) (q := 5) (r := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hY hnoP hnoQ hnoR hnotriple hnot02 hnot12
    a b c).2

/-- 例三（含 2）：`Sq 2 5 3` 单射层网格立方结构真调用，
顶 `p` 单射、顶 `r` 单射、顶 `q` 恒定。 -/
theorem example_grid_inj_253 {X : Finset (Sq 2 5 3)}
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    (hinj : ∀ b < 5, ∃ j < 5, ∀ a < 2, ∀ c < 3,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card)
    (a b c : ℕ) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x') ∧
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topR x ≠ topR x') ∧
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, topQ x = topQ x') :=
  grid_cube_inj_of_injective (p := 2) (q := 5) (r := 3) (by norm_num)
    (by norm_num) (by norm_num) hnoP hnoR hinj a b c

#check @centerless_common_axis
#check @modal219CubeCore7_of_core8
#check @modal219SingletonCore7_of_core8
#check @tilesOfBigCube2207_of_core8
#check @tilesOfSqDvd2207_of_core8
#check @binaryComparator2207_of_core8
#check @grid220ComparatorSupply_of_cores8
#check @gridTiles220InjectiveSmallCore7_of_core8
#check @gridTiles220NonInjectiveSmallCore7_of_core8
#check @peeled221CaseSupply_of_cores8
#check @example_common_axis_235
#check @example_oneType01_352
#check @example_grid_inj_253

#print axioms cube_diffTwo_of_centerless
#print axioms commonP_planar_of_not12
#print axioms commonQ_planar_of_not02
#print axioms commonR_planar_of_not01
#print axioms centerless_common_axis
#print axioms armTot_lower_bounds
#print axioms sum_indicator_cube
#print axioms cube_eq_one_of_singleton_card_eq
#print axioms modal219CubeCore7_of_core8
#print axioms modal219SingletonCore7_of_core8
#print axioms prime_eq_two_or_three_or_ge_five
#print axioms cube_eq_of_le_card_eq
#print axioms pair_or_triple_of_cube_ge_two
#print axioms tilesOfBigCube2207_of_core8
#print axioms pr_sq_dvd_of_odd
#print axioms tilesOfSqDvd2207_of_core8
#print axioms pureFullQ_of_inside
#print axioms binaryComparator2207_of_core8
#print axioms grid220ComparatorSupply_of_cores8
#print axioms grid_cube_inj_of_injective
#print axioms top_surj_of_cube_card_eq
#print axioms gridTiles220InjectiveSmallCore7_of_core8
#print axioms gridTiles220NonInjectiveSmallCore7_of_core8
#print axioms cube_diffTwo_of_no_triple
#print axioms eq_mul_of_prime_eq_mul
#print axioms triple221_cube_inj
#print axioms oneType01_cube_structure
#print axioms oneType02_cube_structure
#print axioms oneType12_cube_structure
#print axioms commonP_planar_of_not12_noTriple
#print axioms commonQ_planar_of_not02_noTriple
#print axioms commonR_planar_of_not01_noTriple
#print axioms triple221Core7_of_core8
#print axioms oneType221Core7_of_core8
#print axioms twoType221Core7_of_core8
#print axioms threeType221Core7_of_core8
#print axioms noneType221Core7_of_core8
#print axioms peeled221CaseSupply_of_cores8
#print axioms example_common_axis_235
#print axioms example_oneType01_352
#print axioms example_grid_inj_253

end PaqBRC.SquareBatch8C
