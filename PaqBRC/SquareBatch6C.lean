module

public import PaqBRC.SquareBatch5C

@[expose] public section

/-!
# 三平方支线第六批 C 路：218 二元轴 / 219 平面 / 220 网格 / 221 五案

纸稿：`~/workspace/fuglede_square/纸稿/note-218.md`（§2–3 原始 D 顶等式、
中位/孔洞二分；纸面只给奇非 A 轴结论）、`note-219.md`（§1 平面匹配、
§2 立方模态支撑、§3 单点耦合）、`note-220.md`（§1 最大轴正则网格、
§§2–5 单射/非单射层 shear 补集）、`note-221.md`（§1 三重/三对型、
§2 恰一对型、§§3–5 恰二对型）。
分支图 `BRANCH_MAP_SQUARE.md` 第五批节 C 路剩余：
`Residual218BinaryCoreSupply`、`Planar219CubeCore` /
`Planar219SingletonCore`、`Grid220ComparatorSupply`、
`GridTiles220InjectiveCore` / `GridTiles220NonInjectiveCore`、
`Peeled221CaseSupply` 五案。门槛线 `~/workspace/fuglede_lean/` 未动；
已有文件不改，只新建本文件。

## 签名审计（先于攻坚）

* `Residual218BinaryCoreSupply` 字面结论（`q = 2` 时周期或 `4 ∣ N`）
  **强于纸面 218**：纸面二分只对奇 `D` 给 `D² ∣ N`，二元轴在纸面
  靠另两轴共指标绕开（4C 已注明）。未找到反例（需真谱对），但该
  签名不是纸面结论的转写。本文件证修正版无条件结论
  （周期或另两轴平方共指标，`binary218_corrected`），并把字面核心
  缩到 `Binary218ResidualCore`（内投影无纯顶 q / 例外孔洞两支，
  混合比较支已真证与 `p²r² ∣ N` 不相容）。
* `Grid220ComparatorSupply` 把比较轴**固定为 q 轴**，纸面 §1 取
  最大轴 `D`。`q` 非最大时 `cube < q` 与比较点都不是纸面输出；
  签名靠 `Tiles` 析取支才可能为真。本文件证 `q` 奇时它由两个
  更小核心（`q² ∣ N ⇒ Tiles`、大立方 `⇒ Tiles`）推出，孔洞二分
  本体真证；`q = 2` 单独登记。`q` 最大且 `≥ 5` 时大立方核心由
  立方界 `≤ max(4, 中间素数) < q` 无条件关闭。
* `Planar219CubeCore` / `SingletonCore`、`GridTiles220*Core`、
  `Peeled221CaseSupply` 签名与纸面一致（假设未偷加结论）；
  分别缩到模态特征向量核心、至多一素数整除 `k` 的小核心、
  带已证 mask/界数据的五案核心。三对型案进一步算术关闭到
  `{2,3,5}`、`N = 120`、每立方恰 4 点的剩余核心；三对型+三重型
  子情形无条件关闭。

无 sorry / 占位 / 改命题；剩余核心均为显式 `Prop` 且蕴含真证。
含 2 真调用例见文末。构建：`lake build PaqBRC.SquareBatch6C`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch6C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. Hamming 距离 2 立方界（220 §1 / 221 §1 组合核心）

顶位三元组两两恰差两坐标的集合：或某坐标恒定（平面匹配），
或基数 `≤ 4`（四面体）。证明：固定 `x₀`，其余点按与 `x₀` 共享的
坐标分三部；若 P 坐标不恒定，则 P 部至多一点——否则取 P 坐标
异于 `x₀` 的 `w`，它与 P 部两点比较迫使另两坐标之一同时等于
两不同值。 -/

/-- 恰差两坐标（顶位三元组版）。 -/
def DiffTwo (x y : ℕ × ℕ × ℕ) : Prop :=
  (x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 ≠ y.1 ∧ x.2.2 ≠ y.2.2 ∧ x.2.1 = y.2.1) ∨
  (x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2 ∧ x.1 = y.1)

/-- **Hamming 二分**：两两 `DiffTwo` 的三元组集或某坐标恒定，
或基数 `≤ 4`。 -/
theorem const_coord_or_card_le_four {S : Finset (ℕ × ℕ × ℕ)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → DiffTwo x y) :
    (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1) ∨
    (∀ x ∈ S, ∀ y ∈ S, x.2.1 = y.2.1) ∨
    (∀ x ∈ S, ∀ y ∈ S, x.2.2 = y.2.2) ∨ S.card ≤ 4 := by
  classical
  by_cases h1 : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1
  · exact Or.inl h1
  by_cases h2 : ∀ x ∈ S, ∀ y ∈ S, x.2.1 = y.2.1
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∀ x ∈ S, ∀ y ∈ S, x.2.2 = y.2.2
  · exact Or.inr (Or.inr (Or.inl h3))
  right; right; right
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  -- 三部：与 x0 共享坐标 1 / 2 / 3 的点（不含 x0 本身的论证在界内）
  set A : Finset (ℕ × ℕ × ℕ) := S.filter (fun x => x.1 = x0.1) with hA
  set B : Finset (ℕ × ℕ × ℕ) := S.filter (fun x => x.2.1 = x0.2.1) with hB
  set C : Finset (ℕ × ℕ × ℕ) := S.filter (fun x => x.2.2 = x0.2.2) with hC
  have hcover : S ⊆ A ∪ B ∪ C := by
    intro x hx
    by_cases hx0' : x = x0
    · subst hx0'
      exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨hx, rfl⟩))
    rcases hS x hx x0 hx0 hx0' with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hx, h⟩))
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨hx, h⟩))
  -- 每部至多 2 点且含 x0 时至多「x0 + 1」：实际证 A ⊆ {x0, y} 形
  -- 更强：A 中异于 x0 的点至多一个（用坐标 1 不恒定）
  have hpart : ∀ (T : Finset (ℕ × ℕ × ℕ)) (f g h : ℕ × ℕ × ℕ → ℕ),
      T = S.filter (fun x => f x = f x0) →
      (∀ x y, DiffTwo x y →
        (f x ≠ f y ∧ g x ≠ g y ∧ h x = h y) ∨
        (f x ≠ f y ∧ h x ≠ h y ∧ g x = g y) ∨
        (g x ≠ g y ∧ h x ≠ h y ∧ f x = f y)) →
      (∃ w ∈ S, f w ≠ f x0) → T.card ≤ 2 := by
    intro T f g h hT hdiff ⟨w, hw, hwf⟩
    -- T 中异于 x0 的点两两比较：g、h 皆不同；与 w 比较迫使
    -- g 或 h 等于 w 的对应值，故至多两个候选且不能同在
    by_contra hcard
    push Not at hcard
    have hx0T : x0 ∈ T := by
      rw [hT]; exact mem_filter.mpr ⟨hx0, rfl⟩
    have herase : 1 < (T.erase x0).card := by
      rw [card_erase_of_mem hx0T]; omega
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp herase
    rw [hT] at hy1 hy2
    obtain ⟨hy1S, hy1f⟩ := mem_filter.mp (mem_erase.mp hy1).2
    obtain ⟨hy2S, hy2f⟩ := mem_filter.mp (mem_erase.mp hy2).2
    have hy1ne : y1 ≠ x0 := (mem_erase.mp hy1).1
    have hy2ne : y2 ≠ x0 := (mem_erase.mp hy2).1
    have hg12 : g y1 ≠ g y2 ∧ h y1 ≠ h y2 := by
      rcases hdiff y1 y2 (hS y1 hy1S y2 hy2S hy12) with
        ⟨hf, -, -⟩ | ⟨hf, -, -⟩ | ⟨hg, hh, -⟩
      · exact absurd (hy1f.trans hy2f.symm) hf
      · exact absurd (hy1f.trans hy2f.symm) hf
      · exact ⟨hg, hh⟩
    have hwy : ∀ y ∈ S, y ≠ x0 → f y = f x0 →
        g y = g w ∨ h y = h w := by
      intro y hy hyne hyf
      have hwyne : w ≠ y := fun e => hwf (by rw [e, hyf])
      rcases hdiff w y (hS w hw y hy hwyne) with
        ⟨-, -, hh⟩ | ⟨-, -, hg⟩ | ⟨-, -, hf⟩
      · exact Or.inr hh.symm
      · exact Or.inl hg.symm
      · exact absurd (hf.trans hyf) hwf
    obtain hwy1 := hwy y1 hy1S hy1ne hy1f
    obtain hwy2 := hwy y2 hy2S hy2ne hy2f
    rcases hwy1 with hgy1 | hhy1 <;> rcases hwy2 with hgy2 | hhy2
    · exact hg12.1 (Eq.trans hgy1 hgy2.symm)
    · -- g y1 = g w, h y2 = h w：再用 w 与 x0 的共享坐标定型
      have hhy2eq := hhy2
      have hwx0 : w ≠ x0 := fun e => hwf (by rw [e])
      rcases hdiff w x0 (hS w hw x0 hx0 hwx0) with
        ⟨-, -, hh⟩ | ⟨-, -, hg⟩ | ⟨-, -, hf⟩
      · -- h w = h x0；y1 与 x0 差 g、h（共享 f）⇒ h y1 ≠ h x0
        rcases hdiff y1 x0 (hS y1 hy1S x0 hx0 hy1ne) with
          ⟨hf, -, -⟩ | ⟨hf, -, -⟩ | ⟨-, hh1', -⟩
        · exact absurd hy1f hf
        · exact absurd hy1f hf
        · -- h y2 = h w = h x0，但 y2 与 x0 差 h
          rcases hdiff y2 x0 (hS y2 hy2S x0 hx0 hy2ne) with
            ⟨hf, -, -⟩ | ⟨hf, -, -⟩ | ⟨-, hh2', -⟩
          · exact absurd hy2f hf
          · exact absurd hy2f hf
          · exact hh2' (Eq.trans hhy2eq hh)
      · rcases hdiff y1 x0 (hS y1 hy1S x0 hx0 hy1ne) with
          ⟨hf, -, -⟩ | ⟨hf, -, -⟩ | ⟨hg1', -, -⟩
        · exact absurd hy1f hf
        · exact absurd hy1f hf
        · exact hg1' (Eq.trans hgy1 hg)
      · exact hwf hf
    · have hhy1eq := hhy1
      have hwx0 : w ≠ x0 := fun e => hwf (by rw [e])
      rcases hdiff w x0 (hS w hw x0 hx0 hwx0) with
        ⟨-, -, hh⟩ | ⟨-, -, hg⟩ | ⟨-, -, hf⟩
      · rcases hdiff y1 x0 (hS y1 hy1S x0 hx0 hy1ne) with
          ⟨hf, -, -⟩ | ⟨hf, -, -⟩ | ⟨-, hh1', -⟩
        · exact absurd hy1f hf
        · exact absurd hy1f hf
        · exact hh1' (Eq.trans hhy1eq hh)
      · rcases hdiff y2 x0 (hS y2 hy2S x0 hx0 hy2ne) with
          ⟨hf, -, -⟩ | ⟨hf, -, -⟩ | ⟨hg2', -, -⟩
        · exact absurd hy2f hf
        · exact absurd hy2f hf
        · exact hg2' (Eq.trans hgy2 hg)
      · exact hwf hf
    · exact hg12.2 (hhy1.trans hhy2.symm)
  have hex1 : ∃ w ∈ S, w.1 ≠ x0.1 := by
    by_contra hcon
    push Not at hcon
    exact h1 (fun x hx y hy => (hcon x hx).trans (hcon y hy).symm)
  have hex2 : ∃ w ∈ S, w.2.1 ≠ x0.2.1 := by
    by_contra hcon
    push Not at hcon
    exact h2 (fun x hx y hy => (hcon x hx).trans (hcon y hy).symm)
  have hex3 : ∃ w ∈ S, w.2.2 ≠ x0.2.2 := by
    by_contra hcon
    push Not at hcon
    exact h3 (fun x hx y hy => (hcon x hx).trans (hcon y hy).symm)
  have hA2 : A.card ≤ 2 := hpart A Prod.fst (fun x => x.2.1)
    (fun x => x.2.2) rfl (fun x y h => h) hex1
  have hB2 : B.card ≤ 2 := hpart B (fun x => x.2.1) Prod.fst
    (fun x => x.2.2) rfl (fun x y h => by
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)) hex2
  have hC2 : C.card ≤ 2 := hpart C (fun x => x.2.2) Prod.fst
    (fun x => x.2.1) rfl (fun x y h => by
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)) hex3
  -- x0 在三部中，S ⊆ A∪B∪C 且每部 ≤2，但三部两两交至多 {x0}：
  -- A∩B 中异于 x0 的点与 x0 只差一坐标，与 DiffTwo 矛盾
  -- 直接计数：S.erase x0 ⊆ (A.erase x0) ∪ (B.erase x0) ∪ (C.erase x0)，
  -- 三者两两不交（共享两坐标 ⇒ 与 x0 至多差一坐标）
  have hdisjAB : Disjoint (A.erase x0) (B.erase x0) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨hxne, hxA'⟩ := mem_erase.mp hxA
    obtain ⟨-, hxB'⟩ := mem_erase.mp hxB
    obtain ⟨hxS, hx1⟩ := mem_filter.mp hxA'
    obtain ⟨-, hx2⟩ := mem_filter.mp hxB'
    rcases hS x hxS x0 hx0 hxne with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact h hx1
    · exact h hx1
    · exact h hx2
  have hdisjAC : Disjoint (A.erase x0) (C.erase x0) := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    obtain ⟨hxne, hxA'⟩ := mem_erase.mp hxA
    obtain ⟨-, hxC'⟩ := mem_erase.mp hxC
    obtain ⟨hxS, hx1⟩ := mem_filter.mp hxA'
    obtain ⟨-, hx3⟩ := mem_filter.mp hxC'
    rcases hS x hxS x0 hx0 hxne with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact h hx1
    · exact h hx1
    · exact h hx3
  have hdisjBC : Disjoint (B.erase x0) (C.erase x0) := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    obtain ⟨hxne, hxB'⟩ := mem_erase.mp hxB
    obtain ⟨-, hxC'⟩ := mem_erase.mp hxC
    obtain ⟨hxS, hx2⟩ := mem_filter.mp hxB'
    obtain ⟨-, hx3⟩ := mem_filter.mp hxC'
    rcases hS x hxS x0 hx0 hxne with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact h hx2
    · exact h hx3
    · exact h hx2
  have hcover' : S.erase x0 ⊆
      (A.erase x0) ∪ (B.erase x0) ∪ (C.erase x0) := by
    intro x hx
    obtain ⟨hxne, hxS⟩ := mem_erase.mp hx
    have := hcover hxS
    simp only [mem_union] at this ⊢
    rcases this with (h | h) | h
    · exact Or.inl (Or.inl (mem_erase.mpr ⟨hxne, h⟩))
    · exact Or.inl (Or.inr (mem_erase.mpr ⟨hxne, h⟩))
    · exact Or.inr (mem_erase.mpr ⟨hxne, h⟩)
  have hx0A : x0 ∈ A := mem_filter.mpr ⟨hx0, rfl⟩
  have hx0B : x0 ∈ B := mem_filter.mpr ⟨hx0, rfl⟩
  have hx0C : x0 ∈ C := mem_filter.mpr ⟨hx0, rfl⟩
  have hcardA : (A.erase x0).card ≤ 1 := by
    rw [card_erase_of_mem hx0A]; omega
  have hcardB : (B.erase x0).card ≤ 1 := by
    rw [card_erase_of_mem hx0B]; omega
  have hcardC : (C.erase x0).card ≤ 1 := by
    rw [card_erase_of_mem hx0C]; omega
  have hle : (S.erase x0).card ≤ 3 := by
    calc (S.erase x0).card
        ≤ ((A.erase x0) ∪ (B.erase x0) ∪ (C.erase x0)).card :=
          card_le_card hcover'
      _ = (A.erase x0).card + (B.erase x0).card +
            (C.erase x0).card := by
          have hdisjABC : Disjoint (A.erase x0 ∪ B.erase x0)
              (C.erase x0) := by
            rw [Finset.disjoint_left] at hdisjAC hdisjBC ⊢
            intro x hx
            simp only [mem_union] at hx
            rcases hx with h | h
            · exact hdisjAC h
            · exact hdisjBC h
          rw [card_union_of_disjoint hdisjABC,
            card_union_of_disjoint hdisjAB]
      _ ≤ 3 := by omega
  rw [card_erase_of_mem hx0] at hle
  have : 0 < S.card := card_pos.mpr ⟨x0, hx0⟩
  omega


/-- 纯顶-free 立方顶位型：同立方异点或恰差两顶位，或三顶位全差。 -/
theorem cube_top_diff_cases (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {a b c : ℕ} {x x' : Sq p q r}
    (hx : x ∈ cube X a b c) (hx' : x' ∈ cube X a b c) (hne : x ≠ x') :
    DiffTwo (topP x, topQ x, topR x) (topP x', topQ x', topR x') ∨
    (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x') := by
  obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
  rcases SquareBatch2B.pureFree_card_two_or_triple hp hq hr hpq hpr hqr
      hs hY hnoP hnoQ hnoR hxX hx'X hne (by rw [hx1, hx'1])
      (by rw [hx2, hx'2]) (by rw [hx3, hx'3]) with h | h
  · left
    rcases SquareBatch4C.topDiff_cases_of_card_two h with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · exact Or.inr h

/-- 立方基数界（纯顶-free）：或平面型界（某两轴单射），或 `≤ 4`，
或三重型界（每轴单射）。统一弱界：`≤ max 4 (max (min p q)
(min p r))` 的可用形见下两引理。 -/
theorem cube_card_le_of_inj_pair {X : Finset (Sq p q r)} {a b c : ℕ}
    (hinj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x' ∨ topQ x ≠ topQ x') :
    (cube X a b c).card ≤ p * q := by
  classical
  calc (cube X a b c).card
      = ((cube X a b c).image (fun x => (topP x, topQ x))).card :=
        (card_image_of_injOn (fun x hx x' hx' hEq => by
          by_contra hne
          rcases hinj x hx x' hx' hne with h | h
          · exact h (congrArg Prod.fst hEq)
          · exact h (congrArg Prod.snd hEq))).symm
    _ ≤ (range p ×ˢ range q).card :=
        card_le_card (fun v hv => by
          obtain ⟨x, -, rfl⟩ := mem_image.mp hv
          exact mem_product.mpr ⟨mem_range.mpr (topP_lt (NeZero.pos p) x),
            mem_range.mpr (topQ_lt (NeZero.pos q) x)⟩)
    _ = p * q := by rw [card_product, card_range, card_range]

/-- **纯顶-free 立方界**：无三重对的立方或平面（某顶坐标恒定且
另两轴单射，基数 `≤` 两活跃素数之小者），或基数 `≤ 4`。 -/
theorem cube_planar_or_card_le_four (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x'))
    (a b c : ℕ) :
    SquareBatch4C.PlanarCube (cube X a b c) ∨
      (cube X a b c).card ≤ 4 := by
  classical
  set S : Finset (ℕ × ℕ × ℕ) :=
    (cube X a b c).image (fun x => (topP x, topQ x, topR x)) with hSdef
  have hinj : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      (topP x, topQ x, topR x) = (topP x', topQ x', topR x') →
      x = x' := by
    intro x hx x' hx' hEq
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    apply eq_of_low_top (by rw [hx1, hx'1]) (congrArg Prod.fst hEq)
      (by rw [hx2, hx'2]) (congrArg (fun t => t.2.1) hEq)
      (by rw [hx3, hx'3]) (congrArg (fun t => t.2.2) hEq)
  have hcardS : S.card = (cube X a b c).card :=
    card_image_of_injOn (fun x hx x' hx' hEq => hinj x hx x' hx' hEq)
  have hdiff : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → DiffTwo u v := by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hv
    have hne : x ≠ x' := fun e => huv (by rw [e])
    rcases cube_top_diff_cases hp hq hr hpq hpr hqr hs hY hnoP hnoQ
        hnoR hx hx' hne with h | h
    · exact h
    · obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      exact absurd h (hnotriple x hxX x' hx'X (by rw [hx1, hx'1])
        (by rw [hx2, hx'2]) (by rw [hx3, hx'3]))
  rcases const_coord_or_card_le_four hdiff with
    hconst | hconst | hconst | hle
  · -- topP 恒定：topQ、topR 单射（DiffTwo 迫使）
    left
    right; right
    constructor
    · intro x hx x' hx' hne
      have hmem : (topP x, topQ x, topR x) ∈ S :=
        mem_image.mpr ⟨x, hx, rfl⟩
      have hmem' : (topP x', topQ x', topR x') ∈ S :=
        mem_image.mpr ⟨x', hx', rfl⟩
      have hP : topP x = topP x' := hconst _ hmem _ hmem'
      rcases cube_top_diff_cases hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hx hx' hne with h | ⟨h1, -, -⟩
      · rcases h with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h2, -⟩
        · exact absurd hP h1
        · exact absurd hP h1
        · exact h2
      · exact absurd hP h1
    · left
      intro x hx x' hx' 
      exact hconst _ (mem_image.mpr ⟨x, hx, rfl⟩) _
        (mem_image.mpr ⟨x', hx', rfl⟩)
  · left
    left
    constructor
    · intro x hx x' hx' hne
      have hQ : topQ x = topQ x' :=
        hconst _ (mem_image.mpr ⟨x, hx, rfl⟩) _
          (mem_image.mpr ⟨x', hx', rfl⟩)
      rcases cube_top_diff_cases hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hx hx' hne with h | ⟨-, h2, -⟩
      · rcases h with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
        · exact h1
        · exact h1
        · exact absurd hQ h1
      · exact absurd hQ h2
    · left
      intro x hx x' hx'
      exact hconst _ (mem_image.mpr ⟨x, hx, rfl⟩) _
        (mem_image.mpr ⟨x', hx', rfl⟩)
  · left
    left
    constructor
    · intro x hx x' hx' hne
      have hR : topR x = topR x' :=
        hconst _ (mem_image.mpr ⟨x, hx, rfl⟩) _
          (mem_image.mpr ⟨x', hx', rfl⟩)
      rcases cube_top_diff_cases hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hx hx' hne with h | ⟨-, -, h3⟩
      · rcases h with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
        · exact h1
        · exact absurd hR h2
        · exact absurd hR h2
      · exact absurd hR h3
    · right
      intro x hx x' hx'
      exact hconst _ (mem_image.mpr ⟨x, hx, rfl⟩) _
        (mem_image.mpr ⟨x', hx', rfl⟩)
  · right
    rw [← hcardS]
    exact hle

/-- 平面立方 + 两两恰差两顶位 ⇒ 基数 `≤` 活跃两轴之小者。 -/
theorem planarCube_card_le_min_of_diffTwo {C : Finset (Sq p q r)}
    (hC : SquareBatch4C.PlanarCube C)
    (hdiff : ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' →
      DiffTwo (topP x, topQ x, topR x) (topP x', topQ x', topR x')) :
    C.card ≤ min p q ∨ C.card ≤ min p r ∨ C.card ≤ min q r := by
  have hbound : ∀ (f : Sq p q r → ℕ) (ℓ : ℕ),
      (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → f x ≠ f x') →
      (∀ x ∈ C, f x < ℓ) → C.card ≤ ℓ := by
    intro f ℓ hinj hlt
    calc C.card = (C.image f).card :=
          (card_image_of_injOn (fun x hx x' hx' hEq => by
            by_contra hne
            exact hinj x hx x' hx' hne hEq)).symm
      _ ≤ (range ℓ).card :=
          card_le_card (fun v hv => by
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
            exact mem_range.mpr (hlt x hx))
      _ = ℓ := card_range ℓ
  have hP : (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → topP x ≠ topP x') →
      C.card ≤ p := fun h =>
    hbound topP p h (fun x _ => topP_lt (NeZero.pos p) x)
  have hQ : (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → topQ x ≠ topQ x') →
      C.card ≤ q := fun h =>
    hbound topQ q h (fun x _ => topQ_lt (NeZero.pos q) x)
  have hR : (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → topR x ≠ topR x') →
      C.card ≤ r := fun h =>
    hbound topR r h (fun x _ => topR_lt (NeZero.pos r) x)
  rcases hC with ⟨hinjP, hconst⟩ | ⟨hinjQ, hconst⟩ | ⟨hinjR, hconst⟩
  · rcases hconst with hQc | hRc
    · right; left
      apply le_min (hP hinjP)
      apply hR
      intro x hx x' hx' hne
      rcases hdiff x hx x' hx' hne with
        ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h2, -, -⟩
      · exact absurd (hQc x hx x' hx') h2
      · exact h2
      · exact absurd (hQc x hx x' hx') h2
    · left
      apply le_min (hP hinjP)
      apply hQ
      intro x hx x' hx' hne
      rcases hdiff x hx x' hx' hne with
        ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h2, -, -⟩
      · exact h2
      · exact absurd (hRc x hx x' hx') h2
      · exact h2
  · rcases hconst with hPc | hRc
    · right; right
      apply le_min (hQ hinjQ)
      apply hR
      intro x hx x' hx' hne
      rcases hdiff x hx x' hx' hne with
        ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h2, -⟩
      · exact absurd (hPc x hx x' hx') h1
      · exact absurd (hPc x hx x' hx') h1
      · exact h2
    · left
      apply le_min (hP (fun x hx x' hx' hne => by
        rcases hdiff x hx x' hx' hne with
          ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h2, -⟩
        · exact h1
        · exact h1
        · exact absurd (hRc x hx x' hx') h2)) (hQ hinjQ)
  · rcases hconst with hPc | hQc
    · right; right
      apply le_min (hQ (fun x hx x' hx' hne => by
        rcases hdiff x hx x' hx' hne with
          ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h2, -, -⟩
        · exact absurd (hPc x hx x' hx') h1
        · exact absurd (hPc x hx x' hx') h1
        · exact h2)) (hR hinjR)
    · right; left
      apply le_min (hP (fun x hx x' hx' hne => by
        rcases hdiff x hx x' hx' hne with
          ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h2, -, -⟩
        · exact h1
        · exact h1
        · exact absurd (hQc x hx x' hx') h2)) (hR hinjR)

/-- **立方总界**（纯顶-free、无三重对）：每立方基数
`≤ 4 ∨ ≤ min p q ∨ ≤ min p r ∨ ≤ min q r`。 -/
theorem cube_card_bound_no_triple (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x'))
    (a b c : ℕ) :
    (cube X a b c).card ≤ 4 ∨ (cube X a b c).card ≤ min p q ∨
    (cube X a b c).card ≤ min p r ∨ (cube X a b c).card ≤ min q r := by
  rcases cube_planar_or_card_le_four hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hnotriple a b c with hplanar | hle
  · have hdiff : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        DiffTwo (topP x, topQ x, topR x)
          (topP x', topQ x', topR x') := by
      intro x hx x' hx' hne
      rcases cube_top_diff_cases hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hx hx' hne with h | h
      · exact h
      · obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
        obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
        exact absurd h (hnotriple x hxX x' hx'X (by rw [hx1, hx'1])
          (by rw [hx2, hx'2]) (by rw [hx3, hx'3]))
    rcases planarCube_card_le_min_of_diffTwo hplanar hdiff with
      h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl hle

/-- 立方基数求和：`N = Σ_{a<p,b<q,c<r} |cube a b c|`。 -/
theorem card_eq_sum_cube (X : Finset (Sq p q r)) :
    X.card = ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
      (cube X a b c).card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := X)
    (t := range p ×ˢ range q ×ˢ range r)
    (f := fun x => (lowP x, lowQ x, lowR x))
    (fun x _ => mem_product.mpr ⟨mem_range.mpr (lowP_lt (NeZero.pos p) x),
      mem_product.mpr ⟨mem_range.mpr (lowQ_lt (NeZero.pos q) x),
        mem_range.mpr (lowR_lt (NeZero.pos r) x)⟩⟩), sum_product]
  apply sum_congr rfl
  intro a _
  rw [sum_product]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  congr 1

/-- 每立方 `≤ k` ⇒ `N ≤ k·pqr`。 -/
theorem card_le_of_cube_le {X : Finset (Sq p q r)} {k : ℕ}
    (hk : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card ≤ k) :
    X.card ≤ k * (p * q * r) := by
  rw [card_eq_sum_cube]
  calc (∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
        (cube X a b c).card)
      ≤ ∑ _a ∈ range p, ∑ _b ∈ range q, ∑ _c ∈ range r, k :=
        sum_le_sum (fun a ha => sum_le_sum (fun b hb =>
          sum_le_sum (fun c hc => hk a (mem_range.mp ha) b
            (mem_range.mp hb) c (mem_range.mp hc))))
    _ = k * (p * q * r) := by
        simp only [Finset.sum_const, card_range, smul_eq_mul]
        ring

/-- 正中心线并 ⇒ 中心基数至少最小素数（一条整顶线）。 -/
theorem min_prime_le_center_card (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {Y : Finset (Sq p q r)}
    (hline : LineUnion (centerCube Y))
    (hpos : 0 < (centerCube Y).card) :
    min p (min q r) ≤ (centerCube Y).card := by
  obtain ⟨lines, hline', -, heq⟩ := hline
  have hne : lines.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at heq
    simp at heq
    rw [heq] at hpos
    simp at hpos
  obtain ⟨ℓ, hℓ⟩ := hne
  have hℓsub : ℓ ⊆ centerCube Y := by
    rw [heq]
    exact subset_biUnion_of_mem id hℓ
  have hcard : min p (min q r) ≤ ℓ.card := by
    rcases hline' ℓ hℓ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [card_lineP hp.pos]; exact min_le_left _ _
    · rw [card_lineQ hq.pos]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    · rw [card_lineR hr.pos]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
  exact le_trans hcard (card_le_card hℓsub)

/-! ## 2. 218 二元轴：混合比较支关闭、修正版、残余核心缩减

纸面 218 §3 二分对奇 `D` 给周期或 `D² ∣ N`。`q = 2` 时：
内投影 + 纯顶 q 仍给 `4 ∣ N`（标记层）；混合比较支的 W 表常数
论证在 `D = 2` 用对比版常数表（5C `constant_table_of_contrasts`）
仍成立，且与 `p² ∣ N`、`r² ∣ N`（奇轴已证）不相容——切片立方
基数 `k₀,k₁ ∈ [1,p]`、`N = pr(k₀+k₁)` 迫使 `p ∣ k₀+k₁` 与
`r ∣ k₀+k₁`，但 `k₀+k₁ ∈ {p,2p}`、`r ∤ 2p`。剩余只有内投影
无纯顶 q 与例外孔洞两支，登记为 `Binary218ResidualCore`。 -/

/-- **218 二元混合比较支不可能**：`q = 2`、臂点有混合/纯 p/纯 r
比较点、`p² ∣ N`、`r² ∣ N` ⇒ 矛盾。 -/
theorem binary218_mixed_impossible (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hq2 : q = 2) (hp2 : p ≠ 2) (hr2 : r ≠ 2)
    (hpdvd : p ^ 2 ∣ X.card) (hrdvd : r ^ 2 ∣ X.card)
    {y zP zR zM : Sq p q r} (hy : y ∈ Y) (hzP : zP ∈ Y)
    (hzR : zR ∈ Y) (hzM : zM ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP0 : lowP zP = 0) (hzPQ : lowQ zP = 0) (hzPR : lowR zP = 0)
    (hzR0 : lowP zR = 0) (hzRQ : lowQ zR = 0) (hzRR : lowR zR = 0)
    (hzM0 : lowP zM = 0) (hzMQ : lowQ zM = 0) (hzMR : lowR zM = 0)
    (htopP : topP y ≠ topP zP) (htopPR : topR y = topR zP)
    (htopR : topR y ≠ topR zR) (htopRP : topP y = topP zR)
    (htopMP : topP y ≠ topP zM) (htopMR : topR y ≠ topR zM) :
    False := by
  classical
  -- 每低位 q 切片 b：立方基数与 (a,c) 无关
  have hconst_cube : ∀ b < q, ∀ a < p, ∀ c < r,
      (cube X a b c).card = (cube X 0 b 0).card := by
    intro b hb a ha c hc
    have hconst := SquareBatch5C.constant_table_of_contrasts hq.two_le
      (W := fun j a c => SquareBatch5C.tableW X b j.val a.val c.val)
      (fun j a c => Int.natCast_nonneg _)
      (fun j j' a a' c c' =>
        SquareBatch5C.tableW_mixed_contrast hp hq hr hpq hpr hqr hs hy
          hzM hyP hyQ hyR hzM0 hzMQ hzMR htopMP htopMR hb j.isLt
          j'.isLt a.isLt a'.isLt c.isLt c'.isLt)
      (by
        intro j j' a a'
        rw [Fin.sum_univ_eq_sum_range
            (fun c => SquareBatch5C.tableW X b j.val a.val c) r,
          Fin.sum_univ_eq_sum_range
            (fun c => SquareBatch5C.tableW X b j'.val a.val c) r,
          Fin.sum_univ_eq_sum_range
            (fun c => SquareBatch5C.tableW X b j.val a'.val c) r,
          Fin.sum_univ_eq_sum_range
            (fun c => SquareBatch5C.tableW X b j'.val a'.val c) r]
        exact SquareBatch5C.tableW_rowsum_diff hp hq hr hpq hpr hqr hs
          hy hzP hyP hyQ hyR hzP0 hzPQ hzPR htopP htopPR hb j.isLt
          j'.isLt a.isLt a'.isLt)
      (by
        intro j j' c c'
        rw [Fin.sum_univ_eq_sum_range
            (fun a => SquareBatch5C.tableW X b j.val a c.val) p,
          Fin.sum_univ_eq_sum_range
            (fun a => SquareBatch5C.tableW X b j'.val a c.val) p,
          Fin.sum_univ_eq_sum_range
            (fun a => SquareBatch5C.tableW X b j.val a c'.val) p,
          Fin.sum_univ_eq_sum_range
            (fun a => SquareBatch5C.tableW X b j'.val a c'.val) p]
        exact SquareBatch5C.tableW_colsum_diff hp hq hr hpq hpr hqr hs
          hy hzR hyP hyQ hyR hzR0 hzRQ hzRR htopRP htopR hb j.isLt
          j'.isLt c.isLt c'.isLt)
      (by
        intro a c
        -- 每立方 topQ 恒定（纯顶 p），q = 2 故有零表
        by_cases hempty : (cube X a.val b c.val).Nonempty
        · obtain ⟨x, hx⟩ := hempty
          obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
          refine ⟨⟨1 - topQ x, by
            have h1 := topQ_lt hq.pos x
            omega⟩, ?_⟩
          show SquareBatch5C.tableW X b (1 - topQ x) a.val c.val = 0
          unfold SquareBatch5C.tableW
          rw [Int.natCast_eq_zero, card_eq_zero]
          apply Finset.eq_empty_of_forall_notMem
          intro w hw
          obtain ⟨hwcube, hwtop⟩ := mem_filter.mp hw
          obtain ⟨hwX, hw1, hw2, hw3⟩ := mem_filter.mp hwcube
          have htopQeq : topQ w = topQ x :=
            (SquareBatch2B.topQR_eq_of_pureTopP hp hq hr hpq hpr hqr
              hs hY hPure hwX hxX (by rw [hw1, hx1]) (by rw [hw2, hx2])
              (by rw [hw3, hx3])).1
          have hlt := topQ_lt hq.pos x
          omega
        · refine ⟨⟨0, hq.pos⟩, ?_⟩
          show SquareBatch5C.tableW X b 0 a.val c.val = 0
          unfold SquareBatch5C.tableW
          rw [not_nonempty_iff_eq_empty] at hempty
          rw [hempty]
          simp)
    have h1 : ((cube X a b c).card : ℤ) =
        ((cube X 0 b 0).card : ℤ) := by
      rw [SquareBatch5C.cube_card_eq_sum_tableW hq.pos X a b c,
        SquareBatch5C.cube_card_eq_sum_tableW hq.pos X 0 b 0]
      apply Finset.sum_congr rfl
      intro j hj
      exact hconst ⟨j, mem_range.mp hj⟩ ⟨a, ha⟩ ⟨c, hc⟩
        ⟨0, hp.pos⟩ ⟨0, hr.pos⟩
    exact_mod_cast h1
  set k0 : ℕ := (cube X 0 0 0).card with hk0
  set k1 : ℕ := (cube X 0 1 0).card with hk1
  have hk_le : k0 ≤ p ∧ k1 ≤ p :=
    ⟨SquareBatch2B.card_cube_le_p hp hq hr hpq hpr hqr hs hY hPure
        0 0 0,
      SquareBatch2B.card_cube_le_p hp hq hr hpq hpr hqr hs hY hPure
        0 1 0⟩
  have hk_pos : 1 ≤ k0 ∧ 1 ≤ k1 := by
    obtain ⟨x, hx, x', hx', -, hlowQ, -⟩ := hX
    have hxlt := lowQ_lt hq.pos x
    have hx'lt := lowQ_lt hq.pos x'
    have hmem : ∀ z ∈ X, 1 ≤ (cube X 0 (lowQ z) 0).card := by
      intro z hz
      have h1 : 1 ≤ (cube X (lowP z) (lowQ z) (lowR z)).card :=
        card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, rfl, rfl, rfl⟩⟩
      rwa [hconst_cube (lowQ z) (lowQ_lt hq.pos z) (lowP z)
        (lowP_lt hp.pos z) (lowR z) (lowR_lt hr.pos z)] at h1
    have hcases : (lowQ x = 0 ∧ lowQ x' = 1) ∨
        (lowQ x = 1 ∧ lowQ x' = 0) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · have h := hmem x hx; rwa [h1] at h
      · have h := hmem x' hx'; rwa [h2] at h
    · refine ⟨?_, ?_⟩
      · have h := hmem x' hx'; rwa [h2] at h
      · have h := hmem x hx; rwa [h1] at h
  have hN : X.card = p * r * (k0 + k1) := by
    rw [card_eq_sum_cube]
    have hrange : range q = {0, 1} := by rw [hq2]; decide
    rw [hrange, Finset.sum_comm, sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    have hslice : ∀ b < 2, (∑ a ∈ range p, ∑ c ∈ range r,
        (cube X a b c).card) = p * r * (cube X 0 b 0).card := by
      intro b hb
      rw [sum_congr rfl (g := fun _ => r * (cube X 0 b 0).card)
        (fun a ha => by
          rw [sum_congr rfl (g := fun _ => (cube X 0 b 0).card)
            (fun c hc => hconst_cube b (by omega) a (mem_range.mp ha) c
              (mem_range.mp hc)), Finset.sum_const, card_range,
            smul_eq_mul]),
        Finset.sum_const, card_range, smul_eq_mul]
      ring
    rw [hslice 0 (by norm_num), hslice 1 (by norm_num)]
    ring
  have hpdvd' : p ∣ k0 + k1 := by
    obtain ⟨t, ht⟩ := hpdvd
    rw [hN] at ht
    have h2 : p ∣ r * (k0 + k1) := by
      refine ⟨t, ?_⟩
      have heq : p * (r * (k0 + k1)) = p * (p * t) := by
        linear_combination ht
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    exact Nat.Coprime.dvd_of_dvd_mul_left
      ((Nat.coprime_primes hp hr).mpr hpr) h2
  have hrdvd' : r ∣ k0 + k1 := by
    obtain ⟨t, ht⟩ := hrdvd
    rw [hN] at ht
    have h2 : r ∣ p * (k0 + k1) := by
      refine ⟨t, ?_⟩
      have heq : r * (p * (k0 + k1)) = r * (r * t) := by
        linear_combination ht
      exact Nat.eq_of_mul_eq_mul_left hr.pos heq
    exact Nat.Coprime.dvd_of_dvd_mul_left
      ((Nat.coprime_primes hr hp).mpr (fun e => hpr e.symm)) h2
  obtain ⟨s, hs_eq⟩ := hpdvd'
  have hsum_cases : k0 + k1 = p ∨ k0 + k1 = 2 * p := by
    have hs1 : 1 ≤ s := by
      by_contra hcon
      push Not at hcon
      interval_cases s
      simp at hs_eq
      omega
    have hs2 : s ≤ 2 := by
      by_contra hcon
      push Not at hcon
      have hge : p * 3 ≤ p * s := Nat.mul_le_mul_left p hcon
      omega
    interval_cases s
    · left; omega
    · right; omega
  rcases hsum_cases with hsum | hsum
  · rw [hsum] at hrdvd'
    exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrdvd').symm
  · rw [hsum] at hrdvd'
    rcases (Nat.Prime.dvd_mul hr).mp hrdvd' with h | h
    · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr
        (by norm_num)).mp h
      exact hr2 this
    · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm

/-- **218 二元轴修正版（无条件）**：纸面结论的正确转写——
`q = 2` 时周期或 `p²r² ∣ N`（共指标铺砌入口），`r = 2` 对称。
字面 `4 ∣ N` 是额外强度，见下核心。 -/
theorem binary218_corrected (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    (q = 2 → PeriodP X ∨ p ^ 2 * r ^ 2 ∣ X.card) ∧
    (r = 2 → PeriodP X ∨ p ^ 2 * q ^ 2 ∣ X.card) := by
  obtain ⟨hqmed, hrmed⟩ :=
    SquareBatch5C.residual218MedianSupply_proved hp hq hr hpq hpr hqr
      hs hX hY hPure L R hL hR hdisj hunion hline hfree htop hRne
  obtain ⟨-, -, -, hp2dvd, -, -⟩ :=
    SquareBatch4C.residual218_pureTop_odd_axes hp hq hr hpq hpr hqr
      hs hX hY hPure hL hR hdisj hunion hline hfree htop hRne
  constructor
  · intro hq2
    have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
    have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
    rcases hrmed hr2 with hper | hrdvd
    · exact Or.inl hper
    · right
      exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hr).mpr hpr))
        (hp2dvd hp2) hrdvd)
  · intro hr2
    have hp2 : p ≠ 2 := fun e => hpr (by rw [e, hr2])
    have hq2 : q ≠ 2 := fun e => hqr (by rw [e, hr2])
    rcases hqmed hq2 with hper | hqdvd
    · exact Or.inl hper
    · right
      exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hq).mpr hpq))
        (hp2dvd hp2) hqdvd)

/-- **218 二元残余核心（未证，字面核心的真子集）**：只剩
内投影无纯顶 q、与例外孔洞（无内投影、无混合比较、臂顶位标签
唯一）两支，且已假设非周期与 `p²r² ∣ N`。 -/
def Binary218ResidualCore : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → PureTopP X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y → R ⊆ centerCube Y →
    Disjoint L R → L ∪ R = centerCube Y → LineUnion L →
    (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
    topMoment R = 0 → R.Nonempty →
    ¬ (PureTopQ X ∧ PureTopQ Y) → q = 2 → ¬ PeriodP X →
    p ^ 2 ∣ X.card → r ^ 2 ∣ X.card →
    ((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
        ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∧
      ¬ PureTopQ Y) ∨
    ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
     (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
     (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
        topP y = topP y' ∧ topR y = topR y')) →
    4 ∣ X.card

/-- **218 二元 q 轴缩减**：残余核心 ⇒ q 轴字面结论。
内投影+纯顶 q、混合比较两支已真证关闭。 -/
theorem binary218_q_of_core (hcore : Binary218ResidualCore)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty)
    (hcommon : ¬ (PureTopQ X ∧ PureTopQ Y)) (hq2 : q = 2) :
    PeriodP X ∨ 4 ∣ X.card := by
  classical
  by_cases hper : PeriodP X
  · exact Or.inl hper
  right
  have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
  have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨-, hrmed⟩ :=
    SquareBatch5C.residual218MedianSupply_proved hp hq hr hpq hpr hqr
      hs hX hY hPure L R hL hR hdisj hunion hline hfree htop hRne
  have hrdvd : r ^ 2 ∣ X.card := (hrmed hr2).resolve_left hper
  obtain ⟨-, -, -, hp2dvd, -, -⟩ :=
    SquareBatch4C.residual218_pureTop_odd_axes hp hq hr hpq hpr hqr
      hs hX hY hPure hL hR hdisj hunion hline hfree htop hRne
  have hpdvd : p ^ 2 ∣ X.card := hp2dvd hp2
  have hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0 :=
    fun z hz => (mem_filter.mp (hR hz)).2
  have hRY : R ⊆ Y := fun z hz => (mem_filter.mp (hR hz)).1
  by_cases hinside : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
      ∃ z ∈ R, topP z = topP y ∧ topR z = topR y
  · by_cases hPureQY : PureTopQ Y
    · obtain ⟨y, hy, hyP, hyQ, hyR, z, hzR, hzPtop, hzRtop⟩ := hinside
      have h := SquareBatch5C.sq_dvd_card_of_pureTopQ_fullQ hq hs
        hPureQY hy (hRY hzR)
        (by rw [coordP_eq_cast y, coordP_eq_cast z, hyP,
          (hRlow z hzR).1, hzPtop])
        (by rw [coordR_eq_cast y, coordR_eq_cast z, hyR,
          (hRlow z hzR).2.2, hzRtop])
        (by rw [(hRlow z hzR).2.1]; exact hyQ)
      simpa [hq2] using h
    · exact hcore hp hq hr hpq hpr hqr hs hX hY hPure L R hL hR hdisj
        hunion hline hfree htop hRne hcommon hq2 hper hpdvd hrdvd
        (Or.inl ⟨hinside, hPureQY⟩)
  · -- 残余循环模型与孔洞刻画（218 §3，同 5C q 轴本体）
    have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
        SquareBatch2A.scaledTopMoment R u v w = 0 := by
      intro u v w hu hv hw
      have hcenter : SquareBatch2A.scaledTopMoment (cube Y 0 0 0)
          u v w = 0 :=
        SquareBatch2A.scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr
          hpq hpr hqr hs hX hp.pos hq.pos hr.pos hu hv hw
      have hL0 : SquareBatch2A.scaledTopMoment L u v w = 0 :=
        SquareBatch2A.scaledTopMoment_lineUnion hp hq hr hline hu hv hw
      have hunion' : SquareBatch2A.scaledTopMoment (L ∪ R) u v w = 0 := by
        rw [hunion]; exact hcenter
      rw [SquareBatch2A.scaledTopMoment_union_disjoint hdisj, hL0,
        zero_add] at hunion'
      exact hunion'
    obtain ⟨k, -, -, -, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
      SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
        hp.pos hq.pos hr.pos hR hRne hfree hscaled
    have hproj : ∀ i t, (∃ z ∈ R, topP z = i.val ∧ topR z = t.val) ↔
        ¬ SquareBatch5C.CyclicHole α γ i t :=
      fun i t => SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk2
        hβ hmem hRlow i t
    have hhole : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
        SquareBatch5C.CyclicHole α γ ⟨topP y, topP_lt hp.pos y⟩
          ⟨topR y, topR_lt hr.pos y⟩ := by
      intro y hy hyP hyQ hyR
      by_contra hnot
      obtain ⟨z, hzR, hzPtop, hzRtop⟩ := (hproj _ _).mpr hnot
      exact hinside ⟨y, hy, hyP, hyQ, hyR, z, hzR, hzPtop, hzRtop⟩
    by_cases hmix : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
        ∃ z ∈ R, topP z ≠ topP y ∧ topR z ≠ topR y
    · obtain ⟨y, hy, hyP, hyQ, hyR, zM, hzMR, hmP, hmR⟩ := hmix
      have hholey := hhole y hy hyP hyQ hyR
      obtain ⟨iP, hiPne, hiPnot⟩ :=
        SquareBatch5C.exists_not_hole_left hk2 hα hholey
      obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
        (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
      obtain ⟨tR, htRne, htRnot⟩ :=
        SquareBatch5C.exists_not_hole_right hk2 hγ hholey
      obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
        (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
      exact absurd (binary218_mixed_impossible hp hq hr hpq hpr hqr hs
        hX hY hPure hq2 hp2 hr2 hpdvd hrdvd hy (hRY hzPR) (hRY hzRR)
        (hRY hzMR) hyP hyQ hyR (hRlow zP hzPR).1 (hRlow zP hzPR).2.1
        (hRlow zP hzPR).2.2 (hRlow zR hzRR).1 (hRlow zR hzRR).2.1
        (hRlow zR hzRR).2.2 (hRlow zM hzMR).1 (hRlow zM hzMR).2.1
        (hRlow zM hzMR).2.2
        (fun htopEq => hiPne (Fin.ext (by
          show iP.val = topP y
          rw [← hzPtop]; exact htopEq.symm)))
        hzRtopP.symm
        (fun htopEq => htRne (Fin.ext (by
          show tR.val = topR y
          rw [← hzRtop]; exact htopEq.symm)))
        hzPtopR.symm (Ne.symm hmP) (Ne.symm hmR)) (fun h => h.elim)
    · -- 例外支：臂顶位标签唯一（p ≥ 3，同 5C 例外分析）
      have hmix' : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ z ∈ R, topP z ≠ topP y → topR z = topR y := by
        intro y hy hyP hyQ hyR z hzR hne
        by_contra hneR
        exact hmix ⟨y, hy, hyP, hyQ, hyR, z, hzR, hne, hneR⟩
      have htops : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
          topP y = topP y' ∧ topR y = topR y' := by
        intro y hy hyP hyQ hyR y' hy' hy'P hy'Q hy'R
        by_contra hne
        have hholey := hhole y hy hyP hyQ hyR
        have hholey' := hhole y' hy' hy'P hy'Q hy'R
        obtain ⟨iP, hiPne, hiPnot⟩ :=
          SquareBatch5C.exists_not_hole_left hk2 hα hholey
        obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
          (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
        by_cases htopP : topP y = topP y'
        · have htopR : topR y ≠ topR y' := fun h => hne ⟨htopP, h⟩
          have hneP : topP zP ≠ topP y' := by
            intro hEq
            apply hiPne
            apply Fin.ext
            show iP.val = topP y
            rw [← hzPtop, hEq, htopP]
          exact htopR (hzRtopP.symm.trans
            (hmix' y' hy' hy'P hy'Q hy'R zP hzPR hneP))
        · by_cases htopR : topR y = topR y'
          · obtain ⟨tR, htRne, htRnot⟩ :=
              SquareBatch5C.exists_not_hole_right hk2 hγ hholey
            obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
              (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
            by_cases hEq : topP zR = topP y'
            · exact htopP (hzPtopR.symm.trans hEq)
            · have h := hmix' y' hy' hy'P hy'Q hy'R zR hzRR hEq
              apply htRne
              apply Fin.ext
              show tR.val = topR y
              rw [← hzRtop, h, htopR]
          · have hαeq : (α ⟨topP y, topP_lt hp.pos y⟩).val =
                (α ⟨topP y', topP_lt hp.pos y'⟩).val := by
              apply SquareBatch5C.alpha_eq_of_hole_rows hp3
                (Fin.ne_of_val_ne htopP) _ _ hholey hholey'
              · intro i'' hi''ne
                by_contra hnot
                obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                  (hproj i'' ⟨topR y', topR_lt hr.pos y'⟩).mpr hnot
                by_cases hEq : topP z = topP y
                · apply hi''ne
                  apply Fin.ext
                  show i''.val = topP y
                  rw [← hzPtop]; exact hEq
                · have h := hmix' y hy hyP hyQ hyR z hzR hEq
                  exact htopR (hzRtop.symm.trans h).symm
              · intro i'' hi''ne
                by_contra hnot
                obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                  (hproj i'' ⟨topR y, topR_lt hr.pos y⟩).mpr hnot
                by_cases hEq : topP z = topP y'
                · apply hi''ne
                  apply Fin.ext
                  show i''.val = topP y'
                  rw [← hzPtop]; exact hEq
                · have h := hmix' y' hy' hy'P hy'Q hy'R z hzR hEq
                  exact htopR (hzRtop.symm.trans h)
            by_cases hEq : topP zP = topP y'
            · have hiPeq : iP = ⟨topP y', topP_lt hp.pos y'⟩ :=
                Fin.ext (by
                  show iP.val = topP y'
                  rw [← hzPtop]; exact hEq)
              apply hiPnot
              rw [hiPeq]
              unfold SquareBatch5C.CyclicHole at hholey ⊢
              rcases hholey with h1 | ⟨h1, h2⟩
              · left; omega
              · right; exact ⟨by omega, h2⟩
            · exact htopR (hzRtopP.symm.trans
                (hmix' y' hy' hy'P hy'Q hy'R zP hzPR hEq))
      refine hcore hp hq hr hpq hpr hqr hs hX hY hPure L R hL hR hdisj
        hunion hline hfree htop hRne hcommon hq2 hper hpdvd hrdvd
        (Or.inr ⟨?_, ?_, htops⟩)
      · intro y hy hyP hyQ hyR z hzR
        by_cases h1 : topP z = topP y
        · right
          intro h2
          exact hinside ⟨y, hy, hyP, hyQ, hyR, z, hzR, h1, h2⟩
        · exact Or.inl h1
      · intro y hy hyP hyQ hyR z hzR
        by_cases h1 : topP z = topP y
        · exact Or.inl h1
        · exact Or.inr (hmix' y hy hyP hyQ hyR z hzR h1)

/-- `PureTopQ` 经 swap23 对应 `PureTopR`。 -/
theorem pureTopQ_image_swap23_iff {S : Finset (Sq p q r)} :
    PureTopQ (S.image swap23) ↔ PureTopR S := by
  constructor
  · rintro ⟨u, hu, u', hu', h1, h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
  · rintro ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
    exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩, swap23 x',
      mem_image.mpr ⟨x', hx', rfl⟩, h1, h2, hlow, htop⟩

/-- **218 二元核心缩减组装**：残余核心 ⇒ 字面
`Residual218BinaryCoreSupply`（r 轴经 swap23 搬运）。 -/
theorem residual218BinaryCoreSupply_of_core
    (hcore : Binary218ResidualCore) :
    SquareBatch5C.Residual218BinaryCoreSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  constructor
  · intro hcommon hq2
    rcases binary218_q_of_core hcore hp hq hr hpq hpr hqr hs hX hY
        hPure hL hR hdisj hunion hline hfree htop hRne hcommon hq2 with
      hper | h4
    · exact Or.inl hper
    · right; simpa [hq2] using h4
  · intro hcommon hr2
    have hcommon' : ¬ (PureTopQ (X.image swap23) ∧
        PureTopQ (Y.image swap23)) := by
      rw [pureTopQ_image_swap23_iff, pureTopQ_image_swap23_iff]
      exact hcommon
    have hdisj' : Disjoint (L.image swap23) (R.image swap23) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro z hz1 hz2
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz1
      obtain ⟨w', hw', hww⟩ := mem_image.mp hz2
      have : w' = w := swap23_injective hww
      subst this
      exact hdisj hw hw'
    have hfree' : ∀ ℓ : Finset (Sq p r q), IsTopLine ℓ →
        ¬ ℓ ⊆ R.image swap23 := by
      intro ℓ hℓ hsub
      apply hfree (ℓ.image swap23)
        (SquareBatch5C.isTopLine_image_swap23 hℓ)
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      have hwmem := hsub hw
      obtain ⟨w', hw'R, hww⟩ := mem_image.mp hwmem
      have : w' = swap23 w := by
        have h := congrArg swap23 hww
        rwa [SquareBatch5C.swap23_swap23] at h
      rw [this] at hw'R
      exact hw'R
    rcases binary218_q_of_core hcore hp hr hq hpr hpq
        (fun e => hqr e.symm) (spectralPair_swap23 hs)
        (SquareBatch5C.fullPrimPair_image_swap23 hX)
        (SquareBatch5C.fullLowStar_image_swap23 hY)
        (SquareBatch5C.pureTopP_image_swap23 hPure)
        (by rw [SquareBatch5C.centerCube_image_swap23]
            exact Finset.image_subset_image hL)
        (by rw [SquareBatch5C.centerCube_image_swap23]
            exact Finset.image_subset_image hR)
        hdisj'
        (by rw [← image_union, hunion,
            SquareBatch5C.centerCube_image_swap23])
        (SquareBatch5C.lineUnion_image_swap23 hline) hfree'
        (by rw [SquareBatch5C.topMoment_image_swap23]; exact htop)
        (hRne.image _)
        hcommon' hr2 with hper | h4
    · exact Or.inl (SquareBatch5C.periodP_of_periodP_image_swap23 hper)
    · right
      rw [card_image_of_injective _ swap23_injective] at h4
      simpa [hr2] using h4

/-! ## 3. 219 平面投影：模态特征值核心缩减

纸面 §2–3 的共同终点：某臂投影 `P_A` 有特征向量、特征值
`α ∈ (0,1)`（立方零和模态 `A·a_A/N` 或单点对角 `|Y_D|/N`），
与幂等矛盾。幂等一步真证如下；剩余核心 = 模态支撑构造
（offblock 消失 + 局部压缩形），按立方 `≥2` / 全单点拆两核心，
与 5C 两核心一一对应。 -/

/-- 源块投影对向量线性（标量版）。 -/
theorem proj_smul {X A : Finset (Sq p q r)} (c : ℂ)
    (w : Sq p q r → ℂ) (x : Sq p q r) :
    SquareBatch2B.proj X A (fun z => c * w z) x =
      c * SquareBatch2B.proj X A w x := by
  unfold SquareBatch2B.proj
  have hterm : ∀ y ∈ A, productChar x y *
        (∑ x' ∈ X, star (productChar x' y) * (c * w x')) =
      c * (productChar x y *
        ∑ x' ∈ X, star (productChar x' y) * w x') := by
    intro y _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x' _
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- **投影特征值不可能**：`A ⊆ Y` 的源块投影无 `(0,1)` 内实
特征值（幂等 `P_A² = P_A`，2B `proj_proj_inter`）。 -/
theorem proj_eigen_impossible {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y)
    {w : Sq p q r → ℂ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hw : ∃ x ∈ X, w x ≠ 0)
    (heig : ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x) :
    False := by
  obtain ⟨x, hx, hwx⟩ := hw
  have hidem : SquareBatch2B.proj X A (SquareBatch2B.proj X A w) x =
      SquareBatch2B.proj X A w x := by
    have h := SquareBatch2B.proj_proj_inter hs hX hA hA w x
    rwa [Finset.inter_self] at h
  have hstep : SquareBatch2B.proj X A (SquareBatch2B.proj X A w) x =
      (α : ℂ) * ((α : ℂ) * w x) := by
    rw [SquareBatch2B.proj_congr (v := SquareBatch2B.proj X A w)
      (v' := fun z => (α : ℂ) * w z) heig x, proj_smul, heig x hx]
  rw [hstep, heig x hx] at hidem
  have hαne : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  have hαα : (α : ℂ) * (α : ℂ) = α := by
    -- hidem : α * (α * w x) = α * w x
    have h2 : ((α : ℂ) * α) * w x = α * w x := by
      rw [mul_assoc]; exact hidem
    exact mul_right_cancel₀ hwx h2
  have hα01 : α = 0 ∨ α = 1 := by
    have h : α * α = α := by exact_mod_cast hαα
    have h' : α * (α - 1) = 0 := by linarith [h]
    rcases mul_eq_zero.mp h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases hα01 with h | h <;> linarith

/-- **219 立方模态核心（未证）**：某立方 `≥ 2` 时，某臂投影有
`(0,1)` 内特征值特征向量（219 §2 offblock 消失 + 局部压缩
`(A a_A/N) I - (a_A/N) J` 的模态支撑结论）。 -/
def Modal219CubeCore : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    (∃ a b c : ℕ, 2 ≤ (cube X a b c).card) →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- **219 单点模态核心（未证）**：全立方 `≤ 1` 时同上
（219 §3 直线分量对角标量 `|Y_D|/N`）。 -/
def Modal219SingletonCore : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, SquareBatch4C.PlanarCube (cube X a b c)) →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 1) →
    ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, SquareBatch2B.proj X A w x = (α : ℂ) * w x

/-- 模态核心 ⇒ 5C 立方核心。 -/
theorem planar219CubeCore_of_modal (hcore : Modal219CubeCore) :
    SquareBatch5C.Planar219CubeCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar a b c
  by_contra hgt
  push Not at hgt
  obtain ⟨A, hA, w, α, hα0, hα1, hw, heig⟩ :=
    hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
      hplanar ⟨a, b, c, hgt⟩
  obtain ⟨x0, hx0, -⟩ := hX
  exact proj_eigen_impossible hs ⟨x0, hx0⟩ hA hα0 hα1 hw heig

/-- 模态核心 ⇒ 5C 单点核心。 -/
theorem planar219SingletonCore_of_modal
    (hcore : Modal219SingletonCore) :
    SquareBatch5C.Planar219SingletonCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hcenter
    hnoP hnoQ hnoR hplanar hle
  obtain ⟨A, hA, w, α, hα0, hα1, hw, heig⟩ :=
    hcore hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
      hplanar hle
  obtain ⟨x0, hx0, -⟩ := hX
  exact proj_eigen_impossible hs ⟨x0, hx0⟩ hA hα0 hα1 hw heig

/-- 219 结构：无中心 ⇒ 无三重型（mask 中心计数 `a+b+c > 0`）。 -/
theorem not_triple_of_centerless (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hcenter : (centerCube Y).card = 0) :
    ¬ SquareBatch4C.TripleType X := by
  rintro ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩
  obtain ⟨-, -, -, -, hcent⟩ :=
    SquareBatch2B.triple_mask_data hp hq hr hpq hpr hqr hs hY hx hx'
      h1 h2 h3 ht1 ht2 ht3
  rw [SquareBatch2B.centerCount_image_ePt, hcenter] at hcent
  have hpos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  omega

/-- 219 结构：全单点立方 ⇒ `N ≤ pqr` 且无对型。 -/
theorem singleton219_data {X : Finset (Sq p q r)}
    (hle : ∀ a b c : ℕ, (cube X a b c).card ≤ 1) :
    X.card ≤ p * q * r ∧ ¬ SquareBatch4C.PairType01 X ∧
    ¬ SquareBatch4C.PairType02 X ∧ ¬ SquareBatch4C.PairType12 X := by
  have hcard : X.card ≤ p * q * r := by
    have h := card_le_of_cube_le (X := X) (k := 1)
      (fun a _ b _ c _ => hle a b c)
    simpa using h
  have hno : ∀ {x x' : Sq p q r}, x ∈ X → x' ∈ X →
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      x = x' := by
    intro x x' hx hx' h1 h2 h3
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
  refine ⟨hcard, ?_, ?_, ?_⟩ <;>
    rintro ⟨x, hx, x', hx', h1, h2, h3, hS⟩
  · have heq := hno hx hx' h1 h2 h3
    rw [heq] at hS
    have : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [this] at hS
    exact absurd hS (by decide)
  · have heq := hno hx hx' h1 h2 h3
    rw [heq] at hS
    have : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [this] at hS
    exact absurd hS (by decide)
  · have heq := hno hx hx' h1 h2 h3
    rw [heq] at hS
    have : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [this] at hS
    exact absurd hS (by decide)

/-! ## 4. 220 网格导出：孔洞二分本体与核心缩减

纸面 §1 取最大轴 `D`；5C 比较核心固定 q 轴（审计见文件头）。
`q` 奇时孔洞二分真证：内投影/例外支给纯满 q 比较，与残余
纯顶 q 合成 `q² ∣ N`；通用孔洞支给比较点组。剩余：
`q² ∣ N ⇒ Tiles`、大立方 `⇒ Tiles`、`q = 2` 三个更小核心。
`q` 最大且 `≥ 5` 时大立方核心由立方界关闭（见下）。 -/

/-- 残余循环模型 ⇒ 奇轴纯顶（218/220 共用，不需纯顶 p）。 -/
theorem pureTopQ_of_residual_odd (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) (hq2 : q ≠ 2) :
    PureTopQ Y := by
  have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
      SquareBatch2A.scaledTopMoment R u v w = 0 := by
    intro u v w hu hv hw
    have hcenter : SquareBatch2A.scaledTopMoment (cube Y 0 0 0)
        u v w = 0 :=
      SquareBatch2A.scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr
        hpq hpr hqr hs hX hp.pos hq.pos hr.pos hu hv hw
    have hL0 : SquareBatch2A.scaledTopMoment L u v w = 0 :=
      SquareBatch2A.scaledTopMoment_lineUnion hp hq hr hline hu hv hw
    have hunion' : SquareBatch2A.scaledTopMoment (L ∪ R) u v w = 0 := by
      rw [hunion]; exact hcenter
    rw [SquareBatch2A.scaledTopMoment_union_disjoint hdisj, hL0,
      zero_add] at hunion'
    exact hunion'
  obtain ⟨k, -, hkqle, -, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
      hp.pos hq.pos hr.pos hR hRne hfree hscaled
  have hRY : R ⊆ Y := fun z hz => (mem_filter.mp (hR hz)).1
  exact SquareBatch2A.pureTopQ_mono hRY
    (SquareBatch4C.pureTopQ_of_cyclicModel_odd hp.pos hq.pos hr.pos
      hk2 hkqle (by have := hq.two_le; omega) hα hβ hγ hmem)

/-- **220 剩余核心一（未证）**：`q² ∣ N` 支铺砌
（纸面 §1 内投影/例外支的共指标+纯标记计数排除）。 -/
def TilesOfSqDvd220 : Prop :=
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **220 剩余核心二（未证）**：某立方 `≥ q` 支铺砌
（`q` 最大且 `≥ 5` 时由立方界无条件关闭，见
`cube_lt_of_q_largest`）。 -/
def TilesOfBigCube220 : Prop :=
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **220 剩余核心三（未证）**：`q = 2` 比较支
（纸面最大轴论证不覆盖固定二元 q 轴）。 -/
def BinaryComparator220 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    q = 2 →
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

/-- `q` 最大且 `≥ 5`、无三重对 ⇒ 每立方 `< q`
（立方界 `≤ 4 ∨ ≤ min` 两两，`min < q`）。 -/
theorem cube_lt_of_q_largest (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x'))
    (hpq' : p < q) (hrq : r < q) (hq5 : 5 ≤ q) (a b c : ℕ) :
    (cube X a b c).card < q := by
  rcases cube_card_bound_no_triple hp hq hr hpq hpr hqr hs hY
      hnoP hnoQ hnoR hnotriple a b c with h | h | h | h
  · omega
  · exact lt_of_le_of_lt h (by omega)
  · exact lt_of_le_of_lt h (by
      have : min p r ≤ p := min_le_left _ _
      omega)
  · exact lt_of_le_of_lt h (by omega)

/-- **220 比较核心缩减组装**：三剩余核心 ⇒
`Grid220ComparatorSupply`（`q` 奇孔洞二分本体真证）。 -/
theorem grid220ComparatorSupply_of_cores
    (hdiv : TilesOfSqDvd220) (hbig : TilesOfBigCube220)
    (hbin : BinaryComparator220) :
    SquareBatch5C.Grid220ComparatorSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres
  classical
  by_cases hq2 : q = 2
  · exact hbin hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hq2
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ := hres
  have hres' : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty :=
    ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩
  by_cases hcube : ∀ a b c, (cube X a b c).card < q
  · have hPureQY : PureTopQ Y :=
      pureTopQ_of_residual_odd hp hq hr hpq hpr hqr hs hX hL hR hdisj
        hunion hline hfree hRne hq2
    have hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧ lowR z = 0 :=
      fun z hz => (mem_filter.mp (hR hz)).2
    have hRY : R ⊆ Y := fun z hz => (mem_filter.mp (hR hz)).1
    have hfullQ_tiles : ∀ y z : Sq p q r, y ∈ Y → z ∈ Y →
        y.1 = z.1 → y.2.2 = z.2.2 → lowQ y ≠ lowQ z →
        SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
      fun y z hy hz h1 h2 h3 =>
        hdiv hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres'
          (SquareBatch5C.sq_dvd_card_of_pureTopQ_fullQ hq hs hPureQY
            hy hz h1 h2 h3)
    by_cases hinside : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
        ∃ z ∈ R, topP z = topP y ∧ topR z = topR y
    · obtain ⟨y, hy, hyP, hyQ, hyR, z, hzR, hzPtop, hzRtop⟩ := hinside
      exact Or.inl (hfullQ_tiles y z hy (hRY hzR)
        (by rw [coordP_eq_cast y, coordP_eq_cast z, hyP,
          (hRlow z hzR).1, hzPtop])
        (by rw [coordR_eq_cast y, coordR_eq_cast z, hyR,
          (hRlow z hzR).2.2, hzRtop])
        (by rw [(hRlow z hzR).2.1]; exact hyQ))
    · have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
          SquareBatch2A.scaledTopMoment R u v w = 0 := by
        intro u v w hu hv hw
        have hcenter : SquareBatch2A.scaledTopMoment (cube Y 0 0 0)
            u v w = 0 :=
          SquareBatch2A.scaledTopMoment_cube_eq_zero_of_fullPrim hp hq
            hr hpq hpr hqr hs hX hp.pos hq.pos hr.pos hu hv hw
        have hL0 : SquareBatch2A.scaledTopMoment L u v w = 0 :=
          SquareBatch2A.scaledTopMoment_lineUnion hp hq hr hline hu hv hw
        have hunion' : SquareBatch2A.scaledTopMoment (L ∪ R) u v w = 0 := by
          rw [hunion]; exact hcenter
        rw [SquareBatch2A.scaledTopMoment_union_disjoint hdisj, hL0,
          zero_add] at hunion'
        exact hunion'
      obtain ⟨k, -, -, -, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
        SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr
          hqr hp.pos hq.pos hr.pos hR hRne hfree hscaled
      have hproj : ∀ i t, (∃ z ∈ R, topP z = i.val ∧ topR z = t.val) ↔
          ¬ SquareBatch5C.CyclicHole α γ i t :=
        fun i t => SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr hk2
          hβ hmem hRlow i t
      have hhole : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          SquareBatch5C.CyclicHole α γ ⟨topP y, topP_lt hp.pos y⟩
            ⟨topR y, topR_lt hr.pos y⟩ := by
        intro y hy hyP hyQ hyR
        by_contra hnot
        obtain ⟨z, hzR, hzPtop, hzRtop⟩ := (hproj _ _).mpr hnot
        exact hinside ⟨y, hy, hyP, hyQ, hyR, z, hzR, hzPtop, hzRtop⟩
      by_cases hmix : ∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          ∃ z ∈ R, topP z ≠ topP y ∧ topR z ≠ topR y
      · obtain ⟨y, hy, hyP, hyQ, hyR, zM, hzMR, hmP, hmR⟩ := hmix
        have hholey := hhole y hy hyP hyQ hyR
        obtain ⟨iP, hiPne, hiPnot⟩ :=
          SquareBatch5C.exists_not_hole_left hk2 hα hholey
        obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
          (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
        obtain ⟨tR, htRne, htRnot⟩ :=
          SquareBatch5C.exists_not_hole_right hk2 hγ hholey
        obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
          (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
        obtain ⟨x0, hx0, -⟩ := hX
        exact Or.inr ⟨hPureQY, ⟨x0, hx0⟩, hcube, y, zP, zR, zM, hy,
          hRY hzPR, hRY hzRR, hRY hzMR, hyP, hyQ, hyR,
          (hRlow zP hzPR).1, (hRlow zP hzPR).2.1, (hRlow zP hzPR).2.2,
          (hRlow zR hzRR).1, (hRlow zR hzRR).2.1, (hRlow zR hzRR).2.2,
          (hRlow zM hzMR).1, (hRlow zM hzMR).2.1, (hRlow zM hzMR).2.2,
          (fun htopEq => hiPne (Fin.ext (by
            show iP.val = topP y
            rw [← hzPtop]; exact htopEq.symm))),
          hzRtopP.symm,
          (fun htopEq => htRne (Fin.ext (by
            show tR.val = topR y
            rw [← hzRtop]; exact htopEq.symm))),
          hzPtopR.symm, Ne.symm hmP, Ne.symm hmR⟩
      · -- 例外支：臂顶位标签唯一 ⇒ 纯满 q 比较 ⇒ q² ∣ N
        have hmix' : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
            ∀ z ∈ R, topP z ≠ topP y → topR z = topR y := by
          intro y hy hyP hyQ hyR z hzR hne
          by_contra hneR
          exact hmix ⟨y, hy, hyP, hyQ, hyR, z, hzR, hne, hneR⟩
        have htops : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
            ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
            topP y = topP y' ∧ topR y = topR y' := by
          intro y hy hyP hyQ hyR y' hy' hy'P hy'Q hy'R
          by_contra hne
          have hholey := hhole y hy hyP hyQ hyR
          have hholey' := hhole y' hy' hy'P hy'Q hy'R
          obtain ⟨iP, hiPne, hiPnot⟩ :=
            SquareBatch5C.exists_not_hole_left hk2 hα hholey
          obtain ⟨zP, hzPR, hzPtop, hzRtopP⟩ :=
            (hproj iP ⟨topR y, topR_lt hr.pos y⟩).mpr hiPnot
          obtain ⟨tR, htRne, htRnot⟩ :=
            SquareBatch5C.exists_not_hole_right hk2 hγ hholey
          obtain ⟨zR, hzRR, hzPtopR, hzRtop⟩ :=
            (hproj ⟨topP y, topP_lt hp.pos y⟩ tR).mpr htRnot
          by_cases htopP : topP y = topP y'
          · have htopR : topR y ≠ topR y' := fun h => hne ⟨htopP, h⟩
            have hneP : topP zP ≠ topP y' := by
              intro hEq
              apply hiPne
              apply Fin.ext
              show iP.val = topP y
              rw [← hzPtop, hEq, htopP]
            exact htopR (hzRtopP.symm.trans
              (hmix' y' hy' hy'P hy'Q hy'R zP hzPR hneP))
          · by_cases htopR : topR y = topR y'
            · by_cases hEq : topP zR = topP y'
              · exact htopP (hzPtopR.symm.trans hEq)
              · have h := hmix' y' hy' hy'P hy'Q hy'R zR hzRR hEq
                apply htRne
                apply Fin.ext
                show tR.val = topR y
                rw [← hzRtop, h, htopR]
            · by_cases hp3 : 3 ≤ p
              · have hαeq : (α ⟨topP y, topP_lt hp.pos y⟩).val =
                    (α ⟨topP y', topP_lt hp.pos y'⟩).val := by
                  apply SquareBatch5C.alpha_eq_of_hole_rows hp3
                    (Fin.ne_of_val_ne htopP) _ _ hholey hholey'
                  · intro i'' hi''ne
                    by_contra hnot
                    obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                      (hproj i'' ⟨topR y', topR_lt hr.pos y'⟩).mpr hnot
                    by_cases hEq : topP z = topP y
                    · apply hi''ne
                      apply Fin.ext
                      show i''.val = topP y
                      rw [← hzPtop]; exact hEq
                    · have h := hmix' y hy hyP hyQ hyR z hzR hEq
                      exact htopR (hzRtop.symm.trans h).symm
                  · intro i'' hi''ne
                    by_contra hnot
                    obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                      (hproj i'' ⟨topR y, topR_lt hr.pos y⟩).mpr hnot
                    by_cases hEq : topP z = topP y'
                    · apply hi''ne
                      apply Fin.ext
                      show i''.val = topP y'
                      rw [← hzPtop]; exact hEq
                    · have h := hmix' y' hy' hy'P hy'Q hy'R z hzR hEq
                      exact htopR (hzRtop.symm.trans h)
                by_cases hEq : topP zP = topP y'
                · have hiPeq : iP = ⟨topP y', topP_lt hp.pos y'⟩ :=
                    Fin.ext (by
                      show iP.val = topP y'
                      rw [← hzPtop]; exact hEq)
                  apply hiPnot
                  rw [hiPeq]
                  unfold SquareBatch5C.CyclicHole at hholey ⊢
                  rcases hholey with h1 | ⟨h1, h2⟩
                  · left; omega
                  · right; exact ⟨by omega, h2⟩
                · exact htopR (hzRtopP.symm.trans
                    (hmix' y' hy' hy'P hy'Q hy'R zP hzPR hEq))
              · have hr3 : 3 ≤ r := by
                  have hp2le := hp.two_le
                  have hr2le := hr.two_le
                  omega
                have hγeq : (γ ⟨topR y, topR_lt hr.pos y⟩).val =
                    (γ ⟨topR y', topR_lt hr.pos y'⟩).val := by
                  apply SquareBatch5C.gamma_eq_of_hole_cols hr3
                    (Fin.ne_of_val_ne htopR) _ _ hholey hholey'
                  · intro t'' ht''ne
                    by_contra hnot
                    obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                      (hproj ⟨topP y', topP_lt hp.pos y'⟩ t'').mpr hnot
                    by_cases hEq : topP z = topP y
                    · exact htopP (hzPtop.symm.trans hEq).symm
                    · have h := hmix' y hy hyP hyQ hyR z hzR hEq
                      apply ht''ne
                      apply Fin.ext
                      show t''.val = topR y
                      rw [← hzRtop]; exact h
                  · intro t'' ht''ne
                    by_contra hnot
                    obtain ⟨z, hzR, hzPtop, hzRtop⟩ :=
                      (hproj ⟨topP y, topP_lt hp.pos y⟩ t'').mpr hnot
                    by_cases hEq : topP z = topP y'
                    · exact htopP (hzPtop.symm.trans hEq)
                    · have h := hmix' y' hy' hy'P hy'Q hy'R z hzR hEq
                      apply ht''ne
                      apply Fin.ext
                      show t''.val = topR y'
                      rw [← hzRtop]; exact h
                by_cases hEq : topP zR = topP y'
                · exact htopP (hzPtopR.symm.trans hEq)
                · have h := hmix' y' hy' hy'P hy'Q hy'R zR hzRR hEq
                  have htReq : tR = ⟨topR y', topR_lt hr.pos y'⟩ :=
                    Fin.ext (by
                      show tR.val = topR y'
                      rw [← hzRtop]; exact h)
                  apply htRnot
                  rw [htReq]
                  unfold SquareBatch5C.CyclicHole at hholey ⊢
                  rcases hholey with h1 | ⟨h1, h2⟩
                  · left; omega
                  · right; exact ⟨h1, by omega⟩
        have hq3 : 3 ≤ q := by have := hq.two_le; omega
        obtain ⟨y1, hy1, hy1P, hy1Q, hy1R⟩ :=
          hY.2.2.1 1 (by omega) (by norm_num)
        obtain ⟨y2, hy2, hy2P, hy2Q, hy2R⟩ :=
          hY.2.2.1 2 (by omega) (by norm_num)
        obtain ⟨htopP, htopR⟩ := htops y1 hy1 hy1P
          (by rw [hy1Q]; norm_num) hy1R y2 hy2 hy2P
          (by rw [hy2Q]; norm_num) hy2R
        exact Or.inl (hfullQ_tiles y1 y2 hy1 hy2
          (by rw [coordP_eq_cast y1, coordP_eq_cast y2, hy1P, hy2P,
            htopP])
          (by rw [coordR_eq_cast y1, coordR_eq_cast y2, hy1R, hy2R,
            htopR])
          (by rw [hy1Q, hy2Q]; norm_num))
  · exact Or.inl (hbig hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR
      hres' hcube)

/-! ## 5. 220 网格铺砌：共指标子情形与小 k 核心缩减 -/

/-- 正则网格基数公式 `N = k·pqr`。 -/
theorem card_eq_of_regularGrid {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) :
    X.card = k * (p * q * r) := by
  rw [card_eq_sum_cube]
  rw [sum_congr rfl (g := fun _ => q * (r * k)) (fun a ha => by
    rw [sum_congr rfl (g := fun _ => r * k) (fun b hb => by
      rw [sum_congr rfl (g := fun _ => k) (fun c hc =>
        hgrid a (mem_range.mp ha) b (mem_range.mp hb) c
          (mem_range.mp hc)), Finset.sum_const, card_range, smul_eq_mul]),
      Finset.sum_const, card_range, smul_eq_mul]),
    Finset.sum_const, card_range, smul_eq_mul]
  ring

/-- 网格 `k` 被两素数整除 ⇒ 共指标铺砌（220 §§2–5 的
大 `k` 子情形无条件关闭）。 -/
theorem tiles_of_regularGrid_two_prime_dvd (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {k : ℕ} (hk : 0 < k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hdvd : (p ∣ k ∧ q ∣ k) ∨ (p ∣ k ∧ r ∣ k) ∨ (q ∣ k ∧ r ∣ k)) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have hXne : X.Nonempty := by
    have h1 : (cube X 0 0 0).card = k := hgrid 0 hp.pos 0 hq.pos 0 hr.pos
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [h1]; exact hk)
    exact ⟨x, (mem_filter.mp hx).1⟩
  have hN : X.card = k * (p * q * r) := card_eq_of_regularGrid hgrid
  rcases hdvd with ⟨hpk, hqk⟩ | ⟨hpk, hrk⟩ | ⟨hqk, hrk⟩
  · apply SquareBatch3B.tiles_both_of_coindexR hp hq hr hpr hqr hs hXne
    obtain ⟨u, hu⟩ := hpk
    rw [hu] at hqk
    obtain ⟨w, hw⟩ : q ∣ u := by
      rcases (Nat.Prime.dvd_mul hq).mp hqk with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
          (fun e => hpq e.symm)
      · exact h
    use w * r
    rw [hN, hu, hw]
    ring
  · apply SquareBatch3B.tiles_both_of_coindexQ hp hq hr hpq hqr hs hXne
    obtain ⟨u, hu⟩ := hpk
    rw [hu] at hrk
    obtain ⟨w, hw⟩ : r ∣ u := by
      rcases (Nat.Prime.dvd_mul hr).mp hrk with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
          (fun e => hpr e.symm)
      · exact h
    use w * q
    rw [hN, hu, hw]
    ring
  · apply SquareBatch3B.tiles_both_of_coindexP hp hq hr hpq hpr hs hXne
    obtain ⟨u, hu⟩ := hqk
    rw [hu] at hrk
    obtain ⟨w, hw⟩ : r ∣ u := by
      rcases (Nat.Prime.dvd_mul hr).mp hrk with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
          (fun e => hqr e.symm)
      · exact h
    use w * p
    rw [hN, hu, hw]
    ring

/-- **220 单射层小 k 核心（未证）**：`k` 至多被一素数整除时
的 product 图 / shear 补集本体（220 §2）。 -/
def GridTiles220InjectiveSmallCore : Prop :=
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **220 非单射层小 k 核心（未证）**：同上，220 §§4–5
pair-only 估值 + 二元奇例外本体。 -/
def GridTiles220NonInjectiveSmallCore : Prop :=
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 小 k 核心 ⇒ 5C 单射层核心。 -/
theorem gridTiles220InjectiveCore_of_small
    (hcore : GridTiles220InjectiveSmallCore) :
    SquareBatch5C.GridTiles220InjectiveCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hgrid hinj
  obtain ⟨k, hk, hgrid'⟩ := hgrid
  by_cases hdvd : (p ∣ k ∧ q ∣ k) ∨ (p ∣ k ∧ r ∣ k) ∨ (q ∣ k ∧ r ∣ k)
  · exact tiles_of_regularGrid_two_prime_dvd hp hq hr hpq hpr hqr hs
      hk hgrid' hdvd
  · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k hk
      hgrid' (fun h => hdvd (Or.inl h)) (fun h => hdvd (Or.inr (Or.inl h)))
      (fun h => hdvd (Or.inr (Or.inr h))) hinj

/-- 小 k 核心 ⇒ 5C 非单射层核心。 -/
theorem gridTiles220NonInjectiveCore_of_small
    (hcore : GridTiles220NonInjectiveSmallCore) :
    SquareBatch5C.GridTiles220NonInjectiveCore := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hres hgrid hinj
  obtain ⟨k, hk, hgrid'⟩ := hgrid
  by_cases hdvd : (p ∣ k ∧ q ∣ k) ∨ (p ∣ k ∧ r ∣ k) ∨ (q ∣ k ∧ r ∣ k)
  · exact tiles_of_regularGrid_two_prime_dvd hp hq hr hpq hpr hqr hs
      hk hgrid' hdvd
  · exact hcore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k hk
      hgrid' (fun h => hdvd (Or.inl h)) (fun h => hdvd (Or.inr (Or.inl h)))
      (fun h => hdvd (Or.inr (Or.inr h))) hinj

/-- 单射层结构：每低位 q 切片 `topQ` 恒定。 -/
theorem topQ_const_of_injective_layer {X : Finset (Sq p q r)}
    (hinj : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card) :
    ∀ b < q, ∃ j < q, ∀ x ∈ X, lowQ x = b → topQ x = j := by
  intro b hb
  obtain ⟨j, hj, htable⟩ := hinj b hb
  refine ⟨j, hj, fun x hx hxb => ?_⟩
  have ha : lowP x < p := lowP_lt (NeZero.pos p) x
  have hc : lowR x < r := lowR_lt (NeZero.pos r) x
  have h1 := htable (lowP x) ha (lowR x) hc
  have hxmem : x ∈ cube X (lowP x) b (lowR x) :=
    mem_filter.mpr ⟨hx, rfl, hxb, rfl⟩
  have hsub : (cube X (lowP x) b (lowR x)).filter
        (fun w => topQ w = j) ⊆ cube X (lowP x) b (lowR x) :=
    filter_subset _ _
  have hcard : ((cube X (lowP x) b (lowR x)).filter
        (fun w => topQ w = j)).card =
      (cube X (lowP x) b (lowR x)).card := by
    have h2 : SquareBatch5C.tableW X b j (lowP x) (lowR x) =
        ((cube X (lowP x) b (lowR x)).card : ℤ) := h1
    unfold SquareBatch5C.tableW at h2
    exact_mod_cast h2
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have : x ∈ (cube X (lowP x) b (lowR x)).filter
      (fun w => topQ w = j) := by
    rw [heq]; exact hxmem
  exact (mem_filter.mp this).2

/-! ## 6. 221 五案：mask 数据缩减与三对型算术关闭

五案核心均带已证数据（mask 方程、立方界、无三重型）；
三对型案算术关闭到 `{2,3,5}`、`N = 120`、中心 2、每立方
恰 4 点；三对型+三重型子情形无条件矛盾。 -/

/-- 对型 mask 方程：型 `{0,1}` ⇒ `N = p·a + q·b`（`a,b > 0`）。 -/
theorem pairType01_mask_eq (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (h01 : SquareBatch4C.PairType01 X) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ X.card = p * a + q * b := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h01
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [this] at hS
    exact absurd hS (by decide)
  obtain ⟨-, -, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne h1 h2 h3
  rw [hS, SquareBatch2B.mask_sum_eq] at hcard
  simp at hcard
  refine ⟨SquareStar.aCount (Y.image SquareStar.ePt) 0,
    SquareStar.aCount (Y.image SquareStar.ePt) 1,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1, ?_⟩
  rw [hs.card_eq, hcard]

/-- 对型 mask 方程：型 `{0,2}` ⇒ `N = p·a + r·c`。 -/
theorem pairType02_mask_eq (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (h02 : SquareBatch4C.PairType02 X) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ X.card = p * a + r * c := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h02
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [this] at hS
    exact absurd hS (by decide)
  obtain ⟨-, -, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne h1 h2 h3
  rw [hS, SquareBatch2B.mask_sum_eq] at hcard
  simp at hcard
  refine ⟨SquareStar.aCount (Y.image SquareStar.ePt) 0,
    SquareStar.aCount (Y.image SquareStar.ePt) 2,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2, ?_⟩
  rw [hs.card_eq, hcard]

/-- 对型 mask 方程：型 `{1,2}` ⇒ `N = q·b + r·c`。 -/
theorem pairType12_mask_eq (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (h12 : SquareBatch4C.PairType12 X) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ X.card = q * b + r * c := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h12
  have hne : x ≠ x' := by
    intro e
    rw [e] at hS
    have : SquareBatch2B.topDiffSet x' x' = ∅ := by
      ext i; simp [SquareBatch2B.mem_topDiffSet]
    rw [this] at hS
    exact absurd hS (by decide)
  obtain ⟨-, -, hcard⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne h1 h2 h3
  rw [hS, SquareBatch2B.mask_sum_eq] at hcard
  simp at hcard
  refine ⟨SquareStar.aCount (Y.image SquareStar.ePt) 1,
    SquareStar.aCount (Y.image SquareStar.ePt) 2,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2, ?_⟩
  rw [hs.card_eq, hcard]

/-- 221 五案共同假设的缩写形（仅供本节核心登记展开）。 -/
def Peeled221Hyps (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Sq p q r)) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
  IsSpectralPair X Y ∧ FullPrimPair X ∧ FullLowStar Y ∧
  ¬ PureTopP X ∧ ¬ PureTopQ X ∧ ¬ PureTopR X ∧
  LineUnion (centerCube Y) ∧ 0 < (centerCube Y).card

/-- **221 三重型核心（未证）**：带 mask 数据
`N = pa+qb+rc`、中心 `a+b+c`（221 §1 投影特征值排除）。 -/
def Triple221Core : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, Peeled221Hyps p q r X Y →
    SquareBatch4C.TripleType X →
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      X.card = p * a + q * b + r * c ∧
      (centerCube Y).card = a + b + c) → False

/-- **221 恰一对型核心（未证）**：带 mask 方程与无三重型
（221 §2 显式铺砌 / 奇旁观者降阶）。 -/
def OneType221Core : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, Peeled221Hyps p q r X Y →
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
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **221 恰二对型核心（未证）**：带两 mask 方程、公共轴立方界
与无三重型（221 §§3–5；公共最小轴算术否决 4C 已证，
中/最大轴模态路由未证）。 -/
def TwoType221Core : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, Peeled221Hyps p q r X Y →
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
    False

/-- **221 三对型核心（未证）**：已算术关闭到 `{2,3,5}` 置换、
`N = 120`、中心 2、每立方恰 4 点（221 §1 四面体投影排除）。 -/
def ThreeType221Core : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    SquareBatch4C.PairType01 X → SquareBatch4C.PairType02 X →
    SquareBatch4C.PairType12 X →
    ((p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 2 ∧ q = 5 ∧ r = 3) ∨
     (p = 3 ∧ q = 2 ∧ r = 5) ∨ (p = 3 ∧ q = 5 ∧ r = 2) ∨
     (p = 5 ∧ q = 2 ∧ r = 3) ∨ (p = 5 ∧ q = 3 ∧ r = 2)) →
    X.card = 120 → (centerCube Y).card = 2 →
    (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 4) →
    False

/-- **221 无对型核心（未证）**：全立方单点 + `N ≤ pqr`
（221 §1 单点立方投影）。 -/
def NoneType221Core : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {X Y : Finset (Sq p q r)}, Peeled221Hyps p q r X Y →
    ¬ SquareBatch4C.TripleType X →
    ¬ SquareBatch4C.PairType01 X → ¬ SquareBatch4C.PairType02 X →
    ¬ SquareBatch4C.PairType12 X →
    (∀ a b c : ℕ, (cube X a b c).card ≤ 1) →
    X.card ≤ p * q * r → False

/-- 对型 mask 方程（aCount 版，两型共用见证）。 -/
theorem pairType_mask_aCount (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) :
    (SquareBatch4C.PairType01 X →
      X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
    (SquareBatch4C.PairType02 X →
      X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
    (SquareBatch4C.PairType12 X →
      X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2) := by
  have key : ∀ S : Finset (Fin 3), S.Nonempty →
      (∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ SquareBatch2B.topDiffSet x x' = S) →
      X.card = (if 0 ∈ S then
          p * SquareStar.aCount (Y.image SquareStar.ePt) 0 else 0) +
        (if 1 ∈ S then
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 else 0) +
        (if 2 ∈ S then
          r * SquareStar.aCount (Y.image SquareStar.ePt) 2 else 0) := by
    intro S hSne ⟨x, hx, x', hx', h1, h2, h3, hS⟩
    have hne : x ≠ x' := by
      intro e
      rw [e] at hS
      have hempty : SquareBatch2B.topDiffSet x' x' = ∅ := by
        ext i; simp [SquareBatch2B.mem_topDiffSet]
      rw [hempty] at hS
      obtain ⟨i, hi⟩ := hSne
      rw [← hS] at hi
      simp at hi
    obtain ⟨-, -, hcard⟩ :=
      SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hx hx' hne
        h1 h2 h3
    rw [hS, SquareBatch2B.mask_sum_eq] at hcard
    rw [hs.card_eq, hcard]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := key {0, 1} (by simp) h
    simpa using this
  · have := key {0, 2} (by simp) h
    simpa using this
  · have := key {1, 2} (by simp) h
    simpa using this

/-- **221 五案缩减组装**：五核心 ⇒ `Peeled221CaseSupply`。 -/
theorem peeled221CaseSupply_of_cores
    (htriple : Triple221Core) (hone : OneType221Core)
    (htwo : TwoType221Core) (hthree : ThreeType221Core)
    (hnone : NoneType221Core) :
    SquareBatch4C.Peeled221CaseSupply := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ hnoR
    hpeel hcenter
  classical
  have hhyps : Peeled221Hyps p q r X Y :=
    ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ, hnoR, hpeel,
      hcenter⟩
  have htriple_false : SquareBatch4C.TripleType X → False := by
    intro htriCase
    have htriCopy := htriCase
    obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriCase
    obtain ⟨hcardY, -, -, -, hcent⟩ :=
      SquareBatch2B.triple_mask_data hp hq hr hpq hpr hqr hs hY hx hx'
        h1 h2 h3 ht1 ht2 ht3
    rw [SquareBatch2B.centerCount_image_ePt] at hcent
    refine htriple hhyps htriCopy
      ⟨SquareStar.aCount (Y.image SquareStar.ePt) 0,
        SquareStar.aCount (Y.image SquareStar.ePt) 1,
        SquareStar.aCount (Y.image SquareStar.ePt) 2,
        SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
        SquareBatch2B.aCount_pos_sq hp hq hr hY 1,
        SquareBatch2B.aCount_pos_sq hp hq hr hY 2, ?_, hcent⟩
    rw [hs.card_eq, hcardY]
  have hnotriple_of : ¬ SquareBatch4C.TripleType X →
      ∀ x ∈ X, ∀ x' ∈ X, lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x') :=
    fun hnotri x hx x' hx' h1 h2 h3 ht =>
      hnotri ⟨x, hx, x', hx', h1, h2, h3, ht.1, ht.2.1, ht.2.2⟩
  refine ⟨htriple_false, ?_, ?_, ?_, ?_⟩
  · -- 恰一对型
    intro hcase
    by_cases htriCase : SquareBatch4C.TripleType X
    · exact absurd htriCase (fun h => htriple_false h)
    refine hone hhyps htriCase hcase ?_
    rcases hcase with ⟨h01, -, -⟩ | ⟨-, h02, -⟩ | ⟨-, -, h12⟩
    · obtain ⟨a, b, ha, hb, hN⟩ :=
        pairType01_mask_eq hp hq hr hpq hpr hqr hs hY h01
      exact ⟨a, b, ha, hb, Or.inl hN⟩
    · obtain ⟨a, c, ha, hc, hN⟩ :=
        pairType02_mask_eq hp hq hr hpq hpr hqr hs hY h02
      exact ⟨a, c, ha, hc, Or.inr (Or.inl hN)⟩
    · obtain ⟨b, c, hb, hc, hN⟩ :=
        pairType12_mask_eq hp hq hr hpq hpr hqr hs hY h12
      exact ⟨b, c, hb, hc, Or.inr (Or.inr hN)⟩
  · -- 恰二对型
    intro hcase
    by_cases htriCase : SquareBatch4C.TripleType X
    · exact htriple_false htriCase
    obtain ⟨hm01, hm02, hm12⟩ :=
      pairType_mask_aCount hp hq hr hpq hpr hqr hs hY
    refine htwo hhyps htriCase hcase
      ⟨SquareStar.aCount (Y.image SquareStar.ePt) 0,
        SquareStar.aCount (Y.image SquareStar.ePt) 1,
        SquareStar.aCount (Y.image SquareStar.ePt) 2,
        SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
        SquareBatch2B.aCount_pos_sq hp hq hr hY 1,
        SquareBatch2B.aCount_pos_sq hp hq hr hY 2, ?_⟩
      (fun a b c => cube_card_bound_no_triple hp hq hr hpq hpr hqr hs
        hY hnoP hnoQ hnoR (hnotriple_of htriCase) a b c)
    rcases hcase with ⟨h01, h02, -⟩ | ⟨h01, -, h12⟩ | ⟨-, h02, h12⟩
    · exact Or.inl ⟨hm01 h01, hm02 h02⟩
    · exact Or.inr (Or.inl ⟨hm01 h01, hm12 h12⟩)
    · exact Or.inr (Or.inr ⟨hm02 h02, hm12 h12⟩)
  · -- 三对型：算术关闭到 N = 120 核心
    rintro ⟨h01, h02, h12⟩
    have hperm := SquareBatch5C.peeled221_three_types_primes hp hq hr
      hpq hpr hqr hs hY hcenter h01 h02 h12
    obtain ⟨hpaqb, -, heq⟩ :=
      SquareBatch2B.all_pair_types_data hp hq hr hpq hpr hqr hs hY
        h01 h02 h12
    rw [SquareBatch2B.centerCount_image_ePt] at heq
    obtain ⟨hm01, -, -⟩ :=
      pairType_mask_aCount hp hq hr hpq hpr hqr hs hY
    have hN60 : X.card = 60 * (centerCube Y).card := by
      have hN : X.card =
          2 * (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) := by
        rw [hm01 h01, ← hpaqb]; ring
      have ht : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
          30 * (centerCube Y).card := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;> omega
      rw [hN, ht]; ring
    have hcenter2 : 2 ≤ (centerCube Y).card := by
      have h := min_prime_le_center_card hp hq hr hpeel hcenter
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;> simp at h ⊢ <;> omega
    by_cases htriCase : SquareBatch4C.TripleType X
    · -- 三对型 + 三重型：每立方 ≤ 2，N ≤ 60 < 120 矛盾
      obtain ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ := htriCase
      have hcube_le : ∀ a < p, ∀ b < q, ∀ c < r,
          (cube X a b c).card ≤ 2 := by
        intro a _ b _ c _
        have hinjP : (cube X a b c).card ≤ p :=
          SquareBatch2B.card_cube_le_of_topP_inj hp
            (fun u hu u' hu' hl1 hl2 hl3 hne =>
              (SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
                ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ hu hu' hne
                hl1 hl2 hl3).1) a b c
        have hinjQ : (cube X a b c).card ≤ q :=
          SquareBatch2B.card_cube_le_of_topQ_inj hq
            (fun u hu u' hu' hl1 hl2 hl3 hne =>
              (SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
                ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ hu hu' hne
                hl1 hl2 hl3).2.1) a b c
        have hinjR : (cube X a b c).card ≤ r :=
          SquareBatch2B.card_cube_le_of_topR_inj hr
            (fun u hu u' hu' hl1 hl2 hl3 hne =>
              (SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
                ⟨x, hx, x', hx', h1, h2, h3, ht1, ht2, ht3⟩ hu hu' hne
                hl1 hl2 hl3).2.2) a b c
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;> omega
      have hNle : X.card ≤ 60 := by
        have h := card_le_of_cube_le (X := X) (k := 2) hcube_le
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;> omega
      omega
    · have hcube4 : ∀ a < p, ∀ b < q, ∀ c < r,
          (cube X a b c).card ≤ 4 := by
        intro a _ b _ c _
        rcases cube_card_bound_no_triple hp hq hr hpq hpr hqr hs hY
            hnoP hnoQ hnoR (hnotriple_of htriCase) a b c with
          h | h | h | h
        · exact h
        · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ <;> simp at h ⊢ <;> omega
        · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ <;> simp at h ⊢ <;> omega
        · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ <;> simp at h ⊢ <;> omega
      have hNle : X.card ≤ 120 := by
        have h := card_le_of_cube_le (X := X) (k := 4) hcube4
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;> omega
      have hcenter_eq : (centerCube Y).card = 2 := by omega
      have hN_eq : X.card = 120 := by omega
      refine hthree hhyps htriCase h01 h02 h12 hperm hN_eq hcenter_eq ?_
      intro a ha b hb c hc
      by_contra hne
      have hlt : (cube X a b c).card < 4 :=
        lt_of_le_of_ne (hcube4 a ha b hb c hc) hne
      -- 和严格小于 120
      have hsum_lt : X.card < 120 := by
        rw [card_eq_sum_cube]
        have houter : (∑ a' ∈ range p, ∑ b' ∈ range q,
              ∑ c' ∈ range r, (cube X a' b' c').card) <
            ∑ _a' ∈ range p, q * (r * 4) := by
          apply Finset.sum_lt_sum
          · intro a' ha'
            calc (∑ b' ∈ range q, ∑ c' ∈ range r,
                  (cube X a' b' c').card)
                ≤ ∑ _b' ∈ range q, r * 4 :=
                  sum_le_sum (fun b' hb' => by
                    calc (∑ c' ∈ range r, (cube X a' b' c').card)
                        ≤ ∑ _c' ∈ range r, 4 :=
                          sum_le_sum (fun c' hc' =>
                            hcube4 a' (mem_range.mp ha') b'
                              (mem_range.mp hb') c' (mem_range.mp hc'))
                      _ = r * 4 := by
                          rw [Finset.sum_const, card_range, smul_eq_mul])
              _ = q * (r * 4) := by
                  rw [Finset.sum_const, card_range, smul_eq_mul]
          · refine ⟨a, mem_range.mpr ha, ?_⟩
            calc (∑ b' ∈ range q, ∑ c' ∈ range r,
                  (cube X a b' c').card)
                < ∑ _b' ∈ range q, r * 4 := by
                  apply Finset.sum_lt_sum
                  · intro b' hb'
                    calc (∑ c' ∈ range r, (cube X a b' c').card)
                        ≤ ∑ _c' ∈ range r, 4 :=
                          sum_le_sum (fun c' hc' =>
                            hcube4 a ha b' (mem_range.mp hb') c'
                              (mem_range.mp hc'))
                      _ = r * 4 := by
                          rw [Finset.sum_const, card_range, smul_eq_mul]
                  · refine ⟨b, mem_range.mpr hb, ?_⟩
                    calc (∑ c' ∈ range r, (cube X a b c').card)
                        < ∑ _c' ∈ range r, 4 := by
                          apply Finset.sum_lt_sum
                          · intro c' hc'
                            exact hcube4 a ha b hb c' (mem_range.mp hc')
                          · exact ⟨c, mem_range.mpr hc, hlt⟩
                      _ = r * 4 := by
                          rw [Finset.sum_const, card_range, smul_eq_mul]
              _ = q * (r * 4) := by
                  rw [Finset.sum_const, card_range, smul_eq_mul]
        have htotal : (∑ _a' ∈ range p, q * (r * 4)) = 120 := by
          rw [Finset.sum_const, card_range, smul_eq_mul]
          rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ <;> norm_num
        omega
      omega
  · -- 无对型
    rintro ⟨h01, h02, h12⟩
    by_cases htriCase : SquareBatch4C.TripleType X
    · exact htriple_false htriCase
    have hle1 : ∀ a b c : ℕ, (cube X a b c).card ≤ 1 := by
      intro a b c
      by_contra hgt
      push Not at hgt
      obtain ⟨x, hx, x', hx', hne⟩ :=
        Finset.one_lt_card.mp hgt
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      rcases cube_top_diff_cases hp hq hr hpq hpr hqr hs hY hnoP hnoQ
          hnoR hx hx' hne with h | h
      · rcases h with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht3, ht2⟩ |
          ⟨ht2, ht3, ht1⟩
        · apply h01
          have ht1' : topP x ≠ topP x' := ht1
          have ht2' : topQ x ≠ topQ x' := ht2
          have ht3' : topR x = topR x' := ht3
          refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1],
            by rw [hx2, hx'2], by rw [hx3, hx'3], ?_⟩
          ext i
          fin_cases i <;>
            simp [SquareBatch2B.mem_topDiffSet, ht1', ht2', ht3']
        · apply h02
          have ht1' : topP x ≠ topP x' := ht1
          have ht2' : topQ x = topQ x' := ht2
          have ht3' : topR x ≠ topR x' := ht3
          refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1],
            by rw [hx2, hx'2], by rw [hx3, hx'3], ?_⟩
          ext i
          fin_cases i <;>
            simp [SquareBatch2B.mem_topDiffSet, ht1', ht2', ht3']
        · apply h12
          have ht1' : topP x = topP x' := ht1
          have ht2' : topQ x ≠ topQ x' := ht2
          have ht3' : topR x ≠ topR x' := ht3
          refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1],
            by rw [hx2, hx'2], by rw [hx3, hx'3], ?_⟩
          ext i
          fin_cases i <;>
            simp [SquareBatch2B.mem_topDiffSet, ht1', ht2', ht3']
      · exact htriCase ⟨x, hxX, x', hx'X, by rw [hx1, hx'1],
          by rw [hx2, hx'2], by rw [hx3, hx'3], h.1, h.2.1, h.2.2⟩
    exact hnone hhyps htriCase h01 h02 h12 hle1
      (singleton219_data hle1).1

/-! ## 7. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 3 2 5` 二元轴修正版真调用，
周期或 `3²·5² ∣ N`。 -/
theorem example_binary218_corrected_325 {X Y L R : Finset (Sq 3 2 5)}
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hY : FullLowStar Y) (hPure : PureTopP X)
    (hL : L ⊆ centerCube Y) (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 3 2 5), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    PeriodP X ∨ 3 ^ 2 * 5 ^ 2 ∣ X.card :=
  (binary218_corrected (p := 3) (q := 2) (r := 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hX hY hPure hL hR hdisj hunion hline hfree htop
    hRne).1 rfl

/-- 例二（含 2）：`Sq 2 5 3` 最大轴立方界真调用，每立方 `< 5`。 -/
theorem example_cube_lt_253 {X Y : Finset (Sq 2 5 3)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X,
      lowP x = lowP x' → lowQ x = lowQ x' → lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x ≠ topR x'))
    (a b c : ℕ) :
    (cube X a b c).card < 5 :=
  cube_lt_of_q_largest (p := 2) (q := 5) (r := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hY hnoP hnoQ hnoR hnotriple (by norm_num)
    (by norm_num) (by norm_num) a b c

/-- 例三（含 2）：四面体顶位集 Hamming 二分真调用。 -/
theorem example_hamming_tetra :
    (∀ x ∈ ({(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)} :
        Finset (ℕ × ℕ × ℕ)), ∀ y ∈ ({(0, 0, 0), (0, 1, 1),
        (1, 0, 1), (1, 1, 0)} : Finset (ℕ × ℕ × ℕ)), x.1 = y.1) ∨
    (∀ x ∈ ({(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)} :
        Finset (ℕ × ℕ × ℕ)), ∀ y ∈ ({(0, 0, 0), (0, 1, 1),
        (1, 0, 1), (1, 1, 0)} : Finset (ℕ × ℕ × ℕ)), x.2.1 = y.2.1) ∨
    (∀ x ∈ ({(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)} :
        Finset (ℕ × ℕ × ℕ)), ∀ y ∈ ({(0, 0, 0), (0, 1, 1),
        (1, 0, 1), (1, 1, 0)} : Finset (ℕ × ℕ × ℕ)), x.2.2 = y.2.2) ∨
    ({(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)} :
        Finset (ℕ × ℕ × ℕ)).card ≤ 4 :=
  const_coord_or_card_le_four (by
    intro x hx y hy hne
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      simp [DiffTwo] at hne ⊢)

#check @const_coord_or_card_le_four
#check @cube_card_bound_no_triple
#check @binary218_mixed_impossible
#check @binary218_corrected
#check @residual218BinaryCoreSupply_of_core
#check @proj_eigen_impossible
#check @planar219CubeCore_of_modal
#check @planar219SingletonCore_of_modal
#check @grid220ComparatorSupply_of_cores
#check @gridTiles220InjectiveCore_of_small
#check @gridTiles220NonInjectiveCore_of_small
#check @peeled221CaseSupply_of_cores
#check @example_binary218_corrected_325
#check @example_cube_lt_253

#print axioms const_coord_or_card_le_four
#print axioms cube_card_bound_no_triple
#print axioms binary218_mixed_impossible
#print axioms binary218_corrected
#print axioms binary218_q_of_core
#print axioms residual218BinaryCoreSupply_of_core
#print axioms proj_eigen_impossible
#print axioms planar219CubeCore_of_modal
#print axioms planar219SingletonCore_of_modal
#print axioms grid220ComparatorSupply_of_cores
#print axioms tiles_of_regularGrid_two_prime_dvd
#print axioms gridTiles220InjectiveCore_of_small
#print axioms gridTiles220NonInjectiveCore_of_small
#print axioms peeled221CaseSupply_of_cores
#print axioms example_binary218_corrected_325
#print axioms example_cube_lt_253
#print axioms example_hamming_tetra

end PaqBRC.SquareBatch6C
