module

public import PaqBRC.SquareBatch75B10

@[expose] public section

/-!
# 三平方 batch76 线 A3：note-220 noninjective-layer 分支

目标核心（`SquareBatch11C`，原签名逐字）：
`GridTiles220NonInjectiveSmallCore11`。纸稿
`coordination/papers/note222-original/note-220.md` §§3–4；
复用 75B4（网格 X 侧铺砌）/75B10（comparer 矩形、
swap13 搬运）/65C1（残余循环模型、孔洞分析）/5C
（`tableW` 对比恒定）已验件。

本文件真证（无条件，actual 点集/actual 残余，不用
virtual subspace cardinal 当 actual point set）：
1. **repeated profile overlap geometry**：纯顶-free 下
   立方内两点至多同意一顶坐标；`tableW ≥ 2` 的层内
   两真点 `topP`、`topR` 皆异。
2. **tableW 恒定**（220 §1 `W_d` 恒定的 q 轴形）：
   armQ 点 + 中心三比较点（纯 p/纯 r/混合）+ 立方
   `< q` ⇒ 每 `lowQ` 切片每顶层表在 `(lowP, lowR)`
   上恒定（5C 对比 + `constant_table_of_contrasts`
   真消费；`regularGrid220_of_comparators` 只导出网格，
   本件导出恒定本体）。
3. **profile 推论**：恒定 + 网格 `k` + noninjective
   见证切片 ⇒ 见证切片每层 profile `< k`、层和 `= k`、
   `k ≠ 1`（k=1 支在比较点存在时真空）、profile
   二分（全 `≤ 1` 的 q-active 形，恰 `k` 层取 1；
   或某层 `≥ 2` 的 repeated 形，每立方该层两真点
   横向顶皆异）。
4. **比较点二分**：残余循环模型（组数 `< q`）+
   `3 ≤ p, q` ⇒ `q² ∣ N` 或中心三比较点存在
   （generic hole）；`k < q` 网格下 `q² ∤ N` 数值
   排除例外支。组装：原核心假设子集 + `k < q` +
   轴序 `p < q ∨ r < q` ⇒ 全切片恒定 + `k ≠ 1` +
   profile 二分。
5. **general layer rectangle**：无 hinj 的 p 臂/q 臂
   与 r 臂/q 臂比较 ⇒ 每 `topQ` 层矩形矩与层无关
   （75B10 矩形的 general 形，§4 active 切片谱输入）。

残余（文末精确登记）：k ≥ 2 双岸铺砌本体
（§4 active/inactive 分案 + bundle 对齐 +
two-primary common mate + Y shear）、`k ≥ q` /
`p = 2` / `q = 2` / q 最小轴序情形。
无新 supply Prop、无 sorry/新公理、不改历史定义。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76A3

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. profile 界与 repeated overlap geometry -/

/-- `tableW` 非负。 -/
theorem tableW_nonneg (X : Finset (Sq p q r)) (b j a c : ℕ) :
    0 ≤ SquareBatch5C.tableW X b j a c :=
  Int.natCast_nonneg _

/-- `tableW` 不超过立方基数。 -/
theorem tableW_le_cube_card (X : Finset (Sq p q r))
    (b j a c : ℕ) :
    SquareBatch5C.tableW X b j a c ≤ (cube X a b c).card := by
  unfold SquareBatch5C.tableW
  exact_mod_cast card_filter_le _ _

/-- 网格 `k` 下 `tableW ≤ k`。 -/
theorem tableW_le_of_grid {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card = k)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (j : ℕ) :
    SquareBatch5C.tableW X b j a c ≤ k := by
  have h := tableW_le_cube_card X b j a c
  rw [hgrid a ha b hb c hc] at h
  exact h

/-- 低位+顶位同 ⇒ q 坐标同（65C1 p/r 版的 q 版）。 -/
theorem snd_fst_eq_of_lowQ_topQ {x y : Sq p q r}
    (h1 : lowQ x = lowQ y) (h2 : topQ x = topQ y) :
    x.2.1 = y.2.1 := by
  rw [coordQ_eq_cast x, coordQ_eq_cast y, h1, h2]

/-- **同意两顶 ⇒ 同点（P,Q 版）**：同立方两真点
`topP`、`topQ` 皆同且无纯顶 r ⇒ 两点相等
（220 §4 立方匹配几何：不同点至多同意一顶）。 -/
theorem eq_of_agree_topP_topQ {X : Finset (Sq p q r)}
    (hnoR : ¬ PureTopR X)
    {a b c : ℕ} {x x' : Sq p q r}
    (hx : x ∈ cube X a b c) (hx' : x' ∈ cube X a b c)
    (hP : topP x = topP x') (hQ : topQ x = topQ x') :
    x = x' := by
  obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, h1', h2', h3'⟩ := mem_filter.mp hx'
  have hR : topR x = topR x' := by
    by_contra hne
    exact hnoR ⟨x, hxX, x', hx'X,
      SquareBatch65C1.fst_eq_of_lowP_topP (by rw [h1, h1']) hP,
      snd_fst_eq_of_lowQ_topQ (by rw [h2, h2']) hQ,
      by rw [h3, h3'], hne⟩
  exact Prod.ext
    (SquareBatch65C1.fst_eq_of_lowP_topP (by rw [h1, h1']) hP)
    (Prod.ext (snd_fst_eq_of_lowQ_topQ (by rw [h2, h2']) hQ)
      (SquareBatch65C1.snd_snd_eq_of_lowR_topR
        (by rw [h3, h3']) hR))

/-- **同意两顶 ⇒ 同点（P,R 版）**。 -/
theorem eq_of_agree_topP_topR {X : Finset (Sq p q r)}
    (hnoQ : ¬ PureTopQ X)
    {a b c : ℕ} {x x' : Sq p q r}
    (hx : x ∈ cube X a b c) (hx' : x' ∈ cube X a b c)
    (hP : topP x = topP x') (hR : topR x = topR x') :
    x = x' := by
  obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, h1', h2', h3'⟩ := mem_filter.mp hx'
  have hQ : topQ x = topQ x' := by
    by_contra hne
    exact hnoQ ⟨x, hxX, x', hx'X,
      SquareBatch65C1.fst_eq_of_lowP_topP (by rw [h1, h1']) hP,
      SquareBatch65C1.snd_snd_eq_of_lowR_topR
        (by rw [h3, h3']) hR,
      by rw [h2, h2'], hne⟩
  exact Prod.ext
    (SquareBatch65C1.fst_eq_of_lowP_topP (by rw [h1, h1']) hP)
    (Prod.ext (snd_fst_eq_of_lowQ_topQ (by rw [h2, h2']) hQ)
      (SquareBatch65C1.snd_snd_eq_of_lowR_topR
        (by rw [h3, h3']) hR))

/-- **同意两顶 ⇒ 同点（Q,R 版）**。 -/
theorem eq_of_agree_topQ_topR {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X)
    {a b c : ℕ} {x x' : Sq p q r}
    (hx : x ∈ cube X a b c) (hx' : x' ∈ cube X a b c)
    (hQ : topQ x = topQ x') (hR : topR x = topR x') :
    x = x' := by
  obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, h1', h2', h3'⟩ := mem_filter.mp hx'
  have hP : topP x = topP x' := by
    by_contra hne
    exact hnoP ⟨x, hxX, x', hx'X,
      Prod.ext (snd_fst_eq_of_lowQ_topQ (by rw [h2, h2']) hQ)
        (SquareBatch65C1.snd_snd_eq_of_lowR_topR
          (by rw [h3, h3']) hR),
      by rw [h1, h1'], hne⟩
  exact Prod.ext
    (SquareBatch65C1.fst_eq_of_lowP_topP (by rw [h1, h1']) hP)
    (Prod.ext (snd_fst_eq_of_lowQ_topQ (by rw [h2, h2']) hQ)
      (SquareBatch65C1.snd_snd_eq_of_lowR_topR
        (by rw [h3, h3']) hR))

/-- **repeated profile overlap**（220 §4）：立方内
`topQ = j` 层至少两真点（`tableW ≥ 2`）且纯顶-free
⇒ 该层有两不同真点，`topP`、`topR` 皆异
（同层重复必横向全异，actual overlap geometry）。 -/
theorem exists_pair_of_tableW_ge_two
    {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    {a b c j : ℕ}
    (hW : 2 ≤ SquareBatch5C.tableW X b j a c) :
    ∃ x ∈ cube X a b c, ∃ x' ∈ cube X a b c,
      x ≠ x' ∧ topQ x = j ∧ topQ x' = j ∧
      topP x ≠ topP x' ∧ topR x ≠ topR x' := by
  classical
  have hcard : 2 ≤ ((cube X a b c).filter
      fun x => topQ x = j).card := by
    have h := hW
    unfold SquareBatch5C.tableW at h
    exact_mod_cast h
  obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.mp hcard
  obtain ⟨hxC, hxQ⟩ := mem_filter.mp hx
  obtain ⟨hx'C, hx'Q⟩ := mem_filter.mp hx'
  refine ⟨x, hxC, x', hx'C, hne, hxQ, hx'Q, ?_, ?_⟩
  · intro hP
    exact hne (eq_of_agree_topP_topQ hnoR hxC hx'C hP
      (by rw [hxQ, hx'Q]))
  · intro hR
    exact hne (eq_of_agree_topQ_topR hnoP hxC hx'C
      (by rw [hxQ, hx'Q]) hR)

/-! ## 1. tableW 恒定（220 §1 W_d 恒定，q 轴形） -/

/-- **tableW 切片恒定**：armQ 点 `y` + 中心三比较点
`zP`（顶 p 异、顶 r 同）、`zR`（顶 p 同、顶 r 异）、
`zM`（顶 p、r 皆异）+ 切片 `b` 每立方 `< q`
⇒ 每顶层表 `tableW X b j · ·` 在 `(lowP, lowR)` 上
恒定。5C 混合/行/列对比 + pointwise 空层
（`min_d W_d = 0`）+ `constant_table_of_contrasts`
真消费，不用 median、不假设层间不交。 -/
theorem tableW_const_of_comparators
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {y zP zR zM : Sq p q r}
    (hy : y ∈ Y) (hzP : zP ∈ Y) (hzR : zR ∈ Y)
    (hzM : zM ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP0 : lowP zP = 0) (hzPQ : lowQ zP = 0)
    (hzPR : lowR zP = 0)
    (hzR0 : lowP zR = 0) (hzRQ : lowQ zR = 0)
    (hzRR : lowR zR = 0)
    (hzM0 : lowP zM = 0) (hzMQ : lowQ zM = 0)
    (hzMR : lowR zM = 0)
    (htopP : topP y ≠ topP zP) (htopPR : topR y = topR zP)
    (htopRP : topP y = topP zR) (htopR : topR y ≠ topR zR)
    (htopMP : topP y ≠ topP zM) (htopMR : topR y ≠ topR zM)
    {b : ℕ} (hb : b < q)
    (hcube : ∀ a < p, ∀ c < r, (cube X a b c).card < q) :
    ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p, ∀ c' < r,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j a' c' := by
  classical
  have hconst := SquareBatch5C.constant_table_of_contrasts
    hq.two_le
    (W := fun j a c =>
      SquareBatch5C.tableW X b j.val a.val c.val)
    (fun j a c => tableW_nonneg X b j.val a.val c.val)
    (fun j j' a a' c c' =>
      SquareBatch5C.tableW_mixed_contrast hp hq hr hpq hpr
        hqr hs hy hzM hyP hyQ hyR hzM0 hzMQ hzMR htopMP
        htopMR hb j.isLt j'.isLt a.isLt a'.isLt c.isLt
        c'.isLt)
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
      exact SquareBatch5C.tableW_rowsum_diff hp hq hr hpq
        hpr hqr hs hy hzP hyP hyQ hyR hzP0 hzPQ hzPR htopP
        htopPR hb j.isLt j'.isLt a.isLt a'.isLt)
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
      exact SquareBatch5C.tableW_colsum_diff hp hq hr hpq
        hpr hqr hs hy hzR hyP hyQ hyR hzR0 hzRQ hzRR
        htopRP htopR hb j.isLt j'.isLt c.isLt c'.isLt)
    (fun a c => by
      obtain ⟨j, hj⟩ :=
        SquareBatch64C1.exists_tableW_eq_zero_of_cube_lt
          (hcube a.val a.isLt c.val c.isLt)
      exact ⟨j, hj⟩)
  intro j hj a ha c hc a' ha' c' hc'
  exact hconst ⟨j, hj⟩ ⟨a, ha⟩ ⟨c, hc⟩ ⟨a', ha'⟩ ⟨c', hc'⟩

/-! ## 2. profile 推论：见证切片、k ≠ 1、二分 -/

/-- **见证切片 profile**：网格 `k` + 切片 `b` 表恒定
+ noninjective 见证（每层 `j < q` 有立方表值 `≠ k`）
⇒ 每层 profile `< k` 且层和 `= k`（actual repeated
profile 的精确形：无单层满、无 inactive 切片）。 -/
theorem witness_profile_lt_and_sum
    (hq : q.Prime)
    {X : Finset (Sq p q r)} {k b : ℕ} (hb : b < q)
    (hgrid : ∀ a < p, ∀ b' < q, ∀ c < r,
      (cube X a b' c).card = k)
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j a' c')
    (hwit : ∀ j < q, ∃ a < p, ∃ c < r,
      SquareBatch5C.tableW X b j a c ≠ k) :
    (∀ j < q, SquareBatch5C.tableW X b j 0 0 < k) ∧
    (∑ j ∈ range q, SquareBatch5C.tableW X b j 0 0) = k := by
  classical
  have hp0 : 0 < p := NeZero.pos p
  have hr0 : 0 < r := NeZero.pos r
  constructor
  · intro j hj
    obtain ⟨a, ha, c, hc, hne⟩ := hwit j hj
    have hle : SquareBatch5C.tableW X b j 0 0 ≤ k :=
      tableW_le_of_grid hgrid hp0 hb hr0 j
    have heq : SquareBatch5C.tableW X b j 0 0 =
        SquareBatch5C.tableW X b j a c :=
      hconst j hj 0 hp0 0 hr0 a ha c hc
    omega
  · have h := SquareBatch5C.cube_card_eq_sum_tableW
      hq.pos X 0 b 0
    rw [hgrid 0 hp0 b hb 0 hr0] at h
    exact h.symm

/-- **k = 1 支真空**（比较点恒定下）：见证切片
profile 每层 `< 1` ⇒ 全零，与层和 `= 1` 矛盾。
即 noninjective + 表恒定 ⇒ `k ≠ 1`；核心结论
`k = 1 → TilesG Y` 在此支无需 shear 本体。 -/
theorem k_ne_one_of_witness_profile
    {X : Finset (Sq p q r)} {k b : ℕ}
    (hprof : ∀ j < q, SquareBatch5C.tableW X b j 0 0 < k)
    (hsum : (∑ j ∈ range q,
      SquareBatch5C.tableW X b j 0 0) = k)
    (hk : k = 1) : False := by
  subst hk
  have hzero : ∀ j ∈ range q,
      SquareBatch5C.tableW X b j 0 0 = 0 := by
    intro j hj
    have h1 := hprof j (mem_range.mp hj)
    have h2 := tableW_nonneg X b j 0 0
    omega
  rw [sum_congr rfl hzero] at hsum
  simp at hsum

/-- **profile 二分**（220 §4 active/repeated）：
见证切片 profile 或全 `≤ 1`（q-active 形：恰 `k`
层 profile `= 1`，其余 `0`；每立方恰 `k` 个不同
`topQ` 层各一真点），或某层 `≥ 2`（repeated 形：
每立方该层至少两真点）。 -/
theorem witness_profile_dichotomy
    {X : Finset (Sq p q r)} {k b : ℕ}
    (hsum : (∑ j ∈ range q,
      SquareBatch5C.tableW X b j 0 0) = k) :
    ((∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1) ∧
      ((range q).filter
        fun j => SquareBatch5C.tableW X b j 0 0 = 1).card
        = k) ∨
    (∃ j < q, 2 ≤ SquareBatch5C.tableW X b j 0 0) := by
  classical
  by_cases h : ∀ j < q,
      SquareBatch5C.tableW X b j 0 0 ≤ 1
  · left
    refine ⟨h, ?_⟩
    have hsum' : (∑ j ∈ range q,
        SquareBatch5C.tableW X b j 0 0) =
        ((range q).filter
          fun j => SquareBatch5C.tableW X b j 0 0 = 1).card := by
      calc (∑ j ∈ range q, SquareBatch5C.tableW X b j 0 0)
          = ∑ j ∈ range q,
              if SquareBatch5C.tableW X b j 0 0 = 1 then
                (1 : ℤ) else 0 := by
            apply sum_congr rfl
            intro j hj
            by_cases hj1 :
                SquareBatch5C.tableW X b j 0 0 = 1
            · rw [if_pos hj1, hj1]
            · rw [if_neg hj1]
              have hle := h j (mem_range.mp hj)
              have hnn := tableW_nonneg X b j 0 0
              omega
        _ = ∑ _j ∈ (range q).filter
              (fun j => SquareBatch5C.tableW X b j 0 0 = 1),
              (1 : ℤ) := (sum_filter _ _).symm
        _ = ((range q).filter
              fun j => SquareBatch5C.tableW X b j 0 0 = 1).card := by
            simp
    omega
  · right
    push Not at h
    obtain ⟨j, hj, hgt⟩ := h
    exact ⟨j, hj, by omega⟩

/-! ## 3. 比较点存在性二分（220 §1 generic hole 形） -/

/-- **比较点或 `q² ∣ N`**：残余循环模型（组数
`m < q`）+ `FullLowStar` + `3 ≤ p, q` ⇒ 或
`q² ∣ X.card`（内投影/全例外支，65C1 分析），或
存在 armQ 点 `y` 与中心三比较点 `zP/zR/zM`
（generic hole 支，64C1 `comparators_of_generic_hole`
真消费），顶位模式恰 `tableW_const_of_comparators`
输入形。actual 残余点集，不用 virtual cardinal。 -/
theorem comparators_or_sq_dvd_of_residual_model
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    {X Y R : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hRY : R ⊆ Y)
    {m : ℕ} (hm : 2 ≤ m) (hmq : m < q)
    {α : Fin p → Fin m} {β : Fin q → Fin m}
    {γ : Fin r → Fin m}
    (hα : Function.Surjective α)
    (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      SquareBatch2A.mkTop (p := p) (q := q) (r := r) 0 0 0
          i.val j.val t.val ∈ R ↔
        SquareBatch2A.InCyclicInterval (α i) (β j) (γ t))
    (hRlow : ∀ z ∈ R, lowP z = 0 ∧ lowQ z = 0 ∧
      lowR z = 0) :
    q ^ 2 ∣ X.card ∨
    ∃ y zP zR zM : Sq p q r, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧
      zM ∈ Y ∧
      lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
      lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
      lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
      lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
      topP y ≠ topP zP ∧ topR y = topR zP ∧
      topP y = topP zR ∧ topR y ≠ topR zR ∧
      topP y ≠ topP zM ∧ topR y ≠ topR zM := by
  have hPure : PureTopQ Y :=
    SquareBatch2A.pureTopQ_mono hRY
      (SquareBatch2A.pureTopQ_of_cyclicModel hp.pos hq.pos
        hr.pos hm hmq hα hγ hmem)
  have hanalyze : ∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 →
      lowR y = 0 →
      q ^ 2 ∣ X.card ∨
      (∃ zP zR zM : Sq p q r, zP ∈ Y ∧ zR ∈ Y ∧ zM ∈ Y ∧
        lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
        lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
        lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
        topP y ≠ topP zP ∧ topR y = topR zP ∧
        topP y = topP zR ∧ topR y ≠ topR zR ∧
        topP y ≠ topP zM ∧ topR y ≠ topR zM) ∨
      (m = 2 ∧
        (∀ i', α i' = α ⟨topP y, topP_lt hp.pos y⟩ →
          i' = ⟨topP y, topP_lt hp.pos y⟩) ∧
        (∀ t', γ t' = γ ⟨topR y, topR_lt hr.pos y⟩ →
          t' = ⟨topR y, topR_lt hr.pos y⟩) ∧
        SquareBatch5C.CyclicHole α γ
          ⟨topP y, topP_lt hp.pos y⟩
          ⟨topR y, topR_lt hr.pos y⟩) := by
    intro y hy hyP hyQ hyR
    by_cases hhole : SquareBatch5C.CyclicHole α γ
        ⟨topP y, topP_lt hp.pos y⟩
        ⟨topR y, topR_lt hr.pos y⟩
    · by_cases hmixed : ∃ i' t',
          i' ≠ ⟨topP y, topP_lt hp.pos y⟩ ∧
          t' ≠ ⟨topR y, topR_lt hr.pos y⟩ ∧
          ¬ SquareBatch5C.CyclicHole α γ i' t'
      · right; left
        obtain ⟨zP, zR, zM, hzP, hzR, hzM, hzP1, hzP2,
          hzP3, hzR1, hzR2, hzR3, hzM1, hzM2, hzM3,
          hPP, hPR, hRP, hRR, hMP, hMR⟩ :=
          SquareBatch64C1.comparators_of_generic_hole hp hq
            hr hm hα hβ hγ hmem hRlow hhole hmixed
        exact ⟨zP, zR, zM, hRY hzP, hRY hzR, hRY hzM,
          hzP1, hzP2, hzP3, hzR1, hzR2, hzR3, hzM1, hzM2,
          hzM3, Ne.symm hPP, hPR.symm, hRP.symm,
          Ne.symm hRR, Ne.symm hMP, Ne.symm hMR⟩
      · right; right
        obtain ⟨hm2, hs1, hs2⟩ :=
          SquareBatch65C1.exceptional_of_hole_no_mixed hm
            hα hγ hhole hmixed
        exact ⟨hm2, hs1, hs2, hhole⟩
    · left
      obtain ⟨z, hzR, hzP, hzR'⟩ :=
        (SquareBatch5C.exists_mem_R_iff_not_hole hp hq hr
          hm hβ hmem hRlow ⟨topP y, topP_lt hp.pos y⟩
          ⟨topR y, topR_lt hr.pos y⟩).mpr hhole
      obtain ⟨hz1, hz2, hz3⟩ := hRlow z hzR
      exact SquareBatch65C1.sq_dvd_of_arm_interior hq hs
        hPure hRY hy hzR hyP hyQ hyR hz1 hz2 hz3 hzP.symm
        hzR'.symm
  obtain ⟨y1, hy1, hy1P, hy1Q, hy1R⟩ :=
    hY.2.2.1 1 (by omega) one_ne_zero
  obtain ⟨y2, hy2, hy2P, hy2Q, hy2R⟩ :=
    hY.2.2.1 2 (by omega) (by norm_num)
  rcases hanalyze y1 hy1 hy1P (by rw [hy1Q]; norm_num)
      hy1R with h | h | ⟨hm2, hs1, hs2, hhole1⟩
  · exact Or.inl h
  · obtain ⟨zP, zR, zM, hz⟩ := h
    exact Or.inr ⟨y1, zP, zR, zM, hy1, hz.1, hz.2.1,
      hz.2.2.1, hy1P, by rw [hy1Q]; norm_num, hy1R,
      hz.2.2.2⟩
  rcases hanalyze y2 hy2 hy2P (by rw [hy2Q]; norm_num)
      hy2R with h | h | ⟨-, hs1', hs2', hhole2⟩
  · exact Or.inl h
  · obtain ⟨zP, zR, zM, hz⟩ := h
    exact Or.inr ⟨y2, zP, zR, zM, hy2, hz.1, hz.2.1,
      hz.2.2.1, hy2P, by rw [hy2Q]; norm_num, hy2R,
      hz.2.2.2⟩
  left
  subst hm2
  set i1 : Fin p := ⟨topP y1, topP_lt hp.pos y1⟩ with hi1
  set i2 : Fin p := ⟨topP y2, topP_lt hp.pos y2⟩ with hi2
  set t1 : Fin r := ⟨topR y1, topR_lt hr.pos y1⟩ with ht1
  set t2 : Fin r := ⟨topR y2, topR_lt hr.pos y2⟩ with ht2
  have hαeq : α i1 = α i2 := by
    by_contra hne
    obtain ⟨j, hj1, hj2⟩ :=
      SquareBatch5C.exists_ne_ne_of_three_le hp3 i1 i2
    have hj : α j = α i1 ∨ α j = α i2 := by
      have h1 := (α j).isLt
      have h2 := (α i1).isLt
      have h3 := (α i2).isLt
      have hne' : (α i1).val ≠ (α i2).val :=
        fun h => hne (Fin.ext h)
      rcases (by omega : (α j).val = (α i1).val ∨
          (α j).val = (α i2).val) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hj with h | h
    · exact hj1 (hs1 j h)
    · exact hj2 (hs1' j h)
  have hii : i1 = i2 := (hs1 i2 hαeq.symm).symm
  have hγeq : γ t1 = γ t2 := by
    unfold SquareBatch5C.CyclicHole at hhole1 hhole2
    have h1 := (γ t1).isLt
    have h2 := (γ t2).isLt
    have h3 := (α i1).isLt
    have hαv : (α i1).val = (α i2).val := by rw [hαeq]
    apply Fin.ext
    rcases hhole1 with h | ⟨h, h'⟩ <;>
      rcases hhole2 with h'' | ⟨h'', h'''⟩ <;> omega
  have htt : t1 = t2 := (hs2 t2 hγeq.symm).symm
  have htopP : topP y1 = topP y2 := congrArg Fin.val hii
  have htopR : topR y1 = topR y2 := congrArg Fin.val htt
  exact SquareBatch64C1.sq_dvd_of_exceptional_rows hq hs
    hPure hy1 hy2
    (SquareBatch65C1.fst_eq_of_lowP_topP
      (by rw [hy1P, hy2P]) htopP)
    (SquareBatch65C1.snd_snd_eq_of_lowR_topR
      (by rw [hy1R, hy2R]) htopR)
    (by rw [hy1Q, hy2Q]; norm_num)

/-- **`q² ∤ N`（`k < q` 网格）**：`N = k·pqr`、
`0 < k < q`、三素数互异 ⇒ `q² ∤ N`
（否则 `q ∣ k`）。例外支在此数值排除。 -/
theorem not_sq_dvd_of_grid_lt
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r)
    {X : Finset (Sq p q r)} {k : ℕ}
    (hk0 : 0 < k) (hkq : k < q)
    (hN : X.card = k * (p * q * r)) :
    ¬ q ^ 2 ∣ X.card := by
  intro hdvd
  rw [hN] at hdvd
  have h1 : q ∣ k * (p * r) := by
    have h2 : q * q ∣ q * (k * (p * r)) := by
      have heq : k * (p * q * r) = q * (k * (p * r)) := by
        ring
      rw [heq] at hdvd
      simpa [pow_two] using hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h2
  rcases (hq.dvd_mul.mp h1) with h | h
  · exact absurd (Nat.le_of_dvd hk0 h) (by omega)
  · rcases (hq.dvd_mul.mp h) with h' | h'
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        h').symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h')

/-! ## 4. 核心形组装：恒定 + k ≠ 1 + profile 二分 -/

/-- **noninjective 核心形组装（比较点支闭合部分）**：
原核心假设子集（素数互异、`3 ≤ p, q`、谱对、满阶差、
低位星形、纯顶-free、actual 残余分解、网格 `k`、
`0 < k < q`、noninjective 见证、`N = k·pqr`）+
轴序 `p < q ∨ r < q`（残余组数 `< q`）
⇒ 每切片表恒定、见证切片 profile `< k` 层和 `= k`、
`k ≠ 1`、profile 二分。k ≥ 2 双岸铺砌见残余登记。 -/
theorem noninj_profile_of_core_hyps
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hord : p < q ∨ r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧
      L ∪ R = centerCube Y ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk0 : 0 < k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hwit : ∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
      SquareBatch5C.tableW X b j a c ≠ k) :
    (∀ b < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j a' c') ∧
    k ≠ 1 ∧
    ∃ b < q,
      (∀ j < q, SquareBatch5C.tableW X b j 0 0 < k) ∧
      (∑ j ∈ range q, SquareBatch5C.tableW X b j 0 0) = k ∧
      (((∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1) ∧
        ((range q).filter
          fun j => SquareBatch5C.tableW X b j 0 0 = 1).card
          = k) ∨
      (∃ j < q, 2 ≤ SquareBatch5C.tableW X b j 0 0)) := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, -,
    hRne⟩ := hres
  obtain ⟨m, hm2, hmp, hmqle, hmr, α, β, γ, hα, hβ, hγ,
    hmem, hRY, hRlow⟩ :=
    SquareBatch65C1.cyclicModel_of_original_residual hp hq
      hr hpq hpr hqr hs hX hR hdisj hunion hline hfree hRne
  have hmq : m < q := by
    rcases hord with h | h <;> omega
  rcases comparators_or_sq_dvd_of_residual_model hp hq hr
      hpq hpr hqr hp3 hq3 hs hY hRY hm2 hmq hα hβ hγ hmem
      hRlow with hsq | hcomp
  · exact absurd hsq
      (not_sq_dvd_of_grid_lt hp hq hr hpq hqr hk0 hkq hN)
  obtain ⟨y, zP, zR, zM, hy, hzP, hzR, hzM, hyP, hyQ,
    hyR, hzP0, hzPQ, hzPR, hzR0, hzRQ, hzRR, hzM0, hzMQ,
    hzMR, htopP, htopPR, htopRP, htopR, htopMP, htopMR⟩ :=
    hcomp
  have hconst : ∀ b < q, ∀ j < q, ∀ a < p, ∀ c < r,
      ∀ a' < p, ∀ c' < r,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j a' c' := by
    intro b hb
    exact tableW_const_of_comparators hp hq hr hpq hpr hqr
      hs hy hzP hzR hzM hyP hyQ hyR hzP0 hzPQ hzPR hzR0
      hzRQ hzRR hzM0 hzMQ hzMR htopP htopPR htopRP htopR
      htopMP htopMR hb
      (fun a ha c hc => by
        rw [hgrid a ha b hb c hc]; exact hkq)
  obtain ⟨b, hb, hwitb⟩ := hwit
  obtain ⟨hprof, hsum⟩ := witness_profile_lt_and_sum hq hb
    hgrid (hconst b hb) hwitb
  refine ⟨hconst, fun hk1 =>
    k_ne_one_of_witness_profile hprof hsum hk1, b, hb,
    hprof, hsum, witness_profile_dichotomy hsum⟩

/-! ## 5. general layer rectangle（无 hinj，75B10 推广） -/

/-- **general comparer layer 矩形相等**（220 §4
active 切片谱输入）：p 臂/q 臂比较点（无单射层假设）
⇒ 每 `topQ` 层矩形矩
`∑_c (ζ_r^w)^c ∑_{x∈cube a b c, topQ=j} (ζ_p^t)^{topP x}`
与层 `j` 无关（相对 `q²/p²` 分离 + 相对素数 `q`
系数分离，actual 层点集）。75B10 矩形是缺失层下
此矩 `= 0` 的特例。 -/
theorem layerRect_eq_of_comparer_armQP
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yQ : Sq p q r} (hyP : yP ∈ Y) (hyQ : yQ ∈ Y)
    {t s : ℕ} (ht0 : t ≠ 0) (ht : t < p)
    (hs0 : s ≠ 0) (hsq : s < q)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    {a b : ℕ} (ha : a < p) (hb : b < q)
    {j j' : ℕ} (hj : j < q) (hj' : j' < q) :
    (∑ c ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^
          (topR yP + r - topR yQ)) ^ c *
        ∑ x ∈ (cube X a b c).filter (fun x => topQ x = j),
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x) =
    ∑ c ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^
          (topR yP + r - topR yQ)) ^ c *
        ∑ x ∈ (cube X a b c).filter
            (fun x => topQ x = j'),
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x := by
  classical
  set S := (X.filter fun x => lowQ x = b).filter
    fun x => lowP x = a with hSdef
  set w := topR yP + r - topR yQ with hwdef
  have hyne : yQ ≠ yP := by
    intro h
    apply ht0
    rw [← hP, ← h, hQP]
  have hgram : Selector.gram productChar S yQ yP = 0 :=
    gram_filter_lowP hp hq hr hpq hpr
      (gram_filter_lowQ hp hq hr hpq hqr
        (hs.orthogonal yQ hyQ yP hyP hyne)
        (by rw [hQ, hPQ]; exact hs0) hb)
      (by rw [hQP, hP]; exact Ne.symm ht0) ha
  have hsum : ∑ x ∈ S,
      (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x *
        ((ZMod.stdAddChar (1 : ZMod r) ^ w) ^ lowR x *
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x) = 0 := by
    have hC : (ZMod.stdAddChar ((yP.1 - yQ.1) *
          ((a : ℕ) : ZMod (p ^ 2))) *
        ZMod.stdAddChar ((yP.2.1 - yQ.2.1) *
          ((b : ℕ) : ZMod (q ^ 2)))) ≠ 0 :=
      mul_ne_zero (stdAddChar_ne_zero _)
        (stdAddChar_ne_zero _)
    have h := hgram
    unfold Selector.gram at h
    rw [sum_congr rfl (g := fun x =>
      (ZMod.stdAddChar ((yP.1 - yQ.1) *
            ((a : ℕ) : ZMod (p ^ 2))) *
          ZMod.stdAddChar ((yP.2.1 - yQ.2.1) *
            ((b : ℕ) : ZMod (q ^ 2)))) *
        ((ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ topQ x *
          ((ZMod.stdAddChar (1 : ZMod r) ^ w) ^ lowR x *
            (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x)))
      (fun x hx => by
        rw [hSdef] at hx
        simp only [mem_filter] at hx
        obtain ⟨⟨-, hxQ⟩, hxP⟩ := hx
        exact SquareBatch75B10.gram_term_armQP ht
          (Nat.pos_of_ne_zero hs0) hsq hP hPQ hPR hQP hQ hQR
          hxP hxQ),
      ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hC
  set M : ℕ → ℂ := fun j =>
    ∑ x ∈ S.filter (fun x => topQ x = j),
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ lowR x *
        (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x with hMdef
  have hgroup : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ (q - s)) ^ j * M j
        = 0 := by
    rw [← hsum, ← sum_fiberwise_of_maps_to (g := topQ)
      (t := range q)
      (fun x _ => mem_range.mpr (topQ_lt hq.pos x))]
    apply sum_congr rfl
    intro j _
    rw [hMdef]
    simp only []
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  haveI : NeZero (p * r) :=
    ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne r)⟩
  have hMmem : ∀ j < q, M j ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * r))} : Set ℂ) := by
    intro j _
    rw [hMdef]
    simp only []
    apply sum_mem
    intro x _
    rw [← pow_mul, ← pow_mul]
    exact mul_mem
      (zeta_pow_mem_adjoin (dvd_mul_left r p) _)
      (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
  have hMeq : M j = M j' :=
    coeff_eq_of_prime_sum hq
      (Nat.Coprime.mul_right
        ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
        ((Nat.coprime_primes hq hr).mpr hqr))
      M hMmem (q - s)
      (by
        intro hdvd
        have hlt : q - s < q := by omega
        have hpos : 0 < q - s := by omega
        exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
          (by omega))
      hgroup hj hj'
  have hMrect : ∀ j : ℕ, M j =
      ∑ c ∈ range r,
        (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ c *
          ∑ x ∈ (cube X a b c).filter
              (fun x => topQ x = j),
            (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x := by
    intro j
    rw [hMdef]
    simp only []
    rw [← sum_fiberwise_of_maps_to (g := lowR)
      (t := range r)
      (fun x _ => mem_range.mpr (lowR_lt hr.pos x))]
    apply sum_congr rfl
    intro c _
    have hfilter : (S.filter (fun x => topQ x = j)).filter
        (fun x => lowR x = c) =
        (cube X a b c).filter (fun x => topQ x = j) := by
      ext x
      simp only [hSdef, cube, mem_filter]
      tauto
    rw [hfilter, Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp (mem_filter.mp hx).1).2.2.2]
  rw [← hMrect j, ← hMrect j']
  exact hMeq

/-- **镜像 general layer 矩形相等**：r 臂/q 臂比较
⇒ 每 `topQ` 层矩形矩与层无关（swap13 搬运上条）。 -/
theorem layerRect_eq_of_comparer_armQR
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yR yQ : Sq p q r} (hyR : yR ∈ Y) (hyQ : yQ ∈ Y)
    {t' s : ℕ} (ht0 : t' ≠ 0) (ht : t' < r)
    (hs0 : s ≠ 0) (hsq : s < q)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = t')
    (hQP : lowP yQ = 0) (hQ : lowQ yQ = s)
    (hQR : lowR yQ = 0)
    {b c : ℕ} (hb : b < q) (hc : c < r)
    {j j' : ℕ} (hj : j < q) (hj' : j' < q) :
    (∑ a ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^
          (topP yR + p - topP yQ)) ^ a *
        ∑ x ∈ (cube X a b c).filter (fun x => topQ x = j),
          (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topR x) =
    ∑ a ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^
          (topP yR + p - topP yQ)) ^ a *
        ∑ x ∈ (cube X a b c).filter
            (fun x => topQ x = j'),
          (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topR x := by
  classical
  have h := layerRect_eq_of_comparer_armQP (p := r) (q := q)
    (r := p) hr hq hp (Ne.symm hqr) (Ne.symm hpr)
    (Ne.symm hpq) (SquareBatch75B10.spectralPair_swap13 hs)
    (mem_image.mpr ⟨yR, hyR, rfl⟩)
    (mem_image.mpr ⟨yQ, hyQ, rfl⟩)
    ht0 ht hs0 hsq
    (by rw [SquareBatch75B10.lowP_swap13]; exact hR)
    (by rw [SquareBatch75B10.lowQ_swap13]; exact hRQ)
    (by rw [SquareBatch75B10.lowR_swap13]; exact hRP)
    (by rw [SquareBatch75B10.lowP_swap13]; exact hQR)
    (by rw [SquareBatch75B10.lowQ_swap13]; exact hQ)
    (by rw [SquareBatch75B10.lowR_swap13]; exact hQP)
    hc hb hj hj'
  have hsum : ∀ j : ℕ,
      (∑ a ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^
            (topR (SquareBatch75B10.swap13 yR) + p -
              topR (SquareBatch75B10.swap13 yQ))) ^ a *
          ∑ x' ∈ (cube (X.image SquareBatch75B10.swap13)
              c b a).filter (fun x' => topQ x' = j),
            (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topP x') =
      ∑ a ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^
            (topP yR + p - topP yQ)) ^ a *
          ∑ x ∈ (cube X a b c).filter
              (fun x => topQ x = j),
            (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topR x := by
    intro j
    apply sum_congr rfl
    intro a _
    rw [SquareBatch75B10.topR_swap13,
      SquareBatch75B10.topR_swap13,
      SquareBatch75B10.cube_swap13, Finset.filter_image]
    have hfilter : (cube X a b c).filter
        (fun x => topQ (SquareBatch75B10.swap13 x) = j) =
        (cube X a b c).filter (fun x => topQ x = j) :=
      filter_congr (fun x _ => by
        rw [SquareBatch75B10.topQ_swap13])
    rw [hfilter, sum_image
      (fun x _ y _ hxy =>
        SquareBatch75B10.swap13_injective hxy)]
    congr 1
  rw [hsum j, hsum j'] at h
  exact h

/-! ## 6. 平面立方 profile 二分（220 §4 repeated 排除半边） -/

/-- **平面立方 ⇒ topQ profile 二分**：立方平面
（`PlanarCube`）且非空 ⇒ 或每层 `tableW ≤ 1`
（q-active：topQ 单射，或横向恒定 + 另一横向单射
迫使 topQ 单射），或某层 `tableW =` 立方基数
（q-inactive：topQ 恒定）。repeated
`2 ≤ tableW < card` 在平面立方不可能。 -/
theorem planar_cube_profile_dichotomy
    {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    {a b c : ℕ}
    (hplanar : SquareBatch4C.PlanarCube (cube X a b c))
    (hne : (cube X a b c).Nonempty) :
    (∀ j : ℕ, SquareBatch5C.tableW X b j a c ≤ 1) ∨
    (∃ j : ℕ, SquareBatch5C.tableW X b j a c =
      (cube X a b c).card) := by
  classical
  obtain ⟨x0, hx0⟩ := hne
  have hle_one_of_inj : (∀ x ∈ cube X a b c,
      ∀ x' ∈ cube X a b c, x ≠ x' → topQ x ≠ topQ x') →
      ∀ j : ℕ, SquareBatch5C.tableW X b j a c ≤ 1 := by
    intro hinj j
    unfold SquareBatch5C.tableW
    by_contra hgt
    push Not at hgt
    have hcard : 2 ≤ ((cube X a b c).filter
        fun x => topQ x = j).card := by exact_mod_cast hgt
    obtain ⟨x, hx, x', hx', hxx'⟩ := one_lt_card.mp hcard
    obtain ⟨hxC, hxQ⟩ := mem_filter.mp hx
    obtain ⟨hx'C, hx'Q⟩ := mem_filter.mp hx'
    exact hinj x hxC x' hx'C hxx' (by rw [hxQ, hx'Q])
  have hconst_case : (∀ x ∈ cube X a b c,
      ∀ x' ∈ cube X a b c, topQ x = topQ x') →
      ∃ j : ℕ, SquareBatch5C.tableW X b j a c =
        (cube X a b c).card := by
    intro hconst
    refine ⟨topQ x0, ?_⟩
    unfold SquareBatch5C.tableW
    have hfilter : (cube X a b c).filter
        (fun x => topQ x = topQ x0) = cube X a b c :=
      filter_true_of_mem (fun x hx => hconst x hx x0 hx0)
    rw [hfilter]
  rcases hplanar with ⟨hPinj, hQ | hR⟩ |
    ⟨hQinj, -⟩ | ⟨hRinj, hP | hQ⟩
  · exact Or.inr (hconst_case hQ)
  · -- topP 单射 + topR 恒定 ⇒ topQ 单射
    left
    apply hle_one_of_inj
    intro x hx x' hx' hxx' hQeq
    exact hxx' (eq_of_agree_topQ_topR hnoP hx hx' hQeq
      (hR x hx x' hx'))
  · exact Or.inl (hle_one_of_inj hQinj)
  · -- topR 单射 + topP 恒定 ⇒ topQ 单射
    left
    apply hle_one_of_inj
    intro x hx x' hx' hxx' hQeq
    exact hxx' (eq_of_agree_topP_topQ hnoR hx hx'
      (hP x hx x' hx') hQeq)
  · exact Or.inr (hconst_case hQ)

/-- 回归例：repeated overlap 在 `(2,3,5)` 真调用。 -/
theorem example76a3_repeated_235
    {X : Finset (Sq 2 3 5)}
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X) {a b c j : ℕ}
    (hW : 2 ≤ SquareBatch5C.tableW X b j a c) :
    ∃ x ∈ cube X a b c, ∃ x' ∈ cube X a b c,
      x ≠ x' ∧ topQ x = j ∧ topQ x' = j ∧
      topP x ≠ topP x' ∧ topR x ≠ topR x' :=
  exists_pair_of_tableW_ge_two hnoP hnoQ hnoR hW

/-- 回归例：核心形组装在 `(3,7,5)` 真调用
（`p < q` 轴序、`k < 7`）。 -/
theorem example76a3_profile_375
    {X Y : Finset (Sq 3 7 5)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hres : ∃ L R : Finset (Sq 3 7 5),
      L ⊆ centerCube Y ∧ R ⊆ centerCube Y ∧ Disjoint L R ∧
      L ∪ R = centerCube Y ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq 3 7 5), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk0 : 0 < k) (hkq : k < 7)
    (hgrid : ∀ a < 3, ∀ b < 7, ∀ c < 5,
      (cube X a b c).card = k)
    (hN : X.card = k * (3 * 7 * 5))
    (hwit : ∃ b < 7, ∀ j < 7, ∃ a < 3, ∃ c < 5,
      SquareBatch5C.tableW X b j a c ≠ k) :
    k ≠ 1 :=
  (noninj_profile_of_core_hyps (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))
    hs hX hY hres hk0 hkq hgrid hN hwit).2.1

/-! ## 残余登记（精确，不冒充闭合）

`GridTiles220NonInjectiveSmallCore11` **未无条件
闭合**。本文件无条件真证：repeated overlap 几何、
比较点下 `tableW` 全切片恒定、见证 profile
`< k`/层和/`k ≠ 1`/二分、比较点-or-`q²∣N` 二分、
`k < q` 下例外支数值排除、核心形组装（恒定 +
`k ≠ 1` + 二分）、general layer rectangle 双向。

最小卡点（缺的命题，逐项）：
1. **k ≥ 2 双岸铺砌本体**（220 §4）：profile 二分后
   须证 repeated 形不可能或归一（平面半边已证：
   `planar_cube_profile_dichotomy`；非平面四面体经
   中心计数排除未做）、全切片 active/inactive 分案、bundle
   对齐（additive 表差，64C1 接收器已备）、inactive
   支 two-primary common mate 组装 H 谱 + common
   complement × free D-low、active 支质量计数/
   palette disjointness。general layer rectangle
   已给 active 切片谱输入，配对层未做。
2. **数值/轴序剩余情形**：`k ≥ q`（q 非最大轴或
   小素数时 `cubeBound ≥ q`，立方 `< q` 失效）、
   `p = 2`（例外孔洞两臂点杀法需 `p ≥ 3`，二元支
   §5/A5）、`q = 2`（armQ 单低位）、q 最小
   （残余组数可 `= q`，`PureTopQ` 供给失效；须轴
   置换搬运到最大轴形）。核心原签名无轴序假设，
   这些情形须置换 transport 或单独审计。
3. 核心结论 `k = 1 → TilesG Y`：本文件在
   `3 ≤ p, q`、`k < q`、轴序下证 `k ≠ 1` 真空化；
   其余情形 k=1 的 Y shear 本体未做（75B4 已给
   X 侧）。

无新定义、无新 supply Prop、无 sorry/新公理；
原核心签名未改。
-/

#check @SquareBatch11C.GridTiles220NonInjectiveSmallCore11
#check @tableW_nonneg
#check @tableW_le_cube_card
#check @tableW_le_of_grid
#check @snd_fst_eq_of_lowQ_topQ
#check @eq_of_agree_topP_topQ
#check @eq_of_agree_topP_topR
#check @eq_of_agree_topQ_topR
#check @exists_pair_of_tableW_ge_two
#check @tableW_const_of_comparators
#check @witness_profile_lt_and_sum
#check @k_ne_one_of_witness_profile
#check @witness_profile_dichotomy
#check @example76a3_repeated_235
#check @comparators_or_sq_dvd_of_residual_model
#check @not_sq_dvd_of_grid_lt
#check @noninj_profile_of_core_hyps
#check @layerRect_eq_of_comparer_armQP
#check @layerRect_eq_of_comparer_armQR
#check @example76a3_profile_375
#check @planar_cube_profile_dichotomy
#print axioms exists_pair_of_tableW_ge_two
#print axioms tableW_const_of_comparators
#print axioms witness_profile_lt_and_sum
#print axioms k_ne_one_of_witness_profile
#print axioms witness_profile_dichotomy
#print axioms example76a3_repeated_235
#print axioms comparators_or_sq_dvd_of_residual_model
#print axioms not_sq_dvd_of_grid_lt
#print axioms noninj_profile_of_core_hyps
#print axioms layerRect_eq_of_comparer_armQP
#print axioms layerRect_eq_of_comparer_armQR
#print axioms example76a3_profile_375
#print axioms planar_cube_profile_dichotomy

end PaqBRC.SquareBatch76A3
