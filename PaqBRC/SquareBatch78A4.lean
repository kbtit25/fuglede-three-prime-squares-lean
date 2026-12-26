module

public import PaqBRC.SquareBatch78A1
public import PaqBRC.SquareBatch78A2

@[expose] public section

/-!
# 三平方 batch78 线 A4：hnoninj all-active 残余攻坚（承接 78A2）

归一化坐标沿 77A2：`(p,q,r) = (F,D,E)`，`r < p < q`，
`3 ≤ p`。78A2 的 comparer 假设要求每非零频率
`(t,t')` 都有 `topQ` 异的 `Y_P/Y_R` 比较器；但其
`additive_diff_of_moment_eq` 证明实际只消费单个频率
`(1,1)` 的 moment 全等（5C `mixed_contrast_eq_zero`
单频率分离）。本文件据此把二分锐化为**单个比较器**
二分：

* 有一对 `topQ` 异的臂比较器（任意非零频率）⇒
  每 `(a,c)`、每两切片 upper table 差 additive
  （§1，78A2 cross-slice moment + 单频率 additive）。
* 无任何比较器 ⇒ 两臂 `Y_P/Y_R` 全部点 `topQ` 同
  一常值 `δ`（same-topQ 支的正确全称形）⇒ mask
  计数 `N = D·a_D + L·a_L` 型 + palette 不交界
  ⇒ 算术矛盾（§3，active 形真导，非 inactive 镜像
  假设）。

另：逐切片 profile 分类（active/inactive，repeated
由 78A1 排除，§2）；comparer 下同型表相等与异型
排除（§4）。残余在文末精确登记。
无新 supply Prop、无 sorry/新公理、不改原签名。
边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78A4

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 单频率 moment 全等 ⇒ additive；单比较器 ⇒ 全切片 additive -/

/-- **单频率 additive**（78A2 `additive_diff_of_moment_eq`
的锐化：只消费一个非零频率对 `(t,t')` 的 moment
全等，5C mixed contrast 单频率分离）。 -/
theorem additive_diff_of_single_moment_eq
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {X : Finset (Sq p q r)} {a c b b' t t' : ℕ}
    (ht0 : t ≠ 0) (ht : t < p) (ht'0 : t' ≠ 0)
    (ht' : t' < r)
    (hmoment :
      (∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
              topR x) =
      ∑ x ∈ cube X a b' c,
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^
              topR x) :
    ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ u v,
      SquareBatch78A2.upperTable X a b' c u v -
        SquareBatch78A2.upperTable X a b c u v =
        α u + β v := by
  classical
  set Δ : ℕ → ℕ → ℤ := fun u v =>
    SquareBatch78A2.upperTableNat X a b' c u v -
      SquareBatch78A2.upperTableNat X a b c u v with hΔdef
  have hcontrast : ∀ u < p, ∀ u' < p, ∀ v < r, ∀ v' < r,
      Δ u v - Δ u' v - Δ u v' + Δ u' v' = 0 := by
    intro u hu u' hu' v hv v' hv'
    rw [SquareBatch78A2.cube_moment_eq_table_fourier hp hr
        X a b c t (r - t'),
      SquareBatch78A2.cube_moment_eq_table_fourier hp hr
        X a b' c t (r - t')] at hmoment
    have hz : ∑ u ∈ range p, ∑ v ∈ range r,
        (Δ u v : ℂ) *
          (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ u *
            (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^ v
        = 0 := by
      have heq : (∑ u ∈ range p, ∑ v ∈ range r,
            (Δ u v : ℂ) *
              (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ u *
                (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^ v) =
          (∑ u ∈ range p, ∑ v ∈ range r,
            (SquareBatch78A2.upperTableNat X a b' c u v : ℂ) *
              (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ u *
                (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^ v) -
          ∑ u ∈ range p, ∑ v ∈ range r,
            (SquareBatch78A2.upperTableNat X a b c u v : ℂ) *
              (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ u *
                (ZMod.stdAddChar (1 : ZMod r) ^ (r - t')) ^ v := by
        rw [← Finset.sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        rw [← Finset.sum_sub_distrib]
        apply sum_congr rfl
        intro v _
        show ((SquareBatch78A2.upperTableNat X a b' c u v -
            SquareBatch78A2.upperTableNat X a b c u v : ℤ) : ℂ) *
            _ * _ = _
        push_cast
        ring
      rw [heq, ← hmoment, sub_self]
    exact SquareBatch5C.mixed_contrast_eq_zero hp hr hpr
      (U := t) (W := r - t')
      (fun hdvd => ht0 (by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdvd
        omega))
      (by
        intro hdvd
        have hlt : r - t' < r := by omega
        have hpos : 0 < r - t' := by omega
        exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
          (by omega))
      hz hu hu' hv hv'
  refine ⟨fun u => Δ u.val 0,
    fun v => Δ 0 v.val - Δ 0 0, fun u v => ?_⟩
  have h := hcontrast u.val u.isLt 0 hp.pos v.val v.isLt 0
    hr.pos
  show Δ u.val v.val = Δ u.val 0 + (Δ 0 v.val - Δ 0 0)
  omega

/-- **单比较器 ⇒ 全切片 additive**：一对 `topQ` 异的
`Y_P(t)/Y_R(t')` 臂点（任意非零频率）⇒ 每 `(a,c)`、
每两切片 `b,b'` upper table 差 additive。78A2
`not_mixed_orientation_of_comparers` 的全频率假设
由此弱化为单个比较器。 -/
theorem additive_diff_of_one_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yR : Sq p q r} (hyP : yP ∈ Y) (hyR : yR ∈ Y)
    {t t' : ℕ} (ht0 : t ≠ 0) (ht : t < p)
    (ht'0 : t' ≠ 0) (ht' : t' < r)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0)
    (hPR : lowR yP = 0)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0)
    (hR : lowR yR = t')
    (htopQ : topQ yP ≠ topQ yR)
    {a c b b' : ℕ} (ha : a < p) (hc : c < r)
    (hb : b < q) (hb' : b' < q) :
    ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ u v,
      SquareBatch78A2.upperTable X a b' c u v -
        SquareBatch78A2.upperTable X a b c u v =
        α u + β v :=
  additive_diff_of_single_moment_eq hp hr hpr ht0 ht ht'0 ht'
    (SquareBatch78A2.cross_slice_moment_eq_of_comparer
      hp hq hr hpq hpr hqr hs hyP hyR ht0 ht ht'0 ht'
      hP hPQ hPR hRP hRQ hR htopQ ha hc hb hb')

/-! ## 2. 逐切片 profile 分类（active / inactive） -/

/-- **逐切片分类**（220 §4，A3 组装供给）：归一化
残余假设（77A2 `core_reduction` 残余包分量逐字：
`r < p < q`、`3 ≤ p`、谱对、满阶差、低位星形、
纯顶-free、残余分解、网格 `k ≥ 2`、`X.card` 式、
表全切片恒定）下，**每**切片 `b' < q` 或 active
（profile 全 `≤ 1`、used 层数 `= k`），或 inactive
（某层 `j` 占满每立方：切片内一切点 `topQ = j`）。
repeated proper 形（某层 `2 ≤ W < k` 且无层 `= k`）
由 78A1 `repeated_branch_false` 以该切片为见证
排除——见证切片不必是原 active 见证。 -/
theorem slice_active_or_inactive
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    {b' : ℕ} (hb' : b' < q) :
    ((∀ j < q, SquareBatch5C.tableW X b' j 0 0 ≤ 1) ∧
      ((range q).filter
        fun j => SquareBatch5C.tableW X b' j 0 0 = 1).card = k) ∨
    (∃ j < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b' c,
      topQ x = j) := by
  classical
  have hsum : (∑ j ∈ range q,
      SquareBatch5C.tableW X b' j 0 0) = k := by
    have h := SquareBatch5C.cube_card_eq_sum_tableW
      hq.pos X 0 b' 0
    rw [hgrid 0 hp.pos b' hb' 0 hr.pos] at h
    exact h.symm
  by_cases hinact : ∃ j < q,
      SquareBatch5C.tableW X b' j 0 0 = k
  · right
    obtain ⟨j, hj, hjk⟩ := hinact
    refine ⟨j, hj, fun a ha c hc x hx => ?_⟩
    have hW : SquareBatch5C.tableW X b' j a c = k := by
      rw [hconst b' hb' j hj a ha c hc 0 hp.pos 0 hr.pos]
      exact hjk
    unfold SquareBatch5C.tableW at hW
    have hfilter : (cube X a b' c).filter
        (fun x => topQ x = j) = cube X a b' c :=
      eq_of_subset_of_card_le (filter_subset _ _)
        (by rw [hgrid a ha b' hb' c hc]; exact_mod_cast hW.symm.le)
    have hx' : x ∈ (cube X a b' c).filter
        (fun x => topQ x = j) := by
      rw [hfilter]; exact hx
    exact (mem_filter.mp hx').2
  · left
    have hprof : ∀ j < q,
        SquareBatch5C.tableW X b' j 0 0 < k := by
      intro j hj
      have hle : SquareBatch5C.tableW X b' j 0 0 ≤ k :=
        SquareBatch76A3.tableW_le_of_grid hgrid hp.pos hb'
          hr.pos j
      have hne : SquareBatch5C.tableW X b' j 0 0 ≠ k :=
        fun h => hinact ⟨j, hj, h⟩
      omega
    rcases SquareBatch76A3.witness_profile_dichotomy hsum with
      hact | hrep
    · exact hact
    · exact absurd (SquareBatch78A1.repeated_branch_false
        hp hq hr hpq hpr hqr hrp hpq' hp3 hs hX hY hnoP hnoQ
        hnoR hres (by omega) hgrid hN hb' hconst (by omega)
        hprof hsum hrep) (by simp)

/-- **inactive 切片 ⇒ 立方横向单射**（pair-only 下）：
切片 `topQ` 恒定 + 同立方对顶差恰二元
（`pureFree_card_two_or_triple` 排除 triple 支由
假设供给）⇒ `topP/topR` 立方内单射，即 upper
table 为 matching。 -/
theorem inactive_cube_inj_of_pair_only
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x ≠ topR x'))
    {b' j : ℕ}
    (hj : ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b' c, topQ x = j)
    {a c : ℕ} (ha : a < p) (hc : c < r) :
    (∀ x ∈ cube X a b' c, ∀ x' ∈ cube X a b' c, x ≠ x' →
      topP x ≠ topP x') ∧
    (∀ x ∈ cube X a b' c, ∀ x' ∈ cube X a b' c, x ≠ x' →
      topR x ≠ topR x') := by
  have hpair : ∀ x ∈ cube X a b' c, ∀ x' ∈ cube X a b' c,
      x ≠ x' → topP x ≠ topP x' ∧ topR x ≠ topR x' := by
    intro x hx x' hx' hne
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hQ : topQ x = topQ x' := by
      rw [hj a ha c hc x hx, hj a ha c hc x' hx']
    rcases SquareBatch2B.pureFree_card_two_or_triple hp hq hr
        hpq hpr hqr hs hY hnoP hnoQ hnoR hxX hx'X hne
        (by rw [hx1, hx'1]) (by rw [hx2, hx'2])
        (by rw [hx3, hx'3]) with hcard | htri
    · -- 顶差集基数 2 且 Q 不在其中 ⇒ P,R 皆异
      constructor <;> by_contra hcon
      · have hsub : SquareBatch2B.topDiffSet x x' ⊆ {2} := by
          intro i hi
          rw [SquareBatch2B.mem_topDiffSet] at hi
          fin_cases i
          · exact absurd (by simpa using hi) (by simpa using hcon)
          · exact absurd (by simpa using hi) (by simpa using hQ)
          · simp
        have := card_le_card hsub
        simp at this
        omega
      · have hsub : SquareBatch2B.topDiffSet x x' ⊆ {0} := by
          intro i hi
          rw [SquareBatch2B.mem_topDiffSet] at hi
          fin_cases i
          · simp
          · exact absurd (by simpa using hi) (by simpa using hQ)
          · exact absurd (by simpa using hi) (by simpa using hcon)
        have := card_le_card hsub
        simp at this
        omega
    · exact absurd htri (hnotriple x hxX x' hx'X hne
        (by rw [hx1, hx'1]) (by rw [hx2, hx'2])
        (by rw [hx3, hx'3]))
  exact ⟨fun x hx x' hx' hne => (hpair x hx x' hx' hne).1,
    fun x hx x' hx' hne => (hpair x hx x' hx' hne).2⟩

/-! ## 3. same-topQ 支：无比较器 ⇒ mask + palette 矛盾 -/

/-- 臂标签计数 = `aCount`（P 轴）：`Uniform` 下每非零
`lowP` 标签的 `Y` 点数恒为 `aCount (Y.image ePt) 0`。
经 `ePt` cell 对应真导（星形迫使另两低位为零）。 -/
theorem armP_label_card {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {a : ℕ} (ha : a < p) (ha0 : a ≠ 0) :
    (Y.filter fun y => lowP y = a).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  classical
  have hcell : (Y.filter fun y => lowP y = a).image
        SquareStar.ePt =
      SquareStar.cell (Y.image SquareStar.ePt) 0 (a : ZMod (![p, q, r] 0)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨hyY, hyP⟩ := mem_filter.mp hy
      have hyQR : lowQ y = 0 ∧ lowR y = 0 := by
        rcases hY.1 y hyY with ⟨h1, -⟩ | ⟨h1, -⟩ | h
        · exact absurd h1 (by rw [hyP]; exact ha0)
        · exact absurd h1 (by rw [hyP]; exact ha0)
        · exact h
      simp only [SquareStar.cell, mem_filter]
      refine ⟨mem_image.mpr ⟨y, hyY, rfl⟩, ?_, ?_⟩
      · apply ZMod.val_injective
        rw [SquareBatch2B.lowZ_ePt_val']
        simp only [Matrix.cons_val_zero, hyP]
        show a = ((a : ZMod p)).val
        rw [ZMod.val_natCast_of_lt ha]
      · intro j hj
        rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
        fin_cases j
        · exact absurd rfl hj
        · simpa using hyQR.1
        · simpa using hyQR.2
    · intro hz
      simp only [SquareStar.cell, mem_filter] at hz
      obtain ⟨hzY, hz0, -⟩ := hz
      obtain ⟨y, hyY, rfl⟩ := mem_image.mp hzY
      apply mem_image.mpr
      refine ⟨y, mem_filter.mpr ⟨hyY, ?_⟩, rfl⟩
      have hval := congrArg ZMod.val hz0
      rw [SquareBatch2B.lowZ_ePt_val'] at hval
      simp only [Matrix.cons_val_zero] at hval
      change lowP y = ((a : ZMod p)).val at hval
      rwa [ZMod.val_natCast_of_lt ha] at hval
  rw [← card_image_of_injective _ SquareStar.ePt_injective,
    hcell]
  exact hU (a : ZMod (![p, q, r] 0)) (by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) h0
    omega)

/-- 臂标签计数 = `aCount`（Q 轴，镜像）。 -/
theorem armQ_label_card {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    {b : ℕ} (hb : b < q) (hb0 : b ≠ 0) :
    (Y.filter fun y => lowQ y = b).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  classical
  have hcell : (Y.filter fun y => lowQ y = b).image
        SquareStar.ePt =
      SquareStar.cell (Y.image SquareStar.ePt) 1 (b : ZMod (![p, q, r] 1)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨hyY, hyQ⟩ := mem_filter.mp hy
      have hyPR : lowP y = 0 ∧ lowR y = 0 := by
        rcases hY.1 y hyY with ⟨-, h2⟩ | h | ⟨h1, -⟩
        · exact absurd h2 (by rw [hyQ]; exact hb0)
        · exact h
        · exact absurd h1 (by rw [hyQ]; exact hb0)
      simp only [SquareStar.cell, mem_filter]
      refine ⟨mem_image.mpr ⟨y, hyY, rfl⟩, ?_, ?_⟩
      · apply ZMod.val_injective
        rw [SquareBatch2B.lowZ_ePt_val']
        simp only [Matrix.cons_val_one, Matrix.head_cons, hyQ]
        show b = ((b : ZMod q)).val
        rw [ZMod.val_natCast_of_lt hb]
      · intro j hj
        rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
        fin_cases j
        · simpa using hyPR.1
        · exact absurd rfl hj
        · simpa using hyPR.2
    · intro hz
      simp only [SquareStar.cell, mem_filter] at hz
      obtain ⟨hzY, hz1, -⟩ := hz
      obtain ⟨y, hyY, rfl⟩ := mem_image.mp hzY
      apply mem_image.mpr
      refine ⟨y, mem_filter.mpr ⟨hyY, ?_⟩, rfl⟩
      have hval := congrArg ZMod.val hz1
      rw [SquareBatch2B.lowZ_ePt_val'] at hval
      simp only [Matrix.cons_val_one, Matrix.head_cons] at hval
      change lowQ y = ((b : ZMod q)).val at hval
      rwa [ZMod.val_natCast_of_lt hb] at hval
  rw [← card_image_of_injective _ SquareStar.ePt_injective,
    hcell]
  exact hU (b : ZMod (![p, q, r] 1)) (by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h0
    omega)

/-- 臂标签计数 = `aCount`（R 轴，镜像）。 -/
theorem armR_label_card {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    {c : ℕ} (hc : c < r) (hc0 : c ≠ 0) :
    (Y.filter fun y => lowR y = c).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  classical
  have hcell : (Y.filter fun y => lowR y = c).image
        SquareStar.ePt =
      SquareStar.cell (Y.image SquareStar.ePt) 2 (c : ZMod (![p, q, r] 2)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨hyY, hyR⟩ := mem_filter.mp hy
      have hyPQ : lowP y = 0 ∧ lowQ y = 0 := by
        rcases hY.1 y hyY with h | ⟨-, h2⟩ | ⟨-, h2⟩
        · exact h
        · exact absurd h2 (by rw [hyR]; exact hc0)
        · exact absurd h2 (by rw [hyR]; exact hc0)
      simp only [SquareStar.cell, mem_filter]
      refine ⟨mem_image.mpr ⟨y, hyY, rfl⟩, ?_, ?_⟩
      · apply ZMod.val_injective
        rw [SquareBatch2B.lowZ_ePt_val']
        change lowR y = ((c : ZMod r)).val
        rw [hyR]
        rw [ZMod.val_natCast_of_lt hc]
      · intro j hj
        rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
        fin_cases j
        · simpa using hyPQ.1
        · simpa using hyPQ.2
        · exact absurd rfl hj
    · intro hz
      simp only [SquareStar.cell, mem_filter] at hz
      obtain ⟨hzY, hz2, -⟩ := hz
      obtain ⟨y, hyY, rfl⟩ := mem_image.mp hzY
      apply mem_image.mpr
      refine ⟨y, mem_filter.mpr ⟨hyY, ?_⟩, rfl⟩
      have hval := congrArg ZMod.val hz2
      rw [SquareBatch2B.lowZ_ePt_val'] at hval
      change lowR y = ((c : ZMod r)).val at hval
      rwa [ZMod.val_natCast_of_lt hc] at hval
  rw [← card_image_of_injective _ SquareStar.ePt_injective,
    hcell]
  exact hU (c : ZMod (![p, q, r] 2)) (by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    change r ∣ c at h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) h0
    omega)

/-- **无比较器 ⇒ 两臂 `topQ` 同常值**（same-topQ 支
全称形）：若不存在 `topQ` 异的 `Y_P/Y_R` 臂点对，
则存在 `δ` 使一切 P 臂点与 R 臂点 `topQ = δ`。
单比较器二分的否定侧——78A2 残余登记中「某频率
全同」的弱形由此升级：逐频率失败才需 mask 支，
而逐频率失败即全称同常值。 -/
theorem exists_topQ_const_of_no_comparer
    (hp : p.Prime) (hr : r.Prime)
    {Y : Finset (Sq p q r)} (hY : FullLowStar Y)
    (hnocomp : ¬ ∃ yP ∈ Y, ∃ yR ∈ Y,
      lowP yP ≠ 0 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR ≠ 0 ∧
      topQ yP ≠ topQ yR) :
    ∃ δ : ℕ,
      (∀ y ∈ Y, lowP y ≠ 0 → lowQ y = 0 → lowR y = 0 →
        topQ y = δ) ∧
      (∀ y ∈ Y, lowP y = 0 → lowQ y = 0 → lowR y ≠ 0 →
        topQ y = δ) := by
  obtain ⟨yP0, hyP0, hP0, hQ0, hR0⟩ :=
    hY.2.1 1 hp.one_lt one_ne_zero
  obtain ⟨yR0, hyR0, hP0', hQ0', hR0'⟩ :=
    hY.2.2.2 1 hr.one_lt one_ne_zero
  have hδ0 : topQ yR0 = topQ yP0 := by
    by_contra hne
    exact hnocomp ⟨yP0, hyP0, yR0, hyR0,
      by rw [hP0]; exact one_ne_zero, hQ0, hR0, hP0', hQ0',
      by rw [hR0']; exact one_ne_zero, Ne.symm hne⟩
  refine ⟨topQ yP0, fun y hy hyP hyQ hyR => ?_,
    fun y hy hyP hyQ hyR => ?_⟩
  · by_contra hne
    exact hnocomp ⟨y, hy, yR0, hyR0, hyP, hyQ, hyR, hP0',
      hQ0', by rw [hR0']; exact one_ne_zero,
      fun h => hne (h.trans hδ0)⟩
  · by_contra hne
    exact hnocomp ⟨yP0, hyP0, y, hy,
      by rw [hP0]; exact one_ne_zero, hQ0, hR0, hyP, hyQ,
      hyR, Ne.symm hne⟩

/-- 星形臂点另两低位为零（P 臂）。 -/
theorem lowQR_eq_zero_of_lowP_ne {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) {y : Sq p q r} (hy : y ∈ Y)
    (hyP : lowP y ≠ 0) : lowQ y = 0 ∧ lowR y = 0 := by
  rcases hY.1 y hy with ⟨h1, -⟩ | ⟨h1, -⟩ | h
  · exact absurd h1 hyP
  · exact absurd h1 hyP
  · exact h

/-- 星形臂点另两低位为零（R 臂）。 -/
theorem lowPQ_eq_zero_of_lowR_ne {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) {y : Sq p q r} (hy : y ∈ Y)
    (hyR : lowR y ≠ 0) : lowP y = 0 ∧ lowQ y = 0 := by
  rcases hY.1 y hy with h | ⟨-, h2⟩ | ⟨-, h2⟩
  · exact h
  · exact absurd h2 hyR
  · exact absurd h2 hyR

/-- 星形臂点另两低位为零（Q 臂）。 -/
theorem lowPR_eq_zero_of_lowQ_ne {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) {y : Sq p q r} (hy : y ∈ Y)
    (hyQ : lowQ y ≠ 0) : lowP y = 0 ∧ lowR y = 0 := by
  rcases hY.1 y hy with ⟨-, h2⟩ | h | ⟨h1, -⟩
  · exact absurd h2 hyQ
  · exact h
  · exact absurd h1 hyQ

/-- **P 臂平凡 palette 界**：P 臂 `topQ = δ` 恒定 ⇒
`aP ≤ p·r`（`(topP,topR)` palette 单射入 `p×r`）。 -/
theorem aCountP_le_of_topQ_const (hp : p.Prime) (hr : r.Prime)
    {Y : Finset (Sq p q r)} (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {δ : ℕ}
    (hδ : ∀ y ∈ Y, lowP y ≠ 0 → lowQ y = 0 → lowR y = 0 →
      topQ y = δ) :
    SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ p * r := by
  classical
  have hcard := armP_label_card hY hU hp.one_lt one_ne_zero
  rw [← hcard]
  have hinj : Set.InjOn
      (fun y : Sq p q r =>
        ((⟨topP y, topP_lt hp.pos y⟩ : Fin p),
        (⟨topR y, topR_lt hr.pos y⟩ : Fin r)))
      ((Y.filter fun y => lowP y = 1) : Set (Sq p q r)) := by
    intro y hy y' hy' h
    obtain ⟨hyY, hyP⟩ := mem_filter.mp hy
    obtain ⟨hy'Y, hy'P⟩ := mem_filter.mp hy'
    have htopP : topP y = topP y' :=
      congrArg (fun z : Fin p × Fin r => z.1.val) h
    have htopR : topR y = topR y' :=
      congrArg (fun z : Fin p × Fin r => z.2.val) h
    have hy0 := lowQR_eq_zero_of_lowP_ne hY hyY
      (by rw [hyP]; exact one_ne_zero)
    have hy'0 := lowQR_eq_zero_of_lowP_ne hY hy'Y
      (by rw [hy'P]; exact one_ne_zero)
    exact eq_of_low_top (by rw [hyP, hy'P]) htopP
      (by rw [hy0.1, hy'0.1])
      (by rw [hδ y hyY (by rw [hyP]; exact one_ne_zero)
          hy0.1 hy0.2,
        hδ y' hy'Y (by rw [hy'P]; exact one_ne_zero)
          hy'0.1 hy'0.2])
      (by rw [hy0.2, hy'0.2]) htopR
  calc (Y.filter fun y => lowP y = 1).card
      = ((Y.filter fun y => lowP y = 1).image
          fun y => ((⟨topP y, topP_lt hp.pos y⟩ : Fin p),
            (⟨topR y, topR_lt hr.pos y⟩ : Fin r))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin p × Fin r) := by
        rw [← card_univ]
        exact card_le_card (subset_univ _)
    _ = p * r := by simp

/-- **R 臂平凡 palette 界**（镜像）：`aR ≤ p·r`。 -/
theorem aCountR_le_of_topQ_const (hp : p.Prime) (hr : r.Prime)
    {Y : Finset (Sq p q r)} (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    {δ : ℕ}
    (hδ : ∀ y ∈ Y, lowP y = 0 → lowQ y = 0 → lowR y ≠ 0 →
      topQ y = δ) :
    SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r := by
  classical
  have hcard := armR_label_card hY hU hr.one_lt one_ne_zero
  rw [← hcard]
  have hinj : Set.InjOn
      (fun y : Sq p q r =>
        ((⟨topP y, topP_lt hp.pos y⟩ : Fin p),
        (⟨topR y, topR_lt hr.pos y⟩ : Fin r)))
      ((Y.filter fun y => lowR y = 1) : Set (Sq p q r)) := by
    intro y hy y' hy' h
    obtain ⟨hyY, hyR⟩ := mem_filter.mp hy
    obtain ⟨hy'Y, hy'R⟩ := mem_filter.mp hy'
    have htopP : topP y = topP y' :=
      congrArg (fun z : Fin p × Fin r => z.1.val) h
    have htopR : topR y = topR y' :=
      congrArg (fun z : Fin p × Fin r => z.2.val) h
    have hy0 := lowPQ_eq_zero_of_lowR_ne hY hyY
      (by rw [hyR]; exact one_ne_zero)
    have hy'0 := lowPQ_eq_zero_of_lowR_ne hY hy'Y
      (by rw [hy'R]; exact one_ne_zero)
    exact eq_of_low_top (by rw [hy0.1, hy'0.1]) htopP
      (by rw [hy0.2, hy'0.2])
      (by rw [hδ y hyY hy0.1 hy0.2
          (by rw [hyR]; exact one_ne_zero),
        hδ y' hy'Y hy'0.1 hy'0.2
          (by rw [hy'R]; exact one_ne_zero)])
      (by rw [hyR, hy'R]) htopR
  calc (Y.filter fun y => lowR y = 1).card
      = ((Y.filter fun y => lowR y = 1).image
          fun y => ((⟨topP y, topP_lt hp.pos y⟩ : Fin p),
            (⟨topR y, topR_lt hr.pos y⟩ : Fin r))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin p × Fin r) := by
        rw [← card_univ]
        exact card_le_card (subset_univ _)
    _ = p * r := by simp

/-- **P 臂 palette 不交界**（active 形真导）：
P 臂 `topQ = δ`、`PureTopP Y`、`p² ∤ |X|` ⇒
`(p-1)·aP ≤ p·r`。不同 `lowP` 标签的
`(topP,topR)` palette 两两不交：碰撞给
`MarkP2 X`，与纯顶给的 `MarkP1 X` 合成 `p² ∣ |X|`，
矛盾（76A2 inactive 镜像的 active 形，同一机制）。 -/
theorem paletteP_le_of_topQ_const (hp : p.Prime) (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {δ : ℕ}
    (hδ : ∀ y ∈ Y, lowP y ≠ 0 → lowQ y = 0 → lowR y = 0 →
      topQ y = δ)
    (hPureP : PureTopP Y) (hdvd : ¬ p ^ 2 ∣ X.card) :
    (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0
      ≤ p * r := by
  classical
  apply SquareBatch64C1.mass_le_of_disjoint_palettes
    (S := fun i : Fin (p - 1) =>
      (Y.filter fun y => lowP y = i.val + 1).image
        fun y => ((⟨topP y, topP_lt hp.pos y⟩ : Fin p),
          (⟨topR y, topR_lt hr.pos y⟩ : Fin r)))
  · intro i
    rw [card_image_of_injOn]
    · exact armP_label_card hY hU (by have := i.isLt; omega)
        (by omega)
    · intro y hy y' hy' h
      obtain ⟨hyY, hyP⟩ := mem_filter.mp hy
      obtain ⟨hy'Y, hy'P⟩ := mem_filter.mp hy'
      have htopP : topP y = topP y' :=
        congrArg (fun z : Fin p × Fin r => z.1.val) h
      have htopR : topR y = topR y' :=
        congrArg (fun z : Fin p × Fin r => z.2.val) h
      have hy0 := lowQR_eq_zero_of_lowP_ne hY hyY
        (by rw [hyP]; omega)
      have hy'0 := lowQR_eq_zero_of_lowP_ne hY hy'Y
        (by rw [hy'P]; omega)
      exact eq_of_low_top (by rw [hyP, hy'P]) htopP
        (by rw [hy0.1, hy'0.1])
        (by rw [hδ y hyY (by rw [hyP]; omega) hy0.1 hy0.2,
          hδ y' hy'Y (by rw [hy'P]; omega) hy'0.1 hy'0.2])
        (by rw [hy0.2, hy'0.2]) htopR
  · intro i j hij
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨y', hy', hzz⟩ := mem_image.mp hz'
    obtain ⟨hyY, hyP⟩ := mem_filter.mp hy
    obtain ⟨hy'Y, hy'P⟩ := mem_filter.mp hy'
    have htopP : topP y = topP y' :=
      congrArg (fun z : Fin p × Fin r => z.1.val) hzz.symm
    have htopR : topR y = topR y' :=
      congrArg (fun z : Fin p × Fin r => z.2.val) hzz.symm
    have hy0 := lowQR_eq_zero_of_lowP_ne hY hyY
      (by rw [hyP]; omega)
    have hy'0 := lowQR_eq_zero_of_lowP_ne hY hy'Y
      (by rw [hy'P]; omega)
    have hlowne : lowP y ≠ lowP y' := by
      rw [hyP, hy'P]
      intro h
      apply hij
      apply Fin.ext
      omega
    have h2 : y.2 = y'.2 := by
      apply Prod.ext
      · rw [coordQ_eq_cast, coordQ_eq_cast, hy0.1, hy'0.1,
          hδ y hyY (by rw [hyP]; omega) hy0.1 hy0.2,
          hδ y' hy'Y (by rw [hy'P]; omega) hy'0.1 hy'0.2]
      · rw [coordR_eq_cast, coordR_eq_cast, hy0.2, hy'0.2,
          htopR]
    have hmark2 : SquareBatch3B.MarkP2 X :=
      SquareBatch3B.markP2_of_lowP_ne hp hs.symm hyY hy'Y
        (congrArg Prod.fst h2) (congrArg Prod.snd h2) hlowne
    obtain ⟨z, hz, z', hz', hz2, hzlow, hztop⟩ := hPureP
    have hmark1 : SquareBatch3B.MarkP1 X :=
      SquareBatch3B.markP1_of_topP_ne hp hs.symm hz hz'
        (congrArg Prod.fst hz2) (congrArg Prod.snd hz2) hzlow
        hztop
    exact hdvd (SquareBatch3B.sq_dvd_card_of_marks hp
      hmark1 hmark2)

/-- **R 臂 palette 不交界**（`rotate2` 搬运 P 轴
Mark 机制）：`(r-1)·aR ≤ r·p`。 -/
theorem paletteR_le_of_topQ_const (hp : p.Prime) (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    {δ : ℕ}
    (hδ : ∀ y ∈ Y, lowP y = 0 → lowQ y = 0 → lowR y ≠ 0 →
      topQ y = δ)
    (hPureR : PureTopR Y) (hdvd : ¬ r ^ 2 ∣ X.card) :
    (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2
      ≤ r * p := by
  classical
  apply SquareBatch64C1.mass_le_of_disjoint_palettes
    (S := fun i : Fin (r - 1) =>
      (Y.filter fun y => lowR y = i.val + 1).image
        fun y => ((⟨topR y, topR_lt hr.pos y⟩ : Fin r),
          (⟨topP y, topP_lt hp.pos y⟩ : Fin p)))
  · intro i
    rw [card_image_of_injOn]
    · exact armR_label_card hY hU (by have := i.isLt; omega)
        (by omega)
    · intro y hy y' hy' h
      obtain ⟨hyY, hyR⟩ := mem_filter.mp hy
      obtain ⟨hy'Y, hy'R⟩ := mem_filter.mp hy'
      have htopR : topR y = topR y' :=
        congrArg (fun z : Fin r × Fin p => z.1.val) h
      have htopP : topP y = topP y' :=
        congrArg (fun z : Fin r × Fin p => z.2.val) h
      have hy0 := lowPQ_eq_zero_of_lowR_ne hY hyY
        (by rw [hyR]; omega)
      have hy'0 := lowPQ_eq_zero_of_lowR_ne hY hy'Y
        (by rw [hy'R]; omega)
      exact eq_of_low_top (by rw [hy0.1, hy'0.1]) htopP
        (by rw [hy0.2, hy'0.2])
        (by rw [hδ y hyY hy0.1 hy0.2 (by rw [hyR]; omega),
          hδ y' hy'Y hy'0.1 hy'0.2 (by rw [hy'R]; omega)])
        (by rw [hyR, hy'R]) htopR
  · intro i j hij
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨y', hy', hzz⟩ := mem_image.mp hz'
    obtain ⟨hyY, hyR⟩ := mem_filter.mp hy
    obtain ⟨hy'Y, hy'R⟩ := mem_filter.mp hy'
    have htopR : topR y = topR y' :=
      congrArg (fun z : Fin r × Fin p => z.1.val) hzz.symm
    have htopP : topP y = topP y' :=
      congrArg (fun z : Fin r × Fin p => z.2.val) hzz.symm
    have hy0 := lowPQ_eq_zero_of_lowR_ne hY hyY
      (by rw [hyR]; omega)
    have hy'0 := lowPQ_eq_zero_of_lowR_ne hY hy'Y
      (by rw [hy'R]; omega)
    have hlowne : lowR y ≠ lowR y' := by
      rw [hyR, hy'R]
      intro h
      apply hij
      apply Fin.ext
      omega
    have h1 : y.1 = y'.1 := by
      rw [coordP_eq_cast, coordP_eq_cast, hy0.1, hy'0.1, htopP]
    have h2 : y.2.1 = y'.2.1 := by
      rw [coordQ_eq_cast, coordQ_eq_cast, hy0.2, hy'0.2,
        hδ y hyY hy0.1 hy0.2 (by rw [hyR]; omega),
        hδ y' hy'Y hy'0.1 hy'0.2 (by rw [hy'R]; omega)]
    have hs' := (spectralPair_rotate2 hs).symm
    have hmark2 : SquareBatch3B.MarkP2 (X.image rotate2) :=
      SquareBatch3B.markP2_of_lowP_ne hr hs'
        (mem_image.mpr ⟨y, hyY, rfl⟩)
        (mem_image.mpr ⟨y', hy'Y, rfl⟩) h1 h2 hlowne
    obtain ⟨z, hz, z', hz', hz1, hz2, hzlow, hztop⟩ := hPureR
    have hmark1 : SquareBatch3B.MarkP1 (X.image rotate2) :=
      SquareBatch3B.markP1_of_topP_ne hr hs'
        (mem_image.mpr ⟨z, hz, rfl⟩)
        (mem_image.mpr ⟨z', hz', rfl⟩) hz1 hz2 hzlow hztop
    have hdvd' : r ^ 2 ∣ (X.image rotate2).card :=
      SquareBatch3B.sq_dvd_card_of_marks hr hmark1 hmark2
    rw [card_image_of_injective _ rotate2_injective] at hdvd'
    exact hdvd hdvd'

/-- **Q 臂 palette 不交界**：`PureTopQ Y`、`q² ∤ |X|`
⇒ `(q-1)·aQ ≤ p·q·r`（三顶 palette 两两不交，
`rotate` 搬运 Mark 机制；Q 臂无 `topQ` 常值假设）。 -/
theorem paletteQ_le (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hU : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (hPureQ : PureTopQ Y) (hdvd : ¬ q ^ 2 ∣ X.card) :
    (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1
      ≤ p * q * r := by
  classical
  have h := SquareBatch64C1.card_le_of_pairwise_disjoint
    (ι := Fin (q - 1)) (α := Fin p × Fin q × Fin r)
    (S := fun i : Fin (q - 1) =>
      (Y.filter fun y => lowQ y = i.val + 1).image
        fun y => ((⟨topP y, topP_lt hp.pos y⟩ : Fin p),
          (⟨topQ y, topQ_lt hq.pos y⟩ : Fin q),
          (⟨topR y, topR_lt hr.pos y⟩ : Fin r)))
    (a := SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (by
      intro i
      rw [card_image_of_injOn]
      · exact armQ_label_card hY hU (by have := i.isLt; omega)
          (by omega)
      · intro y hy y' hy' h
        obtain ⟨hyY, hyQ⟩ := mem_filter.mp hy
        obtain ⟨hy'Y, hy'Q⟩ := mem_filter.mp hy'
        have htopP : topP y = topP y' :=
          congrArg (fun z : Fin p × Fin q × Fin r => z.1.val) h
        have htopQ : topQ y = topQ y' :=
          congrArg (fun z : Fin p × Fin q × Fin r => z.2.1.val) h
        have htopR : topR y = topR y' :=
          congrArg (fun z : Fin p × Fin q × Fin r => z.2.2.val) h
        have hy0 := lowPR_eq_zero_of_lowQ_ne hY hyY
          (by rw [hyQ]; omega)
        have hy'0 := lowPR_eq_zero_of_lowQ_ne hY hy'Y
          (by rw [hy'Q]; omega)
        exact eq_of_low_top (by rw [hy0.1, hy'0.1]) htopP
          (by rw [hyQ, hy'Q]) htopQ
          (by rw [hy0.2, hy'0.2]) htopR)
    (by
      intro i j hij
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨y', hy', hzz⟩ := mem_image.mp hz'
      obtain ⟨hyY, hyQ⟩ := mem_filter.mp hy
      obtain ⟨hy'Y, hy'Q⟩ := mem_filter.mp hy'
      have htopP : topP y = topP y' :=
        congrArg (fun z : Fin p × Fin q × Fin r => z.1.val)
          hzz.symm
      have htopQ : topQ y = topQ y' :=
        congrArg (fun z : Fin p × Fin q × Fin r => z.2.1.val)
          hzz.symm
      have htopR : topR y = topR y' :=
        congrArg (fun z : Fin p × Fin q × Fin r => z.2.2.val)
          hzz.symm
      have hy0 := lowPR_eq_zero_of_lowQ_ne hY hyY
        (by rw [hyQ]; omega)
      have hy'0 := lowPR_eq_zero_of_lowQ_ne hY hy'Y
        (by rw [hy'Q]; omega)
      have hlowne : lowQ y ≠ lowQ y' := by
        rw [hyQ, hy'Q]
        intro h
        apply hij
        apply Fin.ext
        omega
      have h1 : y.1 = y'.1 := by
        rw [coordP_eq_cast, coordP_eq_cast, hy0.1, hy'0.1,
          htopP]
      have h2 : y.2.2 = y'.2.2 := by
        rw [coordR_eq_cast, coordR_eq_cast, hy0.2, hy'0.2,
          htopR]
      have hs' := (spectralPair_rotate hs).symm
      have hmark2 : SquareBatch3B.MarkP2 (X.image rotate) :=
        SquareBatch3B.markP2_of_lowP_ne hq hs'
          (mem_image.mpr ⟨y, hyY, rfl⟩)
          (mem_image.mpr ⟨y', hy'Y, rfl⟩) h2 h1 hlowne
      obtain ⟨z, hz, z', hz', hz1, hz2, hzlow, hztop⟩ :=
        hPureQ
      have hmark1 : SquareBatch3B.MarkP1 (X.image rotate) :=
        SquareBatch3B.markP1_of_topP_ne hq hs'
          (mem_image.mpr ⟨z, hz, rfl⟩)
          (mem_image.mpr ⟨z', hz', rfl⟩) hz2 hz1 hzlow hztop
      have hdvd' : q ^ 2 ∣ (X.image rotate).card :=
        SquareBatch3B.sq_dvd_card_of_marks hq hmark1 hmark2
      rw [card_image_of_injective _ rotate_injective] at hdvd'
      exact hdvd hdvd')
  simpa [mul_assoc] using h

/-- 算术：QR 型 mask + palette 界矛盾（`r+3 ≤ q` 由
`r < p < q` 三素数）。 -/
theorem arith_mask_QR {p q r k aQ aR : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hq5 : 5 ≤ q)
    (hrq : r + 3 ≤ q) (hk2 : 2 ≤ k)
    (hmask : k * (p * q * r) = q * aQ + r * aR)
    (hbQ : (q - 1) * aQ ≤ p * q * r) (hbR : aR ≤ p * r) :
    False := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 5 := ⟨q - 5, by omega⟩
  change (s + 4) * aQ ≤ p * (s + 5) * r at hbQ
  have hmul := congrArg (fun n => (s + 4) * n) hmask
  have hb1 : (s + 4) * ((s + 5) * aQ) ≤
      (s + 5) * (p * (s + 5) * r) := by
    have h := Nat.mul_le_mul_left (s + 5) hbQ
    nlinarith [h]
  have hb2 : (s + 4) * (r * aR) ≤ (s + 4) * (r * (p * r)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left r hbR)
  have hkbound : 2 * ((s + 4) * (p * (s + 5) * r)) ≤
      (s + 4) * (k * (p * (s + 5) * r)) := by
    have h := Nat.mul_le_mul_right ((s + 4) * (p * (s + 5) * r))
      hk2
    nlinarith [h]
  nlinarith [hmul, hb1, hb2, hkbound, mul_pos hp hr,
    Nat.mul_le_mul_left (p * r * (s + 4)) hrq,
    Nat.mul_le_mul_left (p * (s + 5)) hrq]

/-- 算术：PQ 型 mask + palette 界矛盾（`p+2 ≤ q`）。 -/
theorem arith_mask_PQ {p q r k aP aQ : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hq5 : 5 ≤ q)
    (hpq : p + 2 ≤ q) (hk2 : 2 ≤ k)
    (hmask : k * (p * q * r) = p * aP + q * aQ)
    (hbP : aP ≤ p * r) (hbQ : (q - 1) * aQ ≤ p * q * r) :
    False := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 5 := ⟨q - 5, by omega⟩
  change (s + 4) * aQ ≤ p * (s + 5) * r at hbQ
  have hmul := congrArg (fun n => (s + 4) * n) hmask
  have hb1 : (s + 4) * ((s + 5) * aQ) ≤
      (s + 5) * (p * (s + 5) * r) := by
    have h := Nat.mul_le_mul_left (s + 5) hbQ
    nlinarith [h]
  have hb2 : (s + 4) * (p * aP) ≤ (s + 4) * (p * (p * r)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p hbP)
  have hkbound : 2 * ((s + 4) * (p * (s + 5) * r)) ≤
      (s + 4) * (k * (p * (s + 5) * r)) := by
    have h := Nat.mul_le_mul_right ((s + 4) * (p * (s + 5) * r))
      hk2
    nlinarith [h]
  nlinarith [hmul, hb1, hb2, hkbound, mul_pos hp hr,
    Nat.mul_le_mul_left (p * r * (s + 4)) hpq,
    Nat.mul_le_mul_left (r * (s + 4)) hpq]

/-- 算术：PR 型 mask + 平凡界矛盾（`p + r < 2q`）。 -/
theorem arith_mask_PR {p q r k aP aR : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hpq : p < q) (hrq : r < q)
    (hk2 : 2 ≤ k)
    (hmask : k * (p * q * r) = p * aP + r * aR)
    (hbP : aP ≤ p * r) (hbR : aR ≤ p * r) :
    False := by
  have hb1 : p * aP ≤ p * (p * r) := Nat.mul_le_mul_left p hbP
  have hb2 : r * aR ≤ r * (p * r) := Nat.mul_le_mul_left r hbR
  have hkbound : 2 * (p * q * r) ≤ k * (p * q * r) :=
    Nat.mul_le_mul_right _ hk2
  nlinarith [hmask, hb1, hb2, hkbound, mul_pos hp hr,
    Nat.mul_le_mul_left (p * r) hpq,
    Nat.mul_le_mul_left (p * r) hrq]

set_option maxHeartbeats 800000 in
/-- 算术：triple 型 `k < r` mask + 三 palette 界矛盾。 -/
theorem arith_mask_triple_lt {p q r k aP aQ aR : ℕ}
    (hp : 0 < p) (hr : 3 ≤ r) (hq5 : 5 ≤ q)
    (hrp : r < p) (hpq : p < q) (hk2 : 2 ≤ k)
    (hmask : k * (p * q * r) = p * aP + q * aQ + r * aR)
    (hbP : (p - 1) * aP ≤ p * r)
    (hbQ : (q - 1) * aQ ≤ p * q * r)
    (hbR : (r - 1) * aR ≤ r * p) :
    False := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 5 := ⟨q - 5, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 4 := ⟨p - 4, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, r = u + 3 := ⟨r - 3, by omega⟩
  change (t + 3) * aP ≤ (t + 4) * (u + 3) at hbP
  change (s + 4) * aQ ≤ (t + 4) * (s + 5) * (u + 3) at hbQ
  change (u + 2) * aR ≤ (u + 3) * (t + 4) at hbR
  have hmul := congrArg (fun n => (s + 4) * n) hmask
  have hb1 : (s + 4) * ((s + 5) * aQ) ≤
      (s + 5) * ((t + 4) * (s + 5) * (u + 3)) := by
    have h := Nat.mul_le_mul_left (s + 5) hbQ
    nlinarith [h]
  have hPa : (t + 4) * aP ≤ (t + 4) * (u + 3) + aP := by
    nlinarith [hbP]
  have hRa : (u + 3) * aR ≤ (u + 3) * (t + 4) + aR := by
    nlinarith [hbR]
  have haP2 : 2 * aP ≤ (t + 4) * (u + 3) := by
    nlinarith [hbP]
  have haR2 : 2 * aR ≤ (u + 3) * (t + 4) := by
    nlinarith [hbR]
  have hb2 : (s + 4) * ((t + 4) * aP) ≤
      (s + 4) * ((t + 4) * (u + 3) + aP) :=
    Nat.mul_le_mul_left _ hPa
  have hb3 : (s + 4) * ((u + 3) * aR) ≤
      (s + 4) * ((u + 3) * (t + 4) + aR) :=
    Nat.mul_le_mul_left _ hRa
  have hkbound : 2 * ((s + 4) * ((t + 4) * (s + 5) * (u + 3))) ≤
      (s + 4) * (k * ((t + 4) * (s + 5) * (u + 3))) := by
    have h := Nat.mul_le_mul_right
      ((s + 4) * ((t + 4) * (s + 5) * (u + 3))) hk2
    nlinarith [h]
  have key : 2 * ((s + 4) * ((t + 4) * (s + 5) * (u + 3))) ≤
      (s + 5) * ((t + 4) * (s + 5) * (u + 3)) +
        (s + 4) * ((t + 4) * (u + 3) + aP) +
        (s + 4) * ((u + 3) * (t + 4) + aR) := by
    nlinarith [hmul, hb1, hb2, hb3, hkbound]
  nlinarith [key, haP2, haR2, hpq,
    Nat.mul_le_mul_left (s + 4) haP2,
    Nat.mul_le_mul_left (s + 4) haR2,
    mul_pos (show 0 < t + 4 by omega) (show 0 < u + 3 by omega)]

set_option maxHeartbeats 800000 in
/-- 算术：triple 型 `k = r` mask + palette 界矛盾
（R 臂只用平凡界，`r² ∣ N` 时 palette 不交失效）。 -/
theorem arith_mask_triple_eq {p q r aP aQ aR : ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hr2 : 2 ≤ r)
    (hrp : r < p) (hpq : p + 2 ≤ q)
    (hmask : r * (p * q * r) = p * aP + q * aQ + r * aR)
    (hbP : (p - 1) * aP ≤ p * r)
    (hbQ : (q - 1) * aQ ≤ p * q * r)
    (hbR : aR ≤ p * r) :
    False := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 5 := ⟨q - 5, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, r = u + 2 := ⟨r - 2, by omega⟩
  change (t + 2) * aP ≤ (t + 3) * (u + 2) at hbP
  change (s + 4) * aQ ≤ (t + 3) * (s + 5) * (u + 2) at hbQ
  have hmul := congrArg (fun n => (t + 2) * (s + 4) * n) hmask
  have hb1 : (t + 2) * (s + 4) * ((s + 5) * aQ) ≤
      (t + 2) * (s + 5) * ((t + 3) * (s + 5) * (u + 2)) := by
    have h := Nat.mul_le_mul_left ((t + 2) * (s + 5)) hbQ
    nlinarith [h]
  have hb2 : (t + 2) * (s + 4) * ((t + 3) * aP) ≤
      (s + 4) * (t + 3) * ((t + 3) * (u + 2)) := by
    have h := Nat.mul_le_mul_left ((s + 4) * (t + 3)) hbP
    nlinarith [h]
  have hb3 : (t + 2) * (s + 4) * ((u + 2) * aR) ≤
      (t + 2) * (s + 4) * ((u + 2) * ((t + 3) * (u + 2))) :=
    Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left (u + 2) hbR)
  have key : (t + 2) * (s + 4) *
        ((u + 2) * ((t + 3) * (s + 5) * (u + 2))) ≤
      (s + 4) * (t + 3) * ((t + 3) * (u + 2)) +
        (t + 2) * (s + 5) * ((t + 3) * (s + 5) * (u + 2)) +
        (t + 2) * (s + 4) * ((u + 2) * ((t + 3) * (u + 2))) := by
    nlinarith [hmul, hb1, hb2, hb3]
  ring_nf at key
  omega

/-- 奇素数间隔：`a < b` 素数、`a ≠ 2` ⇒ `a + 2 ≤ b`。 -/
theorem prime_add_two_le {a b : ℕ} (ha : a.Prime)
    (hb : b.Prime) (hab : a < b) (ha2 : a ≠ 2) :
    a + 2 ≤ b := by
  have ha3 : 3 ≤ a := by
    have := ha.two_le
    omega
  obtain ⟨i, hi⟩ := ha.odd_of_ne_two ha2
  obtain ⟨j, hj⟩ := hb.odd_of_ne_two (by omega)
  omega

/-- **same-topQ 支闭合**（220 §4 末段，item 1）：
归一化残余假设 + `2 ≤ k < q` + 无任何 `topQ` 异的
`Y_P/Y_R` 比较器 ⇒ `False`。路线：两臂 `topQ = δ`
常值；立方内一对的顶差型（triple / QR / PR / PQ）
给 mask 计数 `N = D·a_D + L·a_L` 型（2B `mask_sq`
真消费）；palette 不交界（Q 臂三顶 palette、P/R 臂
`δ` 固定下 `(topP,topR)` palette，纯顶 Y 由残余
`pureTop_odd_of_residual` 供给，`ℓ² ∤ N` 由
`k < q` / triple 时 `k ≤ r < p` 导出）与算术引理
矛盾。active 形真导，不假设 inactive 镜像。 -/
theorem no_comparer_false
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hnocomp : ¬ ∃ yP ∈ Y, ∃ yR ∈ Y,
      lowP yP ≠ 0 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR ≠ 0 ∧
      topQ yP ≠ topQ yR) :
    False := by
  classical
  obtain ⟨δ, hδP, hδR⟩ :=
    exists_topQ_const_of_no_comparer hp hr hY hnocomp
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, -,
    hRne⟩ := hres
  obtain ⟨hPureP, hPureQ, hPureR⟩ :=
    SquareBatch7C.pureTop_odd_of_residual hp hq hr hpq hpr hqr
      hs hX hL hR hdisj hunion hline hfree hRne
  have hq5 : 5 ≤ q := by
    have hq4 : q ≠ 4 := by
      intro h
      rw [h] at hq
      norm_num at hq
    omega
  have hN' : Y.card = k * (p * q * r) := by
    rw [← hs.card_eq, hN]
  -- 立方内一对
  have hcardcube : (cube X 0 0 0).card = k :=
    hgrid 0 hp.pos 0 hq.pos 0 hr.pos
  obtain ⟨x, hx, x', hx', hne⟩ :=
    Finset.one_lt_card.mp (by rw [hcardcube]; omega)
  obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
  have hlowP : lowP x = lowP x' := by rw [hx1, hx'1]
  have hlowQ : lowQ x = lowQ x' := by rw [hx2, hx'2]
  have hlowR : lowR x = lowR x' := by rw [hx3, hx'3]
  obtain ⟨-, hUniform, hmask⟩ :=
    SquareBatch2B.mask_sq hp hq hr hpq hpr hqr hs hY hxX hx'X
      hne hlowP hlowQ hlowR
  rw [SquareBatch2B.mask_sum_eq] at hmask
  -- ℓ² ∤ N 工具
  have hndvd_q : ¬ q ^ 2 ∣ X.card := by
    intro hdvd
    rw [hN] at hdvd
    have h1 : q ∣ k * (p * r) := by
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨m, ?_⟩
      apply Nat.mul_right_cancel (m := q) hq.pos
      calc k * (p * r) * q = k * (p * q * r) := by ring
        _ = q ^ 2 * m := hm
        _ = q * m * q := by ring
    rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
  rcases SquareBatch2B.pureFree_card_two_or_triple hp hq hr
      hpq hpr hqr hs hY hnoP hnoQ hnoR hxX hx'X hne hlowP
      hlowQ hlowR with hcard2 | htri
  · -- pair-only：恰一顶同
    by_cases hPeq : topP x = topP x'
    · -- QR 型
      have hQne : topQ x ≠ topQ x' := by
        intro h
        have hsub : SquareBatch2B.topDiffSet x x' ⊆ {2} := by
          intro i hi
          rw [SquareBatch2B.mem_topDiffSet] at hi
          fin_cases i
          · exact absurd (by simpa using hi) (by simpa using hPeq)
          · exact absurd (by simpa using hi) (by simpa using h)
          · simp
        have := card_le_card hsub
        simp at this
        omega
      have hRne : topR x ≠ topR x' := by
        intro h
        have hsub : SquareBatch2B.topDiffSet x x' ⊆ {1} := by
          intro i hi
          rw [SquareBatch2B.mem_topDiffSet] at hi
          fin_cases i
          · exact absurd (by simpa using hi) (by simpa using hPeq)
          · simp
          · exact absurd (by simpa using hi) (by simpa using h)
        have := card_le_card hsub
        simp at this
        omega
      have hS : SquareBatch2B.topDiffSet x x' = {1, 2} := by
        ext i
        rw [SquareBatch2B.mem_topDiffSet]
        fin_cases i <;> simp [hPeq, hQne, hRne]
      rw [hS] at hmask hUniform
      simp at hmask
      have hUQ := hUniform 1 (by simp)
      have hUR := hUniform 2 (by simp)
      exact arith_mask_QR hp.pos hr.pos hq5 (by
        by_cases hr2 : r = 2
        · omega
        · have h1 := prime_add_two_le hr hp hrp hr2
          have h2 := prime_add_two_le hp hq hpq' (by omega)
          omega) hk2 (by rw [← hN']; exact hmask)
        (paletteQ_le hp hq hr hs hY hUQ (hPureQ (by omega))
          hndvd_q)
        (aCountR_le_of_topQ_const hp hr hY hUR hδR)
    · by_cases hQeq : topQ x = topQ x'
      · -- PR 型
        have hRne : topR x ≠ topR x' := by
          intro h
          have hsub : SquareBatch2B.topDiffSet x x' ⊆ {0} := by
            intro i hi
            rw [SquareBatch2B.mem_topDiffSet] at hi
            fin_cases i
            · simp
            · exact absurd (by simpa using hi)
                (by simpa using hQeq)
            · exact absurd (by simpa using hi) (by simpa using h)
          have := card_le_card hsub
          simp at this
          omega
        have hS : SquareBatch2B.topDiffSet x x' = {0, 2} := by
          ext i
          rw [SquareBatch2B.mem_topDiffSet]
          fin_cases i <;> simp [hPeq, hQeq, hRne]
        rw [hS] at hmask hUniform
        simp at hmask
        have hUP := hUniform 0 (by simp)
        have hUR := hUniform 2 (by simp)
        exact arith_mask_PR hp.pos hr.pos hpq' (by omega) hk2
          (by rw [← hN']; exact hmask)
          (aCountP_le_of_topQ_const hp hr hY hUP hδP)
          (aCountR_le_of_topQ_const hp hr hY hUR hδR)
      · -- PQ 型
        have hReq : topR x = topR x' := by
          by_contra hRne
          have hS : SquareBatch2B.topDiffSet x x' = univ := by
            ext i
            rw [SquareBatch2B.mem_topDiffSet]
            fin_cases i <;> simp [hPeq, hQeq, hRne]
          rw [hS] at hcard2
          simp at hcard2
        have hS : SquareBatch2B.topDiffSet x x' = {0, 1} := by
          ext i
          rw [SquareBatch2B.mem_topDiffSet]
          fin_cases i <;> simp [hPeq, hQeq, hReq]
        rw [hS] at hmask hUniform
        simp at hmask
        have hUP := hUniform 0 (by simp)
        have hUQ := hUniform 1 (by simp)
        exact arith_mask_PQ hp.pos hr.pos hq5
          (prime_add_two_le hp hq hpq' (by omega)) hk2 (by rw [← hN']; exact hmask)
          (aCountP_le_of_topQ_const hp hr hY hUP hδP)
          (paletteQ_le hp hq hr hs hY hUQ (hPureQ (by omega))
            hndvd_q)
  · -- triple 型
    obtain ⟨hPne, hQne, hRne⟩ := htri
    have hS : SquareBatch2B.topDiffSet x x' = univ := by
      ext i
      rw [SquareBatch2B.mem_topDiffSet]
      fin_cases i <;> simp [hPne, hQne, hRne]
    rw [hS] at hmask hUniform
    simp only [Finset.mem_univ, ↓reduceIte] at hmask
    have hUP := hUniform 0 (mem_univ 0)
    have hUQ := hUniform 1 (mem_univ 1)
    have hUR := hUniform 2 (mem_univ 2)
    -- k ≤ r（triple 立方 topR 单射）
    have hkler : k ≤ r := by
      have hinjR : ∀ u ∈ cube X 0 0 0, ∀ u' ∈ cube X 0 0 0,
          u ≠ u' → topR u ≠ topR u' := by
        intro u hu u' hu' hne'
        obtain ⟨huX, hu1, hu2, hu3⟩ := mem_filter.mp hu
        obtain ⟨hu'X, hu'1, hu'2, hu'3⟩ := mem_filter.mp hu'
        exact (SquareBatch2B.triple_only hp hq hr hpq hpr hqr
          hs hY ⟨x, hxX, x', hx'X, hlowP, hlowQ, hlowR, hPne,
            hQne, hRne⟩ huX hu'X hne' (by rw [hu1, hu'1])
          (by rw [hu2, hu'2]) (by rw [hu3, hu'3])).2.2
      have h := SquareBatch2B.card_cube_le_of_topR_inj hr
        (fun u hu u' hu' h1 h2 h3 hne' =>
          (SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
            ⟨x, hxX, x', hx'X, hlowP, hlowQ, hlowR, hPne, hQne,
              hRne⟩ hu hu' hne' h1 h2 h3).2.2) 0 0 0
      rwa [hcardcube] at h
    have hndvd_p : ¬ p ^ 2 ∣ X.card := by
      intro hdvd
      rw [hN] at hdvd
      have h1 : p ∣ k * (q * r) := by
        obtain ⟨m, hm⟩ := hdvd
        refine ⟨m, ?_⟩
        apply Nat.mul_right_cancel (m := p) hp.pos
        calc k * (q * r) * p = k * (p * q * r) := by ring
          _ = p ^ 2 * m := hm
          _ = p * m * p := by ring
      rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
        · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
    have hbP := paletteP_le_of_topQ_const hp hr hs hY hUP hδP
      (hPureP (by omega)) hndvd_p
    have hbQ := paletteQ_le hp hq hr hs hY hUQ
      (hPureQ (by omega)) hndvd_q
    rcases lt_or_eq_of_le hkler with hklt | hkeq
    · have hndvd_r : ¬ r ^ 2 ∣ X.card := by
        intro hdvd
        rw [hN] at hdvd
        have h1 : r ∣ k * (p * q) := by
          obtain ⟨m, hm⟩ := hdvd
          refine ⟨m, ?_⟩
          apply Nat.mul_right_cancel (m := r) hr.pos
          calc k * (p * q) * r = k * (p * q * r) := by ring
            _ = r ^ 2 * m := hm
            _ = r * m * r := by ring
        rcases (Nat.Prime.dvd_mul hr).mp h1 with h | h
        · have := Nat.le_of_dvd (by omega) h
          omega
        · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
          · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp
              h).symm
          · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp
              h).symm
      exact arith_mask_triple_lt hp.pos (by omega) hq5 hrp
        hpq' hk2 (by rw [← hN']; exact hmask) hbP hbQ
        (paletteR_le_of_topQ_const hp hr hs hY hUR hδR
          (hPureR (by omega)) hndvd_r)
    · exact arith_mask_triple_eq hp3 hq5 hr.two_le hrp
        (prime_add_two_le hp hq hpq' (by omega))
        (by have hmask' := hmask
            rw [hN', hkeq] at hmask'
            exact hmask') hbP hbQ
        (aCountR_le_of_topQ_const hp hr hY hUR hδR)

/-! ## 4. comparer 支：表对齐（同型相等、异型排除） -/

/-- 行支撑表总量 `≤ r`。 -/
theorem total_le_of_row_support {A : Fin p → Fin r → ℤ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    {u₀ : Fin p} (hrow : ∀ u, u ≠ u₀ → ∀ v, A u v = 0) :
    (∑ u, ∑ v, A u v) ≤ r := by
  rw [Finset.sum_eq_single u₀
    (fun u _ hu => Finset.sum_eq_zero (fun v _ => hrow u hu v))
    (fun h => absurd (Finset.mem_univ u₀) h)]
  calc (∑ v, A u₀ v) ≤ ∑ _v : Fin r, (1 : ℤ) :=
        Finset.sum_le_sum (fun v _ => by
          rcases hA u₀ v with h | h <;> omega)
    _ = r := by simp

/-- 列支撑表总量 `≤ p`。 -/
theorem total_le_of_col_support {A : Fin p → Fin r → ℤ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    {v₁ : Fin r} (hcol : ∀ u, ∀ v, v ≠ v₁ → A u v = 0) :
    (∑ u, ∑ v, A u v) ≤ p := by
  have h : (∑ u, ∑ v, A u v) = ∑ u, A u v₁ := by
    apply Finset.sum_congr rfl
    intro u _
    exact Finset.sum_eq_single v₁
      (fun v _ hv => hcol u v hv)
      (fun h => absurd (Finset.mem_univ v₁) h)
  rw [h]
  calc (∑ u, A u v₁) ≤ ∑ _u : Fin p, (1 : ℤ) :=
        Finset.sum_le_sum (fun u _ => by
          rcases hA u v₁ with h | h <;> omega)
    _ = p := by simp

/-- matching 表总量 `≤ r`（列和 `≤ 1`）。 -/
theorem total_le_of_colsum_le_one {A : Fin p → Fin r → ℤ}
    (hcol : ∀ v, (∑ u, A u v) ≤ 1) :
    (∑ u, ∑ v, A u v) ≤ r := by
  rw [Finset.sum_comm]
  calc (∑ v, ∑ u, A u v) ≤ ∑ _v : Fin r, (1 : ℤ) :=
        Finset.sum_le_sum (fun v _ => hcol v)
    _ = r := by simp

/-- 行支撑表每行每列有零（总量 `k < r`）。 -/
theorem row_col_zero_of_row_support (hp : p.Prime)
    (hr : r.Prime) {A : Fin p → Fin r → ℤ} {k : ℕ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    {u₀ : Fin p} (hrow : ∀ u, u ≠ u₀ → ∀ v, A u v = 0)
    (htotal : (∑ u, ∑ v, A u v) = k) (hkr : k < r) :
    (∀ u, ∃ v, A u v = 0) ∧ (∀ v, ∃ u, A u v = 0) := by
  constructor
  · intro u
    by_cases hu : u = u₀
    · rw [hu]
      by_contra hcon
      push Not at hcon
      have h1 : ∀ v, A u₀ v = 1 :=
        fun v => (hA u₀ v).resolve_left (hcon v)
      have htotal' : (∑ u, ∑ v, A u v) = r := by
        rw [Finset.sum_eq_single u₀
          (fun u _ hu => Finset.sum_eq_zero
            (fun v _ => hrow u hu v))
          (fun h => absurd (Finset.mem_univ u₀) h),
          Finset.sum_congr rfl (fun v _ => h1 v)]
        simp
      omega
    · exact ⟨⟨0, hr.pos⟩, hrow u hu _⟩
  · intro v
    obtain ⟨u, hu⟩ : ∃ u : Fin p, u ≠ u₀ := by
      by_contra hcon
      push Not at hcon
      have : Fintype.card (Fin p) ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hcon a, hcon b]
      simp at this
      have := hp.two_le
      omega
    exact ⟨u, hrow u hu v⟩

/-- 列支撑表每行每列有零（总量 `k < p`，镜像）。 -/
theorem row_col_zero_of_col_support (hp : p.Prime)
    (hr : r.Prime) {A : Fin p → Fin r → ℤ} {k : ℕ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    {v₁ : Fin r} (hcol : ∀ u, ∀ v, v ≠ v₁ → A u v = 0)
    (htotal : (∑ u, ∑ v, A u v) = k) (hkp : k < p) :
    (∀ u, ∃ v, A u v = 0) ∧ (∀ v, ∃ u, A u v = 0) := by
  constructor
  · intro u
    obtain ⟨v, hv⟩ : ∃ v : Fin r, v ≠ v₁ := by
      by_contra hcon
      push Not at hcon
      have : Fintype.card (Fin r) ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hcon a, hcon b]
      simp at this
      have := hr.two_le
      omega
    exact ⟨v, hcol u v hv⟩
  · intro v
    by_cases hv : v = v₁
    · rw [hv]
      by_contra hcon
      push Not at hcon
      have h1 : ∀ u, A u v₁ = 1 :=
        fun u => (hA u v₁).resolve_left (hcon u)
      have htotal' : (∑ u, ∑ v, A u v) = p := by
        rw [Finset.sum_congr rfl (g := fun u => A u v₁)
          (fun u _ => Finset.sum_eq_single v₁
            (fun v _ hv => hcol u v hv)
            (fun h => absurd (Finset.mem_univ v₁) h)),
          Finset.sum_congr rfl (fun u _ => h1 u)]
        simp
      omega
    · exact ⟨⟨0, hp.pos⟩, hcol _ v hv⟩

/-- matching 表每行每列有零（行/列和 `≤ 1`、`p,r ≥ 2`）。 -/
theorem row_col_zero_of_matching (hp : p.Prime) (hr : r.Prime)
    {A : Fin p → Fin r → ℤ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hrow : ∀ u, (∑ v, A u v) ≤ 1)
    (hcol : ∀ v, (∑ u, A u v) ≤ 1) :
    (∀ u, ∃ v, A u v = 0) ∧ (∀ v, ∃ u, A u v = 0) := by
  constructor
  · intro u
    by_contra hcon
    push Not at hcon
    have h1 : ∀ v, A u v = 1 :=
      fun v => (hA u v).resolve_left (hcon v)
    have hsum : (∑ v, A u v) = r := by
      rw [Finset.sum_congr rfl (fun v _ => h1 v)]
      simp
    have := hrow u
    have := hr.two_le
    omega
  · intro v
    by_contra hcon
    push Not at hcon
    have h1 : ∀ u, A u v = 1 :=
      fun u => (hA u v).resolve_left (hcon u)
    have hsum : (∑ u, A u v) = p := by
      rw [Finset.sum_congr rfl (fun u _ => h1 u)]
      simp
    have := hcol v
    have := hp.two_le
    omega

/-- **行-行表相等**（common alignment，`k < r`）：
两行支撑 0/1 表总量同为 `k < r`、差 additive
⇒ 表相等（78A2 等总量排除真消费）。 -/
theorem eq_of_additive_row_row (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) {A B : Fin p → Fin r → ℤ} {k : ℕ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    {u₀ u₁ : Fin p}
    (hArow : ∀ u, u ≠ u₀ → ∀ v, A u v = 0)
    (hBrow : ∀ u, u ≠ u₁ → ∀ v, B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = k)
    (hBtotal : (∑ u, ∑ v, B u v) = k) (hkr : k < r)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v) :
    A = B := by
  obtain ⟨hArow0, hAcol0⟩ :=
    row_col_zero_of_row_support hp hr hA hArow hAtotal hkr
  obtain ⟨hBrow0, hBcol0⟩ :=
    row_col_zero_of_row_support hp hr hB hBrow hBtotal hkr
  exact SquareBatch78A2.eq_of_additive_diff_of_row_col_zero
    hp hr hpr hA hB hArow0 hAcol0 hBrow0 hBcol0
    (by rw [hBtotal, hAtotal]) hadd

/-- **列-列表相等**（镜像，`k < p`）。 -/
theorem eq_of_additive_col_col (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) {A B : Fin p → Fin r → ℤ} {k : ℕ}
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    {v₀ v₁ : Fin r}
    (hAcol : ∀ u, ∀ v, v ≠ v₀ → A u v = 0)
    (hBcol : ∀ u, ∀ v, v ≠ v₁ → B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = k)
    (hBtotal : (∑ u, ∑ v, B u v) = k) (hkp : k < p)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v) :
    A = B := by
  obtain ⟨hArow0, hAcol0⟩ :=
    row_col_zero_of_col_support hp hr hA hAcol hAtotal hkp
  obtain ⟨hBrow0, hBcol0⟩ :=
    row_col_zero_of_col_support hp hr hB hBcol hBtotal hkp
  exact SquareBatch78A2.eq_of_additive_diff_of_row_col_zero
    hp hr hpr hA hB hArow0 hAcol0 hBrow0 hBcol0
    (by rw [hBtotal, hAtotal]) hadd

/-- **matching vs 行支撑排除**（inactive vs active-row）：
matching 表（行/列和 `≤1`）与行支撑表总量同 `k`、
`2 ≤ k ≤ r`、差 additive ⇒ `False`。
`k < r`：等总量 additive ⇒ 表相等，行和 `k ≥ 2`
vs `≤ 1`；`k = r`：行表满行，行和差恒定迫使
matching 行和全等，总量 `p·c = r` 与 `r < p` 矛盾。 -/
theorem not_additive_matching_row (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hrp : r < p)
    {A B : Fin p → Fin r → ℤ} {k : ℕ} (hk2 : 2 ≤ k)
    (hkr : k ≤ r)
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    (hArow : ∀ u, (∑ v, A u v) ≤ 1)
    (hAcol : ∀ v, (∑ u, A u v) ≤ 1)
    {u₀ : Fin p} (hBrow : ∀ u, u ≠ u₀ → ∀ v, B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = k)
    (hBtotal : (∑ u, ∑ v, B u v) = k)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v) :
    False := by
  rcases lt_or_eq_of_le hkr with hklt | hkeq
  · obtain ⟨hArow0, hAcol0⟩ :=
      row_col_zero_of_matching hp hr hA hArow hAcol
    obtain ⟨hBrow0, hBcol0⟩ :=
      row_col_zero_of_row_support hp hr hB hBrow hBtotal hklt
    have hAB : A = B :=
      SquareBatch78A2.eq_of_additive_diff_of_row_col_zero
        hp hr hpr hA hB hArow0 hAcol0 hBrow0 hBcol0
        (by rw [hBtotal, hAtotal]) hadd
    have hBrow_sum : (∑ v, B u₀ v) = k := by
      have h : (∑ u, ∑ v, B u v) = ∑ v, B u₀ v :=
        Finset.sum_eq_single u₀
          (fun u _ hu => Finset.sum_eq_zero
            (fun v _ => hBrow u hu v))
          (fun h => absurd (Finset.mem_univ u₀) h)
      rw [hBtotal] at h
      exact h.symm
    have h1 := hArow u₀
    rw [hAB, hBrow_sum] at h1
    omega
  · -- k = r：B 满行
    obtain ⟨α, β, hαβ⟩ := hadd
    have hBfull : ∀ v, B u₀ v = 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨v₀, hv₀⟩ := hcon
      have hv0 : B u₀ v₀ = 0 := (hB u₀ v₀).resolve_right hv₀
      have htotal' : (∑ u, ∑ v, B u v) ≤ r - 1 := by
        have h : (∑ u, ∑ v, B u v) = ∑ v, B u₀ v :=
          Finset.sum_eq_single u₀
            (fun u _ hu => Finset.sum_eq_zero
              (fun v _ => hBrow u hu v))
            (fun h => absurd (Finset.mem_univ u₀) h)
        rw [h]
        have hle : (∑ v, B u₀ v) ≤
            ∑ v ∈ Finset.univ \ {v₀}, (1 : ℤ) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ {v₀})]
          have hsing : (∑ v ∈ {v₀}, B u₀ v) = 0 := by
            simp [hv0]
          rw [hsing, add_zero]
          exact Finset.sum_le_sum (fun v _ => by
            rcases hB u₀ v with h | h <;> omega)
        calc (∑ v, B u₀ v) ≤ ∑ v ∈ Finset.univ \ {v₀},
              (1 : ℤ) := hle
          _ = r - 1 := by
              rw [Finset.sum_const, nsmul_one]
              have hcard : (Finset.univ \ {v₀}).card = r - 1 := by
                simp [Finset.card_sdiff]
              rw [hcard]
              have hr2 := hr.two_le
              omega
      rw [hBtotal, hkeq] at htotal'
      have := hr.two_le
      omega
    -- 行和差：B 行和在 u₀ 为 r、他行 0；
    -- additive ⇒ A 行和差 = α 差 + (B 行和差)
    have hrowsum_diff : ∀ u u' : Fin p,
        (∑ v, B u v) - (∑ v, A u v) -
          ((∑ v, B u' v) - (∑ v, A u' v)) =
          r * (α u - α u') := by
      intro u u'
      have h1 : ∀ w : Fin p,
          (∑ v, B w v) - (∑ v, A w v) =
            r * α w + ∑ v, β v := by
        intro w
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl
          (fun v _ => hαβ w v : ∀ v ∈ Finset.univ,
            B w v - A w v = α w + β v),
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp
      rw [h1 u, h1 u']
      ring
    -- 取 u ≠ u₀：A 行和差有界 ⇒ α u = α u₀ 且行和相等
    obtain ⟨u₁, hu₁⟩ : ∃ u : Fin p, u ≠ u₀ := by
      by_contra hcon
      push Not at hcon
      have hcard : Fintype.card (Fin p) ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hcon a, hcon b]
      simp at hcard
      have := hp.two_le
      omega
    have hBu₀ : (∑ v, B u₀ v) = r := by
      rw [Finset.sum_congr rfl (fun v _ => hBfull v)]
      simp
    have hBu₁ : (∑ v, B u₁ v) = 0 :=
      Finset.sum_eq_zero (fun v _ => hBrow u₁ hu₁ v)
    have hdiff := hrowsum_diff u₀ u₁
    rw [hBu₀, hBu₁] at hdiff
    -- A 行和 ∈ [0,1]
    have hA0 : 0 ≤ ∑ v, A u₀ v :=
      Finset.sum_nonneg (fun v _ => by
        rcases hA u₀ v with h | h <;> omega)
    have hA1 : 0 ≤ ∑ v, A u₁ v :=
      Finset.sum_nonneg (fun v _ => by
        rcases hA u₁ v with h | h <;> omega)
    have hA0' := hArow u₀
    have hA1' := hArow u₁
    -- r - A₀ - (0 - A₁) = r(α₀-α₁)，左 ∈ [r-1, r+1]
    have hr2 := hr.two_le
    have hα : α u₀ - α u₁ = 1 := by
      by_contra hcon
      have hle : α u₀ - α u₁ ≤ 0 ∨ 2 ≤ α u₀ - α u₁ := by
        omega
      rcases hle with h | h
      · have : r * (α u₀ - α u₁) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        omega
      · have : (2 : ℤ) * r ≤ r * (α u₀ - α u₁) := by
          have hrpos : (0 : ℤ) < r := by positivity
          nlinarith [h, hrpos]
        omega
    rw [hα] at hdiff
    -- A₀ = A₁ + ... ：r - A₀ + A₁ = r ⇒ A₀ = A₁
    have hAeq : (∑ v, A u₀ v) = ∑ v, A u₁ v := by
      have hrpos : (0 : ℤ) < r := by positivity
      omega
    -- 同理每行行和相等（u 任意 ≠ u₀）
    have hall : ∀ u : Fin p,
        (∑ v, A u v) = ∑ v, A u₁ v := by
      intro u
      by_cases hu : u = u₀
      · rw [hu]; exact hAeq
      · have hBu : (∑ v, B u v) = 0 :=
          Finset.sum_eq_zero (fun v _ => hBrow u hu v)
        have hdiff' := hrowsum_diff u u₁
        rw [hBu, hBu₁] at hdiff'
        have hAu : 0 ≤ ∑ v, A u v :=
          Finset.sum_nonneg (fun v _ => by
            rcases hA u v with h | h <;> omega)
        have hAu' := hArow u
        -- -(A u) + A u₁ = r(α u - α u₁)，左 ∈ [-1,1]
        have hα' : α u - α u₁ = 0 := by
          by_contra hcon
          have hge : (2 : ℤ) ≤ |r * (α u - α u₁)| := by
            have hrpos : (0 : ℤ) < r := by positivity
            have h1 : (1 : ℤ) ≤ |α u - α u₁| := by
              rcases lt_or_gt_of_ne hcon with h | h
              · rw [abs_of_neg h]; omega
              · rw [abs_of_pos h]; omega
            have hr2' : (2 : ℤ) ≤ r := by
              exact_mod_cast hr.two_le
            calc (2 : ℤ) ≤ |r * (α u - α u₁)| := by
                  rw [abs_mul, abs_of_pos hrpos]
                  nlinarith [h1, hrpos, hr2',
                    abs_nonneg (α u - α u₁)]
              _ ≤ |r * (α u - α u₁)| := le_rfl
          by_cases he : 0 ≤ r * (α u - α u₁)
          · rw [abs_of_nonneg he] at hge
            omega
          · rw [abs_of_neg (by omega : r * (α u - α u₁) < 0)]
              at hge
            omega
        rw [hα'] at hdiff'
        simp at hdiff'
        omega
    -- 总量 p · c = r，c = A u₁ 行和 ∈ {0,1}，r < p 且 r ≥ 2
    have htotal : (∑ u, ∑ v, A u v) =
        p * (∑ v, A u₁ v) := by
      rw [Finset.sum_congr rfl (fun u _ => hall u),
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin]
    rw [hAtotal, hkeq] at htotal
    have hc : (∑ v, A u₁ v) = 0 ∨ (∑ v, A u₁ v) = 1 := by
      omega
    rcases hc with hc | hc
    · rw [hc] at htotal
      simp at htotal
      omega
    · rw [hc] at htotal
      simp at htotal
      omega

/-- **matching vs 列支撑排除**（inactive vs active-col，
镜像）：matching 总量 `k ≤ r < p` 故 `k < p`，
等总量 additive ⇒ 表相等，列和 `k ≥ 2` vs `≤ 1`。 -/
theorem not_additive_matching_col (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hrp : r < p)
    {A B : Fin p → Fin r → ℤ} {k : ℕ} (hk2 : 2 ≤ k)
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    (hArow : ∀ u, (∑ v, A u v) ≤ 1)
    (hAcol : ∀ v, (∑ u, A u v) ≤ 1)
    {v₁ : Fin r} (hBcol : ∀ u, ∀ v, v ≠ v₁ → B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = k)
    (hBtotal : (∑ u, ∑ v, B u v) = k)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v) :
    False := by
  have hkler : k ≤ r := by
    have h := total_le_of_colsum_le_one hAcol
    rw [hAtotal] at h
    exact_mod_cast h
  have hkp : k < p := by omega
  obtain ⟨hArow0, hAcol0⟩ :=
    row_col_zero_of_matching hp hr hA hArow hAcol
  obtain ⟨hBrow0, hBcol0⟩ :=
    row_col_zero_of_col_support hp hr hB hBcol hBtotal hkp
  have hAB : A = B :=
    SquareBatch78A2.eq_of_additive_diff_of_row_col_zero
      hp hr hpr hA hB hArow0 hAcol0 hBrow0 hBcol0
      (by rw [hBtotal, hAtotal]) hadd
  have hBcol_sum : (∑ u, B u v₁) = k := by
    have h : (∑ u, ∑ v, B u v) = ∑ u, B u v₁ := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_eq_single v₁
        (fun v _ hv => hBcol u v hv)
        (fun h => absurd (Finset.mem_univ v₁) h)
    rw [hBtotal] at h
    exact h.symm
  have h1 := hAcol v₁
  rw [hAB, hBcol_sum] at h1
  omega

/-- **行 vs 列排除**（mixed orientation，单比较器版）：
行支撑 vs 列支撑、总量同 `k ≥ 2`、差 additive
⇒ `False`（`k ≤ r` 由行总量，78A2 两排除真消费）。 -/
theorem not_additive_row_col (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hrp : r < p) {A B : Fin p → Fin r → ℤ}
    {k : ℕ}
    (hk2 : 2 ≤ k)
    (hA : ∀ u v, A u v = 0 ∨ A u v = 1)
    (hB : ∀ u v, B u v = 0 ∨ B u v = 1)
    {u₀ : Fin p} (hArow : ∀ u, u ≠ u₀ → ∀ v, A u v = 0)
    {v₁ : Fin r} (hBcol : ∀ u, ∀ v, v ≠ v₁ → B u v = 0)
    (hAtotal : (∑ u, ∑ v, A u v) = k)
    (hBtotal : (∑ u, ∑ v, B u v) = k)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ,
      ∀ u v, B u v - A u v = α u + β v) :
    False := by
  have hkler : k ≤ r := by
    have h := total_le_of_row_support hA hArow
    rw [hAtotal] at h
    exact_mod_cast h
  rcases lt_or_eq_of_le hkler with hklt | hkeq
  · exact SquareBatch78A2.not_additive_diff_row_col_support_of_lt
      hp hr hpr hA hB hArow hBcol hAtotal hBtotal hk2
      (by omega) hklt hadd
  · exact SquareBatch78A2.not_additive_diff_row_col_support_of_eq
      hrp hr.two_le hA hB hArow hBcol
      (by rw [hAtotal, hkeq]) (by rw [hBtotal, hkeq]) hadd

/-- **comparer 支 common alignment**（item 2/4）：
归一化残余 + table 常值 + 一比较器 + 无 triple 对
⇒ 全切片同型：全 inactive / 全行支撑 / 全列支撑；
行型 `k < r`、列型 `k < p` 时 upper table 跨切片
恒定。异型混排由单比较器 additive + 三排除
（matching-row / matching-col / row-col）真排除；
非见证切片逐切片分类（`slice_active_or_inactive`）
+ active 取向（78A2）供给。 -/
theorem comparer_alignment
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x ≠ topR x'))
    (hcomp : ∃ yP ∈ Y, ∃ yR ∈ Y,
      lowP yP ≠ 0 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR ≠ 0 ∧
      topQ yP ≠ topQ yR) :
    (∀ b' < q, ∃ j < q, ∀ a < p, ∀ c < r,
      ∀ x ∈ cube X a b' c, topQ x = j) ∨
    ((∀ b' < q, ∀ a < p, ∀ c < r, ∃ u₀ : Fin p,
        ∀ u, u ≠ u₀ → ∀ v,
          SquareBatch78A2.upperTable X a b' c u v = 0) ∧
      (k < r → ∀ a < p, ∀ c < r, ∀ b < q, ∀ b' < q,
        SquareBatch78A2.upperTable X a b c =
          SquareBatch78A2.upperTable X a b' c)) ∨
    ((∀ b' < q, ∀ a < p, ∀ c < r, ∃ v₁ : Fin r,
        ∀ u, ∀ v, v ≠ v₁ →
          SquareBatch78A2.upperTable X a b' c u v = 0) ∧
      (k < p → ∀ a < p, ∀ c < r, ∀ b < q, ∀ b' < q,
        SquareBatch78A2.upperTable X a b c =
          SquareBatch78A2.upperTable X a b' c)) := by
  classical
  obtain ⟨yP, hyP, yR, hyR, hP0, hPQ, hPR, hRP, hRQ, hR0,
    htopQ⟩ := hcomp
  have hadd : ∀ a < p, ∀ c < r, ∀ b < q, ∀ b' < q,
      ∃ α : Fin p → ℤ, ∃ β : Fin r → ℤ, ∀ u v,
        SquareBatch78A2.upperTable X a b' c u v -
          SquareBatch78A2.upperTable X a b c u v =
          α u + β v :=
    fun a ha c hc b hb b' hb' =>
      additive_diff_of_one_comparer hp hq hr hpq hpr hqr hs
        hyP hyR hP0 (lowP_lt hp.pos yP) hR0 (lowR_lt hr.pos yR)
        rfl hPQ hPR hRP hRQ rfl htopQ ha hc hb hb'
  have h01 : ∀ a b c, ∀ u v,
      SquareBatch78A2.upperTable X a b c u v = 0 ∨
        SquareBatch78A2.upperTable X a b c u v = 1 :=
    fun a b c u v =>
      SquareBatch78A2.upperTableNat_zero_or_one hnoQ a b c
        u.val v.val
  have htotal : ∀ a < p, ∀ b < q, ∀ c < r,
      (∑ u, ∑ v, SquareBatch78A2.upperTable X a b c u v) =
        k := by
    intro a ha b hb c hc
    rw [SquareBatch78A2.upperTable_sum hp.pos hr.pos,
      hgrid a ha b hb c hc]
  -- 逐切片三型
  have htype : ∀ b' < q,
      (∃ j < q, ∀ a < p, ∀ c < r,
        ∀ x ∈ cube X a b' c, topQ x = j) ∨
      (∀ a < p, ∀ c < r, ∃ u₀ : Fin p, ∀ u, u ≠ u₀ → ∀ v,
        SquareBatch78A2.upperTable X a b' c u v = 0) ∨
      (∀ a < p, ∀ c < r, ∃ v₁ : Fin r, ∀ u, ∀ v, v ≠ v₁ →
        SquareBatch78A2.upperTable X a b' c u v = 0) := by
    intro b' hb'
    rcases slice_active_or_inactive hp hq hr hpq hpr hqr hrp
        hpq' hp3 hs hX hY hnoP hnoQ hnoR hres hk2 hgrid hN
        hconst hb' with ⟨hactive, hused⟩ | hinactive
    · have hsum : (∑ j ∈ range q,
          SquareBatch5C.tableW X b' j 0 0) = k := by
        have h := SquareBatch5C.cube_card_eq_sum_tableW
          hq.pos X 0 b' 0
        rw [hgrid 0 hp.pos b' hb' 0 hr.pos] at h
        exact h.symm
      have hconst' : ∀ j < q, ∀ a < p, ∀ c < r,
          SquareBatch5C.tableW X b' j a c =
            SquareBatch5C.tableW X b' j 0 0 :=
        fun j hj a ha c hc =>
          hconst b' hb' j hj a ha c hc 0 hp.pos 0 hr.pos
      rcases SquareBatch78A2.active_slice_triple_or_orientation
          hp hq hr hpq hpr hqr hs hY hnoQ hk2 hkq hb' hconst'
          hactive hsum hused with htri | horient | horient
      · obtain ⟨a, ha, c, hc, x, hx, x', hx', hQ, hP, hR⟩ :=
          htri
        obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
        obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
        exact absurd ⟨hP, hQ, hR⟩
          (hnotriple x hxX x' hx'X
            (fun h => hQ (by rw [h])) (by rw [hx1, hx'1])
            (by rw [hx2, hx'2]) (by rw [hx3, hx'3]))
      · right; left
        intro a ha c hc
        have hne : (cube X a b' c).Nonempty := by
          rw [← Finset.card_pos, hgrid a ha b' hb' c hc]
          omega
        exact SquareBatch78A2.upperTable_row_support_of_orientationP
          hconst' hactive
          (fun j hj hjW j' hj' hj'W hjj' =>
            (horient j hj hjW j' hj' hj'W hjj').1)
          ha hc hne
      · right; right
        intro a ha c hc
        have hne : (cube X a b' c).Nonempty := by
          rw [← Finset.card_pos, hgrid a ha b' hb' c hc]
          omega
        exact SquareBatch78A2.upperTable_col_support_of_orientationR
          hconst' hactive
          (fun j hj hjW j' hj' hj'W hjj' =>
            (horient j hj hjW j' hj' hj'W hjj').1)
          ha hc hne
    · exact Or.inl hinactive
  -- 异型排除（在 a=0,c=0 表上）
  have hnot_inactive_row : ∀ b₁ < q, ∀ b₂ < q,
      (∃ j < q, ∀ a < p, ∀ c < r,
        ∀ x ∈ cube X a b₁ c, topQ x = j) →
      (∀ a < p, ∀ c < r, ∃ u₀ : Fin p, ∀ u, u ≠ u₀ → ∀ v,
        SquareBatch78A2.upperTable X a b₂ c u v = 0) →
      False := by
    intro b₁ hb₁ b₂ hb₂ ⟨j, _hjq, hj⟩ hrow
    obtain ⟨hinjP, hinjR⟩ := inactive_cube_inj_of_pair_only
      hp hq hr hpq hpr hqr hs hY hnoP hnoQ hnoR hnotriple hj
      hp.pos hr.pos
    obtain ⟨u₀, hu₀⟩ := hrow 0 hp.pos 0 hr.pos
    have hkler : k ≤ r := by
      have h := total_le_of_row_support (h01 0 b₂ 0) hu₀
      rw [htotal 0 hp.pos b₂ hb₂ 0 hr.pos] at h
      exact_mod_cast h
    exact not_additive_matching_row hp hr hpr hrp hk2 hkler
      (h01 0 b₁ 0) (h01 0 b₂ 0)
      (fun u => SquareBatch78A2.upperTable_rowsum_le_one_of_injP
        hr.pos hinjP u)
      (fun v => SquareBatch78A2.upperTable_colsum_le_one_of_injR
        hp.pos hinjR v)
      hu₀ (htotal 0 hp.pos b₁ hb₁ 0 hr.pos)
      (htotal 0 hp.pos b₂ hb₂ 0 hr.pos)
      (hadd 0 hp.pos 0 hr.pos b₁ hb₁ b₂ hb₂)
  have hnot_inactive_col : ∀ b₁ < q, ∀ b₂ < q,
      (∃ j < q, ∀ a < p, ∀ c < r,
        ∀ x ∈ cube X a b₁ c, topQ x = j) →
      (∀ a < p, ∀ c < r, ∃ v₁ : Fin r, ∀ u, ∀ v, v ≠ v₁ →
        SquareBatch78A2.upperTable X a b₂ c u v = 0) →
      False := by
    intro b₁ hb₁ b₂ hb₂ ⟨j, _hjq, hj⟩ hcol
    obtain ⟨hinjP, hinjR⟩ := inactive_cube_inj_of_pair_only
      hp hq hr hpq hpr hqr hs hY hnoP hnoQ hnoR hnotriple hj
      hp.pos hr.pos
    obtain ⟨v₁, hv₁⟩ := hcol 0 hp.pos 0 hr.pos
    exact not_additive_matching_col hp hr hpr hrp hk2
      (h01 0 b₁ 0) (h01 0 b₂ 0)
      (fun u => SquareBatch78A2.upperTable_rowsum_le_one_of_injP
        hr.pos hinjP u)
      (fun v => SquareBatch78A2.upperTable_colsum_le_one_of_injR
        hp.pos hinjR v)
      hv₁ (htotal 0 hp.pos b₁ hb₁ 0 hr.pos)
      (htotal 0 hp.pos b₂ hb₂ 0 hr.pos)
      (hadd 0 hp.pos 0 hr.pos b₁ hb₁ b₂ hb₂)
  have hnot_row_col : ∀ b₁ < q, ∀ b₂ < q,
      (∀ a < p, ∀ c < r, ∃ u₀ : Fin p, ∀ u, u ≠ u₀ → ∀ v,
        SquareBatch78A2.upperTable X a b₁ c u v = 0) →
      (∀ a < p, ∀ c < r, ∃ v₁ : Fin r, ∀ u, ∀ v, v ≠ v₁ →
        SquareBatch78A2.upperTable X a b₂ c u v = 0) →
      False := by
    intro b₁ hb₁ b₂ hb₂ hrow hcol
    obtain ⟨u₀, hu₀⟩ := hrow 0 hp.pos 0 hr.pos
    obtain ⟨v₁, hv₁⟩ := hcol 0 hp.pos 0 hr.pos
    exact not_additive_row_col hp hr hpr hrp hk2
      (h01 0 b₁ 0) (h01 0 b₂ 0) hu₀ hv₁
      (htotal 0 hp.pos b₁ hb₁ 0 hr.pos)
      (htotal 0 hp.pos b₂ hb₂ 0 hr.pos)
      (hadd 0 hp.pos 0 hr.pos b₁ hb₁ b₂ hb₂)
  -- 全同型
  by_cases hall_inactive : ∀ b' < q,
      ∃ j < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b' c,
        topQ x = j
  · exact Or.inl hall_inactive
  · push Not at hall_inactive
    obtain ⟨b₀, hb₀, hb₀not⟩ := hall_inactive
    rcases htype b₀ hb₀ with hin | hrow₀ | hcol₀
    · obtain ⟨j, hj, hjall⟩ := hin
      obtain ⟨a, ha, c, hc, x, hx, hxne⟩ := hb₀not j hj
      exact absurd (hjall a ha c hc x hx) hxne
    · right; left
      have hrow_all : ∀ b' < q, ∀ a < p, ∀ c < r,
          ∃ u₀ : Fin p, ∀ u, u ≠ u₀ → ∀ v,
            SquareBatch78A2.upperTable X a b' c u v = 0 := by
        intro b' hb'
        rcases htype b' hb' with hin | hrow | hcol
        · exact absurd (hnot_inactive_row b' hb' b₀ hb₀ hin
            hrow₀) (by simp)
        · exact hrow
        · exact absurd (hnot_row_col b₀ hb₀ b' hb' hrow₀ hcol)
            (by simp)
      refine ⟨hrow_all, ?_⟩
      intro hkr a ha c hc b hb b' hb'
      obtain ⟨u₀, hu₀⟩ := hrow_all b hb a ha c hc
      obtain ⟨u₁, hu₁⟩ := hrow_all b' hb' a ha c hc
      exact eq_of_additive_row_row hp hr hpr (h01 a b c)
        (h01 a b' c) hu₀ hu₁ (htotal a ha b hb c hc)
        (htotal a ha b' hb' c hc) hkr
        (hadd a ha c hc b hb b' hb')
    · right; right
      have hcol_all : ∀ b' < q, ∀ a < p, ∀ c < r,
          ∃ v₁ : Fin r, ∀ u, ∀ v, v ≠ v₁ →
            SquareBatch78A2.upperTable X a b' c u v = 0 := by
        intro b' hb'
        rcases htype b' hb' with hin | hrow | hcol
        · exact absurd (hnot_inactive_col b' hb' b₀ hb₀ hin
            hcol₀) (by simp)
        · exact absurd (hnot_row_col b' hb' b₀ hb₀ hrow
            hcol₀) (by simp)
        · exact hcol
      refine ⟨hcol_all, ?_⟩
      intro hkp a ha c hc b hb b' hb'
      obtain ⟨v₀, hv₀⟩ := hcol_all b hb a ha c hc
      obtain ⟨v₁, hv₁⟩ := hcol_all b' hb' a ha c hc
      exact eq_of_additive_col_col hp hr hpr (h01 a b c)
        (h01 a b' c) hv₀ hv₁ (htotal a ha b hb c hc)
        (htotal a ha b' hb' c hc) hkp
        (hadd a ha c hc b hb b' hb')

/-- **triple 支对齐**（item 3 前半）：triple 对存在 +
一比较器 ⇒ 全立方 `topP/topR` 单射（triple matching，
2B `triple_only` 真消费）、`k ≤ r`、upper table
跨切片恒定（78A2 `eq_upperTable_of_triple_additive`
真消费）。剩余 `k = r` 补集 / `1 < k < r` 打包矛盾
见文末残余登记。 -/
theorem triple_alignment
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y) (hnoQ : ¬ PureTopQ X)
    {k : ℕ} (hk2 : 2 ≤ k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (htriple : ∃ x ∈ X, ∃ x' ∈ X,
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topP x ≠ topP x' ∧
      topQ x ≠ topQ x' ∧ topR x ≠ topR x')
    (hcomp : ∃ yP ∈ Y, ∃ yR ∈ Y,
      lowP yP ≠ 0 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR ≠ 0 ∧
      topQ yP ≠ topQ yR) :
    k ≤ r ∧
    (∀ a < p, ∀ b < q, ∀ c < r,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x')) ∧
    (∀ a < p, ∀ c < r, ∀ b < q, ∀ b' < q,
      SquareBatch78A2.upperTable X a b c =
        SquareBatch78A2.upperTable X a b' c) := by
  classical
  obtain ⟨yP, hyP, yR, hyR, hP0, hPQ, hPR, hRP, hRQ, hR0,
    htopQ⟩ := hcomp
  have hinj : ∀ a < p, ∀ b < q, ∀ c < r,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') := by
    intro a _ b _ c _
    constructor <;> intro x hx x' hx' hne
    · obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      exact (SquareBatch2B.triple_only hp hq hr hpq hpr hqr
        hs hY htriple hxX hx'X hne (by rw [hx1, hx'1])
        (by rw [hx2, hx'2]) (by rw [hx3, hx'3])).1
    · obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      exact (SquareBatch2B.triple_only hp hq hr hpq hpr hqr
        hs hY htriple hxX hx'X hne (by rw [hx1, hx'1])
        (by rw [hx2, hx'2]) (by rw [hx3, hx'3])).2.2
  refine ⟨?_, hinj, ?_⟩
  · have h := SquareBatch2B.card_cube_le_of_topR_inj hr
      (fun x hx x' hx' h1 h2 h3 hne =>
        (SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
          htriple hx hx' hne h1 h2 h3).2.2) 0 0 0
    rwa [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h
  · intro a ha c hc b hb b' hb'
    exact SquareBatch78A2.eq_upperTable_of_triple_additive
      hp hr hpr hnoQ (hinj a ha b hb c hc).1
      (hinj a ha b hb c hc).2 (hinj a ha b' hb' c hc).1
      (hinj a ha b' hb' c hc).2
      (additive_diff_of_one_comparer hp hq hr hpq hpr hqr hs
        hyP hyR hP0 (lowP_lt hp.pos yP) hR0 (lowR_lt hr.pos yR)
        rfl hPQ hPR hRP hRQ rfl htopQ ha hc hb hb')

/-! ## 回归真调用（具体素数 `(p,q,r) = (3,5,2)`） -/

example : (3 : ℕ).Prime ∧ (5 : ℕ).Prime ∧ (2 : ℕ).Prime :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- 回归：`no_comparer_false` 真调用（归一化序
`r=2 < p=3 < q=5`，`k=2`）。 -/
example {X Y : Finset (Sq 3 5 2)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 3 5 2), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 3 5 2), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hgrid : ∀ a < 3, ∀ b < 5, ∀ c < 2,
      (cube X a b c).card = 2)
    (hN : X.card = 2 * (3 * 5 * 2))
    (hnocomp : ¬ ∃ yP ∈ Y, ∃ yR ∈ Y,
      lowP yP ≠ 0 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR ≠ 0 ∧
      topQ yP ≠ topQ yR) :
    False :=
  no_comparer_false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hY hnoP hnoQ hnoR hres
    (by norm_num) (by norm_num) hgrid hN hnocomp

/-- 回归：算术引理真调用。 -/
example : ¬ (2 * (3 * 5 * 2) = 5 * 7 + 2 * 3 ∧
    (5 - 1) * 7 ≤ 3 * 5 * 2 ∧ (7 : ℕ) ≤ 3 * 2) := by
  rintro ⟨h1, h2, h3⟩
  exact arith_mask_QR (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h1 h2
    (by omega)

#check @no_comparer_false
#check @comparer_alignment
#check @triple_alignment
#check @slice_active_or_inactive
#check @additive_diff_of_one_comparer
#print axioms no_comparer_false
#print axioms comparer_alignment
#print axioms triple_alignment
#print axioms slice_active_or_inactive
#print axioms additive_diff_of_one_comparer

/-! ## 残余登记（batch78 A4，2026-12-26）

已真证（本文件，sorryAx 0、无新 supply Prop）：
1. **same-topQ 支闭合** `no_comparer_false`：单比较器
   二分锐化（78A2 additive 只消费一个频率 `(1,1)`，
   `additive_diff_of_one_comparer`）；无比较器 ⇒ 两臂
   `topQ = δ`，mask 四型（triple/QR/PR/PQ）+ palette
   不交界 + 算术引理矛盾。active 形真导。
2. **common alignment** `comparer_alignment`：无 triple
   对 + 一比较器 ⇒ 全切片同型（全 inactive / 全行 /
   全列），行型 `k<r`、列型 `k<p` 表跨切片恒定；
   异型混排三排除真证（matching-row 含 `k=r` 满行
   行和论证、matching-col、row-col）。
3. **triple 支前半** `triple_alignment`：triple 对 +
   比较器 ⇒ 全立方 matching、`k ≤ r`、表跨切片恒定。
4. **非见证切片分类** `slice_active_or_inactive` +
   `inactive_cube_inj_of_pair_only`（A3 组装供给）。

未闭（hnoninj 本体未真闭，exact 卡点）：
- (R1) 打包矛盾：表跨切片恒定（行 `k<r` / 列 `k<p` /
  triple `k<r`）时证自由低位补集 moment 全非零
  `∀ d ≠ 0, gram X 0 d ≠ 0`（`d` 低位差），与
  `k ≥ 2` 注入打包矛盾。76A2
  `false_of_table_const_intermediate` 仅 inactive
  matching 镜像；active 形 `Δb ≠ 0` 相位含层
  `topQ = j`，需 `q` 系数与 `p/r` 根分离 + 切片
  `b=0` 乘积图，估 400–700 行，未做。
- (R2) 极大补集：行/triple `k=r`、列 `k=p` 时显式
  补集（自由 `lowP,lowQ` / `lowQ,lowR` 平移）moment
  非零，同样 Fourier 分情形，未做。X 侧 `k=r`
  topR 单射铺砌已有 75B4 引理可接。
- (R3) 全 inactive 支归约：`comparer_alignment` 第一
  支与 76A2 inactive 结论的组装（A3 侧）。
- 原核心 `GridTiles220NonInjectiveSmallCore11`
  （SquareBatch11C）签名未在本文件复述/闭合；
  合成需 R1–R3 + 78A1 repeated + 77A2 k=1。
- 根 `PaqBRC.lean` 未改；仓库未改。 -/

end PaqBRC.SquareBatch78A4
