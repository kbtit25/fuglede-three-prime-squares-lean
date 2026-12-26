module

public import PaqBRC.SquareBatch77A2

@[expose] public section

/-!
# 三平方 batch78 线 A1：note-220 repeated 支闭合

目标：77A2 归一化残余（`r < p < q`、`3 ≤ p`，最大轴
居 `q` 位、中间轴居 `p` 位、最小轴居 `r` 位）的
repeated profile 支（`∃ j < q, 2 ≤ tableW X b j 0 0`）
无条件排除，供 A3 消费 `hnoninj`。纸稿依据
`coordination/papers/batch78-root-local-projection-residual.md`
§A（root clarification）+ note-220 §4。

路线（root A，不做六点/tetra 枚举）：
1. repeated + 77A2 `repeated_false_of_planar` ⇒ 见证
   切片 `b` 有非平面立方；repeated overlap 对
   （76A3 `exists_pair_of_tableW_ge_two`）顶位恰差
   `P,R`，经 2B `triple_only` 排除三重型，故每同低位
   对型恰二元（2B `pureFree_card_two_or_triple`）。
2. 非平面立方 + 4C `planarCube_cube_of_pair_types`
   逆否 ⇒ 三对型 `{0,1},{0,2},{1,2}` 全出现（真导出，
   不假设）。2B `all_pair_types_center_pos_lt`（中心
   正：残余 `R` 非空且 `R ⊆ centerCube Y`）给
   `pqr < qr + pr + pq`，轴序 `r < p < q`、`3 ≤ p`
   迫 `(p,q,r) = (3,5,2)`（精确素数序算术）。
3. 2B `all_pair_types_data` 三 mask 方程 +
   `mask_sq` 对型 `{0,1}` 的 `Y.card = p·a_P + q·a_Q`
   ⇒ `N = 60·(centerCube Y).card`；7C
   `card_le_cubeBound_mul`（`cubeBound 3 5 2 = 4`）
   给 `N ≤ 120`，故中心基数 `≤ 2`。
4. 残余 `R` 缩放顶矩全零（同 7C
   `pureTop_odd_of_residual` 的来源：满阶差中心矩零
   减顶线并矩零），3A `cyclicClassification214_proved`
   给循环模型，组数 `2 ≤ k ≤ r = 2` 故 `k = 2`，
   三标签映射满射。最大轴 `q = 5` 每顶位 `j` 取
   `α i ≠ β j`、`γ t = α i`，则
   `InCyclicInterval (α i) (β j) (γ t)`，故 `R` 在
   `topQ` 上满射、`|R| ≥ 5`，与 `|R| ≤` 中心 `≤ 2`
   矛盾。

新定义：无。全部消费原定义（`PlanarCube`、
`PairType01/02/12`、`TripleType`、`tableW`、
`centerCube`、`InCyclicInterval`、`mkTop` 均为既有
定义，未改、未替换）；无新 supply Prop、无
sorry/新公理。主定理假设逐字取自 77A2
`core_reduction` 归一化残余包分量（素数/轴序/谱对/
满阶差/低位星形/纯顶-free/残余分解/网格/`X.card`
式）+ 见证切片 profile 数据（表恒定/`k ≠ 1`/profile
`< k`/层和）+ repeated 析取支，不加任何假设
（`TilesG` 搬回蕴含与结论无关，未取）。
边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78A1

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch2A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 精确素数序算术：`pqr < qr+pr+pq` ⇒ `(3,5,2)` -/

/-- **三对型中心算术的素数迫定**：`r < p < q`、`3 ≤ p`、
三素数且 `p*q*r < q*r + p*r + p*q`（即
`1/p + 1/q + 1/r > 1`）⇒ `(p,q,r) = (3,5,2)`。
`r ≥ 3` 时右端 `< 3pq ≤ pqr`；`r = 2, p ≥ 5` 时
`pq < 2q + 2p` 与 `q > p ≥ 5` 矛盾；`r = 2, p = 3`
时不等式给 `q < 6`，`q` 素数且 `> 3` 故 `q = 5`。 -/
theorem prime_eq_352_of_all_pair_lt (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    (hlt : p * q * r < q * r + p * r + p * q) :
    p = 3 ∧ q = 5 ∧ r = 2 := by
  have hp4 : p ≠ 4 := by
    intro h
    rw [h] at hp
    norm_num at hp
  have hq4 : q ≠ 4 := by
    intro h
    rw [h] at hq
    norm_num at hq
  have hr2 : r = 2 := by
    by_contra hne
    have hr3 : 3 ≤ r := by
      have := hr.two_le
      omega
    have h1 : q * r < q * p := (Nat.mul_lt_mul_left hq.pos).mpr hrp
    have h2 : p * r < p * q :=
      (Nat.mul_lt_mul_left hp.pos).mpr (lt_trans hrp hpq')
    have h3 : p * q * 3 ≤ p * q * r :=
      Nat.mul_le_mul_left (p * q) hr3
    nlinarith [hlt, h1, h2, h3]
  have hp3eq : p = 3 := by
    by_contra hne
    have hp5 : 5 ≤ p := by omega
    rw [hr2] at hlt
    have h1 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
    nlinarith [hlt, h1, hpq']
  have hq5 : q = 5 := by
    rw [hr2, hp3eq] at hlt
    omega
  exact ⟨hp3eq, hq5, hr2⟩

/-! ## 2. 残余最大轴投影满射：`r = 2` ⇒ `q ≤ |R|` -/

/-- **残余投影下界**（root A 末步）：满阶差谱对的中心
残余分解 `L ∪ R = centerCube Y`（`L` 顶线并、`R`
无线非空）且最小轴 `r = 2` ⇒ `q ≤ R.card`。
`R` 缩放顶矩全零（中心矩零减线并矩零，同 7C
`pureTop_odd_of_residual` 来源），214 分类给组数
`k = 2` 循环模型；每 `j : Fin q` 取 `α i ≠ β j`
（`α` 满射到 `Fin 2`）、`γ t = α i`（`γ` 满射），
则 `mkTop 0 0 0 i j t ∈ R` 且 `topQ` 恰为 `j`，
故 `j ↦` 该点单射入 `R`。 -/
theorem residual_card_ge_q_of_r_eq_two
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) (hr2 : r = 2) :
    q ≤ R.card := by
  classical
  have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
      scaledTopMoment R u v w = 0 := by
    intro u v w hu hv hw
    have hcenter : scaledTopMoment (cube Y 0 0 0) u v w = 0 :=
      scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr
        hs hX hp.pos hq.pos hr.pos hu hv hw
    have hL0 : scaledTopMoment L u v w = 0 :=
      scaledTopMoment_lineUnion hp hq hr hline hu hv hw
    have hunion' : scaledTopMoment (L ∪ R) u v w = 0 := by
      rw [hunion]
      exact hcenter
    rw [scaledTopMoment_union_disjoint hdisj, hL0, zero_add] at hunion'
    exact hunion'
  obtain ⟨kk, hkp, hkq, hkr, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
      hp.pos hq.pos hr.pos hR hRne hfree hscaled
  have hex : ∀ j : Fin q, ∃ i : Fin p, ∃ t : Fin r,
      mkTop (p := p) (q := q) (r := r) 0 0 0 i.val j.val t.val ∈ R := by
    intro j
    obtain ⟨i, hi⟩ : ∃ i : Fin p, α i ≠ β j := by
      obtain ⟨i, hi⟩ := hα ⟨1 - (β j).val, by
        have h1 := (β j).isLt
        omega⟩
      refine ⟨i, ?_⟩
      intro hcon
      have hval := congrArg Fin.val hi
      rw [hcon] at hval
      have h1 := (β j).isLt
      simp only at hval
      omega
    obtain ⟨t, ht⟩ := hγ (α i)
    refine ⟨i, t, ?_⟩
    rw [hmem i j t, ht]
    exact inCyclicInterval_self hi
  choose i t hit using hex
  have hcard := Finset.card_le_card_of_injOn
    (f := fun j : Fin q =>
      mkTop (p := p) (q := q) (r := r) 0 0 0 (i j).val j.val (t j).val)
    (s := (Finset.univ : Finset (Fin q))) (t := R)
    (fun j _ => hit j)
    (by
      intro j _ j' _ h
      have hQ := congrArg topQ h
      rw [topQ_mkTop hq.pos j.isLt, topQ_mkTop hq.pos j'.isLt] at hQ
      exact Fin.ext hQ)
  simpa using hcard

/-! ## 3. 主定理：repeated 支无条件排除 -/

/-- **Repeated 支闭合**（220 §4 非平面半边，root A）：
77A2 归一化残余包分量逐字（`r < p < q`、`3 ≤ p`、
谱对、满阶差、低位星形、纯顶-free、残余分解、网格
`k`、`X.card = k·pqr`）+ 见证切片 `b` 的 profile
数据（表全切片恒定、`k ≠ 1`、profile `< k`、层和
`= k`）+ repeated 析取支 `∃ j < q, 2 ≤ tableW X b j 0 0`
⇒ `False`。不加任何假设；A3 在 `core_reduction`
残余包上对 repeated 析取支直接消费本定理。 -/
theorem repeated_branch_false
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
    {k : ℕ} (hk0 : 0 < k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    {b : ℕ} (hb : b < q)
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (hkne1 : k ≠ 1)
    (hprof : ∀ j < q, SquareBatch5C.tableW X b j 0 0 < k)
    (hsum : (∑ j ∈ range q, SquareBatch5C.tableW X b j 0 0) = k)
    (hrep : ∃ j < q, 2 ≤ SquareBatch5C.tableW X b j 0 0) :
    False := by
  classical
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, -, hRne⟩ := hres
  -- 1. 非平面立方（repeated 平面排除逆否）
  obtain ⟨a, ha, c, hc, hC⟩ :
      ∃ a < p, ∃ c < r, ¬ SquareBatch4C.PlanarCube (cube X a b c) := by
    by_contra hcon
    push Not at hcon
    exact SquareBatch77A2.repeated_false_of_planar hq hk0 hb hgrid
      hnoP hnoR hprof hrep hcon
  -- 2. repeated overlap 对 ⇒ 无三重型 ⇒ 每同低位对型恰二元
  obtain ⟨j, -, hj2⟩ := hrep
  obtain ⟨x, hx, x', hx', hxx', hxQ, hx'Q, -, -⟩ :=
    SquareBatch76A3.exists_pair_of_tableW_ge_two hnoP hnoQ hnoR hj2
  obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
  have hnotriple : ¬ SquareBatch4C.TripleType X := by
    rintro ⟨u, hu, u', hu', hl1, hl2, hl3, ht1, ht2, ht3⟩
    have htri := SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
      ⟨u, hu, u', hu', hl1, hl2, hl3, ht1, ht2, ht3⟩
      hxX hx'X hxx' (by rw [hx1, hx'1]) (by rw [hx2, hx'2])
      (by rw [hx3, hx'3])
    exact htri.2.1 (by rw [hxQ, hx'Q])
  have htype : ∀ u ∈ X, ∀ u' ∈ X, u ≠ u' → lowP u = lowP u' →
      lowQ u = lowQ u' → lowR u = lowR u' →
      (SquareBatch2B.topDiffSet u u').card = 2 := by
    intro u hu u' hu' hne hl1 hl2 hl3
    rcases SquareBatch2B.pureFree_card_two_or_triple hp hq hr hpq hpr
        hqr hs hY hnoP hnoQ hnoR hu hu' hne hl1 hl2 hl3 with
      h | ⟨ht1, ht2, ht3⟩
    · exact h
    · exact absurd ⟨u, hu, u', hu', hl1, hl2, hl3, ht1, ht2, ht3⟩
        hnotriple
  -- 3. 非平面 ⇒ 三对型全出现（4C 平面导出逆否）
  have hall : SquareBatch4C.PairType01 X ∧
      SquareBatch4C.PairType02 X ∧ SquareBatch4C.PairType12 X := by
    by_contra hcon
    exact hC (SquareBatch4C.planarCube_cube_of_pair_types htype hcon
      a b c)
  obtain ⟨h01, h02, h12⟩ := hall
  -- 4. 中心正 ⇒ (p,q,r) = (3,5,2)
  have hcenter : 0 < (centerCube Y).card := by
    obtain ⟨z, hz⟩ := hRne
    exact card_pos.mpr ⟨z, hR hz⟩
  have hlt := SquareBatch2B.all_pair_types_center_pos_lt hp hq hr hpq
    hpr hqr hs hY hcenter h01 h02 h12
  obtain ⟨hp3eq, hq5, hr2⟩ :=
    prime_eq_352_of_all_pair_lt hp hq hr hrp hpq' hp3 hlt
  subst hp3eq
  subst hq5
  subst hr2
  -- 5. mask 方程 + cubeBound ⇒ 中心 ≤ 2
  obtain ⟨heq1, -, heq3⟩ := SquareBatch2B.all_pair_types_data hp hq hr
    hpq hpr hqr hs hY h01 h02 h12
  rw [SquareBatch2B.centerCount_image_ePt] at heq3
  obtain ⟨u, hu, u', hu', hl1, hl2, hl3, hS⟩ := h01
  have hune : u ≠ u' := by
    intro h
    rw [h] at hS
    have hempty : SquareBatch2B.topDiffSet u' u' = ∅ := by
      ext i
      simp [SquareBatch2B.mem_topDiffSet]
    rw [hempty] at hS
    have h0 : (0 : Fin 3) ∈ (∅ : Finset (Fin 3)) := by
      rw [hS]
      simp
    simp at h0
  obtain ⟨-, -, hYcard⟩ := SquareBatch2B.mask_sq hp hq hr hpq hpr hqr
    hs hY hu hu' hune hl1 hl2 hl3
  rw [hS, SquareBatch2B.mask_sum_eq] at hYcard
  simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_or,
    ↓reduceIte] at hYcard
  have hNle := SquareBatch7C.card_le_cubeBound_mul hp hq hr hpq hpr
    hqr hs hY hnoP hnoQ hnoR
  unfold SquareBatch7C.cubeBound at hNle
  norm_num at hNle
  have hcenter_le : (centerCube Y).card ≤ 2 := by
    have hcard_eq := hs.card_eq
    omega
  -- 6. 残余投影 |R| ≥ q = 5，与中心 ≤ 2 矛盾
  have hRge : 5 ≤ R.card :=
    residual_card_ge_q_of_r_eq_two hp hq hr hpq hpr hqr hs hX hL hR
      hdisj hunion hline hfree hRne rfl
  have hRle : R.card ≤ (centerCube Y).card := card_le_card hR
  omega

/-! ## 4. 回归例（真调用） -/

/-- 回归例：repeated 支排除在归一化 `(p,q,r) = (3,5,2)`
真调用主定理。 -/
theorem example78a1_repeated_352
    {X Y : Finset (Sq 3 5 2)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 3 5 2), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 3 5 2), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk0 : 0 < k)
    (hgrid : ∀ a < 3, ∀ b < 5, ∀ c < 2, (cube X a b c).card = k)
    (hN : X.card = k * (3 * 5 * 2))
    {b : ℕ} (hb : b < 5)
    (hconst : ∀ b' < 5, ∀ j < 5, ∀ a < 3, ∀ c < 2, ∀ a' < 3,
      ∀ c' < 2, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (hkne1 : k ≠ 1)
    (hprof : ∀ j < 5, SquareBatch5C.tableW X b j 0 0 < k)
    (hsum : (∑ j ∈ range 5, SquareBatch5C.tableW X b j 0 0) = k)
    (hrep : ∃ j < 5, 2 ≤ SquareBatch5C.tableW X b j 0 0) :
    False :=
  repeated_branch_false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hY hnoP hnoQ hnoR hres hk0
    hgrid hN hb hconst hkne1 hprof hsum hrep

/-! ## 残余登记（精确，不冒充闭合）

77A2 归一化残余的 **repeated 析取支已无条件闭合**
（`repeated_branch_false`：残余包分量 + repeated
⇒ `False`，无新假设）。`GridTiles220NonInjectiveSmallCore11`
整体仍未闭合：active 析取支（profile 全 `≤ 1`）的
bundle 对齐/取向统一属 A2 线，本文件未碰。A3 消费
方式：`core_reduction` 残余包析取支分案，repeated
支直接喂 `repeated_branch_false`（假设逐字对接，
仅未取与结论无关的 `TilesG` 搬回蕴含）。

无新定义、无新 supply Prop、无 sorry/新公理；
原核心签名未改，根 `PaqBRC.lean` 未改（协调集成
时加导入）。
-/

#check @prime_eq_352_of_all_pair_lt
#check @residual_card_ge_q_of_r_eq_two
#check @repeated_branch_false
#check @example78a1_repeated_352
#print axioms prime_eq_352_of_all_pair_lt
#print axioms residual_card_ge_q_of_r_eq_two
#print axioms repeated_branch_false
#print axioms example78a1_repeated_352

end PaqBRC.SquareBatch78A1
