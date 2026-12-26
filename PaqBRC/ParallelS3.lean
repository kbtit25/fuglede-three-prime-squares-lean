module

public import PaqBRC.SquareBatch12A

@[expose] public section

/-!
# 平行线 S3：`GraphAtlasRankOne11` 的 rank-one 全局化与缩减

纸稿：`note-215.md` §5「Both correct unary globally among
unit-bearing cores」（rank-one 子矩阵范数饱和）与 §6 unitless
片 `A` 顶行非空。工作目录为三平方工程独立副本；本模块不改
现有定义/顶层，不接根 import，主线合并时再接入。

## 本批结果

1. **rank-one 全局化本体真证**（`lowQ_eq_of_unitGraphs`，
   镜像 `lowR_eq_of_unitGraphs` 经 `swap23` 搬运）：`X` 片
   `u` 有单位图（每 `B` 顶一单位）、对岸 `Y` 片 `s` 有单位
   图（每 `C` 顶一单位）时，`X_u` 中 `lowR = c₀` 的点必有
   `lowQ = b₀`。证明即纸稿的范数饱和：两图单位行/列的
   `q×r`（含 `A` 线共 `pq×pr`）子矩阵 rank-one、全模长
   `1`，算子范数 `p√(qr)` 等于全行矩阵范数 `√(p²qr)`；
   Bessel 等号迫使图外行与右奇异向量正交。对
   `lowR = c₀, lowQ ≠ b₀` 的点，该正交化为 `r` 个 `q` 次
   单位根之和为零（`prime_dvd_of_sum_zeta_pow_eq_zero`：
   素数根计数均匀 ⇒ `q ∣ r`），与 `q ≠ r` 矛盾。
   结合十字支撑（11A 前已证 `graph_slice_crossX/Y`），
   图片片必正确一元（`sliceLowQUnary_of_graph` /
   `sliceLowRUnary_of_graph`），再经 6A 图册本体关闭。
2. **错误一元支关闭**：Graph11 的错误一元支由 batch12 S2
   已证 `wrongUnaryLambda215_proved` 与鸽巢对直接矛盾关闭
   （质量均匀输入由 9A `wrongUnaryX/Y_massLow*_uniform`
   供给）。
3. **剩余最小卡点**：只剩 unitless 片 `A` 顶行非空，
   登记为 `GraphAtlasUnitlessRow11`（与 `GraphAtlasRankOne11`
   同上下文，结论只剩两岸 unitless 行非空），并真证
   **等价** `graphAtlasRankOne11_iff_unitlessRow`：
   正向图册形给行非空；反向行非空 + 11A 行计数饱和图册
   关闭 unitless 支，graph/错误支由 (1)(2) 关闭。
   故缩减无损：S3 剩余恰为 unitless 行非空本体
   （note-215 §6 后半，未证，不硬上）。

不标顶层过 Lean：顶层正向仍吃 `GraphAtlasUnitlessRow11`
等供给。Terra 模块本批未消费（无直接 rank-one/正根和
模块，工程内 Bessel 基础设施已足够）。
-/

namespace PaqBRC.ParallelS3

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch6A PaqBRC.SquareBatch7A PaqBRC.SquareBatch8A
  PaqBRC.SquareBatch9A PaqBRC.SquareBatch10A PaqBRC.SquareBatch11A
  PaqBRC.SquareBatch12A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. Bessel 饱和与素数根和 -/

/-- **Bessel 等号饱和**：行族 Gram `= N·δ`，子族 `t ⊆ s`
已饱和 Bessel 界 ⇒ `s ∖ t` 中每行与 `w` 正交。
纸稿 §5「full contraction must send its normalized right
rank-one vector exactly into the left vector with zero
component on every outside row」的抽象形。 -/
theorem inner_eq_zero_of_bessel_saturated {ι κ : Type*}
    [DecidableEq ι] [Fintype κ] (s t : Finset ι) (hts : t ⊆ s)
    (v : ι → κ → ℂ) (w : κ → ℂ) {N : ℝ} (hN : 0 < N)
    (hgram : ∀ i ∈ s, ∀ j ∈ s,
      ∑ k : κ, (starRingEnd ℂ) (v i k) * v j k =
        if i = j then (N : ℂ) else 0)
    (hsat : ∑ i ∈ t, ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ ^ 2 =
      N * ∑ k : κ, ‖w k‖ ^ 2)
    {i : ι} (hi : i ∈ s) (hit : i ∉ t) :
    ∑ k : κ, (starRingEnd ℂ) (v i k) * w k = 0 := by
  classical
  have hb := bessel_gram_le s v w hN hgram
  have hsplit := Finset.sum_sdiff (f := fun j =>
    ‖∑ k : κ, (starRingEnd ℂ) (v j k) * w k‖ ^ 2) hts
  have hle : ∑ j ∈ s \ t,
      ‖∑ k : κ, (starRingEnd ℂ) (v j k) * w k‖ ^ 2 ≤ 0 := by
    linarith [hb, hsat, hsplit]
  have hterm : ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ ^ 2 ≤
      ∑ j ∈ s \ t,
        ‖∑ k : κ, (starRingEnd ℂ) (v j k) * w k‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun j => ‖∑ k : κ, (starRingEnd ℂ) (v j k) * w k‖ ^ 2)
      (fun j _ => sq_nonneg _)
      (Finset.mem_sdiff.mpr ⟨hi, hit⟩)
  have hnorm : ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ = 0 := by
    have h1 : ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ ^ 2 ≤ 0 :=
      le_trans hterm hle
    have h2 : ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ ^ 2 = 0 :=
      le_antisymm h1 (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  exact norm_eq_zero.mp hnorm

/-- **素数根正和整除**：`r` 个 `q` 次单位根（`q` 素数）
之和为零 ⇒ `q ∣ r`。计数按剩余类分组，9A 素数根均匀性
`eq_const_of_sum_zeta_eq_zero` 给每类计数相等。
纸稿 §5「positive sum of C B-th roots is zero … impossible
since B does not divide C」。 -/
theorem prime_dvd_of_sum_zeta_pow_eq_zero {q r : ℕ} [NeZero q]
    (hq : q.Prime) (f : ℕ → ℕ)
    (hz : ∑ t ∈ range r,
      (ZMod.stdAddChar (1 : ZMod q)) ^ (f t) = 0) :
    q ∣ r := by
  classical
  set m : ℕ → ℕ := fun c =>
    ((range r).filter fun t => f t % q = c).card with hmdef
  have hζq : (ZMod.stdAddChar (1 : ZMod q)) ^ q = 1 := (CoarseChar.prim q).pow_eq_one
  have hpow : ∀ t : ℕ, (ZMod.stdAddChar (1 : ZMod q)) ^ (f t) =
        (ZMod.stdAddChar (1 : ZMod q)) ^ (f t % q) := by
    intro t
    have hsplit : f t = q * (f t / q) + f t % q := by
      have h := Nat.div_add_mod (f t) q
      omega
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_mul, hζq, one_pow, one_mul]
  have hz' : ∑ c ∈ range q, ((m c : ℚ) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (1 * c) = 0 := by
    have h1 : (∑ c ∈ range q, (m c : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ c) =
        ∑ t ∈ range r, (ZMod.stdAddChar (1 : ZMod q)) ^ (f t) := by
      rw [← sum_fiberwise_of_maps_to
        (s := range r) (t := range q) (g := fun t => f t % q)
        (f := fun t => (ZMod.stdAddChar (1 : ZMod q)) ^ (f t))
        (fun t _ => mem_range.mpr (Nat.mod_lt _ hq.pos))]
      apply sum_congr rfl
      intro c _
      rw [Finset.sum_congr rfl
          (g := fun _ => (ZMod.stdAddChar (1 : ZMod q)) ^ c)
        (fun t ht => by
          rw [hpow t, (mem_filter.mp ht).2]), Finset.sum_const,
        nsmul_eq_mul]
    simp only [one_mul, Rat.cast_natCast]
    rw [h1, hz]
  have hmconst : ∀ c < q, m c = m 0 := by
    intro c hc
    have h := eq_const_of_sum_zeta_eq_zero hq
      (m := fun c => (m c : ℚ)) (w := 1)
      hq.not_dvd_one hz' hc
    exact_mod_cast h
  have hr_eq : r = ∑ c ∈ range q, m c := by
    rw [← card_range r,
      card_eq_sum_card_fiberwise (s := range r) (t := range q)
        (f := fun t => f t % q)
        (fun t _ => mem_range.mpr (Nat.mod_lt _ hq.pos))]
  refine ⟨m 0, ?_⟩
  rw [hr_eq, Finset.sum_congr rfl
    (fun c hc => hmconst c (mem_range.mp hc)), Finset.sum_const,
    card_range, smul_eq_mul]

/-! ## 1. 单位图点与 `swap23` 搬运 -/

/-- **单位权重 ⇒ 整条 `A` 线逐点在集内**：`foldWeight = 1`
的地址 `(b + qj, c + rt)` 上每个 `A` 顶 `i` 的 `mkTop`
点都在 `S` 中。 -/
theorem mkTop_mem_of_foldWeight_eq_one (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)} {u b c j t : ℕ}
    (hu : u < p) (hb : b < q) (hc : c < r) (hj : j < q)
    (ht : t < r)
    (hw : foldWeight S u (((b + q * j : ℕ) : ZMod (q ^ 2)),
      ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {i : ℕ} (hi : i < p) :
    mkTop (p := p) (q := q) (r := r) u b c i j t ∈ S := by
  obtain ⟨x₀, hx₀, hx₀low, hx₀addr, hx₀line⟩ :=
    exists_mem_of_foldWeight_eq_one hp hw
  have hlowQ : lowQ x₀ = b := by
    show x₀.2.1.val % q = b
    rw [congrArg Prod.fst hx₀addr, val_mkCoord hb hj,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have htopQ : topQ x₀ = j := by
    show x₀.2.1.val / q = j
    rw [congrArg Prod.fst hx₀addr, val_mkCoord hb hj,
      Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hb, zero_add]
  have hlowR : lowR x₀ = c := by
    show x₀.2.2.val % r = c
    rw [congrArg Prod.snd hx₀addr, val_mkCoord hc ht,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have htopR : topR x₀ = t := by
    show x₀.2.2.val / r = t
    rw [congrArg Prod.snd hx₀addr, val_mkCoord hc ht,
      Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hc, zero_add]
  have heq : shiftTopP x₀ i =
      mkTop (p := p) (q := q) (r := r) u b c i j t :=
    eq_mkTop_of_digits hu hb hc hi hj ht
      (by rw [lowP_shiftTopP hp x₀ hi, hx₀low])
      (topP_shiftTopP hp x₀ hi) hlowQ htopQ hlowR htopR
  rw [← heq]
  exact hx₀line i hi

/-- **`foldWeight` 经 `swap23` 交换两水平地址**。 -/
theorem foldWeight_image_swap23 (S : Finset (Sq p q r)) (u : ℕ)
    (β : ZMod (q ^ 2)) (γ : ZMod (r ^ 2)) :
    foldWeight (S.image swap23) u (γ, β) = foldWeight S u (β, γ) := by
  classical
  have hfilter : (S.image swap23).filter
        (fun y => lowP y = u ∧ y.2 = (γ, β)) =
      (S.filter fun x => lowP x = u ∧ x.2 = (β, γ)).image
        swap23 := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyS, hylow, hy2⟩ := mem_filter.mp hy
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp hyS
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hxS, ?_, ?_⟩, rfl⟩
      · exact hylow
      · apply Prod.ext
        · exact congrArg Prod.snd hy2
        · exact congrArg Prod.fst hy2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxS, hxlow, hx2⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS, rfl⟩, hxlow, ?_⟩
      apply Prod.ext
      · exact congrArg Prod.snd hx2
      · exact congrArg Prod.fst hx2
  unfold foldWeight foldCount
  rw [hfilter, card_image_of_injective _ swap23_injective]

/-! ## 2. rank-one 全局化：两岸单位图迫使图片正确一元 -/

/-- **rank-one 全局化（`X` 侧）**：`X_u` 有 `B` 单位图
（每 `B` 顶 `j` 一单位，低位 `(b₀, c₀)`）、对岸 `Y_s`
有 `C` 单位图（每 `C` 顶 `t` 一单位，低位 `(b₁, c₁)`）
⇒ `X_u` 中 `lowR = c₀` 的点必 `lowQ = b₀`。

纸稿 §5：两图互子矩阵 rank-one 且范数 `1`（归一化），
全收缩把右 rank-one 向量恰送入左单位向量、图外分量
为零；`lowR = c₀, lowQ ≠ b₀` 的支撑点给出 `r` 个
`q` 次根正和为零，不可能（`q ∤ r`）。 -/
theorem lowQ_eq_of_unitGraphs (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hcard : X.card = p ^ 2 * q * r)
    {u b₀ c₀ : ℕ} (hu : u < p) (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraphX : ∀ j < q, ∃ t < r,
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {s b₁ c₁ : ℕ} (hslt : s < p) (hb₁ : b₁ < q) (hc₁ : c₁ < r)
    (hgraphY : ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {x : Sq p q r} (hx : x ∈ X) (hxu : lowP x = u)
    (hxc : lowR x = c₀) : lowQ x = b₀ := by
  classical
  by_contra hne
  -- 两图单位放置函数
  have hexX : ∀ j, ∃ t, j < q → t < r ∧
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    intro j
    by_cases hj : j < q
    · obtain ⟨t, ht, hw⟩ := hgraphX j hj
      exact ⟨t, fun _ => ⟨ht, hw⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose! tOf htOf using hexX
  have hexY : ∀ t, ∃ j, t < r → j < q ∧
      foldWeight Y s (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
    intro t
    by_cases ht : t < r
    · obtain ⟨j, hj, hw⟩ := hgraphY t ht
      exact ⟨j, fun _ => ⟨hj, hw⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose! jOf hjOf using hexY
  -- 单位行集 `U ⊆ X`、单位列集 `T ⊆ Y`
  set U : Finset (Sq p q r) := (range q ×ˢ range p).image
    (fun ji => mkTop (p := p) (q := q) (r := r) u b₀ c₀ ji.2 ji.1
      (tOf ji.1)) with hUdef
  set T : Finset (Sq p q r) := (range r ×ˢ range p).image
    (fun ti => mkTop (p := p) (q := q) (r := r) s b₁ c₁ ti.2
      (jOf ti.1) ti.1) with hTdef
  have hUsub : U ⊆ X := by
    intro z hz
    obtain ⟨⟨j, i⟩, hji, rfl⟩ := mem_image.mp hz
    rw [mem_product, mem_range, mem_range] at hji
    exact mkTop_mem_of_foldWeight_eq_one hp.pos hq.pos hr.pos
      hu hb₀ hc₀ hji.1 (htOf j hji.1).1 (htOf j hji.1).2 hji.2
  have hTsub : T ⊆ Y := by
    intro z hz
    obtain ⟨⟨t, i⟩, hti, rfl⟩ := mem_image.mp hz
    rw [mem_product, mem_range, mem_range] at hti
    exact mkTop_mem_of_foldWeight_eq_one hp.pos hq.pos hr.pos
      hslt hb₁ hc₁ (hjOf t hti.1).1 hti.1 (hjOf t hti.1).2 hti.2
  have hUcard : U.card = q * p := by
    rw [hUdef, card_image_of_injOn, card_product, card_range,
      card_range]
    intro ⟨j, i⟩ hji ⟨j', i'⟩ hji' hEq
    rw [mem_coe, mem_product, mem_range, mem_range] at hji hji'
    have htopQ := congrArg topQ hEq
    rw [topQ_mkTop hb₀ hji.1, topQ_mkTop hb₀ hji'.1] at htopQ
    have htopP := congrArg topP hEq
    rw [topP_mkTop hu hji.2, topP_mkTop hu hji'.2] at htopP
    simp only [Prod.mk.injEq]
    exact ⟨htopQ, htopP⟩
  have hTcard : T.card = r * p := by
    rw [hTdef, card_image_of_injOn, card_product, card_range,
      card_range]
    intro ⟨t, i⟩ hti ⟨t', i'⟩ hti' hEq
    rw [mem_coe, mem_product, mem_range, mem_range] at hti hti'
    have htopR := congrArg topR hEq
    rw [topR_mkTop hc₁ hti.1, topR_mkTop hc₁ hti'.1] at htopR
    have htopP := congrArg topP hEq
    rw [topP_mkTop hslt hti.2, topP_mkTop hslt hti'.2] at htopP
    simp only [Prod.mk.injEq]
    exact ⟨htopR, htopP⟩
  -- 右 rank-one 向量 `w`：支撑在 `T` 上，值为锚相位
  set x₀ : Sq p q r :=
    mkTop (p := p) (q := q) (r := r) u b₀ c₀ 0 0 0 with hx₀def
  set w : Y → ℂ := fun y =>
    if y.1 ∈ T then productChar x₀ y.1 else 0 with hwdef
  -- 内积公式：`lowP a = u, lowR a = c₀` 的行内积
  -- `= p · C(a) · ∑_t ζ_q^{(b₀+q-lowQ a)·jOf t}`
  have hinner : ∀ a : Sq p q r, lowP a = u → lowR a = c₀ →
      (∑ y : Y, (starRingEnd ℂ) (productChar a y.1) * w y) =
        (p : ℂ) * productChar (x₀ - a)
            (mkTop (p := p) (q := q) (r := r) s b₁ c₁ 0 0 0) *
          ∑ t ∈ range r, (ZMod.stdAddChar (1 : ZMod q)) ^
            ((b₀ + q - lowQ a) * jOf t) := by
    intro a hau hac
    have hΔP : (x₀ - a).1 = -(((p * topP a : ℕ)) : ZMod (p ^ 2)) := by
      rw [hx₀def]
      show ((u + p * 0 : ℕ) : ZMod (p ^ 2)) - a.1 = _
      rw [coordP_eq_cast a, hau]
      push_cast
      ring
    have hΔR : (x₀ - a).2.2 =
        -(((r * topR a : ℕ)) : ZMod (r ^ 2)) := by
      rw [hx₀def]
      show ((c₀ + r * 0 : ℕ) : ZMod (r ^ 2)) - a.2.2 = _
      rw [coordR_eq_cast a, hac]
      push_cast
      ring
    have hΔQ : (x₀ - a).2.1 =
        ((b₀ : ℕ) : ZMod (q ^ 2)) - a.2.1 := by
      rw [hx₀def]
      show ((b₀ + q * 0 : ℕ) : ZMod (q ^ 2)) - a.2.1 = _
      simp
    -- 逐列项公式
    have hterm : ∀ t < r, ∀ i' < p,
        productChar (x₀ - a)
            (mkTop (p := p) (q := q) (r := r) s b₁ c₁ i'
              (jOf t) t) =
          productChar (x₀ - a)
              (mkTop (p := p) (q := q) (r := r) s b₁ c₁ 0 0 0) *
            (ZMod.stdAddChar (1 : ZMod q)) ^
              ((b₀ + q - lowQ a) * jOf t) := by
      intro t ht i' hi'
      have hj' : jOf t < q := (hjOf t ht).1
      have hP : ZMod.stdAddChar ((x₀ - a).1 *
            (((s + p * i' : ℕ)) : ZMod (p ^ 2))) =
          ZMod.stdAddChar ((x₀ - a).1 *
            (((s + p * 0 : ℕ)) : ZMod (p ^ 2))) := by
        have hsplit : ((s + p * i' : ℕ) : ZMod (p ^ 2)) =
            ((s + p * 0 : ℕ) : ZMod (p ^ 2)) +
              ((p * i' : ℕ) : ZMod (p ^ 2)) := by
          push_cast
          ring
        rw [hsplit, mul_add, AddChar.map_add_eq_mul]
        have hzero : (x₀ - a).1 * ((p * i' : ℕ) : ZMod (p ^ 2)) =
            0 := by
          rw [hΔP, neg_mul, ← Nat.cast_mul,
            show p * topP a * (p * i') = p ^ 2 * (topP a * i') by
              ring, Nat.cast_mul, ZMod.natCast_self, zero_mul,
            neg_zero]
        rw [hzero, AddChar.map_zero_eq_one, mul_one]
      have hR : ZMod.stdAddChar ((x₀ - a).2.2 *
            (((c₁ + r * t : ℕ)) : ZMod (r ^ 2))) =
          ZMod.stdAddChar ((x₀ - a).2.2 *
            (((c₁ + r * 0 : ℕ)) : ZMod (r ^ 2))) := by
        have hsplit : ((c₁ + r * t : ℕ) : ZMod (r ^ 2)) =
            ((c₁ + r * 0 : ℕ) : ZMod (r ^ 2)) +
              ((r * t : ℕ) : ZMod (r ^ 2)) := by
          push_cast
          ring
        rw [hsplit, mul_add, AddChar.map_add_eq_mul]
        have hzero : (x₀ - a).2.2 * ((r * t : ℕ) : ZMod (r ^ 2)) =
            0 := by
          rw [hΔR, neg_mul, ← Nat.cast_mul,
            show r * topR a * (r * t) = r ^ 2 * (topR a * t) by
              ring, Nat.cast_mul, ZMod.natCast_self, zero_mul,
            neg_zero]
        rw [hzero, AddChar.map_zero_eq_one, mul_one]
      have hQ : ZMod.stdAddChar ((x₀ - a).2.1 *
            (((b₁ + q * jOf t : ℕ)) : ZMod (q ^ 2))) =
          ZMod.stdAddChar ((x₀ - a).2.1 *
            (((b₁ + q * 0 : ℕ)) : ZMod (q ^ 2))) *
            (ZMod.stdAddChar (1 : ZMod q)) ^
              ((b₀ + q - lowQ a) * jOf t) := by
        have hsplit : ((b₁ + q * jOf t : ℕ) : ZMod (q ^ 2)) =
            ((b₁ + q * 0 : ℕ) : ZMod (q ^ 2)) +
              ((q * jOf t : ℕ) : ZMod (q ^ 2)) := by
          push_cast
          ring
        rw [hsplit, mul_add, AddChar.map_add_eq_mul]
        congr 1
        have hlowQa : lowQ a < q := lowQ_lt hq.pos a
        have hΔQmul : (x₀ - a).2.1 *
            ((q * jOf t : ℕ) : ZMod (q ^ 2)) =
            ((q * ((b₀ + q - lowQ a) * jOf t) : ℕ) :
              ZMod (q ^ 2)) := by
          have hΔQint : (x₀ - a).2.1 =
              (((b₀ : ℤ) - lowQ a - q * topQ a : ℤ) :
                ZMod (q ^ 2)) := by
            rw [hΔQ, coordQ_eq_cast a]
            push_cast
            ring
          rw [hΔQint, ← Int.cast_natCast (q * jOf t),
            ← Int.cast_mul, ← Int.cast_natCast
              (q * ((b₀ + q - lowQ a) * jOf t))]
          rw [ZMod.intCast_eq_intCast_iff]
          rw [Int.modEq_iff_dvd]
          refine ⟨(jOf t : ℤ) + topQ a * jOf t, ?_⟩
          have hd : ((b₀ + q - lowQ a : ℕ) : ℤ) =
              (b₀ : ℤ) + q - lowQ a := by
            rw [Nat.cast_sub (by omega : lowQ a ≤ b₀ + q)]
            push_cast
            ring
          push_cast [hd]
          ring
        rw [hΔQmul, stdAddChar_natCast_pow, pow_mul,
          zeta_sq_pow]
      unfold productChar mkTop
      simp only []
      rw [hP, hQ, hR]
      ring
    -- 求和化简
    have hsumT : (∑ y : Y, (starRingEnd ℂ) (productChar a y.1) *
          w y) =
        ∑ y ∈ T, productChar (x₀ - a) y := by
      rw [Finset.sum_coe_sort Y
        (fun y => (starRingEnd ℂ) (productChar a y) *
          (if y ∈ T then productChar x₀ y else 0))]
      have hite : (∑ y ∈ Y, (starRingEnd ℂ) (productChar a y) *
            (if y ∈ T then productChar x₀ y else 0)) =
          ∑ y ∈ Y, if y ∈ T then
            (starRingEnd ℂ) (productChar a y) *
              productChar x₀ y else 0 :=
        Finset.sum_congr rfl (fun y _ => by
          by_cases hy : y ∈ T <;> simp [hy])
      rw [hite, ← Finset.sum_filter]
      have hfilter : Y.filter (fun y => y ∈ T) = T := by
        ext y
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hTsub h, h⟩⟩
      rw [hfilter]
      apply sum_congr rfl
      intro y hy
      have hstar : (starRingEnd ℂ) (productChar a y) =
          star (productChar a y) := rfl
      rw [hstar, star_productChar_mul]
    rw [hsumT, hTdef, Finset.sum_image]
    · rw [Finset.sum_product]
      have hsumi : ∀ t ∈ range r,
          (∑ i' ∈ range p, productChar (x₀ - a)
              (mkTop (p := p) (q := q) (r := r) s b₁ c₁ i'
                (jOf t) t)) =
            (p : ℂ) * (productChar (x₀ - a)
                (mkTop (p := p) (q := q) (r := r) s b₁ c₁ 0 0 0) *
              (ZMod.stdAddChar (1 : ZMod q)) ^
                ((b₀ + q - lowQ a) * jOf t)) := by
        intro t ht
        rw [mem_range] at ht
        rw [Finset.sum_congr rfl (fun i' hi' =>
          hterm t ht i' (mem_range.mp hi')), Finset.sum_const,
          card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hsumi, Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    · intro ⟨t, i⟩ hti ⟨t', i'⟩ hti' hEq
      rw [mem_coe, mem_product, mem_range, mem_range] at hti hti'
      have htopR := congrArg topR hEq
      rw [topR_mkTop hc₁ hti.1, topR_mkTop hc₁ hti'.1] at htopR
      have htopP := congrArg topP hEq
      rw [topP_mkTop hslt hti.2, topP_mkTop hslt hti'.2] at htopP
      simp only [Prod.mk.injEq]
      exact ⟨htopR, htopP⟩
  -- Gram 与饱和
  have hYcard : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hgram : ∀ a ∈ X, ∀ a' ∈ X,
      (∑ y : Y, (starRingEnd ℂ) (productChar a y.1) *
          productChar a' y.1) =
        if a = a' then (Y.card : ℂ) else 0 := by
    intro a ha a' ha'
    rw [Finset.sum_coe_sort Y
      (fun y => (starRingEnd ℂ) (productChar a y) *
        productChar a' y)]
    by_cases haa' : a = a'
    · subst haa'
      rw [if_pos rfl,
        Finset.sum_congr rfl (fun y _ =>
          conj_mul_self_eq_one_of_norm_eq_one
            (productChar_norm a y)),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [if_neg haa']
      have horth := hs.symm.orthogonal a ha a' ha' haa'
      unfold Selector.gram at horth
      rw [← horth]
      apply sum_congr rfl
      intro y _
      rw [productChar_comm12 y a, productChar_comm12 y a']
      rfl
  have hsat : (∑ a ∈ U,
        ‖∑ y : Y, (starRingEnd ℂ) (productChar a y.1) * w y‖ ^ 2) =
      (Y.card : ℝ) * ∑ y : Y, ‖w y‖ ^ 2 := by
    have hrow : ∀ a ∈ U,
        ‖∑ y : Y, (starRingEnd ℂ) (productChar a y.1) * w y‖ ^ 2 =
          ((p * r : ℕ) : ℝ) ^ 2 := by
      intro a ha
      obtain ⟨⟨j, i⟩, hji, rfl⟩ := mem_image.mp ha
      rw [mem_product, mem_range, mem_range] at hji
      have hlowP : lowP (mkTop (p := p) (q := q) (r := r)
          u b₀ c₀ i j (tOf j)) = u := lowP_mkTop hu hji.2 _ _ _ _
      have hlowR : lowR (mkTop (p := p) (q := q) (r := r)
          u b₀ c₀ i j (tOf j)) = c₀ :=
        lowR_mkTop hc₀ (htOf j hji.1).1 _ _ _ _
      have hlowQ : lowQ (mkTop (p := p) (q := q) (r := r)
          u b₀ c₀ i j (tOf j)) = b₀ := lowQ_mkTop hb₀ hji.1 _ _ _ _
      rw [hinner _ hlowP hlowR, hlowQ]
      have hroot : ∀ t ∈ range r,
          (ZMod.stdAddChar (1 : ZMod q)) ^
              ((b₀ + q - b₀) * jOf t) = 1 := by
        intro t _
        have hd : b₀ + q - b₀ = q := by omega
        rw [hd, pow_mul, (CoarseChar.prim q).pow_eq_one, one_pow]
      rw [Finset.sum_congr rfl hroot, Finset.sum_const, card_range,
        nsmul_eq_mul, mul_one]
      rw [norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast, productChar_norm]
      push_cast
      ring
    have hwnorm : (∑ y : Y, ‖w y‖ ^ 2) = ((r * p : ℕ) : ℝ) := by
      rw [Finset.sum_coe_sort Y
        (fun y => ‖(if y ∈ T then productChar x₀ y else 0)‖ ^ 2)]
      have hterm' : ∀ y ∈ Y,
          ‖(if y ∈ T then productChar x₀ y else 0)‖ ^ 2 =
            if y ∈ T then (1 : ℝ) else 0 := by
        intro y _
        by_cases hyT : y ∈ T
        · rw [if_pos hyT, if_pos hyT, productChar_norm]
          norm_num
        · rw [if_neg hyT, if_neg hyT]
          simp
      rw [Finset.sum_congr rfl hterm', ← Finset.sum_filter]
      have hfilter : Y.filter (fun y => y ∈ T) = T := by
        ext y
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hTsub h, h⟩⟩
      rw [hfilter, Finset.sum_const, hTcard, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, hUcard,
      nsmul_eq_mul, hwnorm, hYcard]
    push_cast
    ring
  have hxU : x ∉ U := by
    intro hxU
    obtain ⟨⟨j, i⟩, hji, hEq⟩ := mem_image.mp hxU
    rw [mem_product, mem_range, mem_range] at hji
    apply hne
    rw [← hEq]
    exact lowQ_mkTop hb₀ hji.1 _ _ _ _
  have hzero := inner_eq_zero_of_bessel_saturated X U hUsub
    (fun a (y : Y) => productChar a y.1) w
    (N := (Y.card : ℝ))
    (by rw [hYcard]
        exact_mod_cast Nat.mul_pos
          (Nat.mul_pos (pow_pos hp.pos 2) hq.pos) hr.pos)
      hgram hsat hx hxU
  rw [hinner x hxu hxc] at hzero
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hC : productChar (x₀ - x)
      (mkTop (p := p) (q := q) (r := r) s b₁ c₁ 0 0 0) ≠ 0 := by
    intro h0
    have hnorm := productChar_norm (x₀ - x)
      (mkTop (p := p) (q := q) (r := r) s b₁ c₁ 0 0 0)
    rw [h0] at hnorm
    simp at hnorm
  have hrootsum : (∑ t ∈ range r,
      (ZMod.stdAddChar (1 : ZMod q)) ^
        ((b₀ + q - lowQ x) * jOf t)) = 0 := by
    have h := mul_eq_zero.mp hzero
    rcases h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hpC
      · exact absurd h hC
    · exact h
  have hdvd : q ∣ r :=
    prime_dvd_of_sum_zeta_pow_eq_zero hq _ hrootsum
  exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hdvd)

/-- **rank-one 全局化（`Y` 侧镜像）**：经 `swap23` 交换
`q/r` 两轴搬运 `lowQ_eq_of_unitGraphs`。 -/
theorem lowR_eq_of_unitGraphs (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hcard : X.card = p ^ 2 * q * r)
    {s b₀ c₀ : ℕ} (hslt : s < p) (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraphY : ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u b₁ c₁ : ℕ} (hu : u < p) (hb₁ : b₁ < q) (hc₁ : c₁ < r)
    (hgraphX : ∀ j < q, ∃ t < r,
      foldWeight X u (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {y : Sq p q r} (hy : y ∈ Y) (hys : lowP y = s)
    (hyb : lowQ y = b₀) : lowR y = c₀ := by
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injective _ swap23_injective, ← hs.card_eq,
      hcard]
    ring
  have hgraphY' : ∀ t < r, ∃ j < q,
      foldWeight (Y.image swap23) s
        (((c₀ + r * t : ℕ) : ZMod (r ^ 2)),
          ((b₀ + q * j : ℕ) : ZMod (q ^ 2))) = 1 := by
    intro t ht
    obtain ⟨j, hj, hw⟩ := hgraphY t ht
    exact ⟨j, hj, by rw [foldWeight_image_swap23]; exact hw⟩
  have hgraphX' : ∀ j < q, ∃ t < r,
      foldWeight (X.image swap23) u
        (((c₁ + r * t : ℕ) : ZMod (r ^ 2)),
          ((b₁ + q * j : ℕ) : ZMod (q ^ 2))) = 1 := by
    intro j hj
    obtain ⟨t, ht, hw⟩ := hgraphX j hj
    exact ⟨t, ht, by rw [foldWeight_image_swap23]; exact hw⟩
  have h := lowQ_eq_of_unitGraphs (p := p) (q := r) (r := q)
    hp hr hq (Ne.symm hqr) (spectralPair_swap23 hs.symm) hcard'
    hslt hc₀ hb₀ hgraphY' hu hc₁ hb₁ hgraphX'
    (mem_image.mpr ⟨y, hy, rfl⟩) hys hyb
  exact h

/-- **图片片正确一元（`X` 侧）**：十字支撑 + rank-one
全局化 ⇒ `SliceLowQUnary X u b₀`。 -/
theorem sliceLowQUnary_of_graph (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    {u b₀ c₀ : ℕ} (hu : u < p) (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraphX : ∀ j < q, ∃ t < r,
      foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {s b₁ c₁ : ℕ} (hslt : s < p) (hb₁ : b₁ < q) (hc₁ : c₁ < r)
    (hgraphY : ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    SliceLowQUnary X u b₀ := by
  intro x hx hxu
  rcases graph_slice_crossX hp hq hr hncrossX hb₀ hc₀ hgraphX
      x hx hxu with h | h
  · exact h
  · exact lowQ_eq_of_unitGraphs hp hq hr hqr hs hcard hu hb₀ hc₀
      hgraphX hslt hb₁ hc₁ hgraphY hx hxu h

/-- **图片片正确一元（`Y` 侧镜像）**。 -/
theorem sliceLowRUnary_of_graph (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    {s b₀ c₀ : ℕ} (hslt : s < p) (hb₀ : b₀ < q) (hc₀ : c₀ < r)
    (hgraphY : ∀ t < r, ∃ j < q,
      foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u b₁ c₁ : ℕ} (hu : u < p) (hb₁ : b₁ < q) (hc₁ : c₁ < r)
    (hgraphX : ∀ j < q, ∃ t < r,
      foldWeight X u (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    SliceLowRUnary Y s c₀ := by
  intro y hy hys
  rcases graph_slice_crossY hp hq hr hncrossY hb₀ hc₀ hgraphY
      y hy hys with h | h
  · exact lowR_eq_of_unitGraphs hp hq hr hqr hs hcard hslt hb₀
      hc₀ hgraphY hu hb₁ hc₁ hgraphX hy hys h
  · exact h

/-! ## 3. 剩余最小卡点：unitless 片 `A` 顶行非空 -/

/-- **最小卡点（215 §6 unitless 行非空，未证）**：与
`GraphAtlasRankOne11` 同上下文（含对岸单位图、质量均匀
输入），结论只剩两岸 unitless 片每行 `(A 顶 i, C 低 δ)`
（镜像 `(i, B 低 b)`）非空。剩余纸稿步：§6 用对岸单位
图 + 异 `A` 低位比较、相对 `A/C` 分离与匹配计数迫使
`A` 顶标签全覆盖。 -/
def GraphAtlasUnitlessRow11 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      X.card = p ^ 2 * q * r →
      NoCrossAnchor X → NoCrossAnchor Y →
      ¬ CrossAnchor X → ¬ CrossAnchor Y →
      (∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q, ∃ t < r,
        foldWeight X u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
      (∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r, ∃ j < q,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
      (q < r → ∀ u < p, ∀ c < r, massLowR X u c = q) →
      (r < q → ∀ s < p, ∀ b < q, massLowQ Y s b = r) →
      (∀ u < p,
        (((∀ h : Haddr q r, foldWeight X u h ≠ 1) ∧
          (∀ b < q, ∀ c < r, ∀ j < q, ∀ j' < q, ∀ t < r,
            foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) =
            foldWeight X u (((b + q * j' : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
          (∀ b < q, ∀ c < r,
            ∑ j ∈ range q, ∑ t ∈ range r,
              foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) =
            q * ∑ t ∈ range r,
              foldWeight X u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))))) ∧
          ∀ x ∈ X, lowP x = u → ∀ j < q, shiftTopQ x j ∈ X) →
        ∀ i < p, ∀ δ < r, ∃ x ∈ X, lowP x = u ∧
          topP x = i ∧ lowR x = δ) ∧
      (∀ s < p,
        (((∀ h : Haddr q r, foldWeight Y s h ≠ 1) ∧
          (∀ b < q, ∀ c < r, ∀ j < q, ∀ t < r, ∀ t' < r,
            foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) =
            foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t' : ℕ) : ZMod (r ^ 2)))) ∧
          (∀ b < q, ∀ c < r,
            ∑ j ∈ range q, ∑ t ∈ range r,
              foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) =
            r * ∑ j ∈ range q,
              foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * 0 : ℕ) : ZMod (r ^ 2))))) ∧
          ∀ y ∈ Y, lowP y = s → ∀ t < r, shiftTopR y t ∈ Y) →
        ∀ i < p, ∀ b < q, ∃ y ∈ Y, lowP y = s ∧
          topP y = i ∧ lowQ y = b)

/-- **缩减等价（S3 无损）**：`GraphAtlasRankOne11 ⟺
GraphAtlasUnitlessRow11`。正向：图册形逐行给点。反向：
错误一元支由 S2（`wrongUnaryLambda215_proved`）关闭、
图片支由 rank-one 全局化（本文件 §2）+ 6A 图册关闭、
unitless 支由行非空 + 11A 行计数饱和图册关闭。 -/
theorem graphAtlasRankOne11_iff_unitlessRow :
    GraphAtlasRankOne11 ↔ GraphAtlasUnitlessRow11 := by
  constructor
  · intro hcore p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx
      hLUy hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX
      hncrossY hgraphX hgraphY hmassR hmassQ
    obtain ⟨hGX, hGY⟩ := hcore hp hq hr hpq hpr hqr hs hLUx hLUy
      hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX
      hncrossY hgraphX hgraphY hmassR hmassQ
    constructor
    · intro u hu hunit i hi δ hδ
      obtain ⟨b₀, hb₀, -, hex⟩ :=
        hGX u hu (Or.inr (Or.inr hunit)) i hi δ hδ
      obtain ⟨x, hx, -⟩ := hex 0 hq.pos
      exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    · intro s hslt hunit i hi b hb
      obtain ⟨c₀, hc₀, -, hex⟩ :=
        hGY s hslt (Or.inr (Or.inr hunit)) i hi b hb
      obtain ⟨y, hy, -⟩ := hex 0 hr.pos
      exact ⟨y, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  · intro hcore p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx
      hLUy hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX
      hncrossY hgraphX hgraphY hmassR hmassQ
    obtain ⟨hrowX, hrowY⟩ := hcore hp hq hr hpq hpr hqr hs hLUx
      hLUy hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX
      hncrossY hgraphX hgraphY hmassR hmassQ
    obtain ⟨hwrongY, hwrongX⟩ := wrongUnaryLambda215_proved hp hq
      hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY hnRX hnQY
      hcard hncX hncY hncrossX hncrossY
    have hcardY : Y.card = p ^ 2 * q * r := by
      rw [← hs.card_eq, hcard]
    have hmassX : ∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
        (q : ℚ) * r := fun u hu =>
      slice_mass_eq_of_card hp hs hPY hcard hu
    have hmassY : ∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
        (q : ℚ) * r := fun s hslt =>
      slice_mass_eq_of_card hp hs.symm hPX hcardY hslt
    obtain ⟨u₁, hu₁, b₁, hb₁, c₁, hc₁, hgraphX₁⟩ := hgraphX
    obtain ⟨s₁, hs₁, b₂, hb₂, c₂, hc₂, hgraphY₁⟩ := hgraphY
    constructor
    · intro u hu hcase
      rcases hcase with ⟨c₀, hc₀, hunary, hrq, hord, hpair⟩ |
        ⟨b₀, hb₀, c₀, hc₀, hgraph, -, -, -⟩ | hunit
      · have hpair0 := hpair
        obtain ⟨x, hx, x', -, hxlow, -, hxline, -, -, -, -⟩ := hpair
        have hmass : ∀ b < q, massLowQ X u b = r :=
          wrongUnaryX_massLowQ_uniform hp hq hr hpq hpr hqr hs
            hLUy hPX hPY hnQY hcard hncY hncrossY hrq hu hunary
            ⟨x, hx, hxlow, hxline⟩
        exact absurd hxline
          (hwrongX hrq u hu c₀ hc₀ hunary hmass hord hpair0 x hx hxlow)
      · have hunary : SliceLowQUnary X u b₀ :=
          sliceLowQUnary_of_graph hp hq hr hqr hs hcard hncrossX
            hu hb₀ hc₀ hgraph hs₁ hb₂ hc₂ hgraphY₁
        exact atlasSliceX_of_lowQ_unary hp.pos hq.pos hr.pos hnRX
          hu hb₀ hunary (hmassX u hu)
      · exact atlasSliceX_of_shiftQ_row hp hq hr hu hunit.2
          (hmassX u hu) (hrowX u hu hunit)
    · intro s hslt hcase
      rcases hcase with ⟨b₀, hb₀, hunary, hqr', hord, hpair⟩ |
        ⟨b₀, hb₀, c₀, hc₀, hgraph, -, -, -⟩ | hunit
      · have hpair0 := hpair
        obtain ⟨y, hy, y', -, hylow, -, hyline, -, -, -, -⟩ := hpair
        have hmass : ∀ c < r, massLowR Y s c = q :=
          wrongUnaryY_massLowR_uniform hp hq hr hpq hpr hqr hs
            hLUx hPX hPY hnRX hcard hncX hncrossX hqr' hslt
            hunary ⟨y, hy, hylow, hyline⟩
        exact absurd hyline
          (hwrongY hqr' s hslt b₀ hb₀ hunary hmass hord hpair0 y hy
            hylow)
      · have hunary : SliceLowRUnary Y s c₀ :=
          sliceLowRUnary_of_graph hp hq hr hqr hs hcard hncrossY
            hslt hb₀ hc₀ hgraph hu₁ hb₁ hc₁ hgraphX₁
        exact atlasSliceY_of_lowR_unary hp.pos hq.pos hr.pos hnQY
          hslt hc₀ hunary (hmassY s hslt)
      · exact atlasSliceY_of_shiftR_row hp hq hr hslt hunit.2
          (hmassY s hslt) (hrowY s hslt hunit)

/-- **缩减蕴含**：unitless 行非空核心 ⇒ 215 图册核
（经等价 + 11A `graphAtlasRankOne215_of_11`）。 -/
theorem graphAtlasRankOne215_of_unitlessRow
    (hcore : GraphAtlasUnitlessRow11) : GraphAtlasRankOne215 :=
  graphAtlasRankOne215_of_11
    (graphAtlasRankOne11_iff_unitlessRow.mpr hcore)

/-! ## 4. 真调用例与验收 -/

/-- 例（含 `p = 2`）：全集单位权重经
`mkTop_mem_of_foldWeight_eq_one` 给整条 `A` 线点。 -/
theorem example_mkTop_mem_univ_235 :
    mkTop (p := 2) (q := 3) (r := 5) 0 0 0 1 2 3 ∈
      (Finset.univ : Finset (Sq 2 3 5)) :=
  mkTop_mem_of_foldWeight_eq_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (foldWeight_univ (p := 2) (q := 3) (r := 5) (by norm_num)
      (by norm_num) _) (by norm_num)

/-- 例：`3` 个 `3` 次根和为零经
`prime_dvd_of_sum_zeta_pow_eq_zero` 给 `3 ∣ 3`。 -/
theorem example_prime_dvd_root_sum :
    3 ∣ 3 :=
  prime_dvd_of_sum_zeta_pow_eq_zero (q := 3) (r := 3)
    (by norm_num) (fun t => t)
    ((CoarseChar.prim 3).geom_sum_eq_zero (by norm_num))

#check @inner_eq_zero_of_bessel_saturated
#check @prime_dvd_of_sum_zeta_pow_eq_zero
#check @mkTop_mem_of_foldWeight_eq_one
#check @foldWeight_image_swap23
#check @lowQ_eq_of_unitGraphs
#check @lowR_eq_of_unitGraphs
#check @sliceLowQUnary_of_graph
#check @sliceLowRUnary_of_graph
#check @GraphAtlasUnitlessRow11
#check @graphAtlasRankOne11_iff_unitlessRow
#check @graphAtlasRankOne215_of_unitlessRow
#check @example_mkTop_mem_univ_235
#check @example_prime_dvd_root_sum

#print axioms inner_eq_zero_of_bessel_saturated
#print axioms prime_dvd_of_sum_zeta_pow_eq_zero
#print axioms mkTop_mem_of_foldWeight_eq_one
#print axioms foldWeight_image_swap23
#print axioms lowQ_eq_of_unitGraphs
#print axioms lowR_eq_of_unitGraphs
#print axioms sliceLowQUnary_of_graph
#print axioms sliceLowRUnary_of_graph
#print axioms graphAtlasRankOne11_iff_unitlessRow
#print axioms graphAtlasRankOne215_of_unitlessRow
#print axioms example_mkTop_mem_univ_235
#print axioms example_prime_dvd_root_sum
