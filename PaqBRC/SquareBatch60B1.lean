module

public import PaqBRC.SquareBatch59B1

@[expose] public section

/-!
# 三平方 batch60 项 60B1：note-215 §6 `m=1` 本体（λ 加性空行排除）
# + 无全比较打包支路由 + CrossAnchor 交叉侧接回

派单：batch60 60B1（基线 batch59 `741f0d2`）。目标原签名
`ParallelS3.GraphAtlasUnitlessRow11` 与
`SquareBatch11A.AtlasCrossPeriodRow11`（note-215 §6）。
59B1 已全局一元、小岸/周期行、大岸全比较行（吃
`massLowQ = r` / `massLowR = q` 质量输入），残余为
`m_(s,b)=1` 本体、无全比较直接打包支、交叉侧图册缺席。
本批按纸稿 §6 后段的 λ 加性数组论证真做，不新造
supply/axiom，不改原签名/定义。

## 本批实际结果

1. **λ 数组与混合矩零（纸稿 §6 的 λ 本体）**：
   `lamY Y s b c = |{y∈Y : lowP=s, lowQ=b, lowR=c}|/(p·r)`
   （纸稿合并 `B` 顶别名、DFT `C` 循环后的 λ，行和
   `∑_c lamY = massLowQ/r = m_(s,b)`）。顶位频率折叠矩
   分组真证 `foldMoment_top_freq_eq_sum_lamY`；`X` 单位图
   两单位（`j=0,1`）的锚矩零给出 λ 的混合矩零或质量均匀
   二分。加性判据推广到任意非平凡指数
   `additive_of_mixed_moment_eq_zero_gen`（6A 的 `(1,1)`
   版推广，相对分圆系数相等 + 素数根均匀）。
2. **空行排除（`m_(s,b) > 0`，无需质量输入）**：
   unitless 片 `Y_s`（`shiftTopR` 封闭）+ `X` 单位图 ⇒
   每 `(s,b)` bin 非空（`binY_nonempty_of_graphX`，与
   `q,r` 大小无关）。纸稿此处先证 `m` 整性再用加性数组
   排除空行；本批发现空行排除不需要 `m` 整性：
   `shiftTopR` 轨道给 `r ∣ |bin(s,b,c)|`，故
   `lamY ∈ (1/p)ℤ`；空行 + 加性 ⇒ 每行 `lamY` 与 `c`
   无关、总量 `∑ lamY = q` 给 `r·∑k_b = p·q`，
   与 `r` 为异于 `p,q` 的素数矛盾。图两单位同 `C` 顶时
   走质量均匀（`massLowQ = r`，10A 鸽巢论证的无序版）。
   镜像 `binX_nonempty_of_graphY`（`swap23` 搬运）。
   **诚实标注**：`m_(s,b)=1` 精确值未证——纸稿的
   `W_(u,s)` DFT 块迹整性（`m∈ℤ`）未形式化；本批只证
   行结论真正需要的空行排除。`m=1` 精确值在行路由中
   已不再是输入（见 3）。
3. **大岸行路由去质量化 + 打包支决策点精确化**：
   bin 非空给占据点，59B1 占据行 + 全比较给行，故
   `rowY_or_noFullComparisonX`：原上下文（两岸图只用
   `X` 图 + unitless 封闭，**无质量、无大小序**）下
   `Y` 行非空，**或** `X` 无全比较（任一
   `lowP` 异、`lowQ` 异、`lowR` 同的真点对必
   `topR` 同）——后者正是纸稿「无全比较直接打包」支的
   精确条件。镜像 `rowX_or_noFullComparisonY`。
   **决策点（报 GPT）**：纸稿在无全比较支直接打包
   `Y` 铺砌（自由 `B` 顶 × `C` 低补集），不给
   `A` 顶标签覆盖；原签名 `GraphAtlasUnitlessRow11`
   在该支仍要求行非空（`A` 顶全覆盖），强于纸稿出口。
   本批未找到反例（无全比较 + 某 `A` 顶缺失的真实谱对
   未构造），也不删改目标：残余精确为该支的行结论，
   须 GPT 决定补 `A` 顶覆盖论证或把路由改到铺砌出口。
4. **周期图册去质量化 + CrossAnchor 交叉侧接回**：
   `PeriodR Y` + `X` 图 + 全比较 ⇒ `AtlasSliceY`
   （`atlasY_of_periodR_graphX_fullComparison`，无大小序、
   无质量）；`CrossAnchor Y ⇒ PeriodQ X`、
   `CrossAnchor X ⇒ PeriodR Y` 经 7A 加性本体接回
   （`periodQ_X_of_crossAnchorY` 等），再经锚 + 周期给
   单位图，得交叉侧图册
   `atlasY_of_crossAnchorY_periodR_fullComparison` 及镜像
   （仍需对岸周期 + 全比较，见残余）。

## 精确残余（未核销，不冒充）

* **无全比较打包支的行结论**：见 3 决策点。原签名
  `GraphAtlasUnitlessRow11` 本体仍未全证；本批把残余
  从「`m=1` + 打包支」缩到单独的无全比较支。
* **`m_(s,b)=1` 精确整性**：DFT 块迹整性未形式化；
  行路由已不需要，但纸稿打包支的计数
  （每 bin 恰 `A` 条 `C` 线）仍依赖它。
* **`AtlasCrossPeriodRow11` 交叉侧**：`CrossAnchor Y`
  单独（无 `PeriodR Y`、无全比较）给 `AtlasSliceY`
  仍未证；本批只接回对岸周期 + 全比较情形。
  周期分量在无全比较支同样残余行结论。
* 两原签名本体仍未全证，顶层正反仍条件，不标过 Lean。
-/

namespace PaqBRC.SquareBatch60B1

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B
  PaqBRC.SquareBatch5A PaqBRC.SquareBatch6A
  PaqBRC.SquareBatch8A PaqBRC.SquareBatch9A
  PaqBRC.SquareBatch54A PaqBRC.SquareBatch58B
  PaqBRC.SquareBatch59B1 PaqBRC.ParallelS3

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 加性判据推广（任意非平凡混合指数） -/

/-- **加性表判据（推广版）**：有理表单个混合矩
`(jj,tt)`（`q ∤ jj`、`r ∤ tt`）为零 ⇒ 加性表。
6A `additive_of_mixed_moment_eq_zero` 的 `(1,1)` 版
推广：先 `q` 方向相对系数相等（系数在 `ℚ(ζ_r)`），
再 `r` 方向素数根均匀。 -/
theorem additive_of_mixed_moment_eq_zero_gen (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) {W : ℕ → ℕ → ℚ}
    {jj tt : ℕ} (hjj : ¬ q ∣ jj) (htt : ¬ r ∣ tt)
    (hW : ∑ j ∈ range q, ∑ t ∈ range r, (W j t : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * j) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * t) = 0) :
    ∃ A : ℕ → ℚ, ∃ B : ℕ → ℚ,
      ∀ j < q, ∀ t < r, W j t = A j + B t := by
  classical
  set C : ℕ → ℂ := fun j => ∑ t ∈ range r, (W j t : ℂ) *
    (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * t) with hCdef
  have hCmem : ∀ j < q, C j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
    intro j _
    apply sum_mem
    intro t _
    apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ)) (W j t)
      simpa using h
    · exact zeta_pow_mem_adjoin (dvd_refl r) _
  have hCsum : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ jj) ^ j * C j = 0 := by
    rw [← hW]
    apply Finset.sum_congr rfl
    intro j _
    rw [hCdef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← pow_mul, mul_comm jj j]
    ring
  have hCeq : ∀ j < q, C j = C 0 := by
    intro j hj
    exact coeff_eq_of_prime_sum hq
      ((Nat.coprime_primes hq hr).mpr hqr) C hCmem jj
      hjj hCsum hj hq.pos
  refine ⟨fun j => W j 0, fun t => W 0 t - W 0 0,
    fun j hj t ht => ?_⟩
  have hDsum : ∑ t' ∈ range r,
      ((W j t' - W 0 t' : ℚ) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * t') = 0 := by
    have h1 : C j = C 0 := hCeq j hj
    rw [hCdef] at h1
    have h2 : (∑ t' ∈ range r, (W j t' : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * t')) -
        (∑ t' ∈ range r, (W 0 t' : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * t')) = 0 :=
      sub_eq_zero.mpr h1
    rw [← Finset.sum_sub_distrib] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro t' _
    push_cast
    ring
  have hDeq : W j t - W 0 t = W j 0 - W 0 0 :=
    eq_const_of_sum_zeta_eq_zero hr htt hDsum ht
  linarith

/-! ## 2. λ 数组：定义、计数、总量、轨道整除 -/

/-- **λ 数组**（纸稿 §6 合并 `B` 顶别名、DFT `C`
循环后的源权重）：片 `s`、低位 `(b,c)` 的点数除以
`p·r`。行和 `∑_c lamY Y s b c = m_(s,b)`。 -/
def lamY (Y : Finset (Sq p q r)) (s b c : ℕ) : ℚ :=
  ((Y.filter fun y => lowP y = s ∧ lowQ y = b ∧
    lowR y = c).card : ℚ) / (p * r)

/-- **bin 折叠计数求和 = bin 点数**：固定低位 `(b,c)`，
对顶位 `(j,t)` 求和的 `foldCount` 恰为 bin 点数。 -/
theorem sum_foldCount_binY (hq : 0 < q) (hr : 0 < r)
    (Y : Finset (Sq p q r)) (s b c : ℕ) (hb : b < q)
    (hc : c < r) :
    ∑ j ∈ range q, ∑ t ∈ range r,
        foldCount Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      (Y.filter fun y => lowP y = s ∧ lowQ y = b ∧
        lowR y = c).card := by
  classical
  rw [card_eq_sum_card_fiberwise
    (s := Y.filter fun y => lowP y = s ∧ lowQ y = b ∧
      lowR y = c)
    (t := range q ×ˢ range r)
    (f := fun y => (topQ y, topR y))
    (fun y _ => mem_product.mpr
      ⟨mem_range.mpr (topQ_lt hq y),
        mem_range.mpr (topR_lt hr y)⟩), Finset.sum_product]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  unfold foldCount
  congr 1
  ext y
  simp only [mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨hyY, hys, hy2⟩
    have hβ : y.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2)) :=
      congrArg Prod.fst hy2
    have hγ : y.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
      congrArg Prod.snd hy2
    refine ⟨⟨hyY, hys, ?_, ?_⟩, ?_, ?_⟩
    · show lowQ y = b
      unfold lowQ
      rw [hβ, val_mkCoord hb hj, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hb]
    · show lowR y = c
      unfold lowR
      rw [hγ, val_mkCoord hc ht, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc]
    · show topQ y = j
      unfold topQ
      rw [hβ, val_mkCoord hb hj, Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt hb, zero_add]
    · show topR y = t
      unfold topR
      rw [hγ, val_mkCoord hc ht, Nat.add_mul_div_left _ _ hr,
        Nat.div_eq_of_lt hc, zero_add]
  · rintro ⟨⟨hyY, hys, hyb, hyc⟩, hyj, hyt⟩
    refine ⟨hyY, hys, Prod.ext ?_ ?_⟩
    · show y.2.1 = ((b + q * j : ℕ) : ZMod (q ^ 2))
      rw [coordQ_eq_cast y, hyb, hyj]
    · show y.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2))
      rw [coordR_eq_cast y, hyc, hyt]

/-- **顶位频率折叠矩按 λ 分组**：
`foldMoment Y s (q·jj, r·tt) = r · ∑_{b,c} lamY · ζ_q^{jj·b} ζ_r^{tt·c}`。 -/
theorem foldMoment_top_freq_eq_sum_lamY (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (Y : Finset (Sq p q r))
    (s jj tt : ℕ) :
    foldMoment Y s (((q * jj : ℕ) : ZMod (q ^ 2)),
        ((r * tt : ℕ) : ZMod (r ^ 2))) =
      (r : ℂ) * ∑ b ∈ range q, ∑ c ∈ range r,
        (lamY Y s b c : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
  classical
  have hterm : ∀ b < q, ∀ j < q, ∀ c < r, ∀ t < r,
      (foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^
            (jj * ((((b + q * j : ℕ) : ZMod (q ^ 2))).val % q)) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (tt * ((((c + r * t : ℕ) : ZMod (r ^ 2))).val % r))) =
        (foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c)) := by
    intro b hb j hj c hc t ht
    rw [val_mkCoord hb hj, val_mkCoord hc ht,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
  calc foldMoment Y s (((q * jj : ℕ) : ZMod (q ^ 2)),
        ((r * tt : ℕ) : ZMod (r ^ 2)))
      = ∑ b ∈ range q, ∑ j ∈ range q, ∑ c ∈ range r,
          ∑ t ∈ range r,
          (foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c)) := by
        rw [foldMoment_top_freq, sum_haddr_bins]
        apply sum_congr rfl
        intro b hb
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro c hc
        apply sum_congr rfl
        intro t ht
        exact hterm b (mem_range.mp hb) j (mem_range.mp hj)
          c (mem_range.mp hc) t (mem_range.mp ht)
    _ = ∑ b ∈ range q, ∑ c ∈ range r, ∑ j ∈ range q,
          ∑ t ∈ range r,
          (foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c)) :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = (r : ℂ) * ∑ b ∈ range q, ∑ c ∈ range r,
          (lamY Y s b c : ℂ) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (jj * b) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (tt * c) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro b hb
        rw [mem_range] at hb
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro c hc
        rw [mem_range] at hc
        have hinner : ∑ j ∈ range q, ∑ t ∈ range r,
            (foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) =
            (r : ℂ) * (lamY Y s b c : ℂ) := by
          have hrat : ∑ j ∈ range q, ∑ t ∈ range r,
              foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
                ((c + r * t : ℕ) : ZMod (r ^ 2))) =
              (r : ℚ) * lamY Y s b c := by
            have hcount := sum_foldCount_binY hq hr Y s b c
              hb hc
            unfold foldWeight lamY
            simp only [← Finset.sum_div, ← Nat.cast_sum]
            rw [hcount]
            field_simp
          have hcast := congrArg (fun z : ℚ => (z : ℂ)) hrat
          simp only [Rat.cast_sum] at hcast
          rw [Rat.cast_mul, Rat.cast_natCast] at hcast
          exact hcast
        simp only [← Finset.sum_mul]
        rw [hinner]
        ring

/-- **`shiftTopR` 轨道整除 bin 点数**：unitless 片
`shiftTopR` 封闭 ⇒ `r ∣ |bin(s,b,c)|`（按 `(topP,topQ)`
分纤维，每纤维或空或整条 `C` 顶轨道）。 -/
theorem dvd_card_binY_of_shift (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {Y : Finset (Sq p q r)} {s b c : ℕ}
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y) :
    r ∣ (Y.filter fun y => lowP y = s ∧ lowQ y = b ∧
      lowR y = c).card := by
  classical
  rw [card_eq_sum_card_fiberwise
    (s := Y.filter fun y => lowP y = s ∧ lowQ y = b ∧
      lowR y = c)
    (t := range p ×ˢ range q)
    (f := fun y => (topP y, topQ y))
    (fun y _ => mem_product.mpr
      ⟨mem_range.mpr (topP_lt hp y),
        mem_range.mpr (topQ_lt hq y)⟩), Finset.sum_product]
  apply dvd_sum
  intro i hi
  rw [mem_range] at hi
  apply dvd_sum
  intro j hj
  rw [mem_range] at hj
  by_cases hne : ((Y.filter fun y => lowP y = s ∧
      lowQ y = b ∧ lowR y = c).filter
      fun y => (topP y, topQ y) = (i, j)).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨hy₀bin, hy₀ij⟩ := mem_filter.mp hy₀
    obtain ⟨hy₀Y, hy₀s, hy₀b, hy₀c⟩ := mem_filter.mp hy₀bin
    rw [Prod.mk.injEq] at hy₀ij
    obtain ⟨hy₀i, hy₀j⟩ := hy₀ij
    have hEq : (Y.filter fun y => lowP y = s ∧
        lowQ y = b ∧ lowR y = c).filter
        (fun y => (topP y, topQ y) = (i, j)) =
        (range r).image (shiftTopR y₀) := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzbin, hzij⟩ := mem_filter.mp hz
        obtain ⟨hzY, hzs, hzb, hzc⟩ := mem_filter.mp hzbin
        rw [Prod.mk.injEq] at hzij
        obtain ⟨hzi, hzj⟩ := hzij
        refine mem_image.mpr ⟨topR z,
          mem_range.mpr (topR_lt hr z), ?_⟩
        apply eq_of_low_top
        · show lowP (shiftTopR y₀ (topR z)) = lowP z
          rw [hzs]; exact hy₀s
        · show topP (shiftTopR y₀ (topR z)) = topP z
          rw [hzi]; exact hy₀i
        · show lowQ (shiftTopR y₀ (topR z)) = lowQ z
          rw [hzb]; exact hy₀b
        · show topQ (shiftTopR y₀ (topR z)) = topQ z
          rw [hzj]; exact hy₀j
        · show lowR (shiftTopR y₀ (topR z)) = lowR z
          rw [lowR_shiftTopR hr y₀ (topR_lt hr z), hzc, hy₀c]
        · show topR (shiftTopR y₀ (topR z)) = topR z
          rw [topR_shiftTopR hr y₀ (topR_lt hr z)]
      · intro hz
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        rw [mem_range] at ht
        refine mem_filter.mpr ⟨mem_filter.mpr
          ⟨hshift y₀ hy₀Y hy₀s t ht, hy₀s, hy₀b, ?_⟩, ?_⟩
        · rw [lowR_shiftTopR hr y₀ ht, hy₀c]
        · exact Prod.ext hy₀i hy₀j
    rw [hEq, card_image_of_injOn, card_range]
    intro t ht t' ht' hEq'
    simp only [Finset.mem_coe, mem_range] at ht ht'
    have h := congrArg topR hEq'
    rwa [topR_shiftTopR hr y₀ ht,
      topR_shiftTopR hr y₀ ht'] at h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- **`lamY ∈ (1/p)ℤ`**（轨道整除的直接推论）。 -/
theorem exists_lamY_eq_nat_div (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {Y : Finset (Sq p q r)} {s b c : ℕ}
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y) :
    ∃ k : ℕ, lamY Y s b c = (k : ℚ) / p := by
  obtain ⟨k, hk⟩ := dvd_card_binY_of_shift hp hq hr hshift
  refine ⟨k, ?_⟩
  unfold lamY
  rw [hk]
  push_cast
  field_simp

/-- **λ 总量**：`∑_{b,c} lamY Y s b c = q`
（片质量 `qr` 除以 `r`）。 -/
theorem sum_lamY (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hcard : X.card = p ^ 2 * q * r)
    {s : ℕ} (hslt : s < p) :
    ∑ b ∈ range q, ∑ c ∈ range r, lamY Y s b c = q := by
  classical
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hrow : ∀ b < q, ∑ c ∈ range r, lamY Y s b c =
      massLowQ Y s b / r := by
    intro b hb
    have hcardb : (Y.filter fun y => lowP y = s ∧
        lowQ y = b).card =
        ∑ c ∈ range r, (Y.filter fun y => lowP y = s ∧
          lowQ y = b ∧ lowR y = c).card := by
      rw [card_eq_sum_card_fiberwise
        (s := Y.filter fun y => lowP y = s ∧ lowQ y = b)
        (t := range r) (f := lowR)
        (fun y _ => mem_range.mpr (lowR_lt hr.pos y))]
      apply sum_congr rfl
      intro c _
      congr 1
      ext y
      simp only [mem_filter]
      tauto
    rw [massLowQ_eq_card_div hp.pos hq.pos hr.pos Y s b hb,
      hcardb]
    unfold lamY
    rw [← Finset.sum_div, Nat.cast_sum, div_div]
  rw [sum_congr rfl (fun b hb => hrow b (mem_range.mp hb)),
    ← Finset.sum_div, sum_massLowQ,
    slice_mass_eq_of_card hp hs.symm hPX hcardY hslt]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hr.ne_zero : (r : ℚ) ≠ 0)

/-! ## 3. 单位图两单位差频率 -/

/-- **坐标差公式**：同低位两顶位坐标之差为顶位频率。 -/
theorem mkCoord_sub {m : ℕ} (hm : 0 < m) (b₀ j j' : ℕ)
    (hj : j < m) :
    ((b₀ + m * j' : ℕ) : ZMod (m ^ 2)) -
        ((b₀ + m * j : ℕ) : ZMod (m ^ 2)) =
      ((m * (j' + m - j) : ℕ) : ZMod (m ^ 2)) := by
  have h1 : (j' + m - j) + j = j' + m := by omega
  have hcast : ((m * (j' + m - j) : ℕ) : ZMod (m ^ 2)) =
      ((m * j' : ℕ) : ZMod (m ^ 2)) -
        ((m * j : ℕ) : ZMod (m ^ 2)) := by
    have h2 : m * (j' + m - j) + m * j = m * j' + m * m := by
      calc m * (j' + m - j) + m * j
          = m * ((j' + m - j) + j) := by ring
        _ = m * (j' + m) := by rw [h1]
        _ = m * j' + m * m := by ring
    have h3 : ((m * (j' + m - j) + m * j : ℕ) :
        ZMod (m ^ 2)) =
        ((m * j' + m * m : ℕ) : ZMod (m ^ 2)) := by rw [h2]
    push_cast at h3
    have hmm : (m : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) = 0 := by
      rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
    push_cast
    linear_combination h3 + hmm
  push_cast
  push_cast at hcast
  linear_combination -hcast

/-- **单位图两单位**：`X` 单位图在顶位 `j ≠ j'` 处给
真点对，差频率为顶位频率 `(q·(j'+q-j), r·(t'+r-t))`，
锚点带整条 `A` 线。 -/
theorem exists_graph_pair (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)}
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {j j' : ℕ} (hj : j < q) (hj' : j' < q) (hjj : j ≠ j') :
    ∃ x ∈ X, ∃ x' ∈ X, ∃ t < r, ∃ t' < r,
      (∀ i < p, shiftTopP x i ∈ X) ∧ lowP x' = lowP x ∧
      x'.2 ≠ x.2 ∧
      x'.2 - x.2 = (((q * (j' + q - j) : ℕ) : ZMod (q ^ 2)),
        ((r * (t' + r - t) : ℕ) : ZMod (r ^ 2))) := by
  classical
  obtain ⟨u, -, b₀, hb₀, c₀, hc₀, hg⟩ := hgraphX
  obtain ⟨t, ht, hw⟩ := hg j hj
  obtain ⟨t', ht', hw'⟩ := hg j' hj'
  obtain ⟨x, hx, hxlow, hxaddr, hxline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw
  obtain ⟨x', hx', hx'low, hx'addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos hw'
  refine ⟨x, hx, x', hx', t, ht, t', ht', hxline,
    hx'low.trans hxlow.symm, ?_, ?_⟩
  · intro h
    have hval := congrArg (fun h : Haddr q r => h.1.val) h
    rw [hx'addr, hxaddr] at hval
    rw [val_mkCoord hb₀ hj', val_mkCoord hb₀ hj] at hval
    exact hjj (Nat.mul_left_cancel hq.pos
      (Nat.add_left_cancel hval)).symm
  · rw [hx'addr, hxaddr]
    exact Prod.ext (mkCoord_sub hq.pos b₀ j j' hj)
      (mkCoord_sub hr.pos c₀ t t' ht)

/-! ## 4. 空行排除：bin 非空（无质量、无大小序） -/

/-- **空行排除（`Y` 侧）**：`X` 单位图 + unitless 片
`Y_s` 的 `shiftTopR` 封闭 ⇒ 每 `(s,b)` bin 非空。
图两单位同 `C` 顶走质量均匀，异 `C` 顶走 λ 加性
数组 + `(1/p)ℤ` + 总量矛盾。 -/
theorem binY_nonempty_of_graphX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hcard : X.card = p ^ 2 * q * r)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {s b : ℕ} (hslt : s < p) (hb : b < q)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y) :
    ∃ y ∈ Y, lowP y = s ∧ lowQ y = b := by
  classical
  by_contra hempty
  push Not at hempty
  have hbin0 : ∀ c : ℕ, (Y.filter fun y => lowP y = s ∧
      lowQ y = b ∧ lowR y = c).card = 0 := by
    intro c
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy ⟨hys, hyb, _⟩
    exact hempty y hy hys hyb
  obtain ⟨x, hx, x', hx', t, ht, t', ht', hxline, hlow,
    hne2, hdiff⟩ := exists_graph_pair hp hq hr hgraphX
      hq.pos hq.one_lt (by norm_num)
  have hfold : foldMoment Y s (x'.2 - x.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs
      hx' hlow hxline hne2 hslt
  by_cases htt : t' = t
  · -- 同 C 顶：质量均匀 massLowQ = r
    have hfreq : x'.2 - x.2 =
        (((q * 1 : ℕ) : ZMod (q ^ 2)),
          ((r * 0 : ℕ) : ZMod (r ^ 2))) := by
      rw [hdiff, htt]
      apply Prod.ext
      · have h1 : q * (1 + q - 0) = q + q ^ 2 := by
          rw [show 1 + q - 0 = q + 1 by omega]; ring
        rw [h1, Nat.cast_add, ZMod.natCast_self, add_zero]
        simp
      · have h2 : r * (t + r - t) = r ^ 2 := by
          rw [show t + r - t = r by omega]; ring
        rw [h2]
        simp only [mul_zero, Nat.cast_zero]
        exact ZMod.natCast_self _
    rw [hfreq, SquareBatch10A.foldMoment_topQ_freq_eq_sum_massLowQ] at hfold
    have hconst : ∀ b' < q, massLowQ Y s b' =
        massLowQ Y s 0 :=
      fun b' hb' => eq_const_of_sum_zeta_eq_zero hq
        hq.not_dvd_one hfold hb'
    have hcardY : Y.card = p ^ 2 * q * r := by
      rw [← hs.card_eq, hcard]
    have hsumQ : ∑ b' ∈ range q, massLowQ Y s b' =
        (q : ℚ) * r := by
      rw [sum_massLowQ,
        slice_mass_eq_of_card hp hs.symm hPX hcardY hslt]
    have hmassb : massLowQ Y s b = r := by
      have hsum' : ∑ b' ∈ range q, massLowQ Y s b' =
          q * massLowQ Y s 0 := by
        rw [Finset.sum_congr rfl (fun b' hb' =>
          hconst b' (mem_range.mp hb')), Finset.sum_const,
          card_range, nsmul_eq_mul]
      rw [hsum'] at hsumQ
      have hq0 : (q : ℚ) ≠ 0 := by
        exact_mod_cast hq.ne_zero
      have hval0 : massLowQ Y s 0 = r := by
        field_simp at hsumQ
        linarith
      rw [hconst b hb, hval0]
    rw [massLowQ_eq_card_div hp.pos hq.pos hr.pos Y s b hb]
      at hmassb
    have hcardpos : 0 < (Y.filter fun y => lowP y = s ∧
        lowQ y = b).card := by
      by_contra h0
      push Not at h0
      interval_cases hcc : (Y.filter fun y => lowP y = s ∧
          lowQ y = b).card
      · simp only [Nat.cast_zero, zero_div] at hmassb
        exact absurd hmassb.symm
          (by exact_mod_cast hr.pos.ne')
    obtain ⟨y, hy⟩ := card_pos.mp hcardpos
    obtain ⟨hyY, hys, hyb⟩ := mem_filter.mp hy
    exact hempty y hyY hys hyb
  · -- 异 C 顶：λ 混合矩零 ⇒ 加性 ⇒ 空行矛盾
    have hjj : ¬ q ∣ (1 + q - 0) := by
      intro hdvd
      have h1 : q ∣ 1 := by
        have h2 : (1 + q - 0) = q + 1 := by omega
        rw [h2] at hdvd
        have h3 := Nat.dvd_sub hdvd (dvd_refl q)
        simpa using h3
      exact hq.not_dvd_one h1
    have htt' : ¬ r ∣ (t' + r - t) := by
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have h1 : 1 ≤ t' + r - t := by omega
      have h2 : t' + r - t < 2 * r := by omega
      have hk0 : 0 < k := by
        by_contra hk0
        push Not at hk0
        interval_cases k
        simp at hk
        omega
      have hk2 : k < 2 := by
        have h : r * k < r * 2 := by rw [← hk]; omega
        exact (Nat.mul_lt_mul_left hr.pos).mp h
      interval_cases k
      rw [mul_one] at hk
      exact htt (by omega)
    rw [hdiff, foldMoment_top_freq_eq_sum_lamY hp.pos hq.pos
      hr.pos] at hfold
    have hmoment : ∑ b' ∈ range q, ∑ c ∈ range r,
        (lamY Y s b' c : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q)) ^ ((1 + q - 0) * b') *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            ((t' + r - t) * c) = 0 := by
      have hr0 : (r : ℂ) ≠ 0 := by
        exact_mod_cast hr.pos.ne'
      exact (mul_eq_zero.mp hfold).resolve_left hr0
    obtain ⟨A, B, hAB⟩ :=
      additive_of_mixed_moment_eq_zero_gen hq hr hqr hjj
        htt' hmoment
    have hlam_b : ∀ c < r, lamY Y s b c = 0 := by
      intro c _
      unfold lamY
      rw [hbin0 c]
      simp
    have hrow_const : ∀ b' < q, ∀ c < r,
        lamY Y s b' c = A b' - A b := by
      intro b' hb' c hc
      have h1 := hAB b' hb' c hc
      have h2 := hAB b hb c hc
      rw [hlam_b c hc] at h2
      linarith
    choose k hk using fun b' =>
      exists_lamY_eq_nat_div hp.pos hq.pos hr.pos
        (Y := Y) (s := s) (b := b') (c := 0) hshift
    have htotal := sum_lamY hp hq hr hs hPX hcard hslt
    have hsum_eq : (q : ℚ) =
        r * (∑ b' ∈ range q, (k b' : ℚ)) / p := by
      rw [← htotal]
      rw [Finset.sum_congr rfl (fun b' hb' =>
        Finset.sum_congr rfl (fun c hc =>
          hrow_const b' (mem_range.mp hb') c
            (mem_range.mp hc)))]
      have hα : ∀ b' < q, A b' - A b = (k b' : ℚ) / p := by
        intro b' hb'
        have h1 := hrow_const b' hb' 0 hr.pos
        rw [hk b'] at h1
        exact h1.symm
      rw [Finset.sum_congr rfl (fun b' hb' =>
        Finset.sum_congr rfl (fun c _ => hα b'
          (mem_range.mp hb')))]
      rw [Finset.sum_congr rfl (fun b' _ => by
        rw [Finset.sum_const, card_range, nsmul_eq_mul] :
        ∀ b' ∈ range q, (∑ _c ∈ range r, (k b' : ℚ) / p) =
          r * ((k b' : ℚ) / p))]
      rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
    have hnat : r * (∑ b' ∈ range q, k b') = p * q := by
      have hp0 : (p : ℚ) ≠ 0 := by
        exact_mod_cast hp.ne_zero
      have hcast : ((r * (∑ b' ∈ range q, k b') : ℕ) : ℚ) =
          ((p * q : ℕ) : ℚ) := by
        push_cast
        field_simp at hsum_eq ⊢
        linarith [hsum_eq]
      exact_mod_cast hcast
    have hdvd : r ∣ p * q := ⟨∑ b' ∈ range q, k b', hnat.symm⟩
    rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
    · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm

/-- **空行排除（`X` 侧镜像）**：`Y` 单位图 + unitless
片 `X_u` 的 `shiftTopQ` 封闭 ⇒ 每 `(u,δ)` bin 非空。
经 `swap23` 消费 `binY_nonempty_of_graphX`。 -/
theorem binX_nonempty_of_graphY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hcard : X.card = p ^ 2 * q * r)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u δ : ℕ} (hu : u < p) (hδ : δ < r)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X) :
    ∃ x ∈ X, lowP x = u ∧ lowR x = δ := by
  classical
  have hPY' : PureTopP (Y.image swap23) := by
    obtain ⟨y, hy, y', hy', h2, hlow, htop⟩ := hPY
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      swap23 y', mem_image.mpr ⟨y', hy', rfl⟩,
      Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2),
      hlow, htop⟩
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn,
      ← hs.card_eq, hcard]
    ring
  obtain ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, hg⟩ := hgraphY
  have hgraphX' : ∃ u' < p, ∃ b₀' < r, ∃ c₀' < q,
      ∀ j < r, ∃ t < q,
        foldWeight (Y.image swap23) u'
          (((b₀' + r * j : ℕ) : ZMod (r ^ 2)),
            ((c₀' + q * t : ℕ) : ZMod (q ^ 2))) = 1 := by
    refine ⟨s₁, hs₁, c₀, hc₀, b₀, hb₀, fun j hj => ?_⟩
    obtain ⟨t, ht, hw⟩ := hg j hj
    exact ⟨t, ht, by rw [ParallelS3.foldWeight_image_swap23]; exact hw⟩
  have hshift' : ∀ z ∈ X.image swap23, lowP z = u →
      ∀ t < q, shiftTopR z t ∈ X.image swap23 := by
    intro z hz hzu t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨shiftTopQ x t,
      hshift x hx hzu t ht, rfl⟩
  obtain ⟨z, hz, hzu, hzδ⟩ :=
    binY_nonempty_of_graphX (p := p) (q := r) (r := q)
      hp hr hq hpr hpq (Ne.symm hqr)
      (spectralPair_swap23 hs.symm) hPY' hcard' hgraphX'
      hu hδ hshift'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact ⟨x, hx, hzu, hzδ⟩

/-! ## 5. 大岸行路由去质量化：行或无全比较（打包支） -/

/-- **大岸 `Y` 行路由（去质量化）**：`X` 单位图 +
unitless 封闭给 bin 非空；有全比较则行非空，否则
精确落入纸稿无全比较直接打包支（决策点，见文件头）。 -/
theorem rowY_or_noFullComparisonX (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hRY : PureTopR Y)
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = p ^ 2 * q * r)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y) :
    (∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b) ∨
    (∀ x ∈ X, ∀ x' ∈ X, lowP x ≠ lowP x' →
      lowQ x ≠ lowQ x' → lowR x = lowR x' →
      topR x = topR x') := by
  classical
  obtain ⟨y₁, hy₁, hy₁s, hy₁b⟩ :=
    binY_nonempty_of_graphX hp hq hr hpq hpr hqr hs hPX
      hcard hgraphX hslt hb hshift
  by_cases htop : topP y₁ = i₀
  · exact Or.inl ⟨y₁, hy₁, hy₁s, htop, hy₁b⟩
  · by_cases hfull : ∃ x ∈ X, ∃ x' ∈ X, lowP x ≠ lowP x' ∧
        lowQ x ≠ lowQ x' ∧ lowR x = lowR x' ∧
        topR x ≠ topR x'
    · obtain ⟨x, hx, x', hx', hP, hQ, hR, htop'⟩ := hfull
      exact Or.inl (rowY_of_occupied_and_fullComparison hp
        hq hr hpq hpr hqr hs hRY hnQY hcard hslt hb hi₀
        hshift hy₁ hy₁s hy₁b htop hx hx' hP hQ hR htop')
    · refine Or.inr (fun x hx x' hx' hP hQ hR => ?_)
      by_contra htop'
      exact hfull ⟨x, hx, x', hx', hP, hQ, hR, htop'⟩

/-- **大岸 `X` 行路由（镜像，去质量化）**。 -/
theorem rowX_or_noFullComparisonY (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hcard : X.card = p ^ 2 * q * r)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X) :
    (∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ) ∨
    (∀ y ∈ Y, ∀ y' ∈ Y, lowP y ≠ lowP y' →
      lowR y ≠ lowR y' → lowQ y = lowQ y' →
      topQ y = topQ y') := by
  classical
  obtain ⟨x₁, hx₁, hx₁u, hx₁δ⟩ :=
    binX_nonempty_of_graphY hp hq hr hpq hpr hqr hs hPY
      hcard hgraphY hu hδ hshift
  by_cases htop : topP x₁ = i₀
  · exact Or.inl ⟨x₁, hx₁, hx₁u, htop, hx₁δ⟩
  · by_cases hfull : ∃ y ∈ Y, ∃ y' ∈ Y, lowP y ≠ lowP y' ∧
        lowR y ≠ lowR y' ∧ lowQ y = lowQ y' ∧
        topQ y ≠ topQ y'
    · obtain ⟨y, hy, y', hy', hP, hR, hQ, htop'⟩ := hfull
      exact Or.inl (rowX_of_occupied_and_fullComparison hp
        hq hr hpq hpr hqr hs hQX hnRX hcard hu hδ hi₀
        hshift hx₁ hx₁u hx₁δ htop hy hy' hP hR hQ htop')
    · refine Or.inr (fun y hy y' hy' hP hR hQ => ?_)
      by_contra htop'
      exact hfull ⟨y, hy, y', hy', hP, hR, hQ, htop'⟩

/-! ## 6. 周期图册去质量化 + CrossAnchor 交叉侧接回 -/

/-- **`Y` 周期图册（去质量化）**：`PeriodR Y` + `X`
单位图 + 全比较 ⇒ 每片图册形，无大小序、无质量输入。 -/
theorem atlasY_of_periodR_graphX_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hRY : PureTopR Y)
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = p ^ 2 * q * r)
    (hper : PeriodR Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hQ : lowQ x ≠ lowQ x')
    (hR : lowR x = lowR x') (htop : topR x ≠ topR x') :
    ∀ s < p, AtlasSliceY Y s := by
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  intro s hslt
  refine SquareBatch11A.atlasSliceY_of_shiftR_row hp hq hr
    hslt (fun y hy _ t ht => hper y hy t ht)
    (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt)
    (fun i hi b hb => ?_)
  obtain ⟨y₁, hy₁, hy₁s, hy₁b⟩ :=
    binY_nonempty_of_graphX hp hq hr hpq hpr hqr hs hPX
      hcard hgraphX hslt hb
      (fun y hy _ t ht => hper y hy t ht)
  by_cases htopi : topP y₁ = i
  · exact ⟨y₁, hy₁, hy₁s, htopi, hy₁b⟩
  · exact rowY_of_occupied_and_fullComparison hp hq hr
      hpq hpr hqr hs hRY hnQY hcard hslt hb hi
      (fun y hy _ t ht => hper y hy t ht)
      hy₁ hy₁s hy₁b htopi hx hx' hP hQ hR htop

/-- **`X` 周期图册（镜像，去质量化）**。 -/
theorem atlasX_of_periodQ_graphY_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hcard : X.card = p ^ 2 * q * r)
    (hper : PeriodQ X)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hR : lowR y ≠ lowR y')
    (hQ : lowQ y = lowQ y') (htop : topQ y ≠ topQ y') :
    ∀ u < p, AtlasSliceX X u := by
  intro u hu
  refine SquareBatch11A.atlasSliceX_of_shiftQ_row hp hq hr
    hu (fun x hx _ j hj => hper x hx j hj)
    (slice_mass_eq_of_card hp hs hPY hcard hu)
    (fun i hi δ hδ => ?_)
  obtain ⟨x₁, hx₁, hx₁u, hx₁δ⟩ :=
    binX_nonempty_of_graphY hp hq hr hpq hpr hqr hs hPY
      hcard hgraphY hu hδ
      (fun x hx _ j hj => hper x hx j hj)
  by_cases htopi : topP x₁ = i
  · exact ⟨x₁, hx₁, hx₁u, htopi, hx₁δ⟩
  · exact rowX_of_occupied_and_fullComparison hp hq hr
      hpq hpr hqr hs hQX hnRX hcard hu hδ hi
      (fun x hx _ j hj => hper x hx j hj)
      hx₁ hx₁u hx₁δ htopi hy hy' hP hR hQ htop

/-- **`CrossAnchor Y ⇒ PeriodQ X`**（7A 加性本体 +
5A 加性⇒周期接回，交叉侧图册缺席情形的周期来源）。 -/
theorem periodQ_X_of_crossAnchorY (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcross : CrossAnchor Y) : PeriodQ X := by
  obtain ⟨-, haddX⟩ := SquareBatch7A.unitAdditiveSupply215_proved hp hq
    hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY hnRX hnQY
  exact periodQ_of_unitBinAdditive hp hq hr hLUx hnRX
    (haddX hcross)

/-- **`CrossAnchor X ⇒ PeriodR Y`（镜像）**。 -/
theorem periodR_Y_of_crossAnchorX (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcross : CrossAnchor X) : PeriodR Y := by
  obtain ⟨haddY, -⟩ := SquareBatch7A.unitAdditiveSupply215_proved hp hq
    hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY hnRX hnQY
  exact periodR_of_unitBinAdditive hp hq hr hLUy hnQY
    (haddY hcross)

/-- **交叉侧图册（`CrossAnchor Y` + `PeriodR Y` +
全比较）**：交叉锚给对岸周期，锚 + 周期给单位图，
再走去质量化周期图册。 -/
theorem atlasY_of_crossAnchorY_periodR_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncX : NoCrossAnchor X) (hcross : CrossAnchor Y)
    (hper : PeriodR Y)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hQ : lowQ x ≠ lowQ x')
    (hR : lowR x = lowR x') (htop : topR x ≠ topR x') :
    ∀ s < p, AtlasSliceY Y s :=
  atlasY_of_periodR_graphX_fullComparison hp hq hr hpq hpr
    hqr hs hPX hRY hnQY hcard hper
    (exists_unitGraphX_of_periodQ hp.pos hq.pos hr.pos hncX
      (periodQ_X_of_crossAnchorY hp hq hr hpq hpr hqr hs
        hLUx hLUy hPX hPY hQX hRY hnRX hnQY hcross))
    hx hx' hP hQ hR htop

/-- **交叉侧图册（镜像，`CrossAnchor X` + `PeriodQ X`
+ 全比较）**。 -/
theorem atlasX_of_crossAnchorX_periodQ_fullComparison
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncY : NoCrossAnchor Y) (hcross : CrossAnchor X)
    (hper : PeriodQ X)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hR : lowR y ≠ lowR y')
    (hQ : lowQ y = lowQ y') (htop : topQ y ≠ topQ y') :
    ∀ u < p, AtlasSliceX X u :=
  atlasX_of_periodQ_graphY_fullComparison hp hq hr hpq hpr
    hqr hs hPY hQX hnRX hcard hper
    (exists_unitGraphY_of_periodR hp.pos hq.pos hr.pos hncY
      (periodR_Y_of_crossAnchorX hp hq hr hpq hpr hqr hs
        hLUx hLUy hPX hPY hQX hRY hnRX hnQY hcross))
    hy hy' hP hR hQ htop

/-! ## 7. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2 < q = 3 < r = 5`）：空行排除在
具体素数真调用（假设为原上下文形状）。 -/
theorem example_binY_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hcard : X.card = 2 ^ 2 * 3 * 5)
    (hgraphX : ∃ u < 2, ∃ b₀ < 3, ∃ c₀ < 5, ∀ j < 3,
      ∃ t < 5, foldWeight X u
        (((b₀ + 3 * j : ℕ) : ZMod (3 ^ 2)),
          ((c₀ + 5 * t : ℕ) : ZMod (5 ^ 2))) = 1)
    {s b : ℕ} (hslt : s < 2) (hb : b < 3)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < 5,
      shiftTopR y t ∈ Y) :
    ∃ y ∈ Y, lowP y = s ∧ lowQ y = b :=
  binY_nonempty_of_graphX (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hPX hcard hgraphX hslt hb hshift

/-- 例：大岸行路由真调用（行或无全比较打包支，
原签名形状不改，顶层仍条件）。 -/
theorem example_rowY_or_noFull_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hRY : PureTopR Y)
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = 2 ^ 2 * 3 * 5)
    (hgraphX : ∃ u < 2, ∃ b₀ < 3, ∃ c₀ < 5, ∀ j < 3,
      ∃ t < 5, foldWeight X u
        (((b₀ + 3 * j : ℕ) : ZMod (3 ^ 2)),
          ((c₀ + 5 * t : ℕ) : ZMod (5 ^ 2))) = 1)
    {s b i₀ : ℕ} (hslt : s < 2) (hb : b < 3) (hi₀ : i₀ < 2)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < 5,
      shiftTopR y t ∈ Y) :
    (∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b) ∨
    (∀ x ∈ X, ∀ x' ∈ X, lowP x ≠ lowP x' →
      lowQ x ≠ lowQ x' → lowR x = lowR x' →
      topR x = topR x') :=
  rowY_or_noFullComparisonX (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hPX hRY hnQY hcard hgraphX hslt hb hi₀ hshift

/-- 例：原签名路由真消费（两原签名仍为条件输入，
本批不冒充解除；残余见文件头决策点）。 -/
theorem example_routing60
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  example_routing59 hS3 hCross

#check @additive_of_mixed_moment_eq_zero_gen
#check @lamY
#check @sum_foldCount_binY
#check @foldMoment_top_freq_eq_sum_lamY
#check @dvd_card_binY_of_shift
#check @exists_lamY_eq_nat_div
#check @sum_lamY
#check @mkCoord_sub
#check @exists_graph_pair
#check @binY_nonempty_of_graphX
#check @binX_nonempty_of_graphY
#check @rowY_or_noFullComparisonX
#check @rowX_or_noFullComparisonY
#check @atlasY_of_periodR_graphX_fullComparison
#check @atlasX_of_periodQ_graphY_fullComparison
#check @periodQ_X_of_crossAnchorY
#check @periodR_Y_of_crossAnchorX
#check @atlasY_of_crossAnchorY_periodR_fullComparison
#check @atlasX_of_crossAnchorX_periodQ_fullComparison
#check @example_binY_235
#check @example_rowY_or_noFull_235
#check @example_routing60

#print axioms additive_of_mixed_moment_eq_zero_gen
#print axioms sum_foldCount_binY
#print axioms foldMoment_top_freq_eq_sum_lamY
#print axioms dvd_card_binY_of_shift
#print axioms exists_lamY_eq_nat_div
#print axioms sum_lamY
#print axioms mkCoord_sub
#print axioms exists_graph_pair
#print axioms binY_nonempty_of_graphX
#print axioms binX_nonempty_of_graphY
#print axioms rowY_or_noFullComparisonX
#print axioms rowX_or_noFullComparisonY
#print axioms atlasY_of_periodR_graphX_fullComparison
#print axioms atlasX_of_periodQ_graphY_fullComparison
#print axioms periodQ_X_of_crossAnchorY
#print axioms periodR_Y_of_crossAnchorX
#print axioms atlasY_of_crossAnchorY_periodR_fullComparison
#print axioms atlasX_of_crossAnchorX_periodQ_fullComparison
#print axioms example_binY_235
#print axioms example_rowY_or_noFull_235
#print axioms example_routing60

end PaqBRC.SquareBatch60B1
