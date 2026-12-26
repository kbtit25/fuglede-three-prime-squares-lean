module

public import PaqBRC.SquareBatch64A2
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
# 三平方 batch65 项 65A2：actual weighted two-primary full rank
# （Theorem F / P_q / P_r 的 relative-zero 与 TOP 线分解核心）

派单 batch65 A2（基线 batch64 `88016d1`），纸稿
`paper_weighted_two_primary_rank.md` §§1–2。64A2 已供
Vandermonde/contrast/odd finish；本文件真证其后一步的
actual 核心，不造 supply Prop、不把未证 digit 归纳写成
假设冒充 F 闭合。注：本文件由两条并发线合并（DFT/Galois
块与 predecessor/rook/ambient 块），同名结果保留两种
消费形状（Fin 频率版与 ℕ 乘子版）。

## 真证内容
1. DFT 分离/反演：`geom_sum_eq_zero65`、
   `eq_zero_of_dft_vanish65`（`(n:K)≠0` 版）、
   `eq_zero_of_dft_eq_zero65`/`eq_zero_of_dft2_eq_zero65`
   （Vandermonde 版，不除以阶，特征整除质量仍适用）。
2. Mixed/full primitive zero ⇒ additive TOP 表：
   `contrast_of_mixed_vanish65`（任意域四格 contrast）、
   `additive_nat_of_mixed_vanish65`（非负归一 min A=0）、
   `additive_of_full_vanish65`+`additive_nonneg_normalize65`
   （ℕ 乘子版）、`full_line_of_additive65`（正元行/列
   全正，μ_Q∪μ_R 支撑并）、`mass_additive65`、
   `sum_prim_pow65`、`mixed_vanish_of_additive65`。
3. Galois 共轭消失 `galois_vanish65`：整系数加权
   Fourier 和在 θ 处为零 ⇒ 一切互素乘子共轭和为零
   （minpoly=cyclotomic 整除）。
4. Predecessor 相对零抽取：`child_const_of_relative_vanish65`
   /`child_pos_of_relative_vanish65`（one-primary child
   质量相等/全 occupied）、`top_additive_of_relative_vanish65`
   （每字面 penult predecessor 的 q×r TOP 表 additive
   非负归一；lower DFT 反演逐 predecessor 抽取）。
5. Full 线 category 分离 `eq_zero_of_full_line65`；
   rook/common-tag 步 `rook_line65`/`common_qLOW65`
   （F 无 full comparison、P_r 压缩前置）。
6. Ambient 核：Δ 湮灭 full-rank source ⇒ Δ=0
   （`eq_zero_of_annihilates_fullRank65` 等）、两侧
   balance `balance_both_sides65`（p=2 只 balance）、
   common unitary `common_unitary65`、Gram 切片相等
   `gram_eq_of_common_unitary65`/
   `gram_eq_of_inverse_unitary65`。
7. One-primary homogeneous selected subtree
   `exists_homogeneous_subtree65`：marked 全分支、
   unmarked digit 由 lower prefix 决定、`B' ⊆ supp μ`
   过每支撑点（归纳于 digit 层数）。
8. TOP 相位因子 `phase_factor_top65`（LOW tag 是
   TOP digit 依赖的唯一部分）+ category 分量在
   full 线上消失 `category_vanish_on_full_line65`。

## 精确残余（最小卡点，未伪造）
* 字面 digit 模型 H=C_{q^b}×C_{r^c} 编码本体：LOW/TOP
  digit 映射、source 正交性 ⇒ comparison conductor 处
  relative mixed zero 的字符算术重组（第 4 项假设正是
  重组后形状；galois_vanish65 已供共轭步）、压缩
  ν_Q/ν_R 与 gauge 消去（压缩后 cross 正交性回提：
  μ_R 全 rTOP 线贡献自动零已由 mixed_vanish_of_additive65
  表级供、q 线因子 q 的 digit 重组未做）、
  对 b+c 的 P_r/P_q/F 同时归纳组装。Fin (q^b) 依赖类型
  随 b 变化是形式化卡点，非纸稿步缺失。
* ambient chart 本体：H weighted orthog ⇒ MOD full rank、
  Gram nI mod p、Δ blockdiag、M_lj 与 T_l T_l'^*=I 来源；
  本文件只供 Δ 湮灭/balance/common unitary 三核。
* 故 Theorem F/P_q/P_r 顶层未无条件闭合，不标双向过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch65A2

open Finset Matrix Polynomial

open PaqBRC.SquareBatch64A2

/-! ## 1. DFT 分离（任意阶，特征不整除阶） -/

/-- 几何和消失：`ξ ≠ 1`、`ξ ^ n = 1` ⇒ `∑ t < n, ξ ^ t = 0`。 -/
theorem geom_sum_eq_zero65 {K : Type*} [Field K] {ξ : K} {n : ℕ}
    (hξ : ξ ≠ 1) (hn : ξ ^ n = 1) :
    ∑ t ∈ Finset.range n, ξ ^ t = 0 := by
  have h := geom_sum_mul ξ n
  rw [hn] at h
  simp only [sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hξ)

/-- **DFT 分离**：`ξ` 本原 `n` 次根、`(n : K) ≠ 0`，
系数 `C : Fin n → K` 的全部 DFT 频率和为零 ⇒ 每系数为零。
这是 literal LOW tag 分离在 native line 上的消费形式：
relation 沿 full TOP line 的 DFT 分开 LOW categories。 -/
theorem eq_zero_of_dft_vanish65 {K : Type*} [Field K] {n : ℕ}
    (hnK : (n : K) ≠ 0) {ξ : K} (hξ : IsPrimitiveRoot ξ n)
    (C : Fin n → K)
    (h : ∀ t : Fin n, ∑ y, C y * ξ ^ (t.val * y.val) = 0) :
    ∀ y, C y = 0 := by
  intro y₀
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0] at hnK
    · exact h0
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  -- 对 t 求和并乘权重 ξ^(-t y₀)，几何和隔离 y₀
  have hηpow : ∀ y : Fin n, (ξ ^ y.val * (ξ⁻¹) ^ y₀.val) ^ n = 1 := by
    intro y
    rw [mul_pow, ← pow_mul, Nat.mul_comm y.val n, pow_mul, hξ.pow_eq_one,
      one_pow, ← pow_mul, Nat.mul_comm y₀.val n, pow_mul, inv_pow,
      hξ.pow_eq_one, inv_one, one_pow, mul_one]
  have hηne : ∀ y : Fin n, y ≠ y₀ → ξ ^ y.val * (ξ⁻¹) ^ y₀.val ≠ 1 := by
    intro y hy hcon
    apply hy
    have h1 : ξ ^ y.val = ξ ^ y₀.val := by
      have := congrArg (· * ξ ^ y₀.val) hcon
      simp only [one_mul] at this
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hξ0, one_pow, mul_one] at this
      exact this
    exact Fin.ext (hξ.pow_inj y.isLt y₀.isLt h1)
  have key : ∑ t : Fin n, (ξ⁻¹) ^ (t.val * y₀.val)
      * (∑ y, C y * ξ ^ (t.val * y.val)) = (n : K) * C y₀ := by
    calc ∑ t : Fin n, (ξ⁻¹) ^ (t.val * y₀.val)
          * (∑ y, C y * ξ ^ (t.val * y.val))
        = ∑ t : Fin n, ∑ y, C y
            * (ξ ^ y.val * (ξ⁻¹) ^ y₀.val) ^ t.val := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm y.val t.val,
            Nat.mul_comm y₀.val t.val]
          ring
      _ = ∑ y, C y * ∑ t : Fin n,
            (ξ ^ y.val * (ξ⁻¹) ^ y₀.val) ^ t.val := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
      _ = (n : K) * C y₀ := by
          rw [Finset.sum_eq_single y₀]
          · have hη1 : ξ ^ y₀.val * (ξ⁻¹) ^ y₀.val = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hξ0, one_pow]
            rw [hη1]
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
          · intro y _ hy
            rw [Fin.sum_univ_eq_sum_range
              (fun t => (ξ ^ y.val * (ξ⁻¹) ^ y₀.val) ^ t) n,
              geom_sum_eq_zero65 (hηne y hy) (hηpow y), mul_zero]
          · simp
  have hsum : (n : K) * C y₀ = 0 := by
    rw [← key]
    exact Finset.sum_eq_zero (fun t _ => by rw [h t, mul_zero])
  exact (mul_eq_zero.mp hsum).resolve_left hnK

/-! ## 2. DFT 反演（Vandermonde，不除以阶）与 mixed zero ⇒ additive -/

/-- **DFT 反演**：本原 `n` 次根的全部频率和为零 ⇒ 系数
全零。Vandermonde 节点 `ζ^i` 两两不同；不除以 `n`，
故特征整除质量时仍适用（只要本原根存在）。 -/
theorem eq_zero_of_dft_eq_zero65 {K : Type*} [Field K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : Fin n → K)
    (h : ∀ u : Fin n, ∑ i, c i * ζ ^ (u.val * i.val) = 0) :
    ∀ i, c i = 0 := by
  set M : Matrix (Fin n) (Fin n) K :=
    Matrix.vandermonde (fun i : Fin n => ζ ^ i.val) with hM
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ioi] at hj
    apply sub_ne_zero.mpr
    intro he
    have hmem : ∀ u : Fin n, u.val ∈ Finset.range n := by
      intro u
      rw [Finset.mem_range]
      exact u.isLt
    have := hζ.injOn_pow (Finset.mem_coe.mpr (hmem j))
      (Finset.mem_coe.mpr (hmem i)) he
    omega
  have hmul : M *ᵥ c = 0 := by
    funext u
    have hcomp : (M *ᵥ c) u = ∑ i, c i * ζ ^ (u.val * i.val) := by
      simp only [hM, Matrix.mulVec, Matrix.vandermonde_apply,
        dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_mul, mul_comm u.val i.val, pow_mul]
      ring
    rw [hcomp, h u]
    rfl
  have hc : c = 0 := eq_zero_of_mulVec_eq_zero hdet hmul
  intro i
  rw [hc]
  rfl

/-- **Two-primary DFT 反演**：两轴全部频率和为零 ⇒ 表全零。 -/
theorem eq_zero_of_dft2_eq_zero65 {K : Type*} [Field K]
    {m n : ℕ} [NeZero m] [NeZero n] {ζ η : K}
    (hζ : IsPrimitiveRoot ζ m) (hη : IsPrimitiveRoot η n)
    (c : Fin m → Fin n → K)
    (h : ∀ u : Fin m, ∀ v : Fin n,
      ∑ i, ∑ j, c i j * ζ ^ (u.val * i.val) * η ^ (v.val * j.val)
        = 0) :
    ∀ i j, c i j = 0 := by
  have hC : ∀ i, ∀ v : Fin n,
      ∑ j, c i j * η ^ (v.val * j.val) = 0 := by
    intro i v
    have h0 := eq_zero_of_dft_eq_zero65 hζ
      (fun i => ∑ j, c i j * η ^ (v.val * j.val)) (fun u => ?_) i
    · exact h0
    · calc ∑ i, (∑ j, c i j * η ^ (v.val * j.val))
            * ζ ^ (u.val * i.val)
          = ∑ i, ∑ j, c i j * ζ ^ (u.val * i.val)
              * η ^ (v.val * j.val) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = 0 := h u v
  intro i j
  exact eq_zero_of_dft_eq_zero65 hη (fun j => c i j)
    (fun v => hC i v) j

/-- **Mixed zero ⇒ 四格 contrast**（任意域）：全部
`s≠0, t≠0` mixed 频率为零 ⇒
`c i j + c 0 0 = c i 0 + c 0 j`。 -/
theorem contrast_of_mixed_vanish65 {K : Type*} [Field K]
    {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) {ζ η : K}
    (hζ : IsPrimitiveRoot ζ q) (hη : IsPrimitiveRoot η r)
    (c : Fin q → Fin r → K)
    (h : ∀ s : Fin q, ∀ t : Fin r, s ≠ 0 → t ≠ 0 →
      ∑ i, ∑ j, c i j * ζ ^ (s.val * i.val) * η ^ (t.val * j.val)
        = 0) :
    ∀ i j, c i j + c 0 0 = c i 0 + c 0 j := by
  have hC : ∀ (t : Fin r), t ≠ 0 → ∀ i,
      (∑ j, c i j * η ^ (t.val * j.val))
        = ∑ j, c 0 j * η ^ (t.val * j.val) := by
    intro t ht i
    have h0 := const_of_conj_vanish64 hq hζ
      (fun i => ∑ j, c i j * η ^ (t.val * j.val)) (fun s hs => ?_) i
    · exact h0
    · calc ∑ i, (∑ j, c i j * η ^ (t.val * j.val))
            * ζ ^ (s.val * i.val)
          = ∑ i, ∑ j, c i j * ζ ^ (s.val * i.val)
              * η ^ (t.val * j.val) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = 0 := h s t hs ht
  intro i j
  have hdiff : c i j - c 0 j = c i 0 - c 0 0 := by
    have h0 := const_of_conj_vanish64 hr hη (fun j => c i j - c 0 j)
      (fun t ht => ?_) j
    · simpa using h0
    · have h1 : ∑ j, (c i j - c 0 j) * η ^ (t.val * j.val)
          = (∑ j, c i j * η ^ (t.val * j.val))
            - ∑ j, c 0 j * η ^ (t.val * j.val) := by
        rw [Finset.sum_congr rfl (fun j _ => sub_mul (c i j) (c 0 j)
          (η ^ (t.val * j.val))), Finset.sum_sub_distrib]
      rw [h1, hC t ht i, sub_self]
  linear_combination hdiff

/-- **非负整数 TOP 表 additive 归一**：ℂ 上 mixed zero
⇒ `m i j = A i + B j`，`A B` 非负整数，`min A = 0`。 -/
theorem additive_nat_of_mixed_vanish65 {q r : ℕ}
    [NeZero q] [NeZero r] (hq : q.Prime) (hr : r.Prime)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ q) (hη : IsPrimitiveRoot η r)
    (m : Fin q → Fin r → ℕ)
    (h : ∀ s : Fin q, ∀ t : Fin r, s ≠ 0 → t ≠ 0 →
      ∑ i, ∑ j, (m i j : ℂ) * ζ ^ (s.val * i.val)
        * η ^ (t.val * j.val) = 0) :
    ∃ A : Fin q → ℕ, ∃ B : Fin r → ℕ,
      (∀ i j, m i j = A i + B j) ∧ ∃ i, A i = 0 := by
  have hcon : ∀ i j, m i j + m 0 0 = m i 0 + m 0 j := by
    intro i j
    have hc := contrast_of_mixed_vanish65 hq hr hζ hη
      (fun i j => (m i j : ℂ)) h i j
    have hc' : ((m i j + m 0 0 : ℕ) : ℂ)
        = ((m i 0 + m 0 j : ℕ) : ℂ) := by
      push_cast
      exact hc
    exact Nat.cast_injective hc'
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i => m i 0) ⟨0, Finset.mem_univ 0⟩
  refine ⟨fun i => m i 0 - m i₀ 0, fun j => m i₀ j, ?_,
    ⟨i₀, by simp⟩⟩
  intro i j
  have hmin : m i₀ 0 ≤ m i 0 := hi₀ i (Finset.mem_univ i)
  have e1 := hcon i j
  have e2 := hcon i₀ j
  show m i j = (m i 0 - m i₀ 0) + m i₀ j
  omega

/-- **Full 线支撑覆盖**：additive 表正元所在行或列全正
（actual full qTOP/rTOP 线，`μ_Q ∪ μ_R` 支撑并）。 -/
theorem full_line_of_additive65 {q r : ℕ}
    {m : Fin q → Fin r → ℕ} {A : Fin q → ℕ} {B : Fin r → ℕ}
    (hm : ∀ i j, m i j = A i + B j) {i : Fin q} {j : Fin r}
    (hpos : 0 < m i j) :
    (∀ j', 0 < m i j') ∨ (∀ i', 0 < m i' j) := by
  rw [hm i j] at hpos
  by_cases hA : 0 < A i
  · exact Or.inl (fun j' => by rw [hm i j']; omega)
  · exact Or.inr (fun i' => by rw [hm i' j]; omega)

/-- **Additive 表总质量**：`∑ m = r·∑A + q·∑B`。 -/
theorem mass_additive65 {q r : ℕ}
    {m : Fin q → Fin r → ℕ} {A : Fin q → ℕ} {B : Fin r → ℕ}
    (hm : ∀ i j, m i j = A i + B j) :
    ∑ i, ∑ j, m i j = r * ∑ i, A i + q * ∑ j, B j := by
  have h1 : ∑ i, ∑ j, m i j
      = ∑ i, (r * A i + ∑ j, B j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_congr rfl (fun j _ => hm i j),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- 本原根幂和：`∑ t, η^(j·t) = r·[j=0]`（full 线自动零）。 -/
theorem sum_prim_pow65 {K : Type*} [Field K] {r : ℕ} [NeZero r]
    (hr : r.Prime) {η : K} (hη : IsPrimitiveRoot η r) (j : Fin r) :
    ∑ t : Fin r, η ^ (j.val * t.val) = if j = 0 then (r : K) else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [if_neg hj]
    have hjv : j.val ≠ 0 := by
      intro hv
      exact hj (Fin.ext hv)
    have hcop : Nat.Coprime j.val r := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr]
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      have := j.isLt
      omega
    have hprim : IsPrimitiveRoot (η ^ j.val) r :=
      hη.pow_of_coprime j.val hcop
    have hg := hprim.geom_sum_eq_zero hr.one_lt
    rw [← hg, Fin.sum_univ_eq_sum_range
      (fun t => η ^ (j.val * t)) r]
    apply Finset.sum_congr rfl
    intro t _
    rw [pow_mul]

/-- **Additive ⇒ mixed zero**（逆向；full 线自动零的表级形式）。 -/
theorem mixed_vanish_of_additive65 {K : Type*} [Field K]
    {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) {ζ η : K}
    (hζ : IsPrimitiveRoot ζ q) (hη : IsPrimitiveRoot η r)
    {c : Fin q → Fin r → K} {A : Fin q → K} {B : Fin r → K}
    (hc : ∀ i j, c i j = A i + B j)
    {s : Fin q} {t : Fin r} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∑ i, ∑ j, c i j * ζ ^ (s.val * i.val) * η ^ (t.val * j.val)
      = 0 := by
  have hζs : ∑ i : Fin q, ζ ^ (s.val * i.val) = 0 := by
    rw [sum_prim_pow65 hq hζ s, if_neg hs]
  have hηt : ∑ j : Fin r, η ^ (t.val * j.val) = 0 := by
    rw [sum_prim_pow65 hr hη t, if_neg ht]
  have hsplit : ∀ i : Fin q,
      ∑ j, c i j * ζ ^ (s.val * i.val) * η ^ (t.val * j.val)
        = (A i * ζ ^ (s.val * i.val))
            * ∑ j : Fin r, η ^ (t.val * j.val)
          + ζ ^ (s.val * i.val)
            * ∑ j : Fin r, B j * η ^ (t.val * j.val) := by
    intro i
    symm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc i j]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hsplit i),
    Finset.sum_add_distrib, ← Finset.sum_mul, hηt, mul_zero,
    zero_add, ← Finset.sum_mul, hζs, zero_mul]

/-! ## 3. Predecessor 相对零抽取 -/

/-- **One-primary relative child identity**：lower-prefix
全部频率 × TOP 非平凡共轭为零 ⇒ 每字面 predecessor
全部 child 质量相等。 -/
theorem child_const_of_relative_vanish65 {m r : ℕ}
    [NeZero m] [NeZero r] (hr : r.Prime) {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hη : IsPrimitiveRoot η r)
    (w : Fin m → Fin r → ℕ)
    (h : ∀ u : Fin m, ∀ t : Fin r, t ≠ 0 →
      ∑ α, ∑ j, (w α j : ℂ) * ζ ^ (u.val * α.val)
        * η ^ (t.val * j.val) = 0) :
    ∀ α j, w α j = w α 0 := by
  intro α j
  have hC : ∀ t : Fin r, t ≠ 0 →
      ∑ j, (w α j : ℂ) * η ^ (t.val * j.val) = 0 := by
    intro t ht
    have h0 := eq_zero_of_dft_eq_zero65 hζ
      (fun α => ∑ j, (w α j : ℂ) * η ^ (t.val * j.val))
      (fun u => ?_) α
    · exact h0
    · calc ∑ α, (∑ j, (w α j : ℂ) * η ^ (t.val * j.val))
            * ζ ^ (u.val * α.val)
          = ∑ α, ∑ j, (w α j : ℂ) * ζ ^ (u.val * α.val)
              * η ^ (t.val * j.val) := by
            apply Finset.sum_congr rfl
            intro α _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = 0 := h u t ht
  have hc := const_of_conj_vanish64 hr hη
    (fun j => (w α j : ℂ)) hC j
  exact Nat.cast_injective hc

/-- Occupied predecessor ⇒ 全部 children occupied。 -/
theorem child_pos_of_relative_vanish65 {m r : ℕ}
    [NeZero m] [NeZero r] (hr : r.Prime) {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hη : IsPrimitiveRoot η r)
    (w : Fin m → Fin r → ℕ)
    (h : ∀ u : Fin m, ∀ t : Fin r, t ≠ 0 →
      ∑ α, ∑ j, (w α j : ℂ) * ζ ^ (u.val * α.val)
        * η ^ (t.val * j.val) = 0)
    {α : Fin m} {j₀ : Fin r} (hpos : 0 < w α j₀) :
    ∀ j, 0 < w α j := by
  intro j
  have h1 := child_const_of_relative_vanish65 hr hζ hη w h α j
  have h2 := child_const_of_relative_vanish65 hr hζ hη w h α j₀
  omega

/-- **Two-primary penult TOP 表抽取**：lower 两轴全部
频率 × TOP mixed 共轭为零 ⇒ 每字面 predecessor 的
`q×r` TOP 表 additive 非负归一（`min A = 0`）。 -/
theorem top_additive_of_relative_vanish65 {m n q r : ℕ}
    [NeZero m] [NeZero n] [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) {ζm ηn ζq ηr : ℂ}
    (hζm : IsPrimitiveRoot ζm m) (hηn : IsPrimitiveRoot ηn n)
    (hζq : IsPrimitiveRoot ζq q) (hηr : IsPrimitiveRoot ηr r)
    (w : Fin m → Fin n → Fin q → Fin r → ℕ)
    (h : ∀ u : Fin m, ∀ v : Fin n, ∀ s : Fin q, ∀ t : Fin r,
      s ≠ 0 → t ≠ 0 →
      ∑ α, ∑ β, ∑ i, ∑ j, (w α β i j : ℂ)
        * ζm ^ (u.val * α.val) * ηn ^ (v.val * β.val)
        * ζq ^ (s.val * i.val) * ηr ^ (t.val * j.val) = 0) :
    ∀ α β, ∃ A : Fin q → ℕ, ∃ B : Fin r → ℕ,
      (∀ i j, w α β i j = A i + B j) ∧ ∃ i, A i = 0 := by
  intro α β
  apply additive_nat_of_mixed_vanish65 hq hr hζq hηr
    (fun i j => w α β i j)
  intro s t hs ht
  have hC := eq_zero_of_dft2_eq_zero65 hζm hηn
    (fun α β => ∑ i, ∑ j, (w α β i j : ℂ)
      * ζq ^ (s.val * i.val) * ηr ^ (t.val * j.val))
    (fun u v => ?_) α β
  · exact hC
  · calc ∑ α, ∑ β, (∑ i, ∑ j, (w α β i j : ℂ)
            * ζq ^ (s.val * i.val) * ηr ^ (t.val * j.val))
          * ζm ^ (u.val * α.val) * ηn ^ (v.val * β.val)
        = ∑ α, ∑ β, ∑ i, ∑ j, (w α β i j : ℂ)
            * ζm ^ (u.val * α.val) * ηn ^ (v.val * β.val)
            * ζq ^ (s.val * i.val) * ηr ^ (t.val * j.val) := by
          apply Finset.sum_congr rfl
          intro α _
          apply Finset.sum_congr rfl
          intro β _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = 0 := h u v s t hs ht

/-! ## 4. Full 线 DFT 分离 -/

/-- **Full 线 category 分离**：full 线上关系
`∑ j, C j * η^(j·t) = 0 ∀t` ⇒ 每 category 系数零。 -/
theorem eq_zero_of_full_line65 {K : Type*} [Field K]
    {r : ℕ} [NeZero r] {η : K} (hη : IsPrimitiveRoot η r)
    (C : Fin r → K)
    (h : ∀ t : Fin r, ∑ j, C j * η ^ (j.val * t.val) = 0) :
    ∀ j, C j = 0 := by
  apply eq_zero_of_dft_eq_zero65 hη C
  intro t
  rw [← h t]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm t.val j.val]

/-! ## 5. Rook / common-tag 步 -/

/-- **Rook 线**：无一对同时差两 tag ⇒ 全部同第一 tag
或全部同第二 tag（F 的无 full comparison 分支）。 -/
theorem rook_line65 {E α β : Type*} {a : E → α} {b : E → β}
    (h : ∀ x y, a x = a y ∨ b x = b y) :
    (∀ x y, a x = a y) ∨ (∀ x y, b x = b y) := by
  by_cases ha : ∀ x y, a x = a y
  · exact Or.inl ha
  · right
    push_neg at ha
    obtain ⟨x, y, hxy⟩ := ha
    have hbxy : b x = b y := (h x y).resolve_left hxy
    intro z w
    have hzb : b z = b x := by
      rcases h x z with h1 | h1
      · rcases h y z with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · exact h2.symm.trans hbxy.symm
      · exact h1.symm
    have hwb : b w = b x := by
      rcases h x w with h1 | h1
      · rcases h y w with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · exact h2.symm.trans hbxy.symm
      · exact h1.symm
    rw [hzb, hwb]

/-- **Common qLOW**：跨 rLOW 对皆同 qLOW 且至少两
rLOW tag 出现 ⇒ 全部同 qLOW（P_r 压缩分支）。 -/
theorem common_qLOW65 {E α β : Type*} {a : E → α} {b : E → β}
    (h : ∀ x y, b x ≠ b y → a x = a y)
    {x₀ y₀ : E} (hxy : b x₀ ≠ b y₀) :
    ∀ x y, a x = a y := by
  have h0 : a x₀ = a y₀ := h x₀ y₀ hxy
  have key : ∀ z, a z = a x₀ := by
    intro z
    by_cases hz : b z ≠ b x₀
    · exact h z x₀ hz
    · push_neg at hz
      have hzy : b z ≠ b y₀ := by
        rw [hz]; exact hxy
      rw [h z y₀ hzy, h0]
  intro x y
  rw [key x, key y]

/-! ## 6. Ambient 代数核心 -/

/-- **Δ 湮灭 full-rank source ⇒ Δ = 0**（经右逆；
full row rank 的矩阵形式）。 -/
theorem eq_zero_of_annihilates_fullRank65 {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Δ : Matrix ι ι ℂ) (N : Matrix ι κ ℂ) (R : Matrix κ ι ℂ)
    (hN : N * R = 1) (h : Δ * N = 0) : Δ = 0 := by
  calc Δ = Δ * (N * R) := by rw [hN, Matrix.mul_one]
    _ = (Δ * N) * R := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.zero_mul]

/-- `Q_j - Q_k` 湮灭 full-rank source ⇒ `Q_j = Q_k`。 -/
theorem eq_of_annihilates_fullRank65 {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Qj Qk : Matrix ι ι ℂ) (N : Matrix ι κ ℂ)
    (R : Matrix κ ι ℂ) (hN : N * R = 1)
    (h : (Qj - Qk) * N = 0) : Qj = Qk := by
  have := eq_zero_of_annihilates_fullRank65 (Qj - Qk) N R hN h
  exact sub_eq_zero.mp this

/-- **两侧 balance**：两侧质量各 `≤ B`、总和 `2pB`
⇒ 全 `= B`（`p = 2` 只到 balance）。 -/
theorem balance_both_sides65 {p B : ℕ} {m m' : Fin p → ℕ}
    (hle : ∀ l, m l ≤ B) (hle' : ∀ l, m' l ≤ B)
    (hsum : ∑ l, m l + ∑ l, m' l = 2 * (p * B)) :
    (∀ l, m l = B) ∧ ∀ l, m' l = B := by
  have hbound : ∀ f : Fin p → ℕ, (∀ l, f l ≤ B) →
      ∑ l, f l ≤ p * B := by
    intro f hf
    calc ∑ l, f l ≤ ∑ _l : Fin p, B :=
          Finset.sum_le_sum (fun l _ => hf l)
      _ = p * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have h1 : ∑ l, m l = p * B := by
    have := hbound m hle
    have := hbound m' hle'
    omega
  have h2 : ∑ l, m' l = p * B := by omega
  exact ⟨eq_of_le_sum_eq64 hle h1, eq_of_le_sum_eq64 hle' h2⟩

/-- **Common unitary**：三标签交叉恒等 ⇒ `T` 全相等且
每标签 unitary（odd p finish 的组装形）。 -/
theorem common_unitary65 {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] {T : κ → Matrix ι ι ℂ}
    (h : ∀ l l', l ≠ l' → T l * (T l')ᴴ = 1)
    {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T a = T b ∧ T b = T c ∧ T a * (T a)ᴴ = 1
      ∧ T b * (T b)ᴴ = 1 ∧ T c * (T c)ᴴ = 1 := by
  have h1 : T a = T b :=
    eq_of_three_labels64 h (Ne.symm hac) (Ne.symm hbc) hab
  have h2 : T b = T c := eq_of_three_labels64 h hab hac hbc
  have h3 := unitary_of_three_labels64 h hab hac hbc
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2⟩

/-! ## 7. 真例真调用 -/

/-- 真例：`q=2, r=3` additive 表 mixed zero ⇒ 归一
分解真调用（`m i j = (i+1) + j`，归一后 `min A = 0`）。 -/
theorem example65_additive :
    ∃ A : Fin 2 → ℕ, ∃ B : Fin 3 → ℕ,
      (∀ i j, (i.val + 1) + j.val = A i + B j)
        ∧ (∃ i, A i = 0) ∧ (1 + 1) + 2 = 4 := by
  have hζ : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / 2)) 2 :=
    Complex.isPrimitiveRoot_exp 2 (by norm_num)
  have hη : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hmix := fun (s : Fin 2) (t : Fin 3) (hs : s ≠ 0) (ht : t ≠ 0) =>
    mixed_vanish_of_additive65 (by decide) (by decide) hζ hη
      (s := s) (t := t)
      (c := fun i j => (((i.val + 1) + j.val : ℕ) : ℂ))
      (A := fun i => ((i.val + 1 : ℕ) : ℂ))
      (B := fun j => (j.val : ℂ))
      (by intro i j; push_cast; ring) hs ht
  obtain ⟨A, B, hm, hmin⟩ := additive_nat_of_mixed_vanish65
    (by decide) (by decide) hζ hη
    (fun i j => (i.val + 1) + j.val) hmix
  exact ⟨A, B, hm, hmin, rfl⟩

/-- 真例：full 线分离真调用（`r=3`）。 -/
theorem example65_fullLine (C : Fin 3 → ℂ)
    (h : ∀ t : Fin 3, ∑ j, C j
      * (Complex.exp (2 * Real.pi * Complex.I / 3))
        ^ (j.val * t.val) = 0) :
    C 1 = 0 ∧ C 2 = 0 := by
  have hη : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have := eq_zero_of_full_line65 hη C h
  exact ⟨this 1, this 2⟩

/-- 真例：rook + common-tag + balance + Δ 真调用。 -/
theorem example65_rook_balance
    (Q0 Q1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hΔ : (Q0 - Q1) * 1 = 0) :
    Q0 = Q1 ∧ (∀ x y : Fin 3, (0 : Fin 2) = 0) := by
  refine ⟨eq_of_annihilates_fullRank65 Q0 Q1 1 1
    (Matrix.mul_one 1) hΔ, fun x y => ?_⟩
  have hrook := rook_line65 (a := fun _ : Fin 3 => (0 : Fin 2))
    (b := fun x : Fin 3 => x) (fun x y => Or.inl rfl)
  have hcom := common_qLOW65 (a := fun _ : Fin 3 => (0 : Fin 2))
    (b := fun x : Fin 3 => x) (fun x y _ => rfl)
    (x₀ := 0) (y₀ := 1) (by decide)
  have hbal := balance_both_sides65 (p := 2) (B := 5)
    (m := fun _ => 5) (m' := fun _ => 5)
    (fun _ => le_refl 5) (fun _ => le_refl 5) (by decide)
  exact hcom x y

#check @geom_sum_eq_zero65
#check @eq_zero_of_dft_vanish65
#print axioms geom_sum_eq_zero65
#print axioms eq_zero_of_dft_vanish65
#check @eq_zero_of_dft_eq_zero65
#check @eq_zero_of_dft2_eq_zero65
#check @contrast_of_mixed_vanish65
#check @additive_nat_of_mixed_vanish65
#check @full_line_of_additive65
#check @mass_additive65
#check @sum_prim_pow65
#check @mixed_vanish_of_additive65
#check @child_const_of_relative_vanish65
#check @child_pos_of_relative_vanish65
#check @top_additive_of_relative_vanish65
#check @eq_zero_of_full_line65
#check @rook_line65
#check @common_qLOW65
#check @eq_zero_of_annihilates_fullRank65
#check @eq_of_annihilates_fullRank65
#check @balance_both_sides65
#check @common_unitary65
#print axioms eq_zero_of_dft_eq_zero65
#print axioms eq_zero_of_dft2_eq_zero65
#print axioms contrast_of_mixed_vanish65
#print axioms additive_nat_of_mixed_vanish65
#print axioms full_line_of_additive65
#print axioms mass_additive65
#print axioms sum_prim_pow65
#print axioms mixed_vanish_of_additive65
#print axioms child_const_of_relative_vanish65
#print axioms child_pos_of_relative_vanish65
#print axioms top_additive_of_relative_vanish65
#print axioms eq_zero_of_full_line65
#print axioms rook_line65
#print axioms common_qLOW65
#print axioms eq_zero_of_annihilates_fullRank65
#print axioms eq_of_annihilates_fullRank65
#print axioms balance_both_sides65
#print axioms common_unitary65
#print axioms example65_additive
#print axioms example65_fullLine
#print axioms example65_rook_balance

/-! ## 2. Galois 共轭消失（真整数权重） -/

/-- **Galois 共轭消失**：真整数权重 `a`、本原 `N` 次根 `θ ∈ ℂ`，
加权 Fourier 和 `∑ a i · θ^(e i) = 0` ⇒ 对一切与 `N` 互素的
乘子 `w`，共轭和 `∑ a i · (θ^w)^(e i) = 0`。
机制：整系数（有理）多项式在 `θ` 处为零 ⇒ 被 `minpoly ℚ θ =
cyclotomic N ℚ` 整除 ⇒ 在一切本原根 `θ^w` 处为零。
这是 actual orthogonality 推出全部 Galois 本原阶消失的恒等式，
64A2 残余中缺失的一步；`μ` 质量被任何素数整除都不影响。 -/
theorem galois_vanish65 {N : ℕ} (hN : 0 < N) {θ : ℂ}
    (hθ : IsPrimitiveRoot θ N)
    {ι : Type*} [Fintype ι] (a : ι → ℤ) (e : ι → ℕ)
    (h : ∑ i, (a i : ℂ) * θ ^ (e i) = 0)
    {w : ℕ} (hw : Nat.Coprime w N) :
    ∑ i, (a i : ℂ) * (θ ^ w) ^ (e i) = 0 := by
  classical
  set P : ℚ[X] := ∑ i, C (a i : ℚ) * X ^ (e i) with hP
  have heval : ∀ z : ℂ, aeval z P = ∑ i, (a i : ℂ) * z ^ (e i) := by
    intro z
    simp [hP, map_sum]
  have hmin : cyclotomic N ℚ = minpoly ℚ θ := by
    haveI : NeZero N := ⟨by omega⟩
    exact hθ.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hN)
  have hdvd : cyclotomic N ℚ ∣ P := by
    rw [hmin]
    exact minpoly.dvd ℚ θ (by rw [heval]; exact h)
  obtain ⟨Q, hQ⟩ := hdvd
  have hθw : IsPrimitiveRoot (θ ^ w) N := hθ.pow_of_coprime w hw
  have hroot : aeval (θ ^ w) (cyclotomic N ℚ) = 0 := by
    have h1 := hθw.isRoot_cyclotomic (R := ℂ) hN
    -- cyclotomic 在 ℚ 上求值 = 在 ℂ 上求值
    rw [Polynomial.IsRoot.def] at h1
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact h1
  have : aeval (θ ^ w) P = 0 := by
    rw [hQ, map_mul, hroot, zero_mul]
  rw [heval] at this
  exact this

/-! ## 3. Full primitive 消失 ⇒ additive TOP 表 -/

/-- **Additive 表**：整数表 `m : Fin q → Fin r → ℤ`（`q r` 素数），
`ω ρ ∈ ℂ` 本原 `q/r` 次根，若全部 full primitive 阶消失
`∑ i j, m i j · ω^(a i) ρ^(a' j) = 0`（一切 `q ∤ a, r ∤ a'`），
则 `m i j = A i + B j`。机制：行 `r`-变换与行指标无关
（64A2 one-primary 分离），故行差为常数行。 -/
theorem additive_of_full_vanish65 {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    {ω ρ : ℂ} (hω : IsPrimitiveRoot ω q) (hρ : IsPrimitiveRoot ρ r)
    (m : Fin q → Fin r → ℤ)
    (h : ∀ a a' : ℕ, ¬ q ∣ a → ¬ r ∣ a' →
      ∑ i, ∑ j, (m i j : ℂ) * ω ^ (a * i.val) * ρ ^ (a' * j.val) = 0) :
    ∃ A : Fin q → ℤ, ∃ B : Fin r → ℤ, ∀ i j, m i j = A i + B j := by
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  haveI : NeZero r := ⟨hr.pos.ne'⟩
  -- 行变换 R i a' 与 i 无关
  have hR : ∀ (i : Fin q) (a' : ℕ), ¬ r ∣ a' →
      (∑ j, (m i j : ℂ) * ρ ^ (a' * j.val))
        = ∑ j, (m 0 j : ℂ) * ρ ^ (a' * j.val) := by
    intro i a' ha'
    have hconst := const_of_conj_vanish64 hq hω
      (fun i => ∑ j, (m i j : ℂ) * ρ ^ (a' * j.val))
      (fun u hu => ?_) i
    · exact hconst
    · have hqu : ¬ q ∣ u.val := by
        intro hdvd
        have hu0 : u.val = 0 := by
          rcases Nat.eq_zero_or_pos u.val with h0 | h0
          · exact h0
          · exact absurd (Nat.le_of_dvd h0 hdvd) (by have := u.isLt; omega)
        exact hu (Fin.ext hu0)
      calc ∑ i, (∑ j, (m i j : ℂ) * ρ ^ (a' * j.val))
            * ω ^ (u.val * i.val)
          = ∑ i, ∑ j, (m i j : ℂ) * ω ^ (u.val * i.val)
              * ρ ^ (a' * j.val) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = 0 := h u.val a' hqu ha'
  -- 行差 d j = m i j - m 0 j 为常数
  have hd : ∀ (i : Fin q) (j : Fin r),
      m i j - m 0 j = m i 0 - m 0 0 := by
    intro i j
    have hconst := const_of_conj_vanish64 hr hρ
      (fun j => ((m i j - m 0 j : ℤ) : ℂ))
      (fun v hv => ?_) j
    · have h2 : ((m i j - m 0 j : ℤ) : ℂ)
          = ((m i 0 - m 0 0 : ℤ) : ℂ) := hconst
      exact Int.cast_injective h2
    · have hrv : ¬ r ∣ v.val := by
        intro hdvd
        have hv0 : v.val = 0 := by
          rcases Nat.eq_zero_or_pos v.val with h0 | h0
          · exact h0
          · exact absurd (Nat.le_of_dvd h0 hdvd) (by have := v.isLt; omega)
        exact hv (Fin.ext hv0)
      calc ∑ j, ((m i j - m 0 j : ℤ) : ℂ) * ρ ^ (v.val * j.val)
          = (∑ j, (m i j : ℂ) * ρ ^ (v.val * j.val))
            - ∑ j, (m 0 j : ℂ) * ρ ^ (v.val * j.val) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _
            push_cast
            ring
        _ = 0 := by rw [hR i v.val hrv, sub_self]
  refine ⟨fun i => m i 0 - m 0 0, fun j => m 0 j, fun i j => ?_⟩
  have hdi := hd i j
  show m i j = (m i 0 - m 0 0) + m 0 j
  omega

/-- **Normalize**：非负整数表 additive ⇒ 非负整数 `A B` 分解，
且 `min A = 0`（某 `A i = 0`）。即派单 normalize min A 后
`A_i, B_j` 全非负整数，native line 分解的输入。 -/
theorem additive_nonneg_normalize65 {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    {m : Fin q → Fin r → ℕ}
    (hadd : ∃ A : Fin q → ℤ, ∃ B : Fin r → ℤ,
      ∀ i j, (m i j : ℤ) = A i + B j) :
    ∃ A : Fin q → ℕ, ∃ B : Fin r → ℕ,
      (∀ i j, m i j = A i + B j) ∧ ∃ i, A i = 0 := by
  obtain ⟨A, B, hAB⟩ := hadd
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  haveI : NeZero r := ⟨hr.pos.ne'⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ A
    ⟨0, Finset.mem_univ 0⟩
  refine ⟨fun i => (A i - A i₀).toNat, fun j => (B j + A i₀).toNat,
    fun i j => ?_, i₀, by simp⟩
  have hAi : 0 ≤ A i - A i₀ := by
    have := hi₀ i (Finset.mem_univ i); omega
  have hBj : 0 ≤ B j + A i₀ := by
    have h1 := hAB i₀ j
    have h2 : (0 : ℤ) ≤ (m i₀ j : ℤ) := by exact_mod_cast Nat.zero_le _
    omega
  have h3 : (m i j : ℤ) = (A i - A i₀) + (B j + A i₀) := by
    rw [hAB i j]; ring
  have h4 : m i j = (A i - A i₀).toNat + (B j + A i₀).toNat := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [Int.toNat_of_nonneg hAi, Int.toNat_of_nonneg hBj]
    exact h3
  exact h4

#check @galois_vanish65
#check @additive_of_full_vanish65
#check @additive_nonneg_normalize65
#print axioms galois_vanish65
#print axioms additive_of_full_vanish65
#print axioms additive_nonneg_normalize65

/-! ## 8. One-primary homogeneous subtree 选取 -/

/-- **Homogeneous selected subtree**（纸稿 §1 选取步）：
digit 点 `Fin b → Fin q`、非负整数权 `μ`、marked 层集 `T`；
marked 层 occupied predecessor 全部 children occupied
（relative pure zero 的点形式，`child_pos_of_relative_vanish65`
供质量形式）。则对每支撑点 `b0` 存在有限子树 `B'`：
`b0 ∈ B' ⊆ supp μ`，marked 层全分支（同 lower prefix
任意 digit 有 `B'` 点），unmarked 层 digit 由 lower
prefix 决定。归纳于 `b`：marked 头层逐 child 递归，
unmarked 头层只取 `b0` 的 child。 -/
theorem exists_homogeneous_subtree65 {q : ℕ} : ∀ b : ℕ,
    ∀ (μ : (Fin b → Fin q) → ℕ) (T : Finset (Fin b)),
    (∀ l ∈ T, ∀ x, 0 < μ x → ∀ d, ∃ y, 0 < μ y
      ∧ (∀ i, i.val < l.val → y i = x i) ∧ y l = d) →
    ∀ b0 : Fin b → Fin q, 0 < μ b0 →
    ∃ B' : Finset (Fin b → Fin q), b0 ∈ B'
      ∧ (∀ x ∈ B', 0 < μ x)
      ∧ (∀ x ∈ B', ∀ l ∈ T, ∀ d, ∃ y ∈ B',
          (∀ i, i.val < l.val → y i = x i) ∧ y l = d)
      ∧ (∀ x ∈ B', ∀ y ∈ B', ∀ l, l ∉ T →
          (∀ i, i.val < l.val → x i = y i) → x l = y l) := by
  intro b
  induction b with
  | zero =>
    intro μ T hbranch b0 hb0
    refine ⟨{b0}, by simp, fun x hx => ?_, fun x hx l hl => ?_,
      fun x hx y hy l hl hagree => ?_⟩
    · rw [Finset.mem_singleton] at hx; rw [hx]; exact hb0
    · exact absurd l.isLt (by simp)
    · exact absurd l.isLt (by simp)
  | succ b ih =>
    intro μ T hbranch b0 hb0
    -- 子树权与 marked 集移位
    set T' : Finset (Fin b) :=
      Finset.univ.filter (fun l : Fin b => l.succ ∈ T) with hT'
    have hbranch' : ∀ d : Fin q,
        ∀ l ∈ T', ∀ x, 0 < μ (Fin.cons d x) → ∀ d',
          ∃ y, 0 < μ (Fin.cons d y)
            ∧ (∀ i, i.val < l.val → y i = x i) ∧ y l = d' := by
      intro d l hl x hx d'
      rw [hT', Finset.mem_filter] at hl
      obtain ⟨Y, hY, hagree, hYl⟩ :=
        hbranch l.succ hl.2 (Fin.cons d x) hx d'
      have hY0 : Y 0 = d := by
        have h := hagree 0 (by simp)
        rwa [Fin.cons_zero] at h
      refine ⟨Fin.tail Y, ?_, fun i hi => ?_, ?_⟩
      · have hcons : Fin.cons d (Fin.tail Y) = Y := by
          rw [← hY0]; exact Fin.cons_self_tail Y
        rw [hcons]; exact hY
      · have h := hagree i.succ (by
          rw [Fin.val_succ, Fin.val_succ]; omega)
        rwa [Fin.cons_succ] at h
      · show Fin.tail Y l = d'
        rw [Fin.tail_def]
        exact hYl
    -- succ 指标分解工具
    have succ_decomp : ∀ l : Fin (b + 1), l ≠ 0 →
        ∃ l' : Fin b, l = l'.succ := by
      intro l hl
      have hlv : 0 < l.val := by
        rcases Nat.eq_zero_or_pos l.val with h0 | h0
        · exact absurd (Fin.ext h0) hl
        · exact h0
      exact ⟨⟨l.val - 1, by have := l.isLt; omega⟩,
        Fin.ext (by simp; omega)⟩
    have agree_succ : ∀ {x y : Fin (b + 1) → Fin q} {l' : Fin b},
        (∀ i, i.val < l'.succ.val → x i = y i) →
        ∀ i, i.val < l'.val → Fin.tail x i = Fin.tail y i := by
      intro x y l' hagree i hi
      have h := hagree i.succ (by
        rw [Fin.val_succ, Fin.val_succ]; omega)
      rwa [Fin.tail_def, Fin.tail_def]
    by_cases h0T : (0 : Fin (b + 1)) ∈ T
    · -- marked 头层：逐 child 递归
      have hbase : ∀ d : Fin q, ∃ base : Fin b → Fin q,
          0 < μ (Fin.cons d base)
            ∧ (d = b0 0 → base = Fin.tail b0) := by
        intro d
        by_cases hd : d = b0 0
        · subst hd
          exact ⟨Fin.tail b0, by rwa [Fin.cons_self_tail],
            fun _ => rfl⟩
        · obtain ⟨y, hy, _, hy0⟩ := hbranch 0 h0T b0 hb0 d
          refine ⟨Fin.tail y, ?_, fun h => absurd h hd⟩
          have hcons : Fin.cons d (Fin.tail y) = y := by
            rw [← hy0]; exact Fin.cons_self_tail y
          rw [hcons]; exact hy
      choose base hbase using hbase
      have hBd : ∀ d : Fin q, ∃ B' : Finset (Fin b → Fin q),
          base d ∈ B' ∧ (∀ x ∈ B', 0 < μ (Fin.cons d x))
          ∧ (∀ x ∈ B', ∀ l ∈ T', ∀ d', ∃ y ∈ B',
              (∀ i, i.val < l.val → y i = x i) ∧ y l = d')
          ∧ (∀ x ∈ B', ∀ y ∈ B', ∀ l, l ∉ T' →
              (∀ i, i.val < l.val → x i = y i) → x l = y l) :=
        fun d => ih (fun x => μ (Fin.cons d x)) T'
          (hbranch' d) (base d) (hbase d).1
      choose Bd hBd using hBd
      refine ⟨Finset.univ.biUnion
          (fun d => (Bd d).image (Fin.cons d)), ?_, ?_, ?_, ?_⟩
      · rw [Finset.mem_biUnion]
        refine ⟨b0 0, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_image]
        refine ⟨Fin.tail b0, ?_, Fin.cons_self_tail b0⟩
        have hbase_eq : base (b0 0) = Fin.tail b0 :=
          (hbase (b0 0)).2 rfl
        rw [← hbase_eq]
        exact (hBd (b0 0)).1
      · intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨d, _, hx⟩ := hx
        rw [Finset.mem_image] at hx
        obtain ⟨rest, hrest, rfl⟩ := hx
        exact (hBd d).2.1 rest hrest
      · intro x hx l hl dtarget
        rw [Finset.mem_biUnion] at hx
        obtain ⟨d, _, hx⟩ := hx
        rw [Finset.mem_image] at hx
        obtain ⟨rest, hrest, rfl⟩ := hx
        by_cases hl0 : l = 0
        · subst hl0
          refine ⟨Fin.cons dtarget (base dtarget), ?_,
            fun i hi => by simp at hi, Fin.cons_zero _ _⟩
          rw [Finset.mem_biUnion]
          exact ⟨dtarget, Finset.mem_univ _,
            Finset.mem_image.mpr
              ⟨base dtarget, (hBd dtarget).1, rfl⟩⟩
        · obtain ⟨l', rfl⟩ := succ_decomp l hl0
          have hl'T : l' ∈ T' := by
            rw [hT', Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hl⟩
          obtain ⟨rest', hrest', hagree, hrest'l⟩ :=
            (hBd d).2.2.1 rest hrest l' hl'T dtarget
          refine ⟨Fin.cons d rest', ?_, fun i hi => ?_, ?_⟩
          · rw [Finset.mem_biUnion]
            exact ⟨d, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨rest', hrest', rfl⟩⟩
          · by_cases hi0 : i.val = 0
            · have : i = 0 := Fin.ext hi0
              subst this
              rw [Fin.cons_zero, Fin.cons_zero]
            · obtain ⟨i', rfl⟩ := succ_decomp i (fun h => hi0
                (by rw [h]; rfl))
              rw [Fin.cons_succ, Fin.cons_succ]
              exact hagree i' (by
                have := hi
                rw [Fin.val_succ, Fin.val_succ] at this
                omega)
          · rw [Fin.cons_succ]; exact hrest'l
      · intro x hx y hy l hl hagree
        rw [Finset.mem_biUnion] at hx hy
        obtain ⟨dx, _, hx⟩ := hx
        obtain ⟨dy, _, hy⟩ := hy
        rw [Finset.mem_image] at hx hy
        obtain ⟨restx, hrestx, rfl⟩ := hx
        obtain ⟨resty, hresty, rfl⟩ := hy
        have hl0 : l ≠ 0 := fun h => hl (h ▸ h0T)
        obtain ⟨l', rfl⟩ := succ_decomp l hl0
        have hdxdy : dx = dy := by
          have h := hagree 0 (by rw [Fin.val_succ]; simp)
          rwa [Fin.cons_zero, Fin.cons_zero] at h
        subst hdxdy
        have hl'T : l' ∉ T' := by
          rw [hT', Finset.mem_filter]
          push Not
          intro _
          exact hl
        rw [Fin.cons_succ, Fin.cons_succ]
        exact (hBd dx).2.2.2 restx hrestx resty hresty l' hl'T
          (fun i hi => by
            have h := hagree i.succ (by
              rw [Fin.val_succ, Fin.val_succ]; omega)
            rwa [Fin.cons_succ, Fin.cons_succ] at h)
    · -- unmarked 头层：只取 b0 的 child
      obtain ⟨B', hB'mem, hB'supp, hB'branch, hB'det⟩ :=
        ih (fun x => μ (Fin.cons (b0 0) x)) T'
          (hbranch' (b0 0)) (Fin.tail b0)
          (by rwa [Fin.cons_self_tail])
      refine ⟨B'.image (Fin.cons (b0 0)), ?_, ?_, ?_, ?_⟩
      · rw [Finset.mem_image]
        exact ⟨Fin.tail b0, hB'mem, Fin.cons_self_tail b0⟩
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨rest, hrest, rfl⟩ := hx
        exact hB'supp rest hrest
      · intro x hx l hl dtarget
        rw [Finset.mem_image] at hx
        obtain ⟨rest, hrest, rfl⟩ := hx
        have hl0 : l ≠ 0 := fun h => h0T (h ▸ hl)
        obtain ⟨l', rfl⟩ := succ_decomp l hl0
        have hl'T : l' ∈ T' := by
          rw [hT', Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hl⟩
        obtain ⟨rest', hrest', hagree, hrest'l⟩ :=
          hB'branch rest hrest l' hl'T dtarget
        refine ⟨Fin.cons (b0 0) rest',
          Finset.mem_image.mpr ⟨rest', hrest', rfl⟩,
          fun i hi => ?_, by rw [Fin.cons_succ]; exact hrest'l⟩
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0
          subst this
          rw [Fin.cons_zero, Fin.cons_zero]
        · obtain ⟨i', rfl⟩ := succ_decomp i (fun h => hi0
            (by rw [h]; rfl))
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hagree i' (by
            have := hi
            rw [Fin.val_succ, Fin.val_succ] at this
            omega)
      · intro x hx y hy l hl hagree
        rw [Finset.mem_image] at hx hy
        obtain ⟨restx, hrestx, rfl⟩ := hx
        obtain ⟨resty, hresty, rfl⟩ := hy
        by_cases hl0 : l = 0
        · subst hl0
          rw [Fin.cons_zero, Fin.cons_zero]
        · obtain ⟨l', rfl⟩ := succ_decomp l hl0
          have hl'T : l' ∉ T' := by
            rw [hT', Finset.mem_filter]
            push Not
            intro _
            exact hl
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hB'det restx hrestx resty hresty l' hl'T
            (fun i hi => by
              have h := hagree i.succ (by
                rw [Fin.val_succ, Fin.val_succ]; omega)
              rwa [Fin.cons_succ, Fin.cons_succ] at h)

/-! ## 9. TOP 相位因子与 category 分量消失 -/

/-- **TOP 相位因子**：频率 `e`、target `yr + j·r^(c-1)`
（penult predecessor `yr`、TOP digit `j`），`ξ^(r^c) = 1`
⇒ 相位 `= ξ^(e·yr) · (ξ^(r^(c-1)))^((e % r)·j)`：
LOW tag `e % r` 是唯一依赖 `j` 的部分。两轴通用。 -/
theorem phase_factor_top65 {K : Type*} [Field K] {r c : ℕ}
    (hc : 1 ≤ c) {ξ : K} (hξ : ξ ^ (r ^ c) = 1)
    (e yr j : ℕ) :
    ξ ^ (e * (yr + j * r ^ (c - 1)))
      = ξ ^ (e * yr) * (ξ ^ (r ^ (c - 1))) ^ ((e % r) * j) := by
  have hrc : r * r ^ (c - 1) = r ^ c := by
    rw [← pow_succ']
    congr 1
    omega
  have he : e = r * (e / r) + e % r := (Nat.div_add_mod e r).symm
  calc ξ ^ (e * (yr + j * r ^ (c - 1)))
      = ξ ^ (e * yr) * ξ ^ (e * (j * r ^ (c - 1))) := by
        rw [← pow_add]
        congr 1
        ring
    _ = ξ ^ (e * yr) * (ξ ^ (r ^ (c - 1))) ^ ((e % r) * j) := by
        congr 1
        have h1 : ξ ^ (r * (e / r) * (j * r ^ (c - 1))) = 1 := by
          have hexp : r * (e / r) * (j * r ^ (c - 1))
              = r ^ c * ((e / r) * j) := by
            rw [← hrc]; ring
          rw [hexp, pow_mul, hξ, one_pow]
        calc ξ ^ (e * (j * r ^ (c - 1)))
            = ξ ^ (r * (e / r) * (j * r ^ (c - 1)))
              * ξ ^ (e % r * (j * r ^ (c - 1))) := by
              rw [← pow_add, ← add_mul, ← he]
          _ = ξ ^ (e % r * (j * r ^ (c - 1))) := by
              rw [h1, one_mul]
          _ = (ξ ^ (r ^ (c - 1))) ^ ((e % r) * j) := by
              have hexp : e % r * (j * r ^ (c - 1))
                  = r ^ (c - 1) * (e % r * j) := by ring
              rw [hexp, pow_mul]

/-- **Category 分量在 full 线上消失**：频率集 `E` 按
literal LOW tag 分 category，relation 沿 full TOP 线
`t : Fin r` 为 `∑ e, coeff e · base e · η^(tag e · t) = 0`
（`base` 为 `phase_factor_top65` 的 `j`-无关部分），
则每 category 分量 `∑_{tag e = k} coeff e · base e = 0`。
`P_r/P_q` 在 native line 上的分离步。 -/
theorem category_vanish_on_full_line65 {K : Type*} [Field K]
    {r : ℕ} [NeZero r] {η : K} (hη : IsPrimitiveRoot η r)
    {E : Type*} [Fintype E] [DecidableEq E]
    (tag : E → Fin r) (coeff base : E → K)
    (hrel : ∀ t : Fin r,
      ∑ e, coeff e * base e * η ^ ((tag e).val * t.val) = 0) :
    ∀ k : Fin r,
      ∑ e ∈ Finset.univ.filter (fun e => tag e = k),
        coeff e * base e = 0 := by
  apply eq_zero_of_full_line65 hη
    (fun k => ∑ e ∈ Finset.univ.filter (fun e => tag e = k),
      coeff e * base e)
  intro t
  calc ∑ k, (∑ e ∈ Finset.univ.filter (fun e => tag e = k),
        coeff e * base e) * η ^ (k.val * t.val)
      = ∑ k, ∑ e ∈ Finset.univ.filter (fun e => tag e = k),
          coeff e * base e * η ^ ((tag e).val * t.val) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.mem_filter] at he
        rw [he.2]
    _ = ∑ e, coeff e * base e * η ^ ((tag e).val * t.val) := by
        rw [Finset.sum_fiberwise_of_maps_to
          (g := tag) (t := Finset.univ)
          (fun e _ => Finset.mem_univ (tag e))]
    _ = 0 := hrel t

/-! ## 10. Ambient Gram 切片相等 -/

/-- **Gram 切片相等**：`Mk = Mj · T`、`T` unitary
⇒ `Mk Mk* = Mj Mj*`（odd p common unitary ⇒ 全部
cross H 谱切片同 Gram 的代数步）。 -/
theorem gram_eq_of_common_unitary65 {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Mj Mk T : Matrix ι ι ℂ)
    (hMk : Mk = Mj * T) (hT : T * Tᴴ = 1) :
    Mk * Mkᴴ = Mj * Mjᴴ := by
  rw [hMk, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc T Tᴴ Mjᴴ, hT, Matrix.one_mul]

/-- `T = Nj⁻¹ 形`：`Mj · Nj = 1` 且 `Nj · Mk` unitary
⇒ Gram 相等。 -/
theorem gram_eq_of_inverse_unitary65 {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Mj Mk Nj : Matrix ι ι ℂ)
    (hNj : Mj * Nj = 1) (hT : (Nj * Mk) * (Nj * Mk)ᴴ = 1) :
    Mk * Mkᴴ = Mj * Mjᴴ := by
  apply gram_eq_of_common_unitary65 Mj Mk (Nj * Mk) _ hT
  rw [← Matrix.mul_assoc, hNj, Matrix.one_mul]

/-- 真例：homogeneous subtree 真调用（`b=2, q=2`，
marked 层 `{0}`，全支撑权 1）。 -/
theorem example65_subtree :
    ∃ B' : Finset (Fin 2 → Fin 2),
      (fun _ => 0) ∈ B' ∧ ∀ x ∈ B', 0 < (1 : ℕ) := by
  obtain ⟨B', hmem, hsupp, -, -⟩ :=
    exists_homogeneous_subtree65 (q := 2) 2 (fun _ => 1) {0}
      (by
        intro l hl x hx d
        refine ⟨Function.update x l d, by simp, ?_, ?_⟩
        · intro i hi
          rw [Function.update_of_ne]
          intro h
          rw [h] at hi
          exact absurd hi (lt_irrefl _)
        · rw [Function.update_self])
      (fun _ => 0) (by simp)
  exact ⟨B', hmem, fun x hx => hsupp x hx⟩

#check @exists_homogeneous_subtree65
#check @phase_factor_top65
#check @category_vanish_on_full_line65
#check @gram_eq_of_common_unitary65
#check @gram_eq_of_inverse_unitary65
#print axioms exists_homogeneous_subtree65
#print axioms phase_factor_top65
#print axioms category_vanish_on_full_line65
#print axioms gram_eq_of_common_unitary65
#print axioms gram_eq_of_inverse_unitary65
#print axioms example65_subtree

end PaqBRC.SquareBatch65A2
