module

import Mathlib.LinearAlgebra.Matrix.Nondegenerate

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# 三平方 batch64 项 64A2：two-primary weighted Fourier MOD rank
# 分离层 + ambient singleton p full fold 代数核心

派单 batch64 A2/B1 前半（基线 batch63 `0a85a77`）。派单原文
允许：residue 形式化重时拆 finite-field/relative cyclotomic
与 physical weighted rank 并登记精确剩余假设，绝不伪造 full
source。本文件即按此拆分真证下列可复用核心，**不**声称
literal LOW category 归纳本体已闭。

## 真证内容

1. **Relative cyclotomic / one-primary DFT 分离**
   `const_of_conj_vanish64`：任意域 `K`、素数 `ℓ`、本原
   `ℓ` 次根 `ζ`，系数 `c : Fin ℓ → K` 若全部非平凡共轭
   频率 `∑ i, c i * ζ^(u·i) = 0`（`u ≠ 0`），则 `c` 为常数。
   机制：删去 `u=0/i=0` 的 Vandermonde 子式
   `ζ^((u+1)(i+1)) = diag(ζ^(u+1)) · Vandermonde(ζ^(u+1))`
   行列式非零（节点两两不同），差向量 `c_{i+1} - c_0` 在核中
   ⇒ 为零。不除以 `ℓ`，故对 `μ` 质量被特征整除的 residue
   情形同样适用（只要本原根存在，即特征 `≠ ℓ`）。
2. **Two-primary simultaneous DFT 分离**
   `const_of_twoPrimary_vanish64`：`q r` 不同素数（只需各自
   素性与 `(q:K) ≠ 0, (r:K) ≠ 0`，即特征 `≠ q, r`，与派单
   一致），`c : Fin q → Fin r → K` 全部 `(u,v) ≠ (0,0)` 混合/
   纯频率和为零 ⇒ `c` 为常数。机制：先对每行做 r-变换，
   one-primary 分离给出变换与行指标无关，再对行差做
   one-primary 分离，最后 `(r:K) ≠ 0` 消去行常差。
3. **Physical weighted rank** `linearIndependent_of_weighted_orth64`：
   复数域上非负权 `μ`、两两 `μ`-正交且自质量非零的行族
   线性无关（Gram 对角化）。这是特征 0 的 physical rank；
   MOD rank 中自质量可被 `p` 整除而消失，正是需要上面
   relative cyclotomic 分离 + literal LOW 归纳的原因，
   本文件不冒充该步。
4. **Additive table 核心**（two-primary 线分解的两块）：
   `contrast_dichotomy64`：`a l * b j = A l + B j`（整环）
   ⇒ `a` 常数或 `b` 常数（mixed contrast
   `(a l - a l')(b j - b j') = 0`）；
   `additive_line_decomp64`：非负整数表 `m i j = A i + B j`
   在统一界 `N` 下逐层分解为 native 行线 + 列线指示和
   `∑ s<N, 1_{s<A i} + 1_{s<B j}`。
5. **Singleton p balance squeeze** `eq_of_le_sum_eq64`：
   `p` 个标签质量各 `≤ B` 且总和 `= p·B` ⇒ 每个恰 `= B`
   （派单 `m_l ≤ n/p`、总和 `n` ⇒ 全 `n/p` 的算术步；
   `p = 2` 只到 balance 为止）。
   `eq_of_annihilates_sum_one64`：`Δ = Q_j - Q_k` 湮灭全部
   `Q_s` 且 `∑ Q_s = 1` ⇒ `Q_j = Q_k`（Δ 步的代数核心；
   Δ blockdiag 且每块杀满 `X_l` 是 chart 侧输入，未在此造）。
6. **Odd p finish 与 binary 分离**：
   `unitary_of_three_labels64`：三个不同标签
   `T_l (T_{l'})ᴴ = 1`（`l ≠ l'`）⇒ 每个 `T_l (T_l)ᴴ = 1`
   （≥3 标签迫使 unitary；odd p 的 `T_l = M_lj⁻¹ M_lk` 步）。
   `binary_finish_false64`：两标签时结论为假的显式反例
   （`T₀ = 2, T₁ = 1/2`：交叉恒等但 `T₀ T₀ᴴ = 4 ≠ 1`），
   故 odd finish 绝不能用到 binary，`p = 2` 只 balance。

## 精确残余（未证，未伪造）

* literal LOW category 分离归纳本体：one-primary homogeneous
  subset 选取（marked 分支/unmarked 选一）、TOP marked 时
  DFT 分离 LOW tag 后 compress、missing TOP mark 时 strip
  shared gauge；two-primary `P_r/P_q/F` simultaneous 归纳、
  FULL H primitive zero ⇒ penult TOP 表 additive 的 chart
  推导、positive line measure 的 complex cross orthog 回提。
  本文件只供其每步消费的分离/线分解/contrast 工具。
* ambient singleton chart 本体：exact-chart H weighted orthog
  ⇒ MOD full rank 与 adjoint 两 residue place、relative p
  cross identities、`N_j* N_k = 0`、Δ blockdiag 杀满 `X_l`、
  每 `M_lj` full row rank。只供 balance squeeze、Δ 湮灭、
  odd finish 三块代数核心。
* 故 `Odd23Residual63` / BinaryClose 消费端未在本文件闭合，
  仍待上述 chart + LOW 归纳（或 A1/B1 其他线）供给。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch64A2

open Finset Matrix

/-! ## 1. Relative cyclotomic one-primary DFT 分离 -/

/-- Vandermonde 子式核为零：节点两两不同、非零的
`ζ^((u+1)(i+1))` 型矩阵乘向量为零 ⇒ 向量为零。 -/
theorem eq_zero_of_vandermonde_minor64 {K : Type*} [Field K]
    {n : ℕ} {x : Fin n → K} (hx0 : ∀ u, x u ≠ 0)
    (hxinj : Function.Injective x) {d : Fin n → K}
    (hd : ∀ u, ∑ i, x u ^ (i.val + 1) * d i = 0) :
    ∀ i, d i = 0 := by
  -- M = diagonal x * vandermonde x, (M *ᵥ d) u = ∑ i, x u^(i+1) d i
  set M : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal x * Matrix.vandermonde x with hM
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun u _ => hx0 u)
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      rw [Finset.mem_Ioi] at hj
      exact sub_ne_zero.mpr (fun he => absurd (hxinj he) (ne_of_gt hj))
  have hmul : M *ᵥ d = 0 := by
    have h1 : M *ᵥ d
        = Matrix.diagonal x *ᵥ (Matrix.vandermonde x *ᵥ d) := by
      rw [hM, Matrix.mulVec_mulVec]
    funext u
    have hcomp : (M *ᵥ d) u = ∑ i, x u ^ (i.val + 1) * d i := by
      rw [h1]
      simp only [Matrix.mulVec, Matrix.diagonal, dotProduct,
        Matrix.vandermonde_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single u]
      · simp only [if_true]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      · intro i _ hiu
        simp [Ne.symm hiu]
      · simp
    rw [hcomp, hd u]
    rfl
  have hd0 : d = 0 := eq_zero_of_mulVec_eq_zero hdet hmul
  intro i
  rw [hd0]
  rfl


/-- **Relative cyclotomic one-primary DFT 分离**：全部非平凡
共轭频率为零 ⇒ 系数常数。任意域、本原根存在即可（特征
`≠ ℓ` 由本原根存在蕴含），不除以 `ℓ`。 -/
theorem const_of_conj_vanish64 {K : Type*} [Field K] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (c : Fin ℓ → K)
    (h : ∀ u : Fin ℓ, u ≠ 0 →
      ∑ i, c i * ζ ^ (u.val * i.val) = 0) :
    ∀ i, c i = c 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by have := hℓ.two_le; omega⟩
  have hn : 1 ≤ n := by have := hℓ.two_le; omega
  -- 差向量 d i = c (i+1) - c 0 被 Vandermonde 子式杀死
  have hd : ∀ i : Fin n, c i.succ - c 0 = 0 := by
    apply eq_zero_of_vandermonde_minor64
      (x := fun u : Fin n => ζ ^ (u.val + 1))
      (d := fun i : Fin n => c i.succ - c 0)
    · intro u
      exact pow_ne_zero _ (hζ.ne_zero (by omega))
    · intro a b hab
      have hmem : ∀ u : Fin n, u.val + 1 ∈ Finset.range (n + 1) := by
        intro u
        rw [Finset.mem_range]
        have := u.isLt
        omega
      have hexp : a.val + 1 = b.val + 1 :=
        hζ.injOn_pow (Finset.mem_coe.mpr (hmem a))
          (Finset.mem_coe.mpr (hmem b)) hab
      exact Fin.ext (by omega)
    · intro u
      -- u+1 频率方程拆出 i=0 项
      have hu := h u.succ (Fin.succ_ne_zero u)
      rw [Fin.sum_univ_succ] at hu
      simp only [Fin.val_zero, mul_zero, pow_zero, mul_one] at hu
      -- ∑ i, c i.succ * ζ^((u+1)(i+1)) = -c 0
      have hsum : ∑ i : Fin n, c i.succ * ζ ^ ((u.val + 1) * (i.val + 1))
          = -c 0 := by
        have h1 : ∑ i : Fin n, c i.succ * ζ ^ (u.succ.val * i.succ.val)
            = -c 0 := by
          linear_combination hu
        convert h1 using 2 with i
        simp [Fin.succ]
      -- 几何和 ∑ i, ζ^((u+1)(i+1)) = -1
      have hprim : IsPrimitiveRoot (ζ ^ (u.val + 1)) (n + 1) := by
        apply hζ.pow_of_coprime
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        have := u.isLt
        omega
      have hgeom : ∑ i : Fin n, ζ ^ ((u.val + 1) * (i.val + 1)) = -1 := by
        have hg := hprim.geom_sum_eq_zero (by omega)
        rw [Finset.sum_range_succ'] at hg
        simp only [pow_zero] at hg
        have h2 : ∑ i : Fin n, ζ ^ ((u.val + 1) * (i.val + 1))
            = ∑ k ∈ Finset.range n, (ζ ^ (u.val + 1)) ^ (k + 1) := by
          rw [Fin.sum_univ_eq_sum_range
            (fun k => ζ ^ ((u.val + 1) * (k + 1))) n]
          apply Finset.sum_congr rfl
          intro k _
          rw [pow_mul]
        rw [h2]
        have : ∑ k ∈ Finset.range n, (ζ ^ (u.val + 1)) ^ (k + 1) + 1
            = 0 := hg
        linear_combination this
      -- 组装行和
      have hterm : ∀ i : Fin n,
          (ζ ^ (u.val + 1)) ^ (i.val + 1) * (c i.succ - c 0)
            = c i.succ * ζ ^ ((u.val + 1) * (i.val + 1))
              - c 0 * ζ ^ ((u.val + 1) * (i.val + 1)) := by
        intro i
        rw [← pow_mul]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i),
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hgeom]
      simp
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rfl
  · have := hd i'
    exact sub_eq_zero.mp this

/-- **Two-primary simultaneous DFT 分离**：`q r` 素数、特征
`≠ q, r`（`(q:K) ≠ 0, (r:K) ≠ 0`），全部 `(u,v) ≠ (0,0)`
频率和为零 ⇒ 表常数。 -/
theorem const_of_twoPrimary_vanish64 {K : Type*} [Field K]
    {q r : ℕ} [NeZero q] [NeZero r] (hq : q.Prime) (hr : r.Prime)
    (hq0 : (q : K) ≠ 0) (hr0 : (r : K) ≠ 0)
    {ζ η : K} (hζ : IsPrimitiveRoot ζ q) (hη : IsPrimitiveRoot η r)
    (c : Fin q → Fin r → K)
    (h : ∀ u : Fin q, ∀ v : Fin r, (u, v) ≠ (0, 0) →
      ∑ i, ∑ j, c i j * ζ ^ (u.val * i.val) * η ^ (v.val * j.val) = 0) :
    ∀ i j, c i j = c 0 0 := by
  -- 行 r-变换 C i v 与 i 无关
  have hC : ∀ (i : Fin q) (v : Fin r),
      (∑ j, c i j * η ^ (v.val * j.val))
        = ∑ j, c 0 j * η ^ (v.val * j.val) := by
    intro i v
    have := const_of_conj_vanish64 hq hζ
      (fun i => ∑ j, c i j * η ^ (v.val * j.val)) (fun u hu => ?_) i
    · exact this
    · have huv : (u, v) ≠ (0, 0) := by
        intro hcon
        exact hu (Prod.mk.injEq .. |>.mp hcon).1
      calc ∑ i, (∑ j, c i j * η ^ (v.val * j.val)) * ζ ^ (u.val * i.val)
          = ∑ i, ∑ j, c i j * ζ ^ (u.val * i.val) * η ^ (v.val * j.val) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = 0 := h u v huv
  -- 第 0 行常数：v ≠ 0 时 q * C 0 v = 0
  have hrow0 : ∀ j, c 0 j = c 0 0 := by
    apply const_of_conj_vanish64 hr hη (fun j => c 0 j)
    intro v hv
    have hsum : ∑ i : Fin q, (∑ j, c 0 j * η ^ (v.val * j.val)) = 0 := by
      have h1 := h 0 v (by
        intro hcon
        exact hv (Prod.mk.injEq .. |>.mp hcon).2)
      rw [← h1]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hC i v]
      apply Finset.sum_congr rfl
      intro j _
      simp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hq0
  -- 行差常数 + v=0 变换相等消去行常差
  intro i j
  have hdiff : ∀ j, c i j - c 0 j = c i 0 - c 0 0 := by
    intro j
    have := const_of_conj_vanish64 hr hη (fun j => c i j - c 0 j)
      (fun v hv => ?_) j
    · simpa using this
    · have h1 : ∑ j, (c i j - c 0 j) * η ^ (v.val * j.val)
          = (∑ j, c i j * η ^ (v.val * j.val))
            - ∑ j, c 0 j * η ^ (v.val * j.val) := by
        rw [Finset.sum_congr rfl (fun j _ => sub_mul (c i j) (c 0 j)
          (η ^ (v.val * j.val))), Finset.sum_sub_distrib]
      rw [h1, hC i v, sub_self]
  have hcol : c i 0 = c 0 0 := by
    have h1 := hC i 0
    simp only [Fin.val_zero, zero_mul, pow_zero, mul_one] at h1
    have h2 : ∑ j : Fin r, (c i 0 - c 0 0) = 0 := by
      have h3 : ∑ j : Fin r, (c i j - c 0 j) = 0 := by
        rw [Finset.sum_sub_distrib, h1, sub_self]
      rw [← h3]
      exact Finset.sum_congr rfl (fun j _ => (hdiff j).symm)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have := (mul_eq_zero.mp h2).resolve_left hr0
    exact sub_eq_zero.mp this
  have hj := hdiff j
  rw [hcol, sub_self] at hj
  rw [← hrow0 j]
  exact sub_eq_zero.mp hj

/-! ## 2. Physical weighted rank（特征 0） -/

/-- **Physical weighted rank**：两两 `μ`-正交、自质量非零的
行族在 ℂ 上线性无关。MOD 情形自质量可消失，不在此声称。 -/
theorem linearIndependent_of_weighted_orth64 {E ι : Type*}
    [Fintype ι] (μ : ι → ℝ) (f : E → ι → ℂ)
    (horth : ∀ e e', e ≠ e' →
      ∑ i, (μ i : ℂ) * (starRingEnd ℂ (f e i)) * f e' i = 0)
    (hdiag : ∀ e,
      ∑ i, (μ i : ℂ) * (starRingEnd ℂ (f e i)) * f e i ≠ 0) :
    LinearIndependent ℂ f := by
  rw [linearIndependent_iff']
  intro s g hg e he
  have hpoint : ∀ i, ∑ e' ∈ s, g e' * f e' i = 0 := by
    intro i
    have := congrFun hg i
    simpa [Finset.sum_apply] using this
  have key : g e * (∑ i, (μ i : ℂ) * (starRingEnd ℂ (f e i)) * f e i)
      = 0 := by
    have h1 : (∑ i, (μ i : ℂ) * (starRingEnd ℂ (f e i))
          * ∑ e' ∈ s, g e' * f e' i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hpoint i, mul_zero]
    have h1' : (∑ e' ∈ s, ∑ i,
          (μ i : ℂ) * (starRingEnd ℂ (f e i)) * (g e' * f e' i)) = 0 := by
      rw [Finset.sum_comm]
      rw [← h1]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    clear h1
    have h2 : ∀ e' ∈ s,
        (∑ i, (μ i : ℂ) * (starRingEnd ℂ (f e i)) * (g e' * f e' i))
          = g e' * ∑ i, (μ i : ℂ) * (starRingEnd ℂ (f e i)) * f e' i := by
      intro e' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [Finset.sum_congr rfl h2] at h1'
    rw [Finset.sum_eq_single e] at h1'
    · exact h1'
    · intro e' _ hee'
      rw [horth e e' (Ne.symm hee'), mul_zero]
    · intro hcon
      exact absurd he hcon
  exact (mul_eq_zero.mp key).resolve_right (hdiag e)

/-! ## 3. Additive table：contrast 二分与线分解 -/

/-- **Mixed contrast 二分**：`a l * b j = A l + B j`（整环）
⇒ `a` 常数或 `b` 常数。 -/
theorem contrast_dichotomy64 {K ι κ : Type*} [CommRing K]
    [NoZeroDivisors K] {a A : ι → K} {b B : κ → K}
    (h : ∀ l j, a l * b j = A l + B j) :
    (∀ l l', a l = a l') ∨ (∀ j j', b j = b j') := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨l, l', hl⟩, ⟨j, j', hj⟩⟩ := hcon
  have hcontrast : (a l - a l') * (b j - b j') = 0 := by
    have e1 := h l j
    have e2 := h l j'
    have e3 := h l' j
    have e4 := h l' j'
    linear_combination e1 - e2 - e3 + e4
  rcases mul_eq_zero.mp hcontrast with h1 | h1
  · exact hl (sub_eq_zero.mp h1)
  · exact hj (sub_eq_zero.mp h1)

/-- 层计数：`∑ s<N, 1_{s<a} = a`（`a ≤ N`）。 -/
theorem sum_indicator_lt64 {a N : ℕ} (ha : a ≤ N) :
    ∑ s ∈ Finset.range N, (if s < a then 1 else 0) = a := by
  have h1 : ∑ s ∈ Finset.range a, (if s < a then 1 else 0) = a := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun s hs => by
      rw [Finset.mem_range] at hs
      rw [if_pos hs])]
    simp
  calc ∑ s ∈ Finset.range N, (if s < a then 1 else 0)
      = ∑ s ∈ Finset.range a, (if s < a then 1 else 0) :=
        (Finset.sum_subset (f := fun s => if s < a then 1 else 0)
          (Finset.range_mono ha)
          (fun s _ hs => if_neg (by
            simp only [Finset.mem_range, not_lt] at hs
            exact not_lt.mpr hs))).symm
    _ = a := h1

/-- **Additive 非负表线分解**：`m i j = A i + B j`、统一界
`N` ⇒ 逐层 native 行线 + 列线指示和。 -/
theorem additive_line_decomp64 {ι κ : Type*} {A : ι → ℕ}
    {B : κ → ℕ} {N : ℕ} (hA : ∀ i, A i ≤ N) (hB : ∀ j, B j ≤ N)
    (i : ι) (j : κ) :
    A i + B j
      = ∑ s ∈ Finset.range N,
          ((if s < A i then 1 else 0) + (if s < B j then 1 else 0)) := by
  rw [Finset.sum_add_distrib, sum_indicator_lt64 (hA i),
    sum_indicator_lt64 (hB j)]

/-! ## 4. Singleton balance squeeze 与 Δ 湮灭 -/

/-- **Balance squeeze**：`p` 标签质量各 `≤ B`、总和 `p·B`
⇒ 每标签恰 `B`。`p = 2` 只到 balance。 -/
theorem eq_of_le_sum_eq64 {p B : ℕ} {m : Fin p → ℕ}
    (hle : ∀ l, m l ≤ B) (hsum : ∑ l, m l = p * B) :
    ∀ l, m l = B := by
  intro l
  by_contra hne
  have hlt : m l < B := lt_of_le_of_ne (hle l) hne
  have hsumlt : ∑ l', m l' < ∑ _l' : Fin p, B := by
    apply Finset.sum_lt_sum
    · intro l' _
      exact hle l'
    · exact ⟨l, Finset.mem_univ l, hlt⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsumlt
  omega

/-- **Δ 湮灭核心**：`Q_j - Q_k` 湮灭全部 `Q_s` 且
`∑ Q_s = 1` ⇒ `Q_j = Q_k`。 -/
theorem eq_of_annihilates_sum_one64 {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {Q : κ → Matrix ι ι ℂ}
    (hsum : ∑ s, Q s = 1) {j k : κ}
    (hann : ∀ s, (Q j - Q k) * Q s = 0) :
    Q j = Q k := by
  have hΔ : Q j - Q k = 0 := by
    calc Q j - Q k = (Q j - Q k) * ∑ s, Q s := by
            rw [hsum, Matrix.mul_one]
      _ = ∑ s, (Q j - Q k) * Q s := by rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero (fun s _ => hann s)
  exact sub_eq_zero.mp hΔ

/-! ## 5. Odd finish（≥3 标签）与 binary 反例 -/

/-- 三标签互异时后两标签的 `T` 相等（交叉恒等迫使）。 -/
theorem eq_of_three_labels64 {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] {T : κ → Matrix ι ι ℂ}
    (h : ∀ l l', l ≠ l' → T l * (T l')ᴴ = 1)
    {x y z : κ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    T y = T z := by
  have h1 : (T x)ᴴ * T y = 1 :=
    mul_eq_one_comm.mp (h y x (Ne.symm hxy))
  have hzy : T z = T y := by
    calc T z = T z * ((T x)ᴴ * T y) := by rw [h1, Matrix.mul_one]
      _ = (T z * (T x)ᴴ) * T y := by rw [Matrix.mul_assoc]
      _ = T y := by rw [h z x (Ne.symm hxz), Matrix.one_mul]
  exact hzy.symm

/-- **Odd p finish 核心**：≥3 标签交叉恒等
`T_l (T_{l'})ᴴ = 1`（`l ≠ l'`）⇒ 每标签 unitary
`T_l (T_l)ᴴ = 1`。 -/
theorem unitary_of_three_labels64 {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] {T : κ → Matrix ι ι ℂ}
    (h : ∀ l l', l ≠ l' → T l * (T l')ᴴ = 1)
    {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T a * (T a)ᴴ = 1 ∧ T b * (T b)ᴴ = 1 ∧ T c * (T c)ᴴ = 1 := by
  have hab' : T a = T b :=
    eq_of_three_labels64 h (Ne.symm hac) (Ne.symm hbc) hab
  have hbc' : T b = T c := eq_of_three_labels64 h hab hac hbc
  have hca' : T c = T a :=
    eq_of_three_labels64 h hbc (Ne.symm hab) (Ne.symm hac)
  refine ⟨?_, ?_, ?_⟩
  · nth_rewrite 1 [hab']
    exact h b a (Ne.symm hab)
  · nth_rewrite 1 [hbc']
    exact h c b (Ne.symm hbc)
  · nth_rewrite 1 [hca']
    exact h a c hac

/-- **Binary finish 为假**：两标签交叉恒等不迫使 unitary
（`T₀ = 2, T₁ = 1/2`）。`p = 2` 只 balance，绝不套 odd
finish。 -/
theorem binary_finish_false64 :
    ∃ T : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ,
      T 0 * (T 1)ᴴ = 1 ∧ T 1 * (T 0)ᴴ = 1 ∧ T 0 * (T 0)ᴴ ≠ 1 := by
  refine ⟨fun l => (if l = 0 then (2 : ℂ) else 1 / 2) • 1, ?_, ?_, ?_⟩
  all_goals
    simp only [Fin.isValue, Fin.mk_one, Fin.mk_zero, ↓reduceIte,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
  · norm_num
  · norm_num
  · intro hcon
    have := congrFun (congrFun hcon 0) 0
    simp at this
    norm_num at this

/-! ## 6. 真例真调用 -/

/-- 真例：ℂ 中 `exp(2πi/3)` 本原 3 次根，one-primary 分离
真调用。 -/
theorem example64_onePrimary (c : Fin 3 → ℂ)
    (h : ∀ u : Fin 3, u ≠ 0 →
      ∑ i, c i * (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ (u.val * i.val)
        = 0) :
    c 1 = c 0 ∧ c 2 = c 0 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have := const_of_conj_vanish64 (by decide) hprim c h
  exact ⟨this 1, this 2⟩

/-- 真例：weighted orthog 行族线性无关真调用。 -/
theorem example64_weighted :
    LinearIndependent ℂ (fun e : Fin 2 => fun i : Fin 2 =>
      if e = i then (1 : ℂ) else 0) := by
  apply linearIndependent_of_weighted_orth64 (fun _ => 1)
  · intro e e' hee'
    fin_cases e <;> fin_cases e' <;> simp_all [Finset.sum]
  · intro e
    fin_cases e <;> simp [Finset.sum]

/-- 真例：三标签 odd finish 真调用（常数 unitary 族）。 -/
theorem example64_oddFinish :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
  have h := unitary_of_three_labels64
    (T := fun _ : Fin 3 => (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun l l' _ => by simp) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)
  exact h.1

/-- 真例：balance squeeze 真调用（`p = 3, B = 4`）。 -/
theorem example64_balance (m : Fin 3 → ℕ) (hle : ∀ l, m l ≤ 4)
    (hsum : ∑ l, m l = 3 * 4) : m 0 = 4 ∧ m 1 = 4 ∧ m 2 = 4 := by
  have := eq_of_le_sum_eq64 hle hsum
  exact ⟨this 0, this 1, this 2⟩

/-- 真例：additive 线分解 + contrast 真调用。 -/
theorem example64_additive :
    (2 + 3 : ℕ) = ∑ s ∈ Finset.range 3,
        ((if s < 2 then 1 else 0) + (if s < 3 then 1 else 0)) ∧
      ((∀ l l' : Fin 2, (fun _ => (1 : ℚ)) l = (fun _ => (1 : ℚ)) l') ∨
        (∀ j j' : Fin 2, (fun j => (j.val : ℚ)) j
          = (fun j => (j.val : ℚ)) j')) := by
  refine ⟨additive_line_decomp64 (A := fun _ : Fin 1 => 2)
    (B := fun _ : Fin 1 => 3) (N := 3) (fun _ => by norm_num)
    (fun _ => by norm_num) 0 0, ?_⟩
  apply contrast_dichotomy64 (A := fun _ => (0 : ℚ))
    (B := fun j => (j.val : ℚ))
  intro l j
  simp

#check @eq_zero_of_vandermonde_minor64
#check @const_of_conj_vanish64
#check @const_of_twoPrimary_vanish64
#check @linearIndependent_of_weighted_orth64
#check @contrast_dichotomy64
#check @additive_line_decomp64
#check @eq_of_le_sum_eq64
#check @eq_of_annihilates_sum_one64
#check @unitary_of_three_labels64
#check @binary_finish_false64
#print axioms eq_zero_of_vandermonde_minor64
#print axioms const_of_conj_vanish64
#print axioms const_of_twoPrimary_vanish64
#print axioms linearIndependent_of_weighted_orth64
#print axioms contrast_dichotomy64
#print axioms additive_line_decomp64
#print axioms eq_of_le_sum_eq64
#print axioms eq_of_annihilates_sum_one64
#print axioms unitary_of_three_labels64
#print axioms binary_finish_false64
#print axioms example64_onePrimary
#print axioms example64_weighted
#print axioms example64_oddFinish
#print axioms example64_balance
#print axioms example64_additive

end PaqBRC.SquareBatch64A2
