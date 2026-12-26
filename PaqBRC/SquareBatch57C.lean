module

public import PaqBRC.SquareBatch56C
public import PaqBRC.SmallPackV2.FugledeAudit.CoprimeCyclotomic

@[expose] public section

/-!
# 三平方 batch57 项 57C：Li 反向桥——Lemma 3.1 特征延拓与系数层

派单：batch57（对方 commit `1313739`，基线 batch56 `afc98d2`）57C。
文献：Hu–Li–Wang–Wang–Wu–Zhu, *Integer tiles are spectral sets:
a proof of the Coven–Meyerowitz conjecture*, arXiv:2609.14026v2 §3。
本文件独立形式化 §3 的特征延拓桥（Lemma 3.1）与有限 Fourier
反演系数层，消费 56C 的 `row_or_column56` / `minor_sum56` /
`eq_zero_of_sq_eq_zero56` 与既有互素分圆刚性
`FugledeAudit.coprime_prime_coefficient_rigidity`；不复制任何
外部代码，不把 Theorem 1.3 / (3.8) 写成 axiom 或未证 Prop。

## 设置（Li §3，全群任意指数形）

`p` 素数、`p ∤ n`（横截）、`k ≥ 0`。约化群的特征由横截根
`η`（本原 `n·p^k` 次根，`k = 0` 时本原 `n` 次根）的值域
`K = ℚ(η)` 承载；延拓特征把 `p` 坐标根从本原 `p^k` 次的
`ξ = ζ^p` 提升到本原 `p^{k+1}` 次的 `ζ`。切片 Fourier 值
`c_r ∈ K`（`r ∈ Fin p`）在延拓特征处组装为 `∑ r, c_r ζ^r`。

## 本批真证

1. **相对不可约（Lemma 3.1 本体，`k ≥ 1`）**：
   `minpoly ℚ(η) ζ = X^p - C ξ_K`，其中 `ξ_K ∈ ℚ(η)` 的像为
   `ζ^p`。证法：`[ℚ(η,ζ):ℚ] ≥ φ(lcm(n p^k, p^{k+1}))
   = φ(n p^{k+1}) = p·φ(n p^k) = p·[ℚ(η):ℚ]`（分圆次数下界
   `IsPrimitiveRoot.lcm_totient_le_finrank`），故
   `deg minpoly ≥ p`，而 `ζ` 满足首一 `p` 次的 `X^p - ξ_K`。
2. **系数消失（`k ≥ 1`）**：`∑ r, c_r ζ^r = 0`（`c_r ∈ ℚ(η)`）
   ⇒ 全部 `c_r = 0`。次数 `< p` 的多项式被 `p` 次极小多项式
   整除只能为零。
3. **系数相等（`k = 0`）**：`∑ r, c_r ω^r = 0`（`ω` 本原 `p`
   次、`c_r ∈ ℚ(η)`、`η` 本原 `n` 次、`p ∤ n`）⇒ 全部 `c_r`
   相等。消费既有互素刚性（`Φ_p` 在 `ℚ(η)` 上不可约）。
4. **铺砌二分（(3.2) 的系数形）**：两组切片系数在延拓特征处
   乘积为零时，`k ≥ 1` 给出「一侧切片 Fourier 全零」，
   `k = 0` 给出「一侧切片 Fourier 全相等」。
5. **有限 Fourier 反演（(3.3) 的提取形）**：`p·c_r` 由延拓值
   `A_j = ∑ s, c_s ω^{j s}` 经逆 DFT 精确恢复。
6. **实际切片应用**：乘积群 `ZMod n × ZMod (p^K)`（`K ≥ 2`）
   的实际铺砌对、实际横截特征 `α`（本原 `n` 次）与顶层
   `p` 特征 `ζ`（本原 `p^K` 次）处，低位切片 Fourier 系数
   （56C `digitSlice56` 的 Fourier 值）满足二分：一侧全部
   切片在约化特征 `(α, ζ^p)` 处消失。含 2 真例 `ZMod 3 ×
   ZMod 4`。
7. **与 56C 的接合登记**：`row_or_column56` / `minor_sum56` /
   `eq_zero_of_sq_eq_zero56` 原签名真调用例（`Y_*` 排除的
   代数三块与本批系数层并排），条件接收器
   `SquareCyclicT2Spec52` 原样登记。

## 残余（精确登记，不标反向顶层过 Lean）

载体恒等式 (3.8) `E_r C_q = H_L(y) f_r` 本体**仍未证**：
本批闭合的是其上游 Lemma 3.1 特征延拓（相对不可约 +
系数消失/相等二分）与 Fourier 反演提取；从二分到 (3.8)
还需 §3.2 把二元矩阵 `u_{rq}`（`E_r C_q` 的支撑系数）
的矩形恒等式 (3.3) 与对角和 (3.5) 从实际铺砌导出、再经
56C 行/列分类与平方零排除 `Y_*`——该导出（群环系数层
`E_r C_q` 的展开与 `H_L(y) f_r + Y_*` 分解）未形式化；
§§4–6 混合零点恢复与归纳亦未形式化。
`SquareBatch52C.SquareCyclicT2Spec52 p q r` 本体仍未证，
条件接收器仍是 52C `square_reverse_of_spec52`（`hspec`
显式）。未改既有定义/命题；未加实质假设；Terra 未消费。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch57C

open Finset Polynomial

/-! ## §1 Lemma 3.1 相对不可约（`k ≥ 1`）：`minpoly ℚ(η) ζ = X^p - ξ` -/

/-- **相对不可约（Li Lemma 3.1 本体）**：`p` 素数、`p ∤ n`、
`k ≥ 1`、`η` 本原 `n·p^k` 次根、`ζ` 本原 `p^{k+1}` 次根时，
`ζ^p ∈ ℚ(η)` 且 `ζ` 在 `ℚ(η)` 上的极小多项式恰为
`X^p - C ξ_K`。即特征从约化群（`p^k` 层）延拓到 `p^{k+1}`
层时相对次数恰为 `p`，无更低次数关系。 -/
theorem minpoly_adjoin_prime_pow_succ57 {p n k : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hk : 1 ≤ k)
    {η ζ : ℂ} (hη : IsPrimitiveRoot η (n * p ^ k))
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    ∃ ξK : IntermediateField.adjoin ℚ {η},
      (ξK : ℂ) = ζ ^ p
        ∧ minpoly (IntermediateField.adjoin ℚ {η}) ζ
          = Polynomial.X ^ p - Polynomial.C ξK := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  haveI : NeZero p := ⟨hp0⟩
  haveI : NeZero (n * p ^ k) :=
    ⟨Nat.mul_ne_zero hn0 (pow_ne_zero k hp0)⟩
  haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp0⟩
  have hcop : Nat.Coprime n (p ^ k) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).symm.pow_right k
  -- ξ = ζ^p 是本原 p^k 次根，且落在 ℚ(η) 中
  have hξprim : IsPrimitiveRoot (ζ ^ p) (p ^ k) := by
    have h := hζ.pow (by positivity : 0 < p ^ (k + 1))
      (show p ^ (k + 1) = p * p ^ k by rw [pow_succ'])
    exact h
  have hηn : IsPrimitiveRoot (η ^ n) (p ^ k) := by
    have h := hη.pow (by positivity : 0 < n * p ^ k)
      (show n * p ^ k = n * p ^ k from rfl)
    exact h
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp0⟩
  obtain ⟨u, _hu, huξ⟩ := hηn.eq_pow_of_pow_eq_one
    (k := p ^ k) hξprim.pow_eq_one
  -- ξK := η^(n*u) ∈ ℚ(η)，像为 ζ^p
  have hηmem : η ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ {η} rfl
  refine ⟨⟨η ^ (n * u),
    IntermediateField.pow_mem _ hηmem (n * u)⟩, ?_, ?_⟩
  · show η ^ (n * u) = ζ ^ p
    rw [pow_mul]
    exact huξ
  · -- 次数下界：deg minpoly ≥ p
    set K := IntermediateField.adjoin ℚ ({η} : Set ℂ) with hK
    set L := IntermediateField.adjoin K ({ζ} : Set ℂ) with hL
    have hηint : IsIntegral ℚ η :=
      IsIntegral.of_pow (by positivity) (hη.pow_eq_one ▸ isIntegral_one)
    have hζint : IsIntegral K ζ :=
      IsIntegral.of_pow (by positivity) (hζ.pow_eq_one ▸ isIntegral_one)
    haveI : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional hηint
    haveI : FiniteDimensional K L :=
      IntermediateField.adjoin.finiteDimensional hζint
    haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
    have hKcyc : IsCyclotomicExtension {n * p ^ k} ℚ K := by
      change IsCyclotomicExtension {n * p ^ k} ℚ
        (IntermediateField.adjoin ℚ {η}).toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        hηint.isAlgebraic]
      exact hη.adjoin_isCyclotomicExtension ℚ
    have hKdim : Module.finrank ℚ K = (n * p ^ k).totient :=
      IsCyclotomicExtension.finrank K
        (cyclotomic.irreducible_rat (by positivity))
    have hLdim : Module.finrank K L = (minpoly K ζ).natDegree :=
      IntermediateField.adjoin.finrank hζint
    let ηK : K := IntermediateField.AdjoinSimple.gen ℚ η
    let ζL : L := IntermediateField.AdjoinSimple.gen K ζ
    have hηK : IsPrimitiveRoot ηK (n * p ^ k) :=
      IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
    have hζL : IsPrimitiveRoot ζL (p ^ (k + 1)) :=
      IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    have hηL : IsPrimitiveRoot (algebraMap K L ηK) (n * p ^ k) :=
      hηK.map_of_injective (algebraMap K L).injective
    have hlcm : Nat.lcm (n * p ^ k) (p ^ (k + 1)) = n * p ^ (k + 1) := by
      apply Nat.dvd_antisymm
      · apply Nat.lcm_dvd
        · exact Nat.mul_dvd_mul_left n (pow_dvd_pow p (by omega))
        · exact dvd_mul_left _ _
      · have hcop' : Nat.Coprime n (p ^ (k + 1)) :=
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).symm.pow_right _
        apply hcop'.mul_dvd_of_dvd_of_dvd
        · exact dvd_trans (dvd_mul_right n (p ^ k)) (Nat.dvd_lcm_left _ _)
        · exact Nat.dvd_lcm_right _ _
    have hlower := hηL.lcm_totient_le_finrank (K := ℚ) hζL
      (by rw [hlcm]
          exact cyclotomic.irreducible_rat
            (Nat.mul_pos (Nat.pos_of_ne_zero hn0) (pow_pos hp.pos _)))
    rw [hlcm, ← Module.finrank_mul_finrank ℚ K L, hKdim, hLdim]
      at hlower
    -- φ(n p^{k+1}) = p · φ(n p^k)
    have hφ : (n * p ^ (k + 1)).totient
        = p * (n * p ^ k).totient := by
      have hcop1 : Nat.Coprime n (p ^ (k + 1)) :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).symm.pow_right _
      rw [Nat.totient_mul hcop1, Nat.totient_mul hcop,
        Nat.totient_prime_pow hp (by omega : 0 < k + 1),
        Nat.totient_prime_pow hp (by omega : 0 < k)]
      have hk' : k - 1 + 1 = k := by omega
      have hpow : p ^ (k + 1 - 1) = p * p ^ (k - 1) := by
        rw [show k + 1 - 1 = k from rfl, ← hk', pow_succ,
          show k - 1 + 1 - 1 = k - 1 by omega]
        ring
      rw [hpow]
      ring
    rw [hφ] at hlower
    have hφpos : 0 < (n * p ^ k).totient :=
      Nat.totient_pos.mpr (by positivity)
    have hdeg : p ≤ (minpoly K ζ).natDegree := by
      nlinarith [hlower, hφpos]
    -- X^p - C ξK 首一、次数 p、ζ 为根
    have hmonic : (Polynomial.X ^ p
        - Polynomial.C (⟨η ^ (n * u),
          IntermediateField.pow_mem _ hηmem (n * u)⟩ : K)).Monic :=
      Polynomial.monic_X_pow_sub_C _ hp0
    have hdegX : (Polynomial.X ^ p
        - Polynomial.C (⟨η ^ (n * u),
          IntermediateField.pow_mem _ hηmem (n * u)⟩ : K)).natDegree = p :=
      Polynomial.natDegree_X_pow_sub_C
    have heval : Polynomial.aeval ζ (Polynomial.X ^ p
        - Polynomial.C (⟨η ^ (n * u),
          IntermediateField.pow_mem _ hηmem (n * u)⟩ : K)) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      show ζ ^ p - η ^ (n * u) = 0
      rw [pow_mul, huξ, sub_self]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hζint)
      hmonic (minpoly.dvd K ζ heval)
      (by rw [hdegX]; exact hdeg)).symm


/-! ## §2 系数消失（`k ≥ 1`）与系数相等（`k = 0`）：Lemma 3.1 二分 -/

/-- **系数消失（Li Lemma 3.1，`k ≥ 1`）**：切片 Fourier 系数
`c_r ∈ ℚ(η)` 在延拓特征处组装为零 ⇒ 全部 `c_r = 0`。 -/
theorem coeff_eq_zero57 {p n k : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hk : 1 ≤ k)
    {η ζ : ℂ} (hη : IsPrimitiveRoot η (n * p ^ k))
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    {c : Fin p → IntermediateField.adjoin ℚ {η}}
    (hzero : ∑ r : Fin p, (c r : ℂ) * ζ ^ r.val = 0) :
    ∀ r, c r = 0 := by
  classical
  obtain ⟨ξK, _hξ, hmin⟩ :=
    minpoly_adjoin_prime_pow_succ57 hp hn hn0 hk hη hζ
  have hdeg : (∑ r : Fin p, Polynomial.monomial r.val (c r)).natDegree
      < p := by
    have hppos := hp.pos
    rcases Nat.eq_zero_or_pos
        (∑ r : Fin p, Polynomial.monomial r.val (c r)).natDegree
      with h0 | h0
    · omega
    · apply lt_of_le_of_lt _ (by omega : p - 1 < p)
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro r _
      exact (Polynomial.natDegree_monomial_le _).trans (by
        have := r.isLt
        omega)
  have heval : Polynomial.aeval ζ
      (∑ r : Fin p, Polynomial.monomial r.val (c r)) = 0 := by
    simpa [Polynomial.aeval_monomial] using hzero
  have hζint : IsIntegral (IntermediateField.adjoin ℚ {η}) ζ :=
    IsIntegral.of_pow (pow_pos hp.pos _)
      (hζ.pow_eq_one ▸ isIntegral_one)
  have hdvd : minpoly (IntermediateField.adjoin ℚ {η}) ζ
      ∣ ∑ r : Fin p, Polynomial.monomial r.val (c r) :=
    minpoly.dvd (IntermediateField.adjoin ℚ {η}) ζ heval
  rw [hmin] at hdvd
  have hP0 : (∑ r : Fin p, Polynomial.monomial r.val (c r)) = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_X_pow_sub_C] at hle
    omega
  intro r
  have hcoeff := congrArg
    (fun P : (IntermediateField.adjoin ℚ {η})[X] => P.coeff r.val) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Fin.val_inj, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single r] at hcoeff
  · simpa using hcoeff
  · intro s _ hsr
    simp [hsr]
  · intro hr'
    exact absurd (Finset.mem_univ r) hr'

/-- **系数相等（Li Lemma 3.1，`k = 0`）**：横截层切片系数
`c_r ∈ ℚ(η)`（`η` 本原 `n` 次、`p ∤ n`）在 `p` 延拓特征处
组装为零 ⇒ 全部 `c_r` 相等。消费既有互素分圆刚性
（`Φ_p` 在 `ℚ(η)` 上不可约）。 -/
theorem coeff_all_eq57 {p n : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0)
    {η ω : ℂ} (hη : IsPrimitiveRoot η n)
    (hω : IsPrimitiveRoot ω p)
    {c : Fin p → IntermediateField.adjoin ℚ {η}}
    (hzero : ∑ r : Fin p, (c r : ℂ) * ω ^ r.val = 0) :
    ∀ r s, c r = c s := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero n := ⟨hn0⟩
  exact FugledeAudit.coprime_prime_coefficient_rigidity p n hp
    (((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)) ω η hω hη c hzero

/-- **铺砌二分（(3.2) 系数形，`k ≥ 1`）**：两组切片系数在
延拓特征处乘积为零 ⇒ 一侧切片 Fourier 全零。 -/
theorem dichotomy57 {p n k : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hk : 1 ≤ k)
    {η ζ : ℂ} (hη : IsPrimitiveRoot η (n * p ^ k))
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    {c d : Fin p → IntermediateField.adjoin ℚ {η}}
    (hprod : (∑ r : Fin p, (c r : ℂ) * ζ ^ r.val)
      * (∑ r : Fin p, (d r : ℂ) * ζ ^ r.val) = 0) :
    (∀ r, c r = 0) ∨ (∀ r, d r = 0) := by
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (coeff_eq_zero57 hp hn hn0 hk hη hζ h)
  · exact Or.inr (coeff_eq_zero57 hp hn hn0 hk hη hζ h)

/-- **铺砌二分（(3.2) 系数形，`k = 0`）**：横截层乘积为零
⇒ 一侧切片 Fourier 全相等（均布侧的特征形）。 -/
theorem dichotomy_zero57 {p n : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0)
    {η ω : ℂ} (hη : IsPrimitiveRoot η n)
    (hω : IsPrimitiveRoot ω p)
    {c d : Fin p → IntermediateField.adjoin ℚ {η}}
    (hprod : (∑ r : Fin p, (c r : ℂ) * ω ^ r.val)
      * (∑ r : Fin p, (d r : ℂ) * ω ^ r.val) = 0) :
    (∀ r s, c r = c s) ∨ (∀ r s, d r = d s) := by
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (coeff_all_eq57 hp hn hn0 hη hω h)
  · exact Or.inr (coeff_all_eq57 hp hn hn0 hη hω h)

/-- 几何和消失：`β ≠ 1`、`β^m = 1` ⇒ `∑ j < m, β^j = 0`。 -/
theorem geom_sum_eq_zero57 {β : ℂ} (hβ : β ≠ 1) {m : ℕ}
    (hm : β ^ m = 1) : ∑ j ∈ Finset.range m, β ^ j = 0 := by
  have h := geom_sum_mul β m
  rw [hm] at h
  have h2 : (∑ j ∈ Finset.range m, β ^ j) * (β - 1) = 0 := by
    rw [h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd (sub_eq_zero.mp h3) hβ

/-! ## §3 有限 Fourier 反演（(3.3) 提取形） -/

/-- **逆 DFT 提取**：延拓值 `A_j = ∑ s, c_s ω^{j·s}`（`ω`
本原 `p` 次）经逆变换精确恢复系数：`p • c_r = ∑ j,
ω^{(p-r)·j} A_j`。这是 (3.3) 从延拓特征方程提取系数
恒等式的机制。 -/
theorem fourier_inversion57 {p : ℕ} (hp : p.Prime)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p) (c : Fin p → ℂ) (r : Fin p) :
    (p : ℂ) * c r
      = ∑ j : Fin p, ω ^ ((p - r.val) * j.val)
          * ∑ s : Fin p, c s * ω ^ (j.val * s.val) := by
  classical
  symm
  rw [Finset.sum_congr rfl
    (g := fun j : Fin p => ∑ s : Fin p,
      ω ^ ((p - r.val) * j.val) * (c s * ω ^ (j.val * s.val)))
    (fun j _ => Finset.mul_sum _ _ _)]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single r]
  · -- s = r 项：每项 ω^{j·p} = 1
    rw [Finset.sum_congr rfl (g := fun _ : Fin p => c r) (fun j _ => by
      have hexp : (p - r.val) * j.val + j.val * r.val = j.val * p := by
        have hr := r.isLt
        rw [mul_comm j.val r.val, ← add_mul,
          Nat.sub_add_cancel hr.le, mul_comm]
      calc ω ^ ((p - r.val) * j.val) * (c r * ω ^ (j.val * r.val))
          = c r * ω ^ ((p - r.val) * j.val + j.val * r.val) := by
            rw [pow_add]; ring
        _ = c r := by
            rw [hexp, mul_comm j.val p, pow_mul, hω.pow_eq_one, one_pow, mul_one])]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  · intro s _ hsr
    -- s ≠ r：几何和为零
    have hβ : ω ^ (p - r.val + s.val) ≠ 1 := by
      intro h1
      have hdvd : p ∣ p - r.val + s.val :=
        (hω.pow_eq_one_iff_dvd _).mp h1
      have hr := r.isLt
      have hs := s.isLt
      have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
      obtain ⟨t, ht⟩ := hdvd
      rcases t with _ | _ | t
      · simp at ht
        omega
      · simp at ht
        omega
      · have ht' : p - r.val + s.val = p * (t + 2) := ht
        have hge : 2 * p ≤ p * (t + 2) := by
          have := Nat.mul_le_mul_left p (show 2 ≤ t + 2 by omega)
          simpa [mul_comm] using this
        have hpr : p - r.val + r.val = p :=
          Nat.sub_add_cancel hr.le
        omega
    have hsum : ∑ j : Fin p, ω ^ ((p - r.val) * j.val)
        * (c s * ω ^ (j.val * s.val)) = 0 := by
      rw [Finset.sum_congr rfl
        (g := fun j : Fin p => c s * (ω ^ (p - r.val + s.val)) ^ j.val)
        (fun j _ => by
          calc ω ^ ((p - r.val) * j.val) * (c s * ω ^ (j.val * s.val))
              = c s * ω ^ ((p - r.val) * j.val + j.val * s.val) := by
                rw [pow_add]; ring
            _ = c s * (ω ^ (p - r.val + s.val)) ^ j.val := by
                rw [← pow_mul]
                congr 2
                ring)]
      rw [← Finset.mul_sum]
      have hgeom : ∑ j : Fin p, (ω ^ (p - r.val + s.val)) ^ j.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        exact geom_sum_eq_zero57 hβ
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one,
            one_pow])
      rw [hgeom, mul_zero]
    exact hsum
  · intro hr'
    exact absurd (Finset.mem_univ r) hr'

/-! ## §4 实际切片应用：乘积群铺砌的低位切片 Fourier 二分 -/

/-- 低位切片 Fourier 系数（实际集、实际特征）：`P ⊆ ZMod n ×
ZMod (p^K)` 在横截特征 `α`（本原 `n` 次）与约化 `p` 特征
`ξ`（本原 `p^{K-1}` 次）处、按低位数字 `r` 的切片和
（与 56C `digitSlice56 P r` 的低位部分同指标；本文件直接
以低位部分求和，不经像集搬运）。 -/
def sliceFourier57 {n p K : ℕ} (P : Finset (ZMod n × ZMod (p ^ K)))
    (α ξ : ℂ) (r : ℕ) : ℂ :=
  ∑ x ∈ P.filter (fun x => x.2.val % p = r),
    α ^ x.1.val * ξ ^ (x.2.val / p)

/-- 切片组装：延拓特征 `(α, ζ)`（`ζ^p = ξ`）处的 Fourier
值 = `∑ r, sliceFourier57 P α ξ r · ζ^r`。 -/
theorem fourier_eq_sum_slice57 {n p K : ℕ} (hp : 0 < p)
    (P : Finset (ZMod n × ZMod (p ^ K))) (α ζ : ℂ) :
    ∑ x ∈ P, α ^ x.1.val * ζ ^ x.2.val
      = ∑ r ∈ Finset.range p, sliceFourier57 P α (ζ ^ p) r * ζ ^ r := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := P) (t := Finset.range p)
    (g := fun x : ZMod n × ZMod (p ^ K) => x.2.val % p)
    (f := fun x : ZMod n × ZMod (p ^ K) => α ^ x.1.val * ζ ^ x.2.val)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))]
  apply Finset.sum_congr rfl
  intro r _
  rw [sliceFourier57, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hxr : x.2.val % p = r := (Finset.mem_filter.mp hx).2
  have hdecomp : x.2.val = r + p * (x.2.val / p) := by
    have hdm := Nat.div_add_mod x.2.val p
    omega
  nth_rewrite 1 [hdecomp]
  rw [pow_add, pow_mul]
  ring

/-- **实际切片二分（Li §3 桥的实际集形，`K ≥ 2`）**：
`A ⊕ B = ZMod n × ZMod (p^K)`（`p` 素数、`p ∤ n`、`K ≥ 2`），
横截特征 `α` 本原 `n` 次、顶层特征 `ζ` 本原 `p^K` 次，
且延拓特征 `(α, ζ)` 非平凡（`α ≠ 1 ∨ ζ ≠ 1`，`K ≥ 2` 时
`ζ ≠ 1` 自动）时：一侧全部低位切片在约化特征 `(α, ζ^p)`
处 Fourier 消失。机制：铺砌 ⇒ 延拓特征处乘积为零
（特征和乘积 = 全群特征和 = 0）⇒ 切片组装 ⇒ Lemma 3.1
系数消失（系数落在 `ℚ(η)`，`η` 本原 `n·p^{K-1}` 次，
`α` 与 `ζ^p` 均为 `η` 的幂）。 -/
theorem slice_dichotomy57 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hK : 2 ≤ K)
    {A B : Finset (ZMod n × ZMod (p ^ K))}
    (hAB : ReverseV7.TilesPair A B)
    {α ζ : ℂ} (hα : IsPrimitiveRoot α n)
    (hζ : IsPrimitiveRoot ζ (p ^ K)) :
    (∀ r < p, sliceFourier57 A α (ζ ^ p) r = 0)
      ∨ (∀ r < p, sliceFourier57 B α (ζ ^ p) r = 0) := by
  classical
  -- η 本原 n·p^{K-1} 次，α 与 ζ^p 均为 η 的幂
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨η, hη⟩ := ReverseV7.exists_primitiveRoot (n * p ^ (K - 1))
    (Nat.mul_pos (Nat.pos_of_ne_zero hn0) (pow_pos hp.pos _))
  have hαpow : ∃ a, η ^ a = α := by
    have h1 : IsPrimitiveRoot (η ^ (p ^ (K - 1))) n := by
      have h := hη.pow (Nat.mul_pos (Nat.pos_of_ne_zero hn0)
        (pow_pos hp.pos _))
        (show n * p ^ (K - 1) = p ^ (K - 1) * n by ring)
      exact h
    obtain ⟨a, _ha, haα⟩ := h1.eq_pow_of_pow_eq_one hα.pow_eq_one
    exact ⟨p ^ (K - 1) * a, by rw [pow_mul]; exact haα⟩
  have hξpow : ∃ b, η ^ b = ζ ^ p := by
    have hξ : IsPrimitiveRoot (ζ ^ p) (p ^ (K - 1)) := by
      have h := hζ.pow (pow_pos hp.pos K)
        (show p ^ K = p * p ^ (K - 1) by
          rw [← pow_succ']
          congr 1
          omega)
      exact h
    have h1 : IsPrimitiveRoot (η ^ n) (p ^ (K - 1)) := by
      have h := hη.pow (Nat.mul_pos (Nat.pos_of_ne_zero hn0)
        (pow_pos hp.pos _))
        (show n * p ^ (K - 1) = n * p ^ (K - 1) from rfl)
      exact h
    obtain ⟨b, _hb, hbξ⟩ := h1.eq_pow_of_pow_eq_one hξ.pow_eq_one
    exact ⟨n * b, by rw [pow_mul]; exact hbξ⟩
  obtain ⟨a, haα⟩ := hαpow
  obtain ⟨b, hbξ⟩ := hξpow
  -- 切片系数落在 ℚ(η)
  have hηmem : η ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ {η} rfl
  have hmem : ∀ (P : Finset (ZMod n × ZMod (p ^ K))) (r : ℕ),
      sliceFourier57 P α (ζ ^ p) r
        ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) := by
    intro P r
    rw [sliceFourier57]
    apply IntermediateField.sum_mem
    intro x _
    apply IntermediateField.mul_mem
    · rw [← haα, ← pow_mul]
      exact IntermediateField.pow_mem _ hηmem (a * x.1.val)
    · rw [← hbξ, ← pow_mul]
      exact IntermediateField.pow_mem _ hηmem (b * (x.2.val / p))
  -- 铺砌 ⇒ 延拓特征乘积为零（AddChar 路线，同 52C 机制）
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have h2 : p ^ K ∣ 1 := by
      have := (hζ.pow_eq_one_iff_dvd 1).mp (by rw [h1]; simp)
      exact this
    have h3 : p ^ K ≤ 1 := Nat.le_of_dvd (by norm_num) h2
    have h4 : 4 ≤ p ^ K := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
        _ ≤ p ^ K := Nat.pow_le_pow_left hp.two_le K
    omega
  set χ : AddChar (ZMod n × ZMod (p ^ K)) ℂ :=
    (AddChar.zmodChar n hα.pow_eq_one).compAddMonoidHom
        (AddMonoidHom.fst (ZMod n) (ZMod (p ^ K)))
      * (AddChar.zmodChar (p ^ K) hζ.pow_eq_one).compAddMonoidHom
        (AddMonoidHom.snd (ZMod n) (ZMod (p ^ K))) with hχ
  have hχapply : ∀ x : ZMod n × ZMod (p ^ K),
      χ x = α ^ x.1.val * ζ ^ x.2.val := by
    intro x
    simp [hχ, AddChar.mul_apply, AddChar.compAddMonoidHom_apply,
      AddChar.zmodChar_apply]
  have hχ1 : χ ≠ 1 := by
    intro hχeq
    have h1 : χ (0, 1) = 1 := by rw [hχeq]; rfl
    rw [hχapply] at h1
    have h1lt : 1 < p ^ K :=
      one_lt_pow₀ hp.one_lt (by omega : K ≠ 0)
    haveI : Fact (1 < p ^ K) := ⟨h1lt⟩
    simp [ZMod.val_one] at h1
    exact hζ1 h1
  have hprod : (∑ x ∈ A, α ^ x.1.val * ζ ^ x.2.val)
      * (∑ x ∈ B, α ^ x.1.val * ζ ^ x.2.val) = 0 := by
    have hsum : ∀ S : Finset (ZMod n × ZMod (p ^ K)),
        ∑ x ∈ S, α ^ x.1.val * ζ ^ x.2.val = ∑ x ∈ S, χ x :=
      fun S => Finset.sum_congr rfl (fun x _ => (hχapply x).symm)
    rw [hsum A, hsum B, Finset.sum_mul_sum]
    have hbij : ∑ i ∈ A, ∑ j ∈ B, χ i * χ j
        = ∑ g : ZMod n × ZMod (p ^ K), χ g := by
      rw [← Finset.sum_product']
      apply Finset.sum_bij (fun p _ => p.1 + p.2)
      · intro p _
        exact Finset.mem_univ _
      · intro p hp' p' hp'' heq
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp'
        obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hp''
        have hinj := hAB.injective
          (a₁ := ((⟨p.1, ha⟩ : A), (⟨p.2, hb⟩ : B)))
          (a₂ := ((⟨p'.1, ha'⟩ : A), (⟨p'.2, hb'⟩ : B))) heq
        exact Prod.ext (congrArg (fun q : A × B => q.1.val) hinj)
          (congrArg (fun q : A × B => q.2.val) hinj)
      · intro z _
        obtain ⟨⟨a, b⟩, hab⟩ := hAB.surjective z
        exact ⟨(a.val, b.val),
          Finset.mem_product.mpr ⟨a.property, b.property⟩, hab⟩
      · intro p _
        exact (AddChar.map_add_eq_mul χ p.1 p.2).symm
    rw [hbij]
    exact AddChar.sum_eq_zero_of_ne_one hχ1
  -- 组装 + 系数消失
  rw [fourier_eq_sum_slice57 hp.pos A α ζ,
    fourier_eq_sum_slice57 hp.pos B α ζ] at hprod
  -- 转 Fin p 指标
  have hfin : ∀ P : Finset (ZMod n × ZMod (p ^ K)),
      ∑ r ∈ Finset.range p, sliceFourier57 P α (ζ ^ p) r * ζ ^ r
        = ∑ r : Fin p, ((⟨sliceFourier57 P α (ζ ^ p) r.val,
            hmem P r.val⟩ :
            IntermediateField.adjoin ℚ {η}) : ℂ) * ζ ^ r.val := by
    intro P
    rw [Finset.sum_range]
  rw [hfin A, hfin B] at hprod
  have hk : 1 ≤ K - 1 := by omega
  have hζ' : IsPrimitiveRoot ζ (p ^ ((K - 1) + 1)) := by
    have : K - 1 + 1 = K := by omega
    rw [this]
    exact hζ
  rcases dichotomy57 hp hn hn0 hk hη hζ' hprod with h | h
  · left
    intro r hr
    have := h ⟨r, hr⟩
    exact Subtype.ext_iff.mp this
  · right
    intro r hr
    have := h ⟨r, hr⟩
    exact Subtype.ext_iff.mp this

/-! ## §5 与 56C 三块的接合登记 + 条件接收器 -/

/-- 56C 行/列分类原签名真调用（`Y_*` 排除块一）：二元矩阵
矩形恒等式 + 对角和 ⇒ 行形或列形。 -/
theorem row_or_column57 {p : ℕ} [NeZero p]
    {u : ZMod p → ZMod p → ℤ}
    (hbin : ∀ r q, u r q = 0 ∨ u r q = 1)
    (hrect : ∀ r r' q q',
      u r q + u r' q' = u r q' + u r' q)
    (hdiag : ∀ c, ∑ r : ZMod p, u r (c - r) = 1) :
    (∃ r₀, (∀ q, u r₀ q = 1) ∧ ∀ r, r ≠ r₀ → ∀ q, u r q = 0)
    ∨ (∃ q₀, (∀ r, u r q₀ = 1) ∧ ∀ q, q ≠ q₀ → ∀ r, u r q = 0) :=
  SquareBatch56C.row_or_column56 hbin hrect hdiag

/-- 56C minor 求和 + 平方零原签名真调用（`Y_*` 排除块二三）：
minor 全零 ⇒ 和式乘积零；`X + Y = H`、`H·Y = 0`、`X·Y = 0`
⇒ 约化环中 `Y = 0`。 -/
theorem minor_and_sq57 {R : Type*} [CommRing R] [IsReduced R]
    {p : ℕ} [NeZero p] {f g : Fin p → R}
    (h : ∀ r q, (f r - f 0) * (g q - g 0) = 0)
    {X Y H : R} (hsum : X + Y = H) (hHY : H * Y = 0)
    (hXY : X * Y = 0) :
    (∑ r, f r - p • f 0) * (∑ q, g q - p • g 0) = 0 ∧ Y = 0 :=
  ⟨SquareBatch56C.minor_sum56 h,
    SquareBatch56C.eq_zero_of_sq_eq_zero56
      (SquareBatch56C.sq_eq_zero56 hsum hHY hXY)⟩

/-- 条件接收器原样登记（52C）：`SquareCyclicT2Spec52` 本体
未证，本定理条件于 `hspec`，不标无条件反向。 -/
theorem square_reverse_of_spec57 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : SquareBatch52C.SquareCyclicT2Spec52 p q r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  SquareBatch52C.square_reverse_of_spec52 hp hq hr hpq hpr hqr
    hspec hX hTiles

/-! ## §6 真例（含 2）：`ZMod 3 × ZMod 4` 实际铺砌切片二分 -/

/-- 真例：`A = {(0,0),(0,1)}`、`B = {(i, 2j)}` 在
`ZMod 3 × ZMod 4` 真铺砌（`p = 2`、`n = 3`、`K = 2`，含 2）；
对任意本原 3 次根 `α` 与本原 4 次根 `ζ`，切片二分给出
一侧全部低位切片在约化特征 `(α, ζ²)` 处消失——实际
`B` 侧切片 `r = 0` 为 `{(i,0),(i,1)}` 的 Fourier 和
`(1+α+α²)(1+ζ²) = 0`、`r = 1` 为空。真调用
`slice_dichotomy57`。 -/
theorem example57 {α ζ : ℂ} (hα : IsPrimitiveRoot α 3)
    (hζ : IsPrimitiveRoot ζ 4) :
    (∀ r < 2, sliceFourier57 (n := 3) (p := 2) (K := 2)
        ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod 4)) α (ζ ^ 2) r = 0)
      ∨ (∀ r < 2, sliceFourier57 (n := 3) (p := 2) (K := 2)
        ({(0, 0), (1, 0), (2, 0), (0, 2), (1, 2), (2, 2)} :
          Finset (ZMod 3 × ZMod 4)) α (ζ ^ 2) r = 0) := by
  have hpair : ReverseV7.TilesPair
      ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod 4))
      ({(0, 0), (1, 0), (2, 0), (0, 2), (1, 2), (2, 2)} :
        Finset (ZMod 3 × ZMod 4)) := by
    constructor
    · intro x y hxy
      have hinj : ∀ x y : ({(0, 0), (0, 1)} :
          Finset (ZMod 3 × ZMod 4)) × ({(0, 0), (1, 0), (2, 0),
          (0, 2), (1, 2), (2, 2)} : Finset (ZMod 3 × ZMod 4)),
          x.1.val + x.2.val = y.1.val + y.2.val → x = y := by decide
      exact hinj x y hxy
    · intro g
      have hsurj : ∀ g : ZMod 3 × ZMod 4,
          ∃ a ∈ ({(0, 0), (0, 1)} : Finset (ZMod 3 × ZMod 4)),
          ∃ b ∈ ({(0, 0), (1, 0), (2, 0), (0, 2), (1, 2), (2, 2)} :
            Finset (ZMod 3 × ZMod 4)), a + b = g := by decide
      obtain ⟨a, ha, b, hb, hab⟩ := hsurj g
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have h := slice_dichotomy57 (p := 2) (n := 3) (K := 2)
    (by decide) (by decide) (by norm_num) (by norm_num) hpair hα hζ
  exact h

#check @minpoly_adjoin_prime_pow_succ57
#check @coeff_eq_zero57
#check @coeff_all_eq57
#check @dichotomy57
#check @dichotomy_zero57
#check @fourier_inversion57
#check @sliceFourier57
#check @fourier_eq_sum_slice57
#check @slice_dichotomy57
#check @row_or_column57
#check @minor_and_sq57
#check @square_reverse_of_spec57
#check @example57
#print axioms minpoly_adjoin_prime_pow_succ57
#print axioms coeff_eq_zero57
#print axioms coeff_all_eq57
#print axioms dichotomy57
#print axioms dichotomy_zero57
#print axioms fourier_inversion57
#print axioms fourier_eq_sum_slice57
#print axioms slice_dichotomy57
#print axioms row_or_column57
#print axioms minor_and_sq57
#print axioms square_reverse_of_spec57
#print axioms example57

end PaqBRC.SquareBatch57C
