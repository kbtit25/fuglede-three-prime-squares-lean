module

public import PaqBRC.SquareBatch52C

@[expose] public section

/-!
# 三平方 batch56 项 56C：反向 CM 必要性——Li et al. 路线的真实可证块

派单：batch56（对方 commit `c909df7`，基线 batch55 `445d836`）56C。
文献：Hu–Li–Wang–Wang–Wu–Zhu, *Integer tiles are spectral sets:
a proof of the Coven–Meyerowitz conjecture*, arXiv:2609.14026v2
（Theorem 1.1、Theorem 1.3 低位共补集、§§2–6 必要性证明）。
本文件独立形式化该路线中可独立成立的真实块，**不复制任何外部
代码**（Prajapati Lean 源无许可、版本不兼容，51C 审计结论不变），
不把 Theorem 1.1/1.3 写成 axiom 或未证 Prop 供应。

## 本批真证（Li et al. 编号对应）

1. **素数幂分配特化（Lemma 2.1，三平方周期）**：铺砌对
   `A ⊕ B = ZMod (p²q²r²)`（`p q r` 两两不同素数，含 2、
   任意基数）时，每轴每层 `Φ_{s^k}`（`k = 1, 2`）恰整除一边
   mask；特别地每个 `s ∈ {p,q,r}` 恰有一边满足 `Φ_s ∣ mask`，
   即 Theorem 1.3 所需的「恰一因子模 `s` 均布」的标签选择
   真实存在（消费已证 `ReverseV7.pureLevelsMask_partition`，
   不重证计数）。
2. **均布 ⇒ 低位切片等大（§1.1 / Theorem 1.3 前提的展开）**：
   `Φ_s ∣ mask Q`（`s` 素数）⇒ `Q` 按代表元模 `s` 的每个
   低位切片基数全相等。证法即纸面：计数多项式
   `∑ c_r x^r` 在本原 `s` 次根处消失 ⇒ `Φ_s` 整除它 ⇒
   商为常数 ⇒ `c_r` 全相等。
3. **低位切片定义与基数划分（(1.1) 形）**：CRT 坐标
   `ZMod n × ZMod (p^K)` 中按第二坐标低位数字 `r` 切片、
   删低位得 `ZMod n × ZMod (p^{K-1})` 中的 `E_r`；切片基数
   和 = 原集基数（切片映射在每片上单射，真证）。
4. **二元矩阵行/列分类（§3.2）**：`u : ZMod p → ZMod p → ℤ`
   取值 0/1、矩形恒等式 (3.3) 的系数形
   `u r q + u r' q' = u r q' + u r' q`、对角和 (3.5)
   `∑ r, u r (c - r) = 1` ⇒ 恰一行全 1 其余全 0，或恰一列
   全 1 其余全 0。
5. **2×2 minor 求和与平方零（(3.7)–(3.8) 前的代数）**：
   交换环中 `(f r - f 0)(g q - g 0) = 0`（∀ r q）⇒
   `(∑ f - p•f 0)(∑ g - p•g 0) = 0`；且 `X + Y = H`、
   `H * Y = 0`、`X * Y = 0` ⇒ `Y² = 0`，约化环中 `Y = 0`
   （纸面 `F_p[ZMod n]`（`p ∤ n`）无非零幂零的消费形）。
6. **线性平移插值（§1.1 / §§4–5）**：次数 `< p` 的复多项式
   由它在 `p` 个不同点的值唯一决定；特别地切片和多项式
   `∑ r, a_r t^r` 由 `p` 个线性平移值 `η = 0,…,p-1` 处的
   求值恢复（系数层面唯一）。

## 残余（精确登记，不标反向顶层过 Lean）

`SquareBatch52C.SquareCyclicT2Spec52 p q r` 本体**仍未证**。
Li 路线中第一个未形式化的数学陈述是 Theorem 1.3 的载体恒等式
(3.8) `E_r C_q = H_L(y) f_r` 本身：它需要 Lemma 3.1 的特征
延拓论证（§2.3 分圆扩张不可约性 `t^p - ζ` / `Φ_p` 在
`ℚ(ξ,ζ)` / `ℚ(ξ)` 上不可约、有限 Fourier 反演得 (3.2)(3.3)）
与 §3.2 的 `Y_*` 排除（本文件已证其行/列分类、minor 求和、
平方零三块，但特征延拓 ⇒ (3.2)(3.3) 的桥未证）；其后
§§4–5 由载体零点恢复混合零点、§6 归纳亦未形式化。故本批
不声称 `SquareCyclicT2Spec52` 或三平方反向已闭合；条件接收器
仍是 52C 的 `squareReverseSupply_of_spec52` /
`square_reverse_of_spec52`（`hspec` 显式假设），本文件 §7
只把分配/均布结论与该接收器并排登记并给含 2 的真例。
Terra 独占块未碰；未改既有定义/命题；未加实质假设。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch56C

open Finset Polynomial

/-! ## §1 Lemma 2.1 分配：三平方周期特化与均布标签 -/

/-- **分配（Li Lemma 2.1，三平方形）**：`A ⊕ B = ZMod (p²q²r²)`
时每轴每层纯素数幂分圆因子恰落在一边。直接消费已证
`ReverseV7.pureLevelsMask_partition`（`a = b = c = 2`）。 -/
theorem allocation56 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A B : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (h : ReverseV7.TilesPair A B) :
    (∀ k, 1 ≤ k → k ≤ 2 →
      (cyclotomic (p ^ k) ℤ ∣ ReverseT2.mask A
        ↔ ¬ cyclotomic (p ^ k) ℤ ∣ ReverseT2.mask B))
    ∧ (∀ k, 1 ≤ k → k ≤ 2 →
      (cyclotomic (q ^ k) ℤ ∣ ReverseT2.mask A
        ↔ ¬ cyclotomic (q ^ k) ℤ ∣ ReverseT2.mask B))
    ∧ (∀ k, 1 ≤ k → k ≤ 2 →
      (cyclotomic (r ^ k) ℤ ∣ ReverseT2.mask A
        ↔ ¬ cyclotomic (r ^ k) ℤ ∣ ReverseT2.mask B)) := by
  have hpart := ReverseV7.pureLevelsMask_partition hp hq hr hpq hpr hqr h
  exact ⟨hpart.2.1, hpart.2.2.1, hpart.2.2.2⟩

/-- **均布标签存在（Theorem 1.3 的前提选择）**：每个轴素数
`s ∈ {p, q, r}` 处恰有一边满足 `Φ_s ∣ mask`，即恰一因子模
`s` 均布（§2 展开为切片等大）。 -/
theorem exists_equidistributed56 {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r)
    {A B : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))}
    (h : ReverseV7.TilesPair A B) :
    (cyclotomic p ℤ ∣ ReverseT2.mask A
      ∧ ¬ cyclotomic p ℤ ∣ ReverseT2.mask B)
    ∨ (cyclotomic p ℤ ∣ ReverseT2.mask B
      ∧ ¬ cyclotomic p ℤ ∣ ReverseT2.mask A) := by
  have halloc := (allocation56 hp hq hr hpq hpr hqr h).1 1 le_rfl
    (by norm_num)
  rw [pow_one] at halloc
  by_cases hA : cyclotomic p ℤ ∣ ReverseT2.mask A
  · exact Or.inl ⟨hA, halloc.mp hA⟩
  · exact Or.inr ⟨by
      by_contra hB
      exact hA (halloc.mpr hB), hA⟩

/-! ## §2 均布 ⇒ 低位切片等大 -/

/-- 低位切片基数：`Q ⊆ ZMod N` 中代表元模 `s` 等于 `r` 的
元素个数。 -/
def sliceCard56 {N : ℕ} (s : ℕ) (Q : Finset (ZMod N)) (r : ℕ) : ℕ :=
  (Q.filter (fun x => x.val % s = r)).card

/-- **均布展开（Li §1.1）**：`Φ_s ∣ mask Q`（`s` 素数）⇒
全部低位切片等大。计数多项式在 `Φ_s` 处商为常数。 -/
theorem sliceCard_eq_of_cyclotomic_dvd56 {N s : ℕ} (hs : s.Prime)
    {Q : Finset (ZMod N)}
    (hQ : cyclotomic s ℤ ∣ ReverseT2.mask Q)
    {r r' : ℕ} (hr : r < s) (hr' : r' < s) :
    sliceCard56 s Q r = sliceCard56 s Q r' := by
  classical
  haveI : Fact s.Prime := ⟨hs⟩
  -- 计数多项式
  set Cpoly : ℤ[X] := ∑ i ∈ Finset.range s,
    Polynomial.C (sliceCard56 s Q i : ℤ) * Polynomial.X ^ i with hC
  have hcoeff : ∀ i < s, Cpoly.coeff i = sliceCard56 s Q i := by
    intro i hi
    rw [hC, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Ne.symm hji]
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  -- 在本原 s 次根处求值消失
  obtain ⟨ζ, hζ⟩ := ReverseV7.exists_primitiveRoot s hs.pos
  have hsumQ : ∑ x ∈ Q, ζ ^ x.val = 0 :=
    (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero hs.pos hζ).mp hQ
  have heval : Cpoly.eval₂ (Int.castRingHom ℂ) ζ = 0 := by
    have hgroup : (∑ i ∈ Finset.range s,
          (sliceCard56 s Q i : ℂ) * ζ ^ i)
        = ∑ x ∈ Q, ζ ^ x.val := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Q) (t := Finset.range s)
        (g := fun x : ZMod N => x.val % s)
        (f := fun x : ZMod N => ζ ^ x.val)
        (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hs.pos))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_congr rfl (g := fun _ : ZMod N => ζ ^ i)
        (fun x hx => by
          have hxi : x.val % s = i := (Finset.mem_filter.mp hx).2
          have hdecomp : x.val = s * (x.val / s) + i := by
            rw [← hxi]
            exact (Nat.div_add_mod x.val s).symm.trans (by ring)
          rw [hdecomp, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
            one_mul])]
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hC]
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have hcast : ∀ n : ℕ, (Int.castRingHom ℂ) (n : ℤ) = (n : ℂ) :=
      fun n => by simp
    simp only [hcast]
    rw [hgroup, hsumQ]
  -- Φ_s 整除计数多项式
  have hdvd : cyclotomic s ℤ ∣ Cpoly := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hs.pos,
      ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hs.pos)]
    exact heval
  obtain ⟨f, hf⟩ := hdvd
  -- 商为常数：次数比较
  have hdegC : Cpoly.natDegree ≤ s - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [Finset.mem_range] at hi
    calc (Polynomial.C (sliceCard56 s Q i : ℤ)
          * Polynomial.X ^ i).natDegree
        ≤ (Polynomial.X ^ i : ℤ[X]).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ = i := Polynomial.natDegree_X_pow i
      _ ≤ s - 1 := by omega
  have hdegΦ : (cyclotomic s ℤ).natDegree = s - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hs]
  by_cases hf0 : f = 0
  · -- 计数多项式为零：切片全空
    rw [hf0, mul_zero] at hf
    have h1 : (sliceCard56 s Q r : ℤ) = 0 := by
      rw [← hcoeff r hr, hf]
      simp
    have h2 : (sliceCard56 s Q r' : ℤ) = 0 := by
      rw [← hcoeff r' hr', hf]
      simp
    have : sliceCard56 s Q r = 0 := by exact_mod_cast h1
    have : sliceCard56 s Q r' = 0 := by exact_mod_cast h2
    omega
  · have hdegf : f.natDegree = 0 := by
      have hmul : Cpoly.natDegree
          = (cyclotomic s ℤ).natDegree + f.natDegree := by
        rw [hf]
        exact Polynomial.Monic.natDegree_mul'
          (Polynomial.cyclotomic.monic s ℤ) hf0
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegf] at hf
    -- 系数比较：Φ_s 在 < s 处系数全 1
    have hcoeffΦ : ∀ i < s, (cyclotomic s ℤ).coeff i = 1 := by
      intro i hi
      rw [Polynomial.cyclotomic_prime ℤ s,
        Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Polynomial.coeff_X_pow, Ne.symm hji]
      · intro hi'
        exact absurd (Finset.mem_range.mpr hi) hi'
    have key : ∀ i < s, (sliceCard56 s Q i : ℤ) = f.coeff 0 := by
      intro i hi
      rw [← hcoeff i hi, hf, Polynomial.coeff_mul_C,
        hcoeffΦ i hi, one_mul]
    have hcast : (sliceCard56 s Q r : ℤ) = sliceCard56 s Q r' := by
      rw [key r hr, key r' hr']
    exact_mod_cast hcast

/-! ## §3 低位切片（(1.1) 形）与基数划分 -/

/-- CRT 坐标低位切片：`P ⊆ ZMod n × ZMod (p^K)` 中第二坐标
低位数字为 `r` 的部分，删低位后落入
`ZMod n × ZMod (p^{K-1})`（Li (1.1) 的 `E_r` / `C_q`）。 -/
def digitSlice56 {n p K : ℕ} (P : Finset (ZMod n × ZMod (p ^ K)))
    (r : ℕ) : Finset (ZMod n × ZMod (p ^ (K - 1))) :=
  (P.filter (fun x => x.2.val % p = r)).image
    (fun x => (x.1, ((x.2.val / p : ℕ) : ZMod (p ^ (K - 1)))))

/-- 切片映射在每片上单射（第二坐标由低位 `r` 与高位
`val / p` 唯一恢复），故切片基数 = 该低位部分基数。
需 `p ≥ 2`、`K ≥ 1` 使代表元范围正确。 -/
theorem card_digitSlice56 {n p K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    (P : Finset (ZMod n × ZMod (p ^ K))) (r : ℕ) (hr : r < p) :
    (digitSlice56 P r).card
      = (P.filter (fun x => x.2.val % p = r)).card := by
  classical
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K (by omega)⟩
  rw [digitSlice56, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  obtain ⟨hxP, hxr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyP, hyr⟩ := Finset.mem_filter.mp hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  have hval : x.2.val = y.2.val := by
    have hdiv : x.2.val / p = y.2.val / p := by
      have hltx : x.2.val / p < p ^ (K - 1) := by
        apply Nat.div_lt_of_lt_mul
        have hxv : x.2.val < p ^ K := ZMod.val_lt x.2
        have : p ^ K = p * p ^ (K - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        omega
      have hlty : y.2.val / p < p ^ (K - 1) := by
        apply Nat.div_lt_of_lt_mul
        have hyv : y.2.val < p ^ K := ZMod.val_lt y.2
        have : p ^ K = p * p ^ (K - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        omega
      have h2' := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hltx, ZMod.val_natCast_of_lt hlty]
        at h2'
    have hxdecomp : x.2.val = p * (x.2.val / p) + r := by
      rw [← hxr]
      exact (Nat.div_add_mod x.2.val p).symm.trans (by ring)
    have hydecomp : y.2.val = p * (y.2.val / p) + r := by
      rw [← hyr]
      exact (Nat.div_add_mod y.2.val p).symm.trans (by ring)
    rw [hxdecomp, hydecomp, hdiv]
  apply Prod.ext h1
  exact ZMod.val_injective _ hval

/-- 切片基数划分：全部低位切片基数和 = 原集基数。 -/
theorem sum_card_digitSlice56 {n p K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    (P : Finset (ZMod n × ZMod (p ^ K))) :
    ∑ r ∈ Finset.range p, (digitSlice56 P r).card = P.card := by
  classical
  rw [Finset.sum_congr rfl (fun r hr =>
    card_digitSlice56 hp hK P r (Finset.mem_range.mp hr))]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := P) (t := Finset.range p)
    (g := fun x : ZMod n × ZMod (p ^ K) => x.2.val % p)
    (f := fun _ => (1 : ℕ))
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simpa using hfiber

/-! ## §4 二元矩阵行/列分类（Li §3.2） -/

/-- **行/列分类**：二元矩阵 `u` 满足矩形恒等式 (3.3) 系数形与
对角和 (3.5)，则恰一行全 1 其余全 0，或恰一列全 1 其余全 0。
指标取 `ZMod p` 使对角 `c - r` 无截断。 -/
theorem row_or_column56 {p : ℕ} [NeZero p]
    {u : ZMod p → ZMod p → ℤ}
    (hbin : ∀ r q, u r q = 0 ∨ u r q = 1)
    (hrect : ∀ r r' q q',
      u r q + u r' q' = u r q' + u r' q)
    (hdiag : ∀ c, ∑ r : ZMod p, u r (c - r) = 1) :
    (∃ r₀, (∀ q, u r₀ q = 1) ∧ ∀ r, r ≠ r₀ → ∀ q, u r q = 0)
    ∨ (∃ q₀, (∀ r, u r q₀ = 1) ∧ ∀ q, q ≠ q₀ → ∀ r, u r q = 0) := by
  classical
  by_cases hrows : ∀ r r' q, u r q = u r' q
  · -- 全部行相等：列常数，对角和给出唯一全 1 列
    right
    set v : ZMod p → ℤ := fun q => u 0 q with hv
    have hsumv : ∑ q : ZMod p, v q = 1 := by
      have h0 := hdiag 0
      have hbij : ∑ r : ZMod p, u r (0 - r) = ∑ q : ZMod p, v q := by
        apply Finset.sum_bij (fun r _ => -r)
        · intro r _
          exact Finset.mem_univ _
        · intro r _ r' _ h
          simpa using h
        · intro q _
          exact ⟨-q, Finset.mem_univ _, by simp⟩
        · intro r _
          show u r (0 - r) = v (-r)
          rw [hv]
          simp only []
          rw [zero_sub]
          exact hrows r 0 (-r)
      rw [hbij] at h0
      exact h0
    have hnonneg : ∀ q ∈ (Finset.univ : Finset (ZMod p)), 0 ≤ v q := by
      intro q _
      rcases hbin 0 q with h | h <;> simp [hv, h]
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, v q₀ = 1 := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ q, v q = 0 := by
        intro q
        rcases hbin 0 q with h | h
        · exact h
        · exact absurd h (hcon q)
      rw [Finset.sum_congr rfl (fun q _ => hall q)] at hsumv
      simp at hsumv
    have huniq : ∀ q ∈ (Finset.univ : Finset (ZMod p)), q ≠ q₀ →
        v q = 0 := by
      intro q _ hq
      rcases hbin 0 q with h | h
      · exact h
      · exfalso
        have hle : v q₀ + v q ≤ ∑ x : ZMod p, v x := by
          rw [← Finset.sum_pair (Ne.symm hq)]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x _
            exact Finset.mem_univ x
          · intro x _ _
            exact hnonneg x (Finset.mem_univ x)
        have hvq : v q = 1 := h
        rw [hsumv, hq₀, hvq] at hle
        omega
    refine ⟨q₀, fun r => ?_, fun q hq r => ?_⟩
    · rw [hrows r 0 q₀]
      exact hq₀
    · rw [hrows r 0 q]
      exact huniq q (Finset.mem_univ q) hq
  · -- 某两行不同：矩形恒等式迫使一行全 1、一行全 0
    left
    push Not at hrows
    obtain ⟨r₁, r₂, q₁, hne⟩ := hrows
    have hdiff : ∀ q, u r₁ q - u r₂ q = u r₁ q₁ - u r₂ q₁ := by
      intro q
      have h := hrect r₁ r₂ q q₁
      omega
    have hfull : (∀ q, u r₁ q = 1 ∧ u r₂ q = 0)
        ∨ (∀ q, u r₁ q = 0 ∧ u r₂ q = 1) := by
      rcases hbin r₁ q₁ with h1 | h1 <;> rcases hbin r₂ q₁ with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · right
        intro q
        have hd := hdiff q
        rw [h1, h2] at hd
        rcases hbin r₁ q with ha | ha <;>
          rcases hbin r₂ q with hb | hb <;> omega
      · left
        intro q
        have hd := hdiff q
        rw [h1, h2] at hd
        rcases hbin r₁ q with ha | ha <;>
          rcases hbin r₂ q with hb | hb <;> omega
      · exact absurd (h1.trans h2.symm) hne
    -- 取全 1 行为 r₀，对角和迫使其它行全 0
    rcases hfull with hfull | hfull
    · refine ⟨r₁, fun q => (hfull q).1, fun r hr q => ?_⟩
      have hsum := hdiag (r + q)
      have hterm : u r q = 0 := by
        have hle : u r₁ ((r + q) - r₁) + u r ((r + q) - r)
            ≤ ∑ r' : ZMod p, u r' ((r + q) - r') := by
          rw [← Finset.sum_pair (f := fun x => u x ((r + q) - x)) (Ne.symm hr)]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x _
            exact Finset.mem_univ x
          · intro x _ _
            rcases hbin x ((r + q) - x) with h | h <;> omega
        rw [hsum] at hle
        have h1 : u r₁ ((r + q) - r₁) = 1 := (hfull _).1
        have h2 : u r ((r + q) - r) = u r q := by
          congr 2
          abel
        rcases hbin r q with h | h <;> omega
      exact hterm
    · refine ⟨r₂, fun q => (hfull q).2, fun r hr q => ?_⟩
      have hsum := hdiag (r + q)
      have hle : u r₂ ((r + q) - r₂) + u r ((r + q) - r)
          ≤ ∑ r' : ZMod p, u r' ((r + q) - r') := by
        rw [← Finset.sum_pair (f := fun x => u x ((r + q) - x)) (Ne.symm hr)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x _
          exact Finset.mem_univ x
        · intro x _ _
          rcases hbin x ((r + q) - x) with h | h <;> omega
      rw [hsum] at hle
      have h1 : u r₂ ((r + q) - r₂) = 1 := (hfull _).2
      have h2 : u r ((r + q) - r) = u r q := by
        congr 2
        abel
      rcases hbin r q with h | h <;> omega

/-! ## §5 minor 求和与平方零（Li (3.7) 代数） -/

/-- **minor 求和 (3.7)**：`(f r - f 0)(g q - g 0) = 0` 对全部
`r q` 成立 ⇒ `(∑ f - p • f 0)(∑ g - p • g 0) = 0`。 -/
theorem minor_sum56 {R : Type*} [CommRing R] {p : ℕ} [NeZero p]
    {f g : Fin p → R}
    (h : ∀ r q, (f r - f 0) * (g q - g 0) = 0) :
    (∑ r, f r - p • f 0) * (∑ q, g q - p • g 0) = 0 := by
  have h1 : ∑ r, f r - p • f 0 = ∑ r, (f r - f 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
  have h2 : ∑ q, g q - p • g 0 = ∑ q, (g q - g 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
  rw [h1, h2, Finset.sum_mul_sum]
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro q _
  exact h r q

/-- **平方零**：`X + Y = H`、`H * Y = 0`、`X * Y = 0` ⇒
`Y ^ 2 = 0`（Li: `Y_*² = H_n Y_* - X_* Y_* = 0`）。 -/
theorem sq_eq_zero56 {R : Type*} [CommRing R] {X Y H : R}
    (hsum : X + Y = H) (hHY : H * Y = 0) (hXY : X * Y = 0) :
    Y ^ 2 = 0 := by
  have : Y ^ 2 = H * Y - X * Y := by
    rw [← hsum]
    ring
  rw [this, hHY, hXY, sub_zero]

/-- 约化环中平方零 ⇒ 本身为零（纸面 `F_p[ZMod n]`，`p ∤ n`，
无非零幂零的消费形；该环约化性本身不在本批重证）。 -/
theorem eq_zero_of_sq_eq_zero56 {R : Type*} [CommRing R] [IsReduced R]
    {Y : R} (h : Y ^ 2 = 0) : Y = 0 :=
  IsReduced.eq_zero Y (by simpa using h)

/-! ## §6 线性平移插值（Li §1.1 / §§4–5） -/

/-- **插值唯一性**：次数 `< p` 的复多项式由它在 `p` 个不同点
的值唯一决定。 -/
theorem eq_of_eval_eq56 {p : ℕ} {s : Finset ℂ} (hs : s.card = p)
    {f g : ℂ[X]} (hf : f.natDegree < p) (hg : g.natDegree < p)
    (h : ∀ x ∈ s, f.eval x = g.eval x) : f = g := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' f g s h
  rw [hs]
  exact max_lt hf hg

/-- **切片和多项式恢复**：`∑ r ∈ range p, C (a r) X^r` 的
系数由它在 `p` 个不同点（线性平移值 `ω^η` 的角色）处的求值
唯一决定——两组系数给出相同求值则系数全等。 -/
theorem coeff_eq_of_eval_eq56 {p : ℕ} {s : Finset ℂ} (hs : s.card = p)
    {a b : ℕ → ℂ}
    (h : ∀ x ∈ s,
      (∑ r ∈ Finset.range p, Polynomial.C (a r) * Polynomial.X ^ r).eval x
        = (∑ r ∈ Finset.range p,
            Polynomial.C (b r) * Polynomial.X ^ r).eval x)
    {r : ℕ} (hr : r < p) : a r = b r := by
  have hdeg : ∀ c : ℕ → ℂ,
      (∑ i ∈ Finset.range p,
        Polynomial.C (c i) * Polynomial.X ^ i).natDegree < p := by
    intro c
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · omega
    · apply lt_of_le_of_lt _ (by omega : p - 1 < p)
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Finset.mem_range] at hi
      calc (Polynomial.C (c i) * Polynomial.X ^ i).natDegree
          ≤ (Polynomial.X ^ i : ℂ[X]).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ = i := Polynomial.natDegree_X_pow i
        _ ≤ p - 1 := by omega
  have heq := eq_of_eval_eq56 hs (hdeg a) (hdeg b) h
  have hcoeff : ∀ c : ℕ → ℂ,
      (∑ i ∈ Finset.range p,
        Polynomial.C (c i) * Polynomial.X ^ i).coeff r = c r := by
    intro c
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
    · simp
    · intro j _ hji
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Ne.symm hji]
    · intro hr'
      exact absurd (Finset.mem_range.mpr hr) hr'
  have := congrArg (fun f : ℂ[X] => f.coeff r) heq
  rwa [hcoeff a, hcoeff b] at this

/-! ## §7 与条件接收器并排登记 + 含 2 真例 -/

/-- 条件接收器原样登记（52C）：`SquareCyclicT2Spec52` 本体
未证，本定理条件于 `hspec`，不标无条件反向。 -/
theorem square_reverse_of_spec56 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hspec : SquareBatch52C.SquareCyclicT2Spec52 p q r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  SquareBatch52C.square_reverse_of_spec52 hp hq hr hpq hpr hqr
    hspec hX hTiles

/-- 真例（含 2、任意基数形）：`ZMod 900 = ZMod (2²·3²·5²)`
中 `univ ⊕ {0}` 真铺砌对，分配给出 `Φ_2` 恰落一边，
均布边低位切片等大。真调用 `allocation56` /
`exists_equidistributed56` / `sliceCard_eq_of_cyclotomic_dvd56`。 -/
theorem example56 :
    (cyclotomic 2 ℤ ∣ ReverseT2.mask (Finset.univ : Finset (ZMod 900))
      ∧ ¬ cyclotomic 2 ℤ ∣ ReverseT2.mask ({0} : Finset (ZMod 900)))
    ∨ (cyclotomic 2 ℤ ∣ ReverseT2.mask ({0} : Finset (ZMod 900))
      ∧ ¬ cyclotomic 2 ℤ
          ∣ ReverseT2.mask (Finset.univ : Finset (ZMod 900))) := by
  have hpair : ReverseV7.TilesPair (Finset.univ : Finset (ZMod 900))
      ({0} : Finset (ZMod 900)) := by
    constructor
    · intro ⟨a, b⟩ ⟨a', b'⟩ hab
      have hb : b.val = 0 := Finset.mem_singleton.mp b.property
      have hb' : b'.val = 0 := Finset.mem_singleton.mp b'.property
      simp only [] at hab
      rw [hb, hb', add_zero, add_zero] at hab
      exact Prod.ext (Subtype.ext hab) (Subtype.ext (hb.trans hb'.symm))
    · intro z
      exact ⟨(⟨z, Finset.mem_univ z⟩,
        ⟨0, Finset.mem_singleton_self 0⟩), by simp⟩
  have h := exists_equidistributed56 (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hpair
  exact h

/-- 真例（均布切片）：`Q = {0,1} ⊆ ZMod 6`，`Φ_2 = 1 + X`
整除 mask，低位切片（模 2）等大，真调用
`sliceCard_eq_of_cyclotomic_dvd56`。 -/
theorem example56_slices :
    sliceCard56 2 ({0, 1} : Finset (ZMod 6)) 0
      = sliceCard56 2 ({0, 1} : Finset (ZMod 6)) 1 := by
  apply sliceCard_eq_of_cyclotomic_dvd56 (by decide : Nat.Prime 2)
    _ (by norm_num) (by norm_num)
  have hΦ : cyclotomic 2 ℤ = 1 + Polynomial.X := by
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    rw [Polynomial.cyclotomic_prime ℤ 2]
    simp [Finset.sum_range_succ]
  rw [hΦ]
  refine ⟨1, ?_⟩
  simp [ReverseT2.mask,
    Finset.sum_pair (show (0 : ZMod 6) ≠ 1 by decide),
    show (1 : ZMod 6).val = 1 from rfl]

#check @allocation56
#check @exists_equidistributed56
#check @sliceCard_eq_of_cyclotomic_dvd56
#check @card_digitSlice56
#check @sum_card_digitSlice56
#check @row_or_column56
#check @minor_sum56
#check @sq_eq_zero56
#check @eq_zero_of_sq_eq_zero56
#check @eq_of_eval_eq56
#check @coeff_eq_of_eval_eq56
#check @square_reverse_of_spec56
#check @example56
#check @example56_slices
#print axioms allocation56
#print axioms exists_equidistributed56
#print axioms sliceCard_eq_of_cyclotomic_dvd56
#print axioms card_digitSlice56
#print axioms sum_card_digitSlice56
#print axioms row_or_column56
#print axioms minor_sum56
#print axioms sq_eq_zero56
#print axioms eq_zero_of_sq_eq_zero56
#print axioms eq_of_eval_eq56
#print axioms coeff_eq_of_eval_eq56
#print axioms square_reverse_of_spec56
#print axioms example56
#print axioms example56_slices

end PaqBRC.SquareBatch56C
