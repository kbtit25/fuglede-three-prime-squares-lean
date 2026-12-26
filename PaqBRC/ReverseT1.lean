module

public import PaqBRC.ReverseDirection
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section

/-!
# 反向缺口 1：铺砌 ⇒ (T1) 必要性（Coven–Meyerowitz B1 的有限群形式）——已证

文献：E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of
one finite set*, arXiv:math/9802122v1, J. Algebra 212 (1999) 161–174。
原文定理（无数字编号）：**Theorem B1** `A` 铺砌 ℤ ⇒ mask 多项式
`A(X) = ∑_{a∈A} X^a` 满足 (T1) `|A| = ∏_{s∈S_A} Φ_s(1)`，其中
`S_A = {p^α : Φ_{p^α} ∣ A(X)}`；**Theorem B2** `|A|` 至多两个素因子时
铺砌 ⇒ (T2)（B2 不在本文件，见 `ReverseT2.lean` 的签名清单）。

原始输入：`ReverseDirection.FiniteT1` / `pureLevels`（有限群 Fourier 形式
的 (T1)）、`ReverseDirection.exists_complement_pureZero_or`（纯阶分裂）、
`SupportTiling.marks_dvd`（`PrimeBudget.lean`：每轴纯零点层级数给出
素数幂整除点数，其证明正是 mask 桥的纯层级部分：轴投影 mask 多项式
被各 `Φ_{s^k}` 整除、在 `1` 处求值）。

关键观察（使本文件不需要搬运 CM B1 本体）：CM B1 的困难在于周期未知、
`S_A` 可能含任意素数幂；但在固定周期 `M = p^a q^b r^c` 的有限群形式里，
纯阶分裂说每轴每层 `1 ≤ k ≤ 指数` 的纯零点至少落在一边，而
`marks_dvd` 说两边的层级数分别给出素数幂整除两边点数。两边点数乘积
等于群阶，于是层级计数被迫恰好分完、两边点数被迫等于各自的
`∏ 素数^(层级数)`。这正是 B1 在本定理所需精确子结论上的有限群证明；
门槛、素数排序、`p = 2` 与否在此都不用（只需三素数两两不同）。

证明产物：
1. `pureLevels_card_eq_marks_card`：`pureLevels` 与既有 `marks` 计数一致。
2. `pow_pureLevels_card_dvd_card`：每轴 `s^(纯层级数) ∣ |X|`（任意集合）。
3. `exists_complement_finiteT1`：铺砌 ⇒ 存在补集 `T`，`X,T` 都铺砌、
   都满足 `FiniteT1`，且每轴每层纯零点恰落在一边（异或）。
4. `finiteT1_of_tiles` 与 `t1NecessaryThreshold_proved`：
   `ReverseDirection.T1NecessaryThreshold` **已证明**，反向缺口 1 关闭。
5. mask 桥纯层级条（`DEPENDENCIES.md` §5 第 2 条的轴投影版）：
   `axisMask` 及 `cyclotomic_dvd_axisMask_iff_pureZero`：
   `Φ_{s^k} ∣ axisMask X i ↔ CRTBox.PureZero X i k`（`k ≥ 1`）；
   `axisMask_eval_one`、`eval_one_cyclotomic_prime_pow'` 给
   `Φ_{s^k}(1) = s` 的求值条。注意轴投影 mask 是多重集 mask
   （投影重数保留），与 CM 的一元代表元 mask 不是同一多项式；
   两者纯层级整除的等价在 `ReverseT2.lean` 经代表元 mask 桥接。

下一站：`ReverseT2.lean`（mask 桥其余条 + (T2) 的最小剩余签名）。
-/

namespace PaqBRC.ReverseT1

open ReverseDirection Polynomial

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## `pureLevels` 与 `marks` 的计数一致 -/

theorem mem_pureLevels {X : Finset (CRTBox.Crt p q r a b c)}
    {i : Fin 3} {k : ℕ} :
    k ∈ pureLevels X i ↔
      1 ≤ k ∧ k ≤ CRTBox.axes a b c i ∧ CRTBox.PureZero X i k := by
  simp only [pureLevels, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- `ReverseDirection.pureLevels`（层级 `1..指数`）与
`SupportTiling.marks`（下标 `j ∈ Fin 指数`、层级 `指数 - j`）计数相同。 -/
theorem pureLevels_card_eq_marks_card
    (X : Finset (CRTBox.Crt p q r a b c)) (i : Fin 3) :
    (pureLevels X i).card
      = (SupportTiling.marks (CRTBox.axes p q r) (CRTBox.axes a b c)
          (CRTBox.boxImage X) i).card := by
  classical
  set L := CRTBox.axes a b c i with hL
  apply Finset.card_bij (fun k hk => (⟨L - k, by
    obtain ⟨hk1, hkL, -⟩ := mem_pureLevels.mp hk
    omega⟩ : Fin L))
  · intro k hk
    obtain ⟨hk1, hkL, hkPure⟩ := mem_pureLevels.mp hk
    simp only [SupportTiling.marks, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have : L - (L - k) = k := by omega
    rw [this]
    exact hkPure
  · intro k hk k' hk' h
    obtain ⟨hk1, hkL, -⟩ := mem_pureLevels.mp hk
    obtain ⟨hk1', hkL', -⟩ := mem_pureLevels.mp hk'
    have hval : L - k = L - k' := congrArg Fin.val h
    omega
  · intro j hj
    simp only [SupportTiling.marks, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    refine ⟨L - j.val, mem_pureLevels.mpr ⟨by omega, by omega, hj⟩, ?_⟩
    apply Fin.ext
    show L - (L - j.val) = j.val
    omega

/-- 每轴整除（任意集合，无铺砌假设）：纯零点层级数为 `t` 的轴给出
`s^t ∣ |X|`。这是 `SupportTiling.marks_dvd` 的翻译；其证明即 mask 桥
纯层级条 + 在 `1` 处求值（`Φ_{s^k}(1) = s`）。 -/
theorem pow_pureLevels_card_dvd_card
    {X : Finset (CRTBox.Crt p q r a b c)} {i : Fin 3}
    (hs : (CRTBox.axes p q r i).Prime) :
    (CRTBox.axes p q r i) ^ (pureLevels X i).card ∣ X.card := by
  rw [pureLevels_card_eq_marks_card]
  have h := SupportTiling.marks_dvd (CRTBox.axes p q r) (CRTBox.axes a b c)
    (CRTBox.boxImage X) i hs
  rwa [CRTBox.boxImage, Finset.card_map] at h

/-! ## 三轴乘积整除 -/

omit [NeZero p] [NeZero q] [NeZero r] in
private theorem axes_prime {i : Fin 3}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (CRTBox.axes p q r i).Prime := by
  fin_cases i
  · simpa [CRTBox.axes] using hp
  · simpa [CRTBox.axes] using hq
  · simpa [CRTBox.axes] using hr

/-- `∏_轴 素数^(纯层级数) ∣ |X|`（任意集合；三素数两两不同使三因子
两两互素）。左边正是 `FiniteT1` 的右边。 -/
theorem prod_pow_pureLevels_card_dvd_card
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (∏ i, (CRTBox.axes p q r i) ^ (pureLevels X i).card) ∣ X.card := by
  rw [Fin.prod_univ_three]
  simp only [CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  have h0 := pow_pureLevels_card_dvd_card (X := X) (i := 0)
    (by simpa [CRTBox.axes] using hp)
  have h1 := pow_pureLevels_card_dvd_card (X := X) (i := 1)
    (by simpa [CRTBox.axes] using hq)
  have h2 := pow_pureLevels_card_dvd_card (X := X) (i := 2)
    (by simpa [CRTBox.axes] using hr)
  simp only [CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
  have hcop01 : Nat.Coprime (p ^ (pureLevels X 0).card)
      (q ^ (pureLevels X 1).card) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  have hcop012 : Nat.Coprime
      (p ^ (pureLevels X 0).card * q ^ (pureLevels X 1).card)
      (r ^ (pureLevels X 2).card) := by
    apply Nat.Coprime.mul_left
    · exact ((Nat.coprime_primes hp hr).mpr hpr).pow _ _
    · exact ((Nat.coprime_primes hq hr).mpr hqr).pow _ _
  exact hcop012.mul_dvd_of_dvd_of_dvd
    (hcop01.mul_dvd_of_dvd_of_dvd h0 h1) h2

/-! ## 铺砌 ⇒ 两边 (T1) 且纯层级恰好分完 -/

/-- **CM B1 的有限群形式（本定理需要的精确子结论）。**
三素数两两不同时，铺砌集 `X` 有补集 `T` 使两边都铺砌、都满足
`FiniteT1`，且每轴每层 `1 ≤ k ≤ 指数` 的纯零点恰落在一边。
不需要门槛、不需要排序、不需要非空（铺砌已蕴含）。 -/
theorem exists_complement_finiteT1
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : CRTBox.Tiles X) :
    ∃ T : Finset (CRTBox.Crt p q r a b c),
      CRTBox.Tiles T ∧ X.card * T.card = p ^ a * q ^ b * r ^ c ∧
        FiniteT1 X ∧ FiniteT1 T ∧
        ∀ (i : Fin 3) (k : ℕ), 1 ≤ k → k ≤ CRTBox.axes a b c i →
          (CRTBox.PureZero X i k ∧ ¬ CRTBox.PureZero T i k) ∨
            (¬ CRTBox.PureZero X i k ∧ CRTBox.PureZero T i k) := by
  obtain ⟨T, hT, hcard, hsplit⟩ :=
    exists_complement_pureZero_or hp hq hr h
  -- 每轴层级计数：`指数 ≤ |pureLevels X i| + |pureLevels T i|`。
  have hcount : ∀ i : Fin 3,
      CRTBox.axes a b c i
        ≤ (pureLevels X i).card + (pureLevels T i).card := by
    intro i
    have hsub : Finset.Icc 1 (CRTBox.axes a b c i)
        ⊆ pureLevels X i ∪ pureLevels T i := by
      intro k hk
      obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.mp hk
      rcases hsplit i k hk1 hkL with hX | hT'
      · exact Finset.mem_union_left _
          (mem_pureLevels.mpr ⟨hk1, hkL, hX⟩)
      · exact Finset.mem_union_right _
          (mem_pureLevels.mpr ⟨hk1, hkL, hT'⟩)
    calc CRTBox.axes a b c i
        = (Finset.Icc 1 (CRTBox.axes a b c i)).card := by
          rw [Nat.card_Icc]; omega
      _ ≤ (pureLevels X i ∪ pureLevels T i).card :=
          Finset.card_le_card hsub
      _ ≤ (pureLevels X i).card + (pureLevels T i).card :=
          Finset.card_union_le _ _
  -- 记 U、V 为两边 `FiniteT1` 右边；U ∣ |X|，V ∣ |T|。
  set U := ∏ i, (CRTBox.axes p q r i) ^ (pureLevels X i).card with hU
  set V := ∏ i, (CRTBox.axes p q r i) ^ (pureLevels T i).card with hV
  have hUdvd : U ∣ X.card :=
    prod_pow_pureLevels_card_dvd_card hp hq hr hpq hpr hqr
  have hVdvd : V ∣ T.card :=
    prod_pow_pureLevels_card_dvd_card hp hq hr hpq hpr hqr
  -- 群阶整除 U * V（逐轴指数比较）。
  have e0 : a ≤ (pureLevels X 0).card + (pureLevels T 0).card := by
    have := hcount 0
    simpa [CRTBox.axes] using this
  have e1 : b ≤ (pureLevels X 1).card + (pureLevels T 1).card := by
    have := hcount 1
    simpa [CRTBox.axes] using this
  have e2 : c ≤ (pureLevels X 2).card + (pureLevels T 2).card := by
    have := hcount 2
    simpa [CRTBox.axes] using this
  have hUV : p ^ a * q ^ b * r ^ c ∣ U * V := by
    rw [hU, hV, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have d0 : p ^ a ∣ p ^ (pureLevels X 0).card
        * p ^ (pureLevels T 0).card := by
      rw [← pow_add]
      exact pow_dvd_pow p e0
    have d1 : q ^ b ∣ q ^ (pureLevels X 1).card
        * q ^ (pureLevels T 1).card := by
      rw [← pow_add]
      exact pow_dvd_pow q e1
    have d2 : r ^ c ∣ r ^ (pureLevels X 2).card
        * r ^ (pureLevels T 2).card := by
      rw [← pow_add]
      exact pow_dvd_pow r e2
    -- 逐因子整除 ⇒ 乘积整除（重排因子）。
    obtain ⟨u0, hu0⟩ := d0
    obtain ⟨u1, hu1⟩ := d1
    obtain ⟨u2, hu2⟩ := d2
    refine ⟨u0 * u1 * u2, ?_⟩
    calc p ^ (pureLevels X 0).card * q ^ (pureLevels X 1).card
          * r ^ (pureLevels X 2).card
          * (p ^ (pureLevels T 0).card * q ^ (pureLevels T 1).card
            * r ^ (pureLevels T 2).card)
        = (p ^ (pureLevels X 0).card * p ^ (pureLevels T 0).card)
          * (q ^ (pureLevels X 1).card * q ^ (pureLevels T 1).card)
          * (r ^ (pureLevels X 2).card
            * r ^ (pureLevels T 2).card) := by ring
      _ = p ^ a * q ^ b * r ^ c * (u0 * u1 * u2) := by
          rw [hu0, hu1, hu2]; ring
  -- 于是 U * V = 群阶 = |X| * |T|，结合 U ∣ |X|、V ∣ |T| 得等号。
  have hUVeq : U * V = X.card * T.card := by
    apply Nat.dvd_antisymm
    · exact Nat.mul_dvd_mul hUdvd hVdvd
    · rw [hcard]
      exact hUV
  obtain ⟨u, hu⟩ := hUdvd
  obtain ⟨v, hv⟩ := hVdvd
  have hUpos : 0 < U := by
    rw [hU]
    apply Finset.prod_pos
    intro i _
    exact pow_pos (axes_prime hp hq hr).pos _
  have hVpos : 0 < V := by
    rw [hV]
    apply Finset.prod_pos
    intro i _
    exact pow_pos (axes_prime hp hq hr).pos _
  have huv : u * v = 1 := by
    have h' : U * V * (u * v) = U * V * 1 := by
      calc U * V * (u * v) = (U * u) * (V * v) := by ring
        _ = X.card * T.card := by rw [← hu, ← hv]
        _ = U * V * 1 := by rw [← hUVeq, mul_one]
    exact Nat.mul_left_cancel (Nat.mul_pos hUpos hVpos) h'
  have hu1 : u = 1 := Nat.dvd_one.mp ⟨v, huv.symm⟩
  have hv1 : v = 1 := Nat.dvd_one.mp ⟨u, by rw [mul_comm]; exact huv.symm⟩
  have hXcard : X.card = U := by rw [hu, hu1, mul_one]
  have hTcard : T.card = V := by rw [hv, hv1, mul_one]
  -- 逐轴计数恰好分完：`A_i + B_i = 指数`。
  have hUVform : U * V
      = p ^ ((pureLevels X 0).card + (pureLevels T 0).card)
        * q ^ ((pureLevels X 1).card + (pureLevels T 1).card)
        * r ^ ((pureLevels X 2).card + (pureLevels T 2).card) := by
    rw [hU, hV, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [CRTBox.axes, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rw [pow_add, pow_add, pow_add]
    ring
  have hgroup : U * V = p ^ a * q ^ b * r ^ c := by rw [hUVeq, hcard]
  have e0' : (pureLevels X 0).card + (pureLevels T 0).card = a := by
    apply le_antisymm _ e0
    have hdvd : p ^ ((pureLevels X 0).card + (pureLevels T 0).card)
        ∣ p ^ a * (q ^ b * r ^ c) := by
      rw [← mul_assoc, ← hgroup, hUVform]
      exact ⟨q ^ ((pureLevels X 1).card + (pureLevels T 1).card)
        * r ^ ((pureLevels X 2).card + (pureLevels T 2).card), by ring⟩
    have hcop : Nat.Coprime
        (p ^ ((pureLevels X 0).card + (pureLevels T 0).card))
        (q ^ b * r ^ c) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hp hq).mpr hpq).pow _ _)
        (((Nat.coprime_primes hp hr).mpr hpr).pow _ _)
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hcop.dvd_of_dvd_mul_right hdvd)
  have e1' : (pureLevels X 1).card + (pureLevels T 1).card = b := by
    apply le_antisymm _ e1
    have hdvd : q ^ ((pureLevels X 1).card + (pureLevels T 1).card)
        ∣ q ^ b * (p ^ a * r ^ c) := by
      rw [show q ^ b * (p ^ a * r ^ c) = p ^ a * q ^ b * r ^ c by ring,
        ← hgroup, hUVform]
      exact ⟨p ^ ((pureLevels X 0).card + (pureLevels T 0).card)
        * r ^ ((pureLevels X 2).card + (pureLevels T 2).card), by ring⟩
    have hcop : Nat.Coprime
        (q ^ ((pureLevels X 1).card + (pureLevels T 1).card))
        (p ^ a * r ^ c) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow _ _)
        (((Nat.coprime_primes hq hr).mpr hqr).pow _ _)
    exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
      (hcop.dvd_of_dvd_mul_right hdvd)
  have e2' : (pureLevels X 2).card + (pureLevels T 2).card = c := by
    apply le_antisymm _ e2
    have hdvd : r ^ ((pureLevels X 2).card + (pureLevels T 2).card)
        ∣ r ^ c * (p ^ a * q ^ b) := by
      rw [show r ^ c * (p ^ a * q ^ b) = p ^ a * q ^ b * r ^ c by ring,
        ← hgroup, hUVform]
      exact ⟨p ^ ((pureLevels X 0).card + (pureLevels T 0).card)
        * q ^ ((pureLevels X 1).card + (pureLevels T 1).card), by ring⟩
    have hcop : Nat.Coprime
        (r ^ ((pureLevels X 2).card + (pureLevels T 2).card))
        (p ^ a * q ^ b) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow _ _)
        (((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow _ _)
    exact (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp
      (hcop.dvd_of_dvd_mul_right hdvd)
  have hsum_eq : ∀ i : Fin 3,
      (pureLevels X i).card + (pureLevels T i).card
        = CRTBox.axes a b c i := by
    intro i
    fin_cases i
    · simpa [CRTBox.axes] using e0'
    · simpa [CRTBox.axes] using e1'
    · simpa [CRTBox.axes] using e2'
  refine ⟨T, hT, hcard, hXcard, hTcard, fun i k hk1 hkL => ?_⟩
  have hnotboth : ¬ (CRTBox.PureZero X i k ∧ CRTBox.PureZero T i k) := by
    rintro ⟨hX, hT''⟩
    have hkX : k ∈ pureLevels X i := mem_pureLevels.mpr ⟨hk1, hkL, hX⟩
    have hkT : k ∈ pureLevels T i := mem_pureLevels.mpr ⟨hk1, hkL, hT''⟩
    have hsub : Finset.Icc 1 (CRTBox.axes a b c i)
        ⊆ pureLevels X i ∪ pureLevels T i := by
      intro j hj
      obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
      rcases hsplit i j hj1 hjL with hjX | hjT
      · exact Finset.mem_union_left _
          (mem_pureLevels.mpr ⟨hj1, hjL, hjX⟩)
      · exact Finset.mem_union_right _
          (mem_pureLevels.mpr ⟨hj1, hjL, hjT⟩)
    have hcardle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcardle
    have hunion := Finset.card_union_add_card_inter
      (pureLevels X i) (pureLevels T i)
    have hinter : 1 ≤ (pureLevels X i ∩ pureLevels T i).card :=
      Finset.card_pos.mpr ⟨k, Finset.mem_inter.mpr ⟨hkX, hkT⟩⟩
    have hsum := hsum_eq i
    omega
  rcases hsplit i k hk1 hkL with hX | hT'
  · exact Or.inl ⟨hX, fun hT'' => hnotboth ⟨hX, hT''⟩⟩
  · exact Or.inr ⟨fun hX' => hnotboth ⟨hX', hT'⟩, hT'⟩

/-- 铺砌 ⇒ `FiniteT1`（无门槛版）。 -/
theorem finiteT1_of_tiles
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : CRTBox.Tiles X) : FiniteT1 X :=
  (exists_complement_finiteT1 hp hq hr hpq hpr hqr h).choose_spec.2.2.1

/-- **反向缺口 1 已关闭**：`T1NecessaryThreshold` 真证明。
门槛与排序只用来给出两两不同；实际用到的只是三素数两两不同。 -/
theorem t1NecessaryThreshold_proved : T1NecessaryThreshold := by
  intro p q r a b c _ _ _ hp hq hr hpq hqr _ _ _ _ X _ hTiles
  exact finiteT1_of_tiles hp hq hr (ne_of_lt hpq)
    (ne_of_lt (hpq.trans hqr)) (ne_of_lt hqr) hTiles

/-! ## mask 桥纯层级条（轴投影版） -/

/-- 轴 `i` 的投影 mask 多项式 `∑_{x∈X} Y^{x_i.val}`（多重集：
投影重数保留）。与 CM 一元代表元 mask 的关系见 `ReverseT2.lean`。 -/
noncomputable def axisMask (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) : ℤ[X] :=
  ∑ x ∈ X, Polynomial.X ^ ((CRTBox.equiv p q r a b c x i).val)

omit [NeZero p] [NeZero q] [NeZero r] in
theorem axisMask_eval_one (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) : (axisMask X i).eval 1 = X.card := by
  simp [axisMask, eval_finsetSum]

/-- `Φ_{s^k}(1) = s`（`s` 素数、`k ≥ 1`）：(T1) 右边每层贡献一个 `s`。 -/
theorem eval_one_cyclotomic_prime_pow' {s k : ℕ} (hs : s.Prime)
    (hk : 1 ≤ k) : (cyclotomic (s ^ k) ℤ).eval 1 = s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have : Fact s.Prime := ⟨hs⟩
  exact eval_one_cyclotomic_prime_pow k'

/-- **mask 桥第 2 条（轴投影版）**：`Φ_{s^k}` 整除轴投影 mask
当且仅当该轴该层纯零点消失。工具：本原根处求值 + 最小多项式
（`cyclotomic_eq_minpoly`、`minpoly.isIntegrallyClosed_dvd_iff`），
与 `SupportTiling.marks_dvd` 同一机制。 -/
theorem cyclotomic_dvd_axisMask_iff_pureZero
    {X : Finset (CRTBox.Crt p q r a b c)} {i : Fin 3} {k : ℕ}
    (_hk : 1 ≤ k) :
    cyclotomic ((CRTBox.axes p q r i) ^ k) ℤ ∣ axisMask X i
      ↔ CRTBox.PureZero X i k := by
  classical
  set s := CRTBox.axes p q r i with hs_def
  have hs : 0 < s := by
    fin_cases i <;> simp [s, CRTBox.axes, NeZero.pos]
  set n := s ^ k with hn_def
  have hn : 0 < n := pow_pos hs k
  have hζ := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
    (1 : ZMod n)
  rw [ZMod.addOrderOf_one] at hζ
  rw [cyclotomic_eq_minpoly hζ hn,
    ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hn)]
  rw [CRTBox.pureZero_iff]
  constructor
  · intro h
    have h' : (∑ x ∈ X, ZMod.stdAddChar
        (((CRTBox.equiv p q r a b c x i).val : ℕ) : ZMod n)) = 0 := by
      simpa [axisMask, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul] using h
    exact h'
  · intro h
    simpa [axisMask, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul] using h

#check @mem_pureLevels
#check @pureLevels_card_eq_marks_card
#check @pow_pureLevels_card_dvd_card
#check @prod_pow_pureLevels_card_dvd_card
#check @exists_complement_finiteT1
#check @finiteT1_of_tiles
#check @t1NecessaryThreshold_proved
#check @axisMask_eval_one
#check @eval_one_cyclotomic_prime_pow'
#check @cyclotomic_dvd_axisMask_iff_pureZero

#print axioms pureLevels_card_eq_marks_card
#print axioms pow_pureLevels_card_dvd_card
#print axioms prod_pow_pureLevels_card_dvd_card
#print axioms exists_complement_finiteT1
#print axioms finiteT1_of_tiles
#print axioms t1NecessaryThreshold_proved
#print axioms axisMask_eval_one
#print axioms eval_one_cyclotomic_prime_pow'
#print axioms cyclotomic_dvd_axisMask_iff_pureZero

end PaqBRC.ReverseT1
