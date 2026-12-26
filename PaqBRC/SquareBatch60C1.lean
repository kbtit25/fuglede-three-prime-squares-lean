module

public import PaqBRC.SquareBatch59C

@[expose] public section

/-!
# 三平方 batch60 项 60C1：Li 实际载体 → Lemma 4.1 / Prop 4.2 传递

派单：batch60（对方 commit `61a29ec`，基线 batch59 `741f0d2`）60C1。
文献：Hu–Li–Wang–Wang–Wu–Zhu, arXiv:2609.14026v2 §4
（§4.1 Lemma 4.1 传递引理、§4.2 Proposition 4.2 切片约化、
§4.3 Proposition 4.3 载体约化；v1 编号同此）。
独立形式化论文陈述与证明机制，不复制外部 Lean 代码，
不把传递结论写成假设 / supply。

## 本批真证

1. **素数幂分配计数（Lemma 2.2 的单素数形）**：实际铺砌
   `E ⊕ F = ZMod N`（和映射双射，即唯一进位）时，对素数
   `u` 与每层 `1 ≤ v ≤ v_u(N)`，`Φ_{u^v}` 恰整除一侧 mask；
   每侧层数恰为 `v_u(|E|)` / `v_u(|F|)`。机制即纸面：
   每层至少一侧消失（非平凡特征乘积为零），一侧全部层
   的分圆因子两两互素、乘积整除 mask，求值于 1 给
   `u^{层数} ∣ |E|`，两侧计数夹逼。
2. **Lemma 4.1（传递）**：`u ≠ p` 素数、`D ⊕ C_j = ZMod N`
   （`j < p`，共同补集）、`ζ` 本原 `u^a` 次（`a ≥ 1`、
   `u^a ∣ N`）、`∑_{j<p} ζ^{t_j} C_j(ζ) = 0` ⇒ 每 `j`
   有 `Φ_{u^a} ∣ C_j`。证明按原文：层集 `S` 与 `j` 无关
   （共同补集的分配补集）、`|S| = v_u(|C_j|)`；若
   `a ∉ S`，写 `C_j = H_* R_j`，`H_*(ζ) ≠ 0` 消去后
   模 `1 - ζ`（形式化为：整系数多项式在 `ζ` 处消失 ⇒
   `Φ_{u^a}` 整除 ⇒ 求值于 1 给 `u ∣ p·w`，`w = R_j(1)`
   与 `u` 互素）与 `u ≠ p` 矛盾。
3. **CRT 运输 (2.3)/(2.4) 实际形**：`κ_K : ZMod (n·p^K) ≃
   ZMod n × ZMod (p^K)` 下特征求值跨坐标运输；横截根
   （阶整除 `n`）与 `p` 坐标根（阶整除 `p^{K-1}`）在
   运输切片 `L_j = κ_{K-1}^{-1}(C_j)` 上的求值等于切片
   二变量求值。铺砌对在加法同构像下保持（唯一进位逐条验）。
4. **Proposition 4.2（切片约化）**：`A ⊕ B = ZMod (n·p^K)`、
   `Φ_p ∣ A` ⇒ 低位切片 `C_j` 有共同补集（消费 59C
   `carrier_tiles59`，`P = κ_K(B)`、`Q = κ_K(A)`，均布由
   56C `sliceCard_eq_of_cyclotomic_dvd56` 逐条验
   `CarrierHyp59`）；(i) `u ≠ p`、`u^b ∣ n`、`Φ_{u^b} ∣ A`
   ⇒ 每 `Φ_{u^b} ∣ L_j`（Lemma 4.1，`t_j = 0`）；
   (ii) `2 ≤ α ≤ K`、`Φ_{p^α} ∣ A` ⇒ 每
   `Φ_{p^{α-1}} ∣ L_j`（消费 59C
   `slice_eq_zero_of_assembly59` 系数消失）；
   (iii) 组装非零 ⇒ 某切片在约化特征处非零。
5. **载体 Fourier 恒等式与 Prop 4.3 运输**：实际
   `f_r = [X_r]`、`g_q = [Y_q] = 0`（59C `Y59_eq_empty`）
   下 `Ê_r(ξ,ω)Ĉ_q(ξ,ω) = (∑_j ω^j) f̂_r(ξ)`；
   `D_η(ξ,1) = P(ξ,1)`（消费 `eval_D59` + 切片组装），
   纯横截分圆因子在 `P` 与运输载体 `κ_{K-1}^{-1}(D_η)`
   间等价保留；Prop 4.3：`P(1,lam) = 0`、`P(ξ,lam) ≠ 0`
   （`lam` 本原 `p^a` 次，`2 ≤ a ≤ K`）⇒ 存在 `η < p`
   使 `D_η(1,lam^p) = 0`、`D_η(ξ,lam^p) ≠ 0` 且 `D_η`
   与全部 `C_q` 铺砌（消费 `exists_eta_ne_zero59` 插值
   选择 + `carrier_tiles59`）。
6. 含 2 真例：Lemma 4.1 在 `ZMod 6` 共同补集上真调用；
   Prop 4.2(i) 在 `ZMod 12 = ZMod (3·2²)` 实际铺砌上
   真调用（`Φ_3` 传递到两运输切片）。

## 残余（精确登记）

本批闭合 §4.1 传递、§4.2 切片约化三条、§4.3 载体选择
的特征求值形。未做：§5 Prop 5.1 最小反例归纳组装
（60C2）、`SquareCyclicT2Spec52` 本体；反向顶层仍条件，
不标过 Lean。`f_r/g_q` 恒等式以特征求值形交付，
群环字面形已在 59C `carrier_identity59` / `e59_mul_c59`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch60C1

open Finset Polynomial Classical

/-! ## §1 分圆求值桥与素数幂分配计数（Li Lemma 2.2 单素数形） -/

/-- 分圆整除 ⟺ 本原根处求值消失（任意整系数多项式版，
`ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero` 的机制）。 -/
theorem cyclotomic_dvd_iff_eval60 {d : ℕ} (hd : 0 < d)
    {P : ℤ[X]} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    cyclotomic d ℤ ∣ P
      ↔ P.eval₂ (Int.castRingHom ℂ) ζ = 0 := by
  rw [cyclotomic_eq_minpoly hζ hd,
    ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hd)]
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- `Φ_{u^v}(ζ) ≠ 0`：`ζ` 本原 `u^a` 次、`v ≥ 1`、`v ≠ a`
（几何和形 `Φ_{u^v}(x) = ∑_{i<u} (x^{u^{v-1}})^i`）。 -/
theorem cyclotomic_prime_pow_eval_ne_zero60 {u a v : ℕ}
    (hu : u.Prime) (hv : 1 ≤ v) (hva : v ≠ a)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (u ^ a)) :
    (cyclotomic (u ^ v) ℤ).eval₂ (Int.castRingHom ℂ) ζ ≠ 0 := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hu]
  simp only [eval₂_finsetSum, eval₂_pow, eval₂_X]
  set y : ℂ := ζ ^ (u ^ v') with hy
  by_cases hy1 : y = 1
  · rw [Finset.sum_congr rfl (g := fun _ : ℕ => (1 : ℂ))
      (fun i _ => by rw [hy1, one_pow]), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hu.pos.ne'
  · intro hsum
    have hgeom := geom_sum_mul y u
    rw [hsum, zero_mul] at hgeom
    have hyu : y ^ u = 1 := sub_eq_zero.mp hgeom.symm
    have h1 : u ^ a ∣ u ^ v' * u := by
      apply (hζ.pow_eq_one_iff_dvd _).mp
      rw [hy, ← pow_mul] at hyu
      convert hyu using 2
    have h2 : ¬ u ^ a ∣ u ^ v' := by
      intro hdvd
      exact hy1 ((hζ.pow_eq_one_iff_dvd _).mpr hdvd)
    have hle : a ≤ v' + 1 := by
      have h := (Nat.pow_dvd_pow_iff_le_right hu.one_lt).mp
        (show u ^ a ∣ u ^ (v' + 1) by
          convert h1 using 2 <;> ring)
      exact h
    have hgt : v' < a := by
      by_contra hcon
      push Not at hcon
      exact h2 (pow_dvd_pow u hcon)
    omega

/-- 一侧全部 `u` 层分圆因子整除 mask ⇒ `u^{层数} ∣ 基数`
（两两互素乘积整除，求值于 1）。 -/
theorem pow_card_dvd_card60 {u M : ℕ} (hu : u.Prime)
    {A : Finset (ZMod M)} {S : Finset ℕ}
    (hS : ∀ v ∈ S, 1 ≤ v)
    (hdvd : ∀ v ∈ S, cyclotomic (u ^ v) ℤ ∣ ReverseT2.mask A) :
    u ^ S.card ∣ A.card := by
  have hprod : (∏ v ∈ S, cyclotomic (u ^ v) ℤ)
      ∣ ReverseT2.mask A :=
    Finset.prod_dvd_of_isRelPrime
      (fun v _ w _ hne =>
        SupportTiling.cyclotomic_isRelPrime_int
          (pow_pos hu.pos v) (pow_pos hu.pos w)
          (fun h => hne (Nat.pow_right_injective hu.two_le h)))
      hdvd
  obtain ⟨f, hf⟩ := hprod
  have heval : ((u ^ S.card : ℕ) : ℤ) ∣ (A.card : ℤ) := by
    refine ⟨f.eval 1, ?_⟩
    have h1 : (ReverseT2.mask A).eval 1 = A.card :=
      ReverseT2.mask_eval_one A
    rw [hf, eval_mul, Polynomial.eval_prod] at h1
    rw [Finset.prod_congr rfl (g := fun _ : ℕ => (u : ℤ))
      (fun v hv => ReverseT1.eval_one_cyclotomic_prime_pow' hu
        (hS v hv)), Finset.prod_const] at h1
    rw [← h1]
    push_cast
    ring
  exact Int.natCast_dvd_natCast.mp heval

/-- 实际铺砌每层至少一侧消失：`u^v ∣ N`、`v ≥ 1` ⇒
`Φ_{u^v}` 整除 `E` 或 `F` 的 mask（非平凡特征乘积为零）。 -/
theorem level_dvd_or60 {u N v : ℕ} (hu : u.Prime) (hv : 1 ≤ v)
    (hN0 : N ≠ 0) (hvN : u ^ v ∣ N) {E F : Finset (ZMod N)}
    (hEF : ReverseV7.TilesPair E F) :
    cyclotomic (u ^ v) ℤ ∣ ReverseT2.mask E
      ∨ cyclotomic (u ^ v) ℤ ∣ ReverseT2.mask F := by
  haveI : NeZero N := ⟨hN0⟩
  obtain ⟨ζ, hζ⟩ := ReverseV7.exists_primitiveRoot (u ^ v)
    (pow_pos hu.pos v)
  have hζN : ζ ^ N = 1 := by
    obtain ⟨k, rfl⟩ := hvN
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have hdvd : u ^ v ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp
      (by rw [h1]; simp)
    have hle : u ^ v ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ u ^ v :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ u ^ 1 := Nat.pow_le_pow_left hu.two_le 1
        _ ≤ u ^ v := Nat.pow_le_pow_right hu.pos hv
    omega
  have hprod := SquareBatch52C.char_sum_mul_eq_zero52 hEF hζN hζ1
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl
      ((ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
        (pow_pos hu.pos v) hζ).mpr h)
  · exact Or.inr
      ((ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
        (pow_pos hu.pos v) hζ).mpr h)

/-- `u` 层集：`{v ∈ [1, v_u(N)] : Φ_{u^v} ∣ mask A}`。 -/
noncomputable def levelSet60 (u N : ℕ) (A : Finset (ZMod N)) :
    Finset ℕ :=
  (Finset.Icc 1 (N.factorization u)).filter
    (fun v => cyclotomic (u ^ v) ℤ ∣ ReverseT2.mask A)

theorem mem_levelSet60 {u N : ℕ} {A : Finset (ZMod N)} {v : ℕ} :
    v ∈ levelSet60 u N A
      ↔ 1 ≤ v ∧ v ≤ N.factorization u
        ∧ cyclotomic (u ^ v) ℤ ∣ ReverseT2.mask A := by
  simp [levelSet60, Finset.mem_Icc, and_assoc]

/-- **分配计数（Li Lemma 2.2 单素数形）**：实际铺砌
`E ⊕ F = ZMod N` 时每层 `1 ≤ v ≤ v_u(N)` 恰落一侧，
且每侧层数恰为该侧基数的 `u` 进赋值。 -/
theorem allocation60 {u N : ℕ} (hu : u.Prime) (hN0 : N ≠ 0)
    {E F : Finset (ZMod N)} (hEF : ReverseV7.TilesPair E F) :
    (∀ v, 1 ≤ v → v ≤ N.factorization u →
      (cyclotomic (u ^ v) ℤ ∣ ReverseT2.mask E
        ↔ ¬ cyclotomic (u ^ v) ℤ ∣ ReverseT2.mask F))
    ∧ (levelSet60 u N E).card = E.card.factorization u
    ∧ (levelSet60 u N F).card = F.card.factorization u := by
  classical
  haveI : NeZero N := ⟨hN0⟩
  have hcard : E.card * F.card = N := by
    have h := SquareBatch52C.card_mul_card_of_tilesPair52 hEF
    rwa [ZMod.card] at h
  have hE0 : E.card ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hcard
    exact hN0 hcard.symm
  have hF0 : F.card ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hcard
    exact hN0 hcard.symm
  -- 每侧层数 ≤ 该侧赋值
  have hleE : (levelSet60 u N E).card ≤ E.card.factorization u := by
    apply (hu.pow_dvd_iff_le_factorization hE0).mp
    apply pow_card_dvd_card60 hu
    · intro v hv
      exact (mem_levelSet60.mp hv).1
    · intro v hv
      exact (mem_levelSet60.mp hv).2.2
  have hleF : (levelSet60 u N F).card ≤ F.card.factorization u := by
    apply (hu.pow_dvd_iff_le_factorization hF0).mp
    apply pow_card_dvd_card60 hu
    · intro v hv
      exact (mem_levelSet60.mp hv).1
    · intro v hv
      exact (mem_levelSet60.mp hv).2.2
  -- 两侧层集并 = 全部层
  have hunion : levelSet60 u N E ∪ levelSet60 u N F
      = Finset.Icc 1 (N.factorization u) := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_Icc.mpr
          ⟨(mem_levelSet60.mp h).1, (mem_levelSet60.mp h).2.1⟩
      · exact Finset.mem_Icc.mpr
          ⟨(mem_levelSet60.mp h).1, (mem_levelSet60.mp h).2.1⟩
    · intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
      have hvN : u ^ v ∣ N :=
        (hu.pow_dvd_iff_le_factorization hN0).mpr hv2
      rcases level_dvd_or60 hu hv1 hN0 hvN hEF with h | h
      · exact Finset.mem_union_left _
          (mem_levelSet60.mpr ⟨hv1, hv2, h⟩)
      · exact Finset.mem_union_right _
          (mem_levelSet60.mpr ⟨hv1, hv2, h⟩)
  have hval : E.card.factorization u + F.card.factorization u
      = N.factorization u := by
    have h := Nat.factorization_mul hE0 hF0
    rw [hcard] at h
    have := congrFun (congrArg DFunLike.coe h) u
    simpa [Finsupp.add_apply] using this.symm
  have hcardIcc : (Finset.Icc 1 (N.factorization u)).card
      = N.factorization u := by
    rw [Nat.card_Icc]
    omega
  have hsumge : N.factorization u
      ≤ (levelSet60 u N E).card + (levelSet60 u N F).card := by
    have h := Finset.card_union_le (levelSet60 u N E)
      (levelSet60 u N F)
    rw [hunion, hcardIcc] at h
    exact h
  have heqE : (levelSet60 u N E).card
      = E.card.factorization u := by omega
  have heqF : (levelSet60 u N F).card
      = F.card.factorization u := by omega
  -- 计数夹逼 ⇒ 两层集不交
  have hdisj : Disjoint (levelSet60 u N E) (levelSet60 u N F) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hpos : 0 < (levelSet60 u N E ∩ levelSet60 u N F).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have h := Finset.card_union_add_card_inter
      (levelSet60 u N E) (levelSet60 u N F)
    rw [hunion, hcardIcc, heqE, heqF] at h
    omega
  refine ⟨?_, heqE, heqF⟩
  intro v hv1 hv2
  constructor
  · intro hE hF
    have hmemE : v ∈ levelSet60 u N E :=
      mem_levelSet60.mpr ⟨hv1, hv2, hE⟩
    have hmemF : v ∈ levelSet60 u N F :=
      mem_levelSet60.mpr ⟨hv1, hv2, hF⟩
    exact Finset.disjoint_left.mp hdisj hmemE hmemF
  · intro hF
    have hvN : u ^ v ∣ N :=
      (hu.pow_dvd_iff_le_factorization hN0).mpr hv2
    rcases level_dvd_or60 hu hv1 hN0 hvN hEF with h | h
    · exact h
    · exact absurd h hF

/-! ## §2 Lemma 4.1：共同补集传递 -/

/-- **Lemma 4.1（Li §4.1）**：`u ≠ p` 素数，共同补集
`D ⊕ C_j = ZMod N`（`j < p`），`ζ` 本原 `u^a` 次
（`a ≥ 1`、`u^a ∣ N`），相位加权和
`∑_{j<p} ζ^{t_j} C_j(ζ) = 0` ⇒ 每 `j < p` 有
`Φ_{u^a} ∣ mask (C_j)`。 -/
theorem lemma41_transfer60 {p u N a : ℕ} (hp : p.Prime)
    (hu : u.Prime) (hup : u ≠ p) (ha : 1 ≤ a) (hN0 : N ≠ 0)
    (haN : u ^ a ∣ N)
    {D : Finset (ZMod N)} {C : ℕ → Finset (ZMod N)}
    (hD : ∀ j < p, ReverseV7.TilesPair D (C j))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (u ^ a)) {t : ℕ → ℤ}
    (hsum : ∑ j ∈ Finset.range p,
      ζ ^ (t j) * (∑ x ∈ C j, ζ ^ x.val) = 0)
    {j : ℕ} (hj : j < p) :
    cyclotomic (u ^ a) ℤ ∣ ReverseT2.mask (C j) := by
  classical
  haveI : NeZero N := ⟨hN0⟩
  have hp0 : 0 < p := hp.pos
  -- 全部 C_j 等大
  have hcard : ∀ j < p, D.card * (C j).card = N := by
    intro j hj
    have h := SquareBatch52C.card_mul_card_of_tilesPair52 (hD j hj)
    rwa [ZMod.card] at h
  have hD0 : D.card ≠ 0 := by
    rintro h
    have h1 := hcard 0 hp0
    rw [h, zero_mul] at h1
    exact hN0 h1.symm
  have hCcard : ∀ j < p, (C j).card = (C 0).card := by
    intro j hj
    have h1 := hcard j hj
    have h2 := hcard 0 hp0
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hD0)
      (h1.trans h2.symm)
  set c : ℕ := (C 0).card with hc
  have hc0 : c ≠ 0 := by
    rintro h
    have h1 := hcard 0 hp0
    rw [← hc, h, mul_zero] at h1
    exact hN0 h1.symm
  -- 层集与 j 无关（分配补集）
  have haN' : a ≤ N.factorization u :=
    (hu.pow_dvd_iff_le_factorization hN0).mp haN
  have hlevel : ∀ j < p, levelSet60 u N (C j)
      = levelSet60 u N (C 0) := by
    intro j hj
    ext v
    by_cases hv : 1 ≤ v ∧ v ≤ N.factorization u
    · obtain ⟨hv1, hv2⟩ := hv
      have h1 := (allocation60 hu hN0 (hD j hj)).1 v hv1 hv2
      have h2 := (allocation60 hu hN0 (hD 0 hp0)).1 v hv1 hv2
      simp only [mem_levelSet60, hv1, hv2, true_and]
      constructor
      · intro h
        by_contra hcon
        exact (h1.mp (h2.mpr hcon)) h
      · intro h
        by_contra hcon
        exact (h2.mp (h1.mpr hcon)) h
    · simp only [mem_levelSet60]
      constructor <;> intro h
      · exact absurd ⟨h.1, h.2.1⟩ hv
      · exact absurd ⟨h.1, h.2.1⟩ hv
  set S : Finset ℕ := levelSet60 u N (C 0) with hS
  have hScard : S.card = c.factorization u :=
    (allocation60 hu hN0 (hD 0 hp0)).2.2
  by_cases haS : a ∈ S
  · -- a 已在层集：直接读出
    have hmem : a ∈ levelSet60 u N (C j) := by
      rw [hlevel j hj]
      exact haS
    exact (mem_levelSet60.mp hmem).2.2
  · exfalso
    -- H_* 与商 R_j
    set Hstar : ℤ[X] := ∏ v ∈ S, cyclotomic (u ^ v) ℤ with hH
    have hHprod : ∀ j < p, Hstar ∣ ReverseT2.mask (C j) := by
      intro j hj
      apply Finset.prod_dvd_of_isRelPrime
        (fun v _ w _ hne =>
          SupportTiling.cyclotomic_isRelPrime_int
            (pow_pos hu.pos v) (pow_pos hu.pos w)
            (fun h => hne (Nat.pow_right_injective hu.two_le h)))
      intro v hv
      have hmem : v ∈ levelSet60 u N (C j) := by
        rw [hlevel j hj]
        exact hv
      exact (mem_levelSet60.mp hmem).2.2
    set R : ℕ → ℤ[X] := fun j =>
      if hj : j < p then Classical.choose (hHprod j hj) else 0 with hRdef
    have hR : ∀ j (hj : j < p),
        ReverseT2.mask (C j) = Hstar * R j := by
      intro j hj
      rw [hRdef]
      simp only [dif_pos hj]
      exact Classical.choose_spec (hHprod j hj)
    -- w = c / u^{v_u(c)}，u ∤ w，R_j(1) = w
    set w : ℕ := c / u ^ (c.factorization u) with hw
    have hpowdvd : u ^ (c.factorization u) ∣ c :=
      (hu.pow_dvd_iff_le_factorization hc0).mpr le_rfl
    have hc_eq : c = u ^ (c.factorization u) * w := by
      rw [hw, Nat.mul_div_cancel' hpowdvd]
    have huw : ¬ u ∣ w := by
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have h1 : u ^ (c.factorization u + 1) ∣ c := by
        refine ⟨k, ?_⟩
        nth_rewrite 1 [hc_eq]
        rw [hk, pow_succ]
        ring
      have h2 := (hu.pow_dvd_iff_le_factorization hc0).mp h1
      omega
    have hR1 : ∀ j < p, (R j).eval 1 = w := by
      intro j hj
      have hmask1 : (ReverseT2.mask (C j)).eval 1 = c := by
        rw [ReverseT2.mask_eval_one, hCcard j hj]
      rw [hR j hj, eval_mul] at hmask1
      have hH1 : Hstar.eval 1 = (u : ℤ) ^ S.card := by
        rw [hH, Polynomial.eval_prod,
          Finset.prod_congr rfl (g := fun _ : ℕ => (u : ℤ))
            (fun v hv => ReverseT1.eval_one_cyclotomic_prime_pow'
              hu (mem_levelSet60.mp hv).1),
          Finset.prod_const]
      rw [hH1, hScard] at hmask1
      have hc_int : (c : ℤ)
          = (u : ℤ) ^ (c.factorization u) * w := by
        nth_rewrite 1 [hc_eq]
        push_cast
        ring
      rw [hc_int] at hmask1
      have hne : ((u : ℤ) ^ (c.factorization u)) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast hu.ne_zero)
      exact mul_left_cancel₀ hne hmask1
    -- H_*(ζ) ≠ 0，消去
    have hHζ : Hstar.eval₂ (Int.castRingHom ℂ) ζ ≠ 0 := by
      rw [hH, eval₂_finsetProd]
      apply Finset.prod_ne_zero_iff.mpr
      intro v hv
      apply cyclotomic_prime_pow_eval_ne_zero60 hu
        (mem_levelSet60.mp hv).1 _ hζ
      intro hva
      exact haS (hva ▸ hv)
    have hmask_eval : ∀ j < p,
        (∑ x ∈ C j, ζ ^ x.val)
          = Hstar.eval₂ (Int.castRingHom ℂ) ζ
            * (R j).eval₂ (Int.castRingHom ℂ) ζ := by
      intro j hj
      have h := congrArg
        (fun P : ℤ[X] => P.eval₂ (Int.castRingHom ℂ) ζ)
        (hR j hj)
      rw [eval₂_mul] at h
      rw [← h]
      simp [ReverseT2.mask, eval₂_finsetSum]
    have hsum' : ∑ j ∈ Finset.range p,
        ζ ^ (t j) * (R j).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
      have hfactor : (∑ j ∈ Finset.range p,
            ζ ^ (t j) * (∑ x ∈ C j, ζ ^ x.val))
          = Hstar.eval₂ (Int.castRingHom ℂ) ζ
            * ∑ j ∈ Finset.range p,
              ζ ^ (t j) * (R j).eval₂ (Int.castRingHom ℂ) ζ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hmask_eval j (Finset.mem_range.mp hj)]
        ring
      rw [hsum] at hfactor
      rcases mul_eq_zero.mp hfactor.symm with h | h
      · exact absurd h hHζ
      · exact h
    -- 整系数多项式 T：平移指数使之为自然数
    set Tshift : ℕ := ∑ j ∈ Finset.range p, (t j).natAbs with hT
    set Tpoly : ℤ[X] := ∑ j ∈ Finset.range p,
      Polynomial.X ^ ((t j + Tshift).toNat) * R j with hTp
    have hζ0 : ζ ≠ 0 := by
      intro h0
      have h1 := hζ.pow_eq_one
      rw [h0, zero_pow (pow_ne_zero a hu.ne_zero)] at h1
      exact zero_ne_one h1
    have hTζ : Tpoly.eval₂ (Int.castRingHom ℂ) ζ = 0 := by
      have hterm : ∀ j ∈ Finset.range p,
          (Polynomial.X ^ ((t j + Tshift).toNat) * R j).eval₂
              (Int.castRingHom ℂ) ζ
            = ζ ^ (Tshift : ℤ)
              * (ζ ^ (t j) * (R j).eval₂ (Int.castRingHom ℂ) ζ) := by
        intro j hj
        have hjp : j < p := Finset.mem_range.mp hj
        have hge : (t j).natAbs ≤ Tshift :=
          Finset.single_le_sum (f := fun j => (t j).natAbs)
            (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hjp)
        have hnonneg : 0 ≤ t j + Tshift := by
          have h1 : -(t j) ≤ ((t j).natAbs : ℤ) := by
            simpa using neg_le_abs (t j)
          have h2 : ((t j).natAbs : ℤ) ≤ Tshift := by exact_mod_cast hge
          omega
        rw [eval₂_mul, eval₂_pow, eval₂_X]
        have hpow : ζ ^ ((t j + Tshift).toNat)
            = ζ ^ (Tshift : ℤ) * ζ ^ (t j) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg,
            zpow_add₀ hζ0]
          exact mul_comm _ _
        rw [hpow]
        ring
      rw [hTp, eval₂_finsetSum,
        Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum',
        mul_zero]
    have hdvdT : cyclotomic (u ^ a) ℤ ∣ Tpoly :=
      (cyclotomic_dvd_iff_eval60 (pow_pos hu.pos a) hζ).mpr hTζ
    obtain ⟨f, hf⟩ := hdvdT
    have hT1 : Tpoly.eval 1 = p * w := by
      rw [hTp, eval_finsetSum]
      rw [Finset.sum_congr rfl (g := fun _ : ℕ => (w : ℤ))
        (fun j hj => by
          rw [eval_mul, eval_pow, eval_X, one_pow, one_mul,
            hR1 j (Finset.mem_range.mp hj)]),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hu_dvd : u ∣ p * w := by
      have h1 : (u : ℤ) ∣ ((p * w : ℕ) : ℤ) := by
        refine ⟨f.eval 1, ?_⟩
        have h2 : Tpoly.eval 1
            = (cyclotomic (u ^ a) ℤ).eval 1 * f.eval 1 := by
          rw [hf, eval_mul]
        rw [ReverseT1.eval_one_cyclotomic_prime_pow' hu ha] at h2
        rw [hT1] at h2
        rw [← h2]
        push_cast
        ring
      exact Int.natCast_dvd_natCast.mp h1
    rcases (hu.dvd_mul.mp hu_dvd) with h | h
    · exact hup ((Nat.prime_dvd_prime_iff_eq hu hp).mp h)
    · exact huw h

/-! ## §3 CRT 运输与 Proposition 4.2（切片约化） -/

/-- CRT 坐标映射 `κ_K : ZMod (n·p^K) ≃ ZMod n × ZMod (p^K)`
（Li (2.2)，`p ∤ n`）。 -/
noncomputable def kappa60 {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (K : ℕ) : ZMod (n * p ^ K) ≃+* ZMod n × ZMod (p ^ K) :=
  ZMod.chineseRemainder
    ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right K)

theorem kappa60_apply {p n K : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (x : ZMod (n * p ^ K)) :
    kappa60 hp hn K x
      = ((x.val : ZMod n), (x.val : ZMod (p ^ K))) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  haveI : NeZero (n * p ^ K) :=
    ⟨Nat.mul_ne_zero hn0 (pow_ne_zero K hp.ne_zero)⟩
  have key : ∀ k : ℕ, kappa60 hp hn K (k : ZMod (n * p ^ K))
      = ((k : ZMod n), (k : ZMod (p ^ K))) := by
    intro k
    rw [map_natCast]
    rfl
  calc kappa60 hp hn K x
      = kappa60 hp hn K (x.val : ZMod (n * p ^ K)) := by
        rw [ZMod.natCast_zmod_val]
    _ = _ := key x.val

/-- 铺砌对在加法同构像下保持（唯一进位逐条运输）。 -/
theorem tilesPair_image60 {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq H] (e : G ≃+ H) {A B : Finset G}
    (h : ReverseV7.TilesPair A B) :
    ReverseV7.TilesPair (A.image e.toEquiv.toEmbedding)
      (B.image e.toEquiv.toEmbedding) := by
  constructor
  · rintro ⟨⟨a₁', ha₁'⟩, ⟨b₁', hb₁'⟩⟩ ⟨⟨a₂', ha₂'⟩, ⟨b₂', hb₂'⟩⟩ heq
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp ha₁'
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hb₁'
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp ha₂'
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hb₂'
    have hsum : a₁ + b₁ = a₂ + b₂ := by
      apply e.injective
      rw [map_add, map_add]
      exact heq
    have hinj := h.injective
      (a₁ := ((⟨a₁, ha₁⟩ : A), (⟨b₁, hb₁⟩ : B)))
      (a₂ := ((⟨a₂, ha₂⟩ : A), (⟨b₂, hb₂⟩ : B))) hsum
    exact Prod.ext
      (Subtype.ext (congrArg (fun q : A × B => e q.1.val) hinj))
      (Subtype.ext (congrArg (fun q : A × B => e q.2.val) hinj))
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := h.surjective (e.symm z)
    refine ⟨(⟨e a.val, Finset.mem_image.mpr
      ⟨a.val, a.property, rfl⟩⟩,
      ⟨e b.val, Finset.mem_image.mpr
        ⟨b.val, b.property, rfl⟩⟩), ?_⟩
    show e a.val + e b.val = z
    have hab' : a.val + b.val = e.symm z := hab
    rw [← map_add, hab', e.apply_symm_apply]

/-- `ξ^n = 1 ⇒ ξ^(m % n) = ξ^m`。 -/
theorem pow_mod_eq60 {ξ : ℂ} {n : ℕ} (hξ : ξ ^ n = 1) (m : ℕ) :
    ξ ^ (m % n) = ξ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hξ, one_pow, one_mul]

/-- **CRT 求值运输 (2.3)**：`ξ^n = 1`、`lam^{p^K} = 1` 时
`κ_K(E)` 的二变量求值 = `E` 在 `ξlam` 处的循环求值。 -/
theorem eval_kappa_image60 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (E : Finset (ZMod (n * p ^ K)))
    {ξ lam : ℂ} (hξ : ξ ^ n = 1) (hlam : lam ^ (p ^ K) = 1) :
    (∑ y ∈ E.image (kappa60 hp hn K).toEquiv.toEmbedding,
      ξ ^ y.1.val * lam ^ y.2.val)
      = ∑ x ∈ E, (ξ * lam) ^ x.val := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x _
    simp only [Equiv.toEmbedding_apply]
    show ξ ^ (kappa60 hp hn K x).1.val
        * lam ^ (kappa60 hp hn K x).2.val = (ξ * lam) ^ x.val
    rw [kappa60_apply]
    have h1 : ξ ^ ((x.val : ZMod n)).val = ξ ^ x.val := by
      rw [ZMod.val_natCast]
      exact pow_mod_eq60 hξ x.val
    have h2 : lam ^ ((x.val : ZMod (p ^ K))).val = lam ^ x.val := by
      rw [ZMod.val_natCast]
      exact pow_mod_eq60 hlam x.val
    rw [h1, h2, mul_pow]
  · intro x _ y _ hxy
    exact (kappa60 hp hn K).injective hxy

/-- 运输集横截求值：`ξ^n = 1` 时
`κ_{K-1}^{-1}(E)` 在 `ξ` 处求值 = `E` 的横截求值。 -/
theorem eval_kappa_symm_image_fst60 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (E : Finset (ZMod n × ZMod (p ^ (K - 1))))
    {ξ : ℂ} (hξ : ξ ^ n = 1) :
    (∑ z ∈ E.image
        (kappa60 hp hn (K - 1)).symm.toAddEquiv.toEmbedding,
      ξ ^ z.val)
      = ∑ y ∈ E, ξ ^ y.1.val := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  haveI : NeZero n := ⟨hn0⟩
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro y _
    set z : ZMod (n * p ^ (K - 1)) :=
      (kappa60 hp hn (K - 1)).symm y with hz
    have hκz : kappa60 hp hn (K - 1) z = y := by
      rw [hz]
      exact (kappa60 hp hn (K - 1)).apply_symm_apply y
    have h1 : (z.val : ZMod n) = y.1 := by
      have h := congrArg Prod.fst hκz
      rwa [kappa60_apply] at h
    have h2 : z.val % n = y.1.val := by
      have h := congrArg ZMod.val h1
      rwa [ZMod.val_natCast] at h
    show ξ ^ z.val = ξ ^ y.1.val
    rw [← h2]
    exact (pow_mod_eq60 hξ z.val).symm
  · intro x _ y _ hxy
    exact (kappa60 hp hn (K - 1)).symm.injective hxy

/-- 运输集 `p` 坐标求值：`lam^{p^{K-1}} = 1` 时
`κ_{K-1}^{-1}(E)` 在 `lam` 处求值 = `E` 的第二坐标求值。 -/
theorem eval_kappa_symm_image_snd60 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (E : Finset (ZMod n × ZMod (p ^ (K - 1))))
    {lam : ℂ} (hlam : lam ^ (p ^ (K - 1)) = 1) :
    (∑ z ∈ E.image
        (kappa60 hp hn (K - 1)).symm.toAddEquiv.toEmbedding,
      lam ^ z.val)
      = ∑ y ∈ E, lam ^ y.2.val := by
  classical
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro y _
    set z : ZMod (n * p ^ (K - 1)) :=
      (kappa60 hp hn (K - 1)).symm y with hz
    have hκz : kappa60 hp hn (K - 1) z = y := by
      rw [hz]
      exact (kappa60 hp hn (K - 1)).apply_symm_apply y
    have h1 : (z.val : ZMod (p ^ (K - 1))) = y.2 := by
      have h := congrArg Prod.snd hκz
      rwa [kappa60_apply] at h
    have h2 : z.val % (p ^ (K - 1)) = y.2.val := by
      have h := congrArg ZMod.val h1
      rwa [ZMod.val_natCast] at h
    show lam ^ z.val = lam ^ y.2.val
    rw [← h2]
    exact (pow_mod_eq60 hlam z.val).symm
  · intro x _ y _ hxy
    exact (kappa60 hp hn (K - 1)).symm.injective hxy

/-- 运输切片 `L_j = κ_{K-1}^{-1}(C_j)`（Li Prop 4.2）。 -/
noncomputable def sliceTransport60 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (A : Finset (ZMod (n * p ^ K))) (j : ℕ) :
    Finset (ZMod (n * p ^ (K - 1))) :=
  (SquareBatch59C.sliceC59
    (A.image (kappa60 hp hn K).toEquiv.toEmbedding) j).image
    (kappa60 hp hn (K - 1)).symm.toAddEquiv.toEmbedding

/-- 切片 Fourier = 切片集二变量求值（`C_j` 形，
消费 59C `sum_slice_pow59`）。 -/
theorem sum_sliceC_pow60 {p n K : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    (Q : Finset (ZMod n × ZMod (p ^ K))) (j : ℕ) (ξ ω : ℂ) :
    (∑ y ∈ SquareBatch59C.sliceC59 Q j, ξ ^ y.1.val * ω ^ y.2.val)
      = SquareBatch57C.sliceFourier57 Q ξ ω j :=
  SquareBatch59C.sum_slice_pow59 hp hK Q j ξ ω

/-- **Proposition 4.2（Li §4.2，切片约化）**：
`A ⊕ B = ZMod (n·p^K)`、`p ∤ n`、`Φ_p ∣ A` 时低位切片
`C_j` 的运输 `L_j = κ_{K-1}^{-1}(C_j)` 有共同补集，且
(i) 横截素数幂因子 `Φ_{u^b}`（`u ≠ p`、`u^b ∣ n`）
传递到每 `L_j`；(ii) `Φ_{p^α}`（`2 ≤ α ≤ K`）降一层
传递到每 `L_j`；(iii) 组装特征非零 ⇒ 某切片约化非零。 -/
theorem prop42_slice60 {p n K : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (hK : 1 ≤ K) {A B : Finset (ZMod (n * p ^ K))}
    (hAB : ReverseV7.TilesPair A B)
    (hΦp : cyclotomic p ℤ ∣ ReverseT2.mask A) :
    (∃ D : Finset (ZMod (n * p ^ (K - 1))), ∀ j < p,
      ReverseV7.TilesPair D (sliceTransport60 hp hn A j))
    ∧ (∀ u b : ℕ, u.Prime → u ≠ p → 1 ≤ b → u ^ b ∣ n →
      cyclotomic (u ^ b) ℤ ∣ ReverseT2.mask A →
      ∀ j < p, cyclotomic (u ^ b) ℤ
        ∣ ReverseT2.mask (sliceTransport60 hp hn A j))
    ∧ (∀ α : ℕ, 2 ≤ α → α ≤ K →
      cyclotomic (p ^ α) ℤ ∣ ReverseT2.mask A →
      ∀ j < p, cyclotomic (p ^ (α - 1)) ℤ
        ∣ ReverseT2.mask (sliceTransport60 hp hn A j))
    ∧ (∀ (ξ lam : ℂ) (α : ℕ), ξ ^ n = 1 →
      IsPrimitiveRoot lam (p ^ α) → 1 ≤ α → α ≤ K →
      (∑ y ∈ A.image (kappa60 hp hn K).toEquiv.toEmbedding,
        ξ ^ y.1.val * lam ^ y.2.val) ≠ 0 →
      ∃ j < p,
        (∑ y ∈ SquareBatch59C.sliceC59
            (A.image (kappa60 hp hn K).toEquiv.toEmbedding) j,
          ξ ^ y.1.val * (lam ^ p) ^ y.2.val) ≠ 0) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  set Q : Finset (ZMod n × ZMod (p ^ K)) :=
    A.image (kappa60 hp hn K).toEquiv.toEmbedding with hQdef
  set P : Finset (ZMod n × ZMod (p ^ K)) :=
    B.image (kappa60 hp hn K).toEquiv.toEmbedding with hPdef
  -- CarrierHyp59 逐条验：铺砌运输 + 均布切片等大
  have hCcard : ∀ r < p,
      (SquareBatch59C.sliceC59 Q r).card
        = SquareBatch56C.sliceCard56 p A r := by
    intro r hr
    show (SquareBatch56C.digitSlice56 Q r).card = _
    rw [SquareBatch56C.card_digitSlice56 hp.two_le hK Q r hr]
    have hfilter : Q.filter (fun y => y.2.val % p = r)
        = (A.filter (fun x => x.val % p = r)).image
          (kappa60 hp hn K).toEquiv.toEmbedding := by
      rw [hQdef, Finset.filter_image]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp only [Function.comp_apply, Equiv.toEmbedding_apply]
      show ((kappa60 hp hn K x).2.val % p = r) ↔ x.val % p = r
      rw [kappa60_apply]
      haveI : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
      rw [ZMod.val_natCast,
        Nat.mod_mod_of_dvd x.val
          (dvd_pow_self p (show K ≠ 0 by omega))]
    rw [hfilter, Finset.card_image_of_injOn]
    · rfl
    · intro x _ y _ hxy
      exact (kappa60 hp hn K).injective hxy
  have H : SquareBatch59C.CarrierHyp59 p n K P Q :=
    ⟨hp, hn, hn0, hK,
      tilesPair_image60 (kappa60 hp hn K).toAddEquiv
        (ReverseV7.tilesPair_symm hAB),
      by
        intro q q' hq hq'
        rw [hCcard q hq, hCcard q' hq']
        exact SquareBatch56C.sliceCard_eq_of_cyclotomic_dvd56
          hp hΦp hq hq'⟩
  -- 共同补集（59C carrier_tiles59 + κ 运输）
  have htiles : ∀ j < p, ReverseV7.TilesPair
      ((SquareBatch59C.D59 P 0).image
        (kappa60 hp hn (K - 1)).symm.toAddEquiv.toEmbedding)
      (sliceTransport60 hp hn A j) := by
    intro j hj
    have h1 := (SquareBatch59C.carrier_tiles59 H 0
      (j : ZMod p)).1
    rw [ZMod.val_natCast_of_lt hj] at h1
    exact tilesPair_image60
      (kappa60 hp hn (K - 1)).symm.toAddEquiv h1
  refine ⟨⟨_, htiles⟩, ?_, ?_, ?_⟩
  · -- (i) 横截因子传递：Lemma 4.1，t_j = 0
    intro u b hu hup hb hubn hΦ j hj
    obtain ⟨ξ, hξ⟩ := ReverseV7.exists_primitiveRoot (u ^ b)
      (pow_pos hu.pos b)
    have hξn : ξ ^ n = 1 := by
      obtain ⟨k, rfl⟩ := hubn
      rw [pow_mul, hξ.pow_eq_one, one_pow]
    have hAeval : ∑ x ∈ A, ξ ^ x.val = 0 :=
      (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
        (pow_pos hu.pos b) hξ).mp hΦ
    have hQeval : ∑ y ∈ Q, ξ ^ y.1.val = 0 := by
      have h := eval_kappa_image60 hp hn A hξn
        (lam := (1 : ℂ)) (by simp)
      simp only [one_pow, mul_one] at h
      rw [hQdef, h]
      exact hAeval
    have hassembly : ∑ j ∈ Finset.range p,
        SquareBatch57C.sliceFourier57 Q ξ 1 j = 0 := by
      have h := SquareBatch57C.fourier_eq_sum_slice57 hp.pos Q ξ 1
      simp only [one_pow, mul_one] at h
      rw [← h]
      exact hQeval
    have hsum : ∑ j ∈ Finset.range p, ξ ^ ((0 : ℕ → ℤ) j)
        * (∑ z ∈ sliceTransport60 hp hn A j, ξ ^ z.val) = 0 := by
      rw [← hassembly]
      apply Finset.sum_congr rfl
      intro j hjp
      simp only [Pi.zero_apply, zpow_zero, one_mul]
      show (∑ z ∈ sliceTransport60 hp hn A j, ξ ^ z.val) = _
      rw [sliceTransport60, eval_kappa_symm_image_fst60 hp hn _ hξn]
      have h := sum_sliceC_pow60 hp.two_le hK Q j ξ 1
      simp only [one_pow, mul_one] at h
      rw [← hQdef]
      exact h
    exact lemma41_transfer60 hp hu hup hb
      (Nat.mul_ne_zero hn0 (pow_ne_zero _ hp.ne_zero))
      (dvd_mul_of_dvd_left hubn _) (fun j hj => htiles j hj)
      hξ hsum hj
  · -- (ii) p 层降一：系数消失
    intro α hα2 hαK hΦ j hj
    obtain ⟨lam, hlam⟩ := ReverseV7.exists_primitiveRoot (p ^ α)
      (pow_pos hp.pos α)
    have hlamK : lam ^ (p ^ K) = 1 := by
      obtain ⟨k, hk⟩ : p ^ α ∣ p ^ K := pow_dvd_pow p hαK
      rw [hk, pow_mul, hlam.pow_eq_one, one_pow]
    have hAeval : ∑ x ∈ A, lam ^ x.val = 0 :=
      (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
        (pow_pos hp.pos α) hlam).mp hΦ
    have hQeval : ∑ y ∈ Q, lam ^ y.2.val = 0 := by
      have h := eval_kappa_image60 hp hn A (ξ := (1 : ℂ))
        (by simp) hlamK
      simp only [one_pow, one_mul] at h
      rw [hQdef, h]
      exact hAeval
    have hassembly : ∑ r ∈ Finset.range p,
        SquareBatch57C.sliceFourier57 Q 1 (lam ^ p) r * lam ^ r = 0 := by
      have h := SquareBatch57C.fourier_eq_sum_slice57 hp.pos Q 1 lam
      simp only [one_pow, one_mul] at h
      rw [← h]
      exact hQeval
    have hslice : SquareBatch57C.sliceFourier57 Q 1 (lam ^ p) j
        = 0 := by
      have hlam' : IsPrimitiveRoot lam (p ^ ((α - 1) + 1)) := by
        rwa [show α - 1 + 1 = α by omega]
      exact SquareBatch59C.slice_eq_zero_of_assembly59 hp hn hn0
        (show 1 ≤ α - 1 by omega) Q (by simp) hlam' hassembly hj
    have hω : IsPrimitiveRoot (lam ^ p) (p ^ (α - 1)) :=
      hlam.pow (pow_pos hp.pos α)
        (show p ^ α = p * p ^ (α - 1) by
          rw [← pow_succ']
          congr 1
          omega)
    apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (pow_pos hp.pos (α - 1)) hω).mpr
    show (∑ z ∈ sliceTransport60 hp hn A j, (lam ^ p) ^ z.val) = 0
    have hωK : (lam ^ p) ^ (p ^ (K - 1)) = 1 := by
      rw [← pow_mul, show p * p ^ (K - 1) = p ^ K by
        rw [← pow_succ']
        congr 1
        omega]
      exact hlamK
    rw [sliceTransport60, eval_kappa_symm_image_snd60 hp hn _ hωK]
    have h := sum_sliceC_pow60 hp.two_le hK Q j 1 (lam ^ p)
    simp only [one_pow, one_mul] at h
    rw [← hQdef, h]
    exact hslice
  · -- (iii) 组装非零 ⇒ 某切片非零
    intro ξ lam α hξn hlam hα1 hαK hne
    by_contra hcon
    push Not at hcon
    apply hne
    have h := SquareBatch57C.fourier_eq_sum_slice57 hp.pos Q ξ lam
    rw [h]
    apply Finset.sum_eq_zero
    intro r hr
    have hrp : r < p := Finset.mem_range.mp hr
    have hslice := hcon r hrp
    have h2 := sum_sliceC_pow60 hp.two_le hK Q r ξ (lam ^ p)
    rw [← h2, hslice, zero_mul]

/-! ## §4 载体 Fourier 恒等式与 Proposition 4.3 运输 -/

/-- `g_q = [Y_q] = 0`（59C `Y59_eq_empty` 的群环形）。 -/
theorem g59_eq_zero60 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q) (q : ZMod p) :
    SquareBatch59C.g59 P Q q = 0 := by
  rw [SquareBatch59C.g59, SquareBatch59C.Y59_eq_empty H q]
  simp [SquareBatch59C.elem59]

/-- `f_r = [X_r]` 的横截特征求值。 -/
theorem f59_eval60 {p n K : ℕ} [NeZero n]
    {P Q : Finset (ZMod n × ZMod (p ^ K))} (r : ZMod p)
    (ξ : ℂ) :
    (∑ h : ZMod n,
      ((SquareBatch59C.f59 P Q r).coeff h : ℂ) * ξ ^ h.val)
      = ∑ h ∈ SquareBatch59C.X59 P Q r, ξ ^ h.val := by
  classical
  rw [Finset.sum_congr rfl (g := fun h : ZMod n =>
      if h ∈ SquareBatch59C.X59 P Q r then ξ ^ h.val else 0)
    (fun h _ => by
      rw [SquareBatch59C.f59, SquareBatch59C.coeff_elem59]
      by_cases hh : h ∈ SquareBatch59C.X59 P Q r <;> simp [hh]),
    ← Finset.sum_filter]
  simp

/-- **载体 Fourier 恒等式**：实际切片满足
`Ê_r(ξ,ω)Ĉ_q(ξ,ω) = (∑_j ω^j) f̂_r(ξ)`
（`ξ^n = 1`、`ω^{p^{K-1}} = 1`；消费 `u59_eq_ind59`、
`u59_indep`、`Y59_eq_empty`，即 (3.8) 的特征求值形）。 -/
theorem carrier_fourier60 {p n K : ℕ} [NeZero n]
    [NeZero (p ^ (K - 1))]
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q)
    (r q : ZMod p) {ξ ω : ℂ} (hξ : ξ ^ n = 1)
    (hω : ω ^ (p ^ (K - 1)) = 1) :
    SquareBatch57C.sliceFourier57 P ξ ω r.val
        * SquareBatch57C.sliceFourier57 Q ξ ω q.val
      = (∑ j : ZMod (p ^ (K - 1)), ω ^ j.val)
        * ∑ h : ZMod n,
          ((SquareBatch59C.f59 P Q r).coeff h : ℂ) * ξ ^ h.val := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero (p ^ (K - 1)) :=
    ⟨pow_ne_zero _ H.hp.ne_zero⟩
  -- 左边 = ∑_z u_{r,q}(z) ξ^{z₁} ω^{z₂}
  have hleft : SquareBatch57C.sliceFourier57 P ξ ω r.val
        * SquareBatch57C.sliceFourier57 Q ξ ω q.val
      = ∑ z : ZMod n × ZMod (p ^ (K - 1)),
          (SquareBatch59C.u59 P Q r.val q.val z : ℂ)
            * (ξ ^ z.1.val * ω ^ z.2.val) := by
    rw [← SquareBatch59C.sum_slice_pow59 H.hp.two_le H.hK P r.val
        ξ ω,
      ← sum_sliceC_pow60 H.hp.two_le H.hK Q q.val ξ ω,
      Finset.sum_mul_sum]
    have hswap : (∑ a ∈ SquareBatch59C.sliceE59 P r.val,
          ∑ b ∈ SquareBatch59C.sliceC59 Q q.val,
            (ξ ^ a.1.val * ω ^ a.2.val)
              * (ξ ^ b.1.val * ω ^ b.2.val))
        = ∑ z : ZMod n × ZMod (p ^ (K - 1)),
            ∑ a ∈ SquareBatch59C.sliceE59 P r.val,
              ∑ b ∈ SquareBatch59C.sliceC59 Q q.val,
                (if a + b = z then
                  ξ ^ z.1.val * ω ^ z.2.val else 0) := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_ite_eq Finset.univ (a + b)
        (fun z => ξ ^ z.1.val * ω ^ z.2.val)]
      simp only [Finset.mem_univ, if_true]
      have h1 : ξ ^ (a + b).1.val
          = ξ ^ a.1.val * ξ ^ b.1.val := by
        show ξ ^ (a.1 + b.1).val = _
        rw [SquareBatch59C.pow_val_add59 hξ, pow_add]
      have h2 : ω ^ (a + b).2.val
          = ω ^ a.2.val * ω ^ b.2.val := by
        show ω ^ (a.2 + b.2).val = _
        rw [SquareBatch59C.pow_val_add59 hω, pow_add]
      rw [h1, h2]
      ring
    rw [hswap]
    apply Finset.sum_congr rfl
    intro z _
    rw [SquareBatch59C.u59_eq_sum]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hcase : a + b = z <;> simp [hcase]
  rw [hleft, f59_eval60]
  -- u_{r,q}(z) = [X_r](z₁)（Y_q = ∅、与第二坐标无关）
  have huval : ∀ z : ZMod n × ZMod (p ^ (K - 1)),
      (SquareBatch59C.u59 P Q r.val q.val z : ℂ)
        = if z.1 ∈ SquareBatch59C.X59 P Q r then 1 else 0 := by
    intro z
    have h1 : SquareBatch59C.u59 P Q r.val q.val z
        = SquareBatch59C.u59 P Q r.val q.val (z.1, 0) := by
      have h := SquareBatch59C.u59_indep H (ZMod.val_lt r)
        (ZMod.val_lt q) z.1 z.2
      rwa [Prod.eta] at h
    rw [h1, SquareBatch59C.u59_eq_ind59 H r q z.1,
      SquareBatch59C.Y59_eq_empty H q]
    simp
  rw [Finset.sum_congr rfl (fun z _ => by rw [huval z]),
    Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (g := fun h : ZMod n =>
      (if h ∈ SquareBatch59C.X59 P Q r then (1 : ℂ) else 0)
        * ξ ^ h.val
        * ∑ j : ZMod (p ^ (K - 1)), ω ^ j.val)
    (fun h _ => by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hh : h ∈ SquareBatch59C.X59 P Q r <;> simp [hh]
        <;> ring)]
  rw [← Finset.sum_mul]
  have hX : (∑ h : ZMod n,
        (if h ∈ SquareBatch59C.X59 P Q r then (1 : ℂ) else 0)
          * ξ ^ h.val)
      = ∑ h ∈ SquareBatch59C.X59 P Q r, ξ ^ h.val := by
    rw [Finset.sum_congr rfl (g := fun h : ZMod n =>
        if h ∈ SquareBatch59C.X59 P Q r then ξ ^ h.val else 0)
      (fun h _ => by
        by_cases hh : h ∈ SquareBatch59C.X59 P Q r <;> simp [hh]),
      ← Finset.sum_filter]
    simp
  rw [hX, mul_comm]

/-- `ZMod p` 求和 = `range p` 求和（`val` 形）。 -/
theorem sum_zmod_range60 {p : ℕ} [NeZero p] (f : ℕ → ℂ) :
    (∑ r : ZMod p, f r.val) = ∑ r ∈ Finset.range p, f r := by
  apply Finset.sum_bij (fun r _ => r.val)
  · intro r _
    exact Finset.mem_range.mpr (ZMod.val_lt r)
  · intro r _ s _ h
    exact ZMod.val_injective p h
  · intro r hr
    exact ⟨(r : ZMod p), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩
  · intro r _
    rfl

/-- **载体横截求值保留**：`D_η(ξ,1) = P(ξ,1)`
（Li Prop 4.3 末式，消费 `eval_D59` + 切片组装）。 -/
theorem carrier_eval_transverse60 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q) (η : ℕ)
    {ξ : ℂ} (hξ : ξ ^ n = 1) :
    (∑ z ∈ SquareBatch59C.D59 P η, ξ ^ z.1.val)
      = ∑ x ∈ P, ξ ^ x.1.val := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero (p ^ (K - 1)) :=
    ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have hD := SquareBatch59C.eval_D59 H η (ξ := ξ) (ω := (1 : ℂ))
    (by simp)
  simp only [one_pow, mul_one, one_mul] at hD
  have hassembly := SquareBatch57C.fourier_eq_sum_slice57
    H.hp.pos P ξ 1
  simp only [one_pow, mul_one] at hassembly
  rw [hD, sum_zmod_range60, ← hassembly]

/-- **Proposition 4.3（Li §4.3，载体约化）**：
`P(1,lam) = 0`、`P(ξ,lam) ≠ 0`（`lam` 本原 `p^a` 次、
`2 ≤ a ≤ K`、`ξ^n = 1`）⇒ 存在 `η < p` 使
`D_η(1,lam^p) = 0`、`D_η(ξ,lam^p) ≠ 0`，且 `D_η`
与全部切片 `C_q` 铺砌。 -/
theorem prop43_carrier60 {p n K a : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q)
    {ξ lam : ℂ} (hξ : ξ ^ n = 1) (ha : 2 ≤ a) (haK : a ≤ K)
    (hlam : IsPrimitiveRoot lam (p ^ a))
    (h0 : ∑ x ∈ P, lam ^ x.2.val = 0)
    (hne : ∑ x ∈ P, ξ ^ x.1.val * lam ^ x.2.val ≠ 0) :
    ∃ η < p,
      (∑ z ∈ SquareBatch59C.D59 P η, (lam ^ p) ^ z.2.val) = 0
      ∧ (∑ z ∈ SquareBatch59C.D59 P η,
          ξ ^ z.1.val * (lam ^ p) ^ z.2.val) ≠ 0
      ∧ ∀ q : ZMod p, ReverseV7.TilesPair
          (SquareBatch59C.D59 P η)
          (SquareBatch59C.sliceC59 Q q.val) := by
  classical
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  haveI : NeZero (p ^ (K - 1)) :=
    ⟨pow_ne_zero _ H.hp.ne_zero⟩
  have hωK : (lam ^ p) ^ (p ^ (K - 1)) = 1 := by
    have hlamK : lam ^ (p ^ K) = 1 := by
      obtain ⟨k, hk⟩ : p ^ a ∣ p ^ K := pow_dvd_pow p haK
      rw [hk, pow_mul, hlam.pow_eq_one, one_pow]
    rw [← pow_mul, show p * p ^ (K - 1) = p ^ K by
      rw [← pow_succ']
      congr 1
      omega]
    exact hlamK
  have hω : IsPrimitiveRoot (lam ^ p) (p ^ (a - 1)) :=
    hlam.pow (pow_pos H.hp.pos a)
      (show p ^ a = p * p ^ (a - 1) by
        rw [← pow_succ']
        congr 1
        omega)
  -- 切片在 (1, lam^p) 全消失
  have hassembly0 : ∑ r ∈ Finset.range p,
      SquareBatch57C.sliceFourier57 P 1 (lam ^ p) r * lam ^ r
      = 0 := by
    have h := SquareBatch57C.fourier_eq_sum_slice57 H.hp.pos P 1 lam
    simp only [one_pow, one_mul] at h
    rw [← h]
    exact h0
  have hslice0 : ∀ r < p,
      SquareBatch57C.sliceFourier57 P 1 (lam ^ p) r = 0 := by
    intro r hr
    have hlam' : IsPrimitiveRoot lam (p ^ ((a - 1) + 1)) := by
      rwa [show a - 1 + 1 = a by omega]
    exact SquareBatch59C.slice_eq_zero_of_assembly59 H.hp H.hn
      H.hn0 (show 1 ≤ a - 1 by omega) P (by simp) hlam'
      hassembly0 hr
  -- η 选择（插值）
  have hassembly : ∑ r ∈ Finset.range p,
      SquareBatch57C.sliceFourier57 P ξ (lam ^ p) r * lam ^ r
      ≠ 0 := by
    have h := SquareBatch57C.fourier_eq_sum_slice57 H.hp.pos P ξ lam
    rw [← h]
    exact hne
  obtain ⟨η, hηp, hηne⟩ := SquareBatch59C.exists_eta_ne_zero59
    H.hp (show 1 ≤ a - 1 by omega) hω hassembly
  refine ⟨η, hηp, ?_, ?_,
    fun q => (SquareBatch59C.carrier_tiles59 H η q).1⟩
  · have hD := SquareBatch59C.eval_D59 H η (ξ := (1 : ℂ))
      (ω := lam ^ p) hωK
    simp only [one_pow, one_mul] at hD
    rw [hD]
    apply Finset.sum_eq_zero
    intro r _
    rw [hslice0 r.val (ZMod.val_lt r), mul_zero]
  · have hD := SquareBatch59C.eval_D59 H η (ξ := ξ)
      (ω := lam ^ p) hωK
    rw [hD, sum_zmod_range60 (fun r =>
      (lam ^ p) ^ (η * r)
        * SquareBatch57C.sliceFourier57 P ξ (lam ^ p) r)]
    intro hzero
    apply hηne
    rw [← hzero]
    apply Finset.sum_congr rfl
    intro r _
    rw [← pow_mul]
    ring

/-- **纯横截因子经载体保留**：`P = κ_K(E)` 时
`Φ_{u^b}`（`u^b ∣ n`）整除运输载体
`κ_{K-1}^{-1}(D_η)` 的 mask ⟺ 整除 `E` 的 mask。 -/
theorem carrier_pure_transfer60 {p n K u b : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hu : u.Prime) (hb : 1 ≤ b) (hubn : u ^ b ∣ n)
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q)
    {E : Finset (ZMod (n * p ^ K))}
    (hP : P = E.image (kappa60 hp hn K).toEquiv.toEmbedding)
    (η : ℕ) :
    cyclotomic (u ^ b) ℤ ∣ ReverseT2.mask
        ((SquareBatch59C.D59 P η).image
          (kappa60 hp hn (K - 1)).symm.toAddEquiv.toEmbedding)
      ↔ cyclotomic (u ^ b) ℤ ∣ ReverseT2.mask E := by
  obtain ⟨ξ, hξ⟩ := ReverseV7.exists_primitiveRoot (u ^ b)
    (pow_pos hu.pos b)
  have hξn : ξ ^ n = 1 := by
    obtain ⟨k, rfl⟩ := hubn
    rw [pow_mul, hξ.pow_eq_one, one_pow]
  rw [ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (pow_pos hu.pos b) hξ,
    ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (pow_pos hu.pos b) hξ,
    eval_kappa_symm_image_fst60 hp hn _ hξn,
    carrier_eval_transverse60 H η hξn, hP]
  have h := eval_kappa_image60 hp hn E hξn (lam := (1 : ℂ))
    (by simp)
  simp only [one_pow, mul_one] at h
  rw [h]

/-! ## §5 真例（含 2）与验收清单 -/

/-- 真例 1：Lemma 4.1 在 `ZMod 6` 共同补集
`{0,1} ⊕ {0,2,4}` 上真调用（`p = 2`、`u = 3`），
`Φ_3 ∣ mask {0,2,4}`。 -/
theorem example60_lemma41 :
    cyclotomic 3 ℤ ∣ ReverseT2.mask
      ({0, 2, 4} : Finset (ZMod 6)) := by
  obtain ⟨ζ, hζ⟩ := ReverseV7.exists_primitiveRoot 3 (by norm_num)
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have hdvd : 3 ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp
      (by rw [h1]; simp)
    norm_num at hdvd
  have hgeom : 1 + ζ + ζ ^ 2 = 0 := by
    have h : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
      have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
      linear_combination h3
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (sub_eq_zero.mp h') hζ1
    · exact h'
  have htiles : ReverseV7.TilesPair
      ({0, 1} : Finset (ZMod 6)) ({0, 2, 4} : Finset (ZMod 6)) := by
    constructor
    · intro x y hxy
      have hinj : ∀ x y : ({0, 1} : Finset (ZMod 6))
            × ({0, 2, 4} : Finset (ZMod 6)),
          x.1.val + x.2.val = y.1.val + y.2.val → x = y := by
        decide
      exact hinj x y hxy
    · intro g
      have hsurj : ∀ g : ZMod 6,
          ∃ a ∈ ({0, 1} : Finset (ZMod 6)),
          ∃ b ∈ ({0, 2, 4} : Finset (ZMod 6)), a + b = g := by
        decide
      obtain ⟨a, ha, b, hb, hab⟩ := hsurj g
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hsumC : (∑ x ∈ ({0, 2, 4} : Finset (ZMod 6)), ζ ^ x.val)
      = 0 := by
    have h4 : ζ ^ 4 = ζ := by
      calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [hζ.pow_eq_one, one_mul]
    rw [Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show ζ ^ 0 + (ζ ^ 2 + ζ ^ 4) = 0
    rw [h4]
    linear_combination hgeom
  have h := lemma41_transfer60 (p := 2) (u := 3) (N := 6) (a := 1)
    (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num)
    (D := ({0, 1} : Finset (ZMod 6)))
    (C := fun _ => ({0, 2, 4} : Finset (ZMod 6)))
    (fun _ _ => htiles) hζ (t := fun _ => 0)
    (by simp [Finset.sum_range_succ, hsumC]) (j := 0) (by norm_num)
  simpa using h

/-- 真例 2：Prop 4.2(i) 在 `ZMod (3·2²)` 实际铺砌
`{0,…,5} ⊕ {0,6}` 上真调用：`Φ_2 ∣ A`、`Φ_3 ∣ A`
⇒ `Φ_3` 传递到两运输切片 `L_0, L_1`。 -/
theorem example60_prop42 :
    cyclotomic (3 ^ 1) ℤ ∣ ReverseT2.mask
        (sliceTransport60 (p := 2) (n := 3) (K := 2)
          (by decide) (by decide)
          ({0, 1, 2, 3, 4, 5} : Finset (ZMod (3 * 2 ^ 2))) 0)
    ∧ cyclotomic (3 ^ 1) ℤ ∣ ReverseT2.mask
        (sliceTransport60 (p := 2) (n := 3) (K := 2)
          (by decide) (by decide)
          ({0, 1, 2, 3, 4, 5} : Finset (ZMod (3 * 2 ^ 2))) 1) := by
  have htiles : ReverseV7.TilesPair
      ({0, 1, 2, 3, 4, 5} : Finset (ZMod (3 * 2 ^ 2)))
      ({0, 6} : Finset (ZMod (3 * 2 ^ 2))) := by
    constructor
    · intro x y hxy
      have hinj : ∀ x y : ({0, 1, 2, 3, 4, 5} :
            Finset (ZMod (3 * 2 ^ 2)))
            × ({0, 6} : Finset (ZMod (3 * 2 ^ 2))),
          x.1.val + x.2.val = y.1.val + y.2.val → x = y := by
        decide
      exact hinj x y hxy
    · intro g
      have hsurj : ∀ g : ZMod (3 * 2 ^ 2),
          ∃ a ∈ ({0, 1, 2, 3, 4, 5} : Finset (ZMod (3 * 2 ^ 2))),
          ∃ b ∈ ({0, 6} : Finset (ZMod (3 * 2 ^ 2))),
            a + b = g := by
        decide
      obtain ⟨a, ha, b, hb, hab⟩ := hsurj g
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hΦ2 : cyclotomic 2 ℤ ∣ ReverseT2.mask
      ({0, 1, 2, 3, 4, 5} : Finset (ZMod (3 * 2 ^ 2))) := by
    obtain ⟨ζ, hζ⟩ := ReverseV7.exists_primitiveRoot 2 (by norm_num)
    have hζeq : ζ = -1 := by
      have h2 : ζ ^ 2 = 1 := hζ.pow_eq_one
      have hζ1 : ζ ≠ 1 := by
        intro h1
        have hdvd : 2 ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp
          (by rw [h1]; simp)
        norm_num at hdvd
      have h : (ζ - 1) * (ζ + 1) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd (sub_eq_zero.mp h') hζ1
      · exact eq_neg_of_add_eq_zero_left h'
    apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (by norm_num) hζ).mpr
    rw [hζeq, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    show (-1 : ℂ) ^ 0 + ((-1) ^ 1 + ((-1) ^ 2
      + ((-1) ^ 3 + ((-1) ^ 4 + (-1) ^ 5)))) = 0
    norm_num
  have hΦ3 : cyclotomic (3 ^ 1) ℤ ∣ ReverseT2.mask
      ({0, 1, 2, 3, 4, 5} : Finset (ZMod (3 * 2 ^ 2))) := by
    obtain ⟨ζ, hζ⟩ := ReverseV7.exists_primitiveRoot (3 ^ 1)
      (by norm_num)
    have hζ1 : ζ ≠ 1 := by
      intro h1
      have hdvd : 3 ^ 1 ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp
        (by rw [h1]; simp)
      norm_num at hdvd
    have hgeom : 1 + ζ + ζ ^ 2 = 0 := by
      have h : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
        have h3 : ζ ^ 3 = 1 := by
          have := hζ.pow_eq_one
          norm_num at this ⊢
          exact this
        linear_combination h3
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd (sub_eq_zero.mp h') hζ1
      · exact h'
    apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (by norm_num) hζ).mpr
    rw [Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    show ζ ^ 0 + (ζ ^ 1 + (ζ ^ 2 + (ζ ^ 3 + (ζ ^ 4 + ζ ^ 5))))
      = 0
    have h3 : ζ ^ 3 = 1 := by
      have h := hζ.pow_eq_one
      norm_num at h ⊢
      exact h
    have h4 : ζ ^ 4 = ζ := by
      calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [h3, one_mul]
    have h5 : ζ ^ 5 = ζ ^ 2 := by
      calc ζ ^ 5 = ζ ^ 3 * ζ ^ 2 := by ring
        _ = ζ ^ 2 := by rw [h3, one_mul]
    rw [h3, h4, h5]
    linear_combination 2 * hgeom
  have h := (prop42_slice60 (p := 2) (n := 3) (K := 2)
    (by decide) (by decide) (by norm_num) htiles hΦ2).2.1
    3 1 (by decide) (by decide) (by norm_num) (by norm_num) hΦ3
  exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩

#check @cyclotomic_dvd_iff_eval60
#check @cyclotomic_prime_pow_eval_ne_zero60
#check @pow_card_dvd_card60
#check @level_dvd_or60
#check @allocation60
#check @lemma41_transfer60
#check @kappa60
#check @tilesPair_image60
#check @eval_kappa_image60
#check @eval_kappa_symm_image_fst60
#check @eval_kappa_symm_image_snd60
#check @sliceTransport60
#check @prop42_slice60
#check @g59_eq_zero60
#check @f59_eval60
#check @carrier_fourier60
#check @carrier_eval_transverse60
#check @prop43_carrier60
#check @carrier_pure_transfer60
#check @example60_lemma41
#check @example60_prop42
#print axioms allocation60
#print axioms lemma41_transfer60
#print axioms prop42_slice60
#print axioms carrier_fourier60
#print axioms prop43_carrier60
#print axioms carrier_pure_transfer60
#print axioms example60_lemma41
#print axioms example60_prop42

end PaqBRC.SquareBatch60C1
