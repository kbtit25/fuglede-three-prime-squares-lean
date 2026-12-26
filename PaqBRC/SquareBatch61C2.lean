module

public import PaqBRC.SquareBatch60C1
public import PaqBRC.SquareBatch60C2

@[expose] public section

/-!
# 三平方 batch61 项 61C2：Prop 5.1 分配/周期真实入口

派单 batch61 61C2（基线 batch60 `b9e3e17`），文献 Li
arXiv:2609.14026v2 §3–§5。结论先行：60C2 接收器的 `hAlloc`
形状**为假**，不是待证——`CarrierDescent60` 要求
`Q = κ(B)` 切片均布，即 `Φ_p ∣ mask B`，而 §5 分配
（Lemma 2.2）只保证 `Φ_p` 恰落一侧；当全部 `p ∈ S` 都有
`Φ_p ∣ mask A` 时原下降数据不存在，周期支也不成立
（反例 `N = 12, A = {0,…,5}, B = {0,6}, S = {2,3}`，
本文件真证 `hAlloc_counterexample61`）。Li §3/§4 的
真实入口是二分（`alloc_dichotomy61`，每 `p ∈ S` 恰一支，
由 60C1 `allocation60` 层 1 分配穷尽，不需要周期支）：

* `Φ_p ∣ mask B` ⇒ 原 `CarrierDescent60` 真构造
  （`P = κ(A), Q = κ(B)`，`hCarrier`/CRT 识别逐条真验，
  `carrierDescent60_of_phi_p61`）；
* `Φ_p ∣ mask A` ⇒ 交换载体 `CarrierHyp59 p n K (κ B) (κ A)`
  真构造（`swappedCarrier61`），下降集是 `A` 的低位切片
  `sliceC59 (κ A) j`、共同补集 `D59 (κ B) η`
  （`swapped_tiles61`），纯因子传递由 60C1 Prop 4.2
  真给出（`slice_pure61`，含层级界 `e q ≤ v_q(N)`
  的分配计数证明 `level_le_factorization61`）。

残余（精确登记）：接收器 `polyT2_of_tiling_step60` 须改
下降支以允许交换支，交换支混合提升
`∀ j < p, Φ_{d'} ∣ mask (slice_j) ⇒ Φ_{p·d'} ∣ mask A`
未证（组装提升，归 61C1/接收器修正）；原支 `Transfer60`
由 61C1 并行构造，本文件不依赖。修正前
`UpstreamSpec52 → SquareCyclicT2Spec52 → 反向 top`
仍条件，不标无条件。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch61C2

open Finset Polynomial

open PaqBRC.SquareBatch60C1 PaqBRC.SquareBatch60C2

/-! ## §1 通用载体构造：`Φ_p ∣ E` ⇒ `CarrierHyp59 (κ D) (κ E)` -/

/-- **§3 载体假设真实入口**：`D ⊕ E = ZMod (n·p^K)`、
`Φ_p ∣ mask E` ⇒ `CarrierHyp59 p n K (κ_K D) (κ_K E)`
（`Q = κ(E)` 切片均布由 56C 逐条验；60C1 Prop 4.2 内
的 `H` 构造的通用导出形，两支共用）。 -/
theorem carrierHyp59_kappa61 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hK : 1 ≤ K)
    {D E : Finset (ZMod (n * p ^ K))}
    (hDE : ReverseV7.TilesPair D E)
    (hΦ : cyclotomic p ℤ ∣ ReverseT2.mask E) :
    SquareBatch59C.CarrierHyp59 p n K
      (D.image (kappa60 hp hn K).toEquiv.toEmbedding)
      (E.image (kappa60 hp hn K).toEquiv.toEmbedding) := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  set Q : Finset (ZMod n × ZMod (p ^ K)) :=
    E.image (kappa60 hp hn K).toEquiv.toEmbedding with hQdef
  have hCcard : ∀ r < p,
      (SquareBatch59C.sliceC59 Q r).card
        = SquareBatch56C.sliceCard56 p E r := by
    intro r hr
    show (SquareBatch56C.digitSlice56 Q r).card = _
    rw [SquareBatch56C.card_digitSlice56 hp.two_le hK Q r hr]
    have hfilter : Q.filter (fun y => y.2.val % p = r)
        = (E.filter (fun x => x.val % p = r)).image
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
  exact ⟨hp, hn, hn0, hK,
    tilesPair_image60 (kappa60 hp hn K).toAddEquiv hDE,
    by
      intro q q' hq hq'
      rw [hCcard q hq, hCcard q' hq']
      exact SquareBatch56C.sliceCard_eq_of_cyclotomic_dvd56
        hp hΦ hq hq'⟩

/-- CRT 字面识别：`castSet hN A = crtSet60 _ (κ_K (castSet hN A))`。 -/
theorem cast_eq_crt_kappa61 {N n p K : ℕ} (hN : N = n * p ^ K)
    (hp : p.Prime) (hn : ¬ p ∣ n) (A : Finset (ZMod N)) :
    ∃ hcop : Nat.Coprime n (p ^ K),
      ReverseV7.castSet hN A
        = crtSet60 hcop
          ((ReverseV7.castSet hN A).image
            (kappa60 hp hn K).toEquiv.toEmbedding) := by
  classical
  refine ⟨(hp.coprime_iff_not_dvd.mpr hn).symm.pow_right K, ?_⟩
  rw [crtSet60, Finset.image_image]
  have hcomp : ⇑(ZMod.chineseRemainder
        ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right K)).symm
      ∘ ⇑(kappa60 hp hn K).toEquiv.toEmbedding = id := by
    funext x
    simp [kappa60]
  rw [hcomp, Finset.image_id]

/-! ## §2 两支真实构造与分配二分 -/

/-- **原支**：`Φ_p ∣ mask B` 时原 `CarrierDescent60`
真构造（`data.p = p`，`P = κ(A), Q = κ(B)`）。 -/
theorem carrierDescent60_of_phi_p61 {N : ℕ}
    {A B : Finset (ZMod N)} {S : Finset ℕ} {e : ℕ → ℕ}
    {p n K : ℕ} (hpS : p ∈ S) (hp : p.Prime) (hn : ¬ p ∣ n)
    (hK : 1 ≤ K) (hN : N = n * p ^ K)
    (hAB : ReverseV7.TilesPair A B)
    (hΦB : cyclotomic p ℤ ∣ ReverseT2.mask B) :
    ∃ data : CarrierDescent60 A B S e,
      data.p = p ∧ data.n = n ∧ data.K = K := by
  refine ⟨⟨p, n, K,
    (ReverseV7.castSet hN A).image
      (kappa60 hp hn K).toEquiv.toEmbedding,
    (ReverseV7.castSet hN B).image
      (kappa60 hp hn K).toEquiv.toEmbedding,
    hpS, hN,
    carrierHyp59_kappa61 hp hn hK
      (ReverseV7.tilesPair_castSet hN hAB)
      ((ReverseV7.cyclotomic_dvd_mask_castSet hN hp.pos B).mpr
        hΦB),
    cast_eq_crt_kappa61 hN hp hn A,
    cast_eq_crt_kappa61 hN hp hn B⟩, rfl, rfl, rfl⟩

/-- **交换支（Li §3/§4 真实形）**：`Φ_p ∣ mask A` 时
交换载体 `CarrierHyp59 p n K (κ B) (κ A)` 真构造，
`cast B = crt P`、`cast A = crt Q`。 -/
theorem swappedCarrier61 {N : ℕ}
    {A B : Finset (ZMod N)}
    {p n K : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (hK : 1 ≤ K) (hN : N = n * p ^ K)
    (hAB : ReverseV7.TilesPair A B)
    (hΦA : cyclotomic p ℤ ∣ ReverseT2.mask A) :
    ∃ P Q : Finset (ZMod n × ZMod (p ^ K)),
      SquareBatch59C.CarrierHyp59 p n K P Q
      ∧ (∃ hcop : Nat.Coprime n (p ^ K),
          ReverseV7.castSet hN B = crtSet60 hcop P)
      ∧ (∃ hcop : Nat.Coprime n (p ^ K),
          ReverseV7.castSet hN A = crtSet60 hcop Q) :=
  ⟨(ReverseV7.castSet hN B).image
      (kappa60 hp hn K).toEquiv.toEmbedding,
    (ReverseV7.castSet hN A).image
      (kappa60 hp hn K).toEquiv.toEmbedding,
    carrierHyp59_kappa61 hp hn hK
      (ReverseV7.tilesPair_castSet hN
        (ReverseV7.tilesPair_symm hAB))
      ((ReverseV7.cyclotomic_dvd_mask_castSet hN hp.pos A).mpr
        hΦA),
    cast_eq_crt_kappa61 hN hp hn B,
    cast_eq_crt_kappa61 hN hp hn A⟩

/-- 交换支下降铺砌：共同补集 `D59 P η` 与 `A` 切片
`sliceC59 Q j` 在乘积坐标及 CRT 字面循环群中铺砌
（59C `carrier_tiles59` 真消费）。 -/
theorem swapped_tiles61 {p n K : ℕ}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q)
    (η : ℕ) (j : ℕ) (hj : j < p) :
    ReverseV7.TilesPair (SquareBatch59C.D59 P η)
        (SquareBatch59C.sliceC59 Q j)
      ∧ ∃ hcop : Nat.Coprime n (p ^ (K - 1)),
          ReverseV7.TilesPair (crtSet60 hcop (SquareBatch59C.D59 P η))
            (crtSet60 hcop (SquareBatch59C.sliceC59 Q j)) := by
  have h1 := (SquareBatch59C.carrier_tiles59 H η (j : ZMod p)).1
  haveI : NeZero p := ⟨H.hp.ne_zero⟩
  rw [ZMod.val_natCast_of_lt hj] at h1
  exact ⟨h1, ⟨coprime_of_carrier60 H, tilesPair_crtSet60 _ h1⟩⟩

/-- `p`-free 分解：`p ∣ N, N ≠ 0` ⇒ `N = n·p^K`、
`¬ p ∣ n`、`1 ≤ K`。 -/
theorem exists_decomp61 {p N : ℕ} (hp : p.Prime) (hN0 : N ≠ 0)
    (hpN : p ∣ N) :
    ∃ n K : ℕ, N = n * p ^ K ∧ ¬ p ∣ n ∧ 1 ≤ K ∧ n ≠ 0 := by
  have aux : ∀ M : ℕ, M ≠ 0 →
      ∃ n K : ℕ, M = n * p ^ K ∧ ¬ p ∣ n := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro hM0
      by_cases hpM : p ∣ M
      · obtain ⟨M', rfl⟩ := hpM
        have hM'0 : M' ≠ 0 := by
          rintro rfl
          exact hM0 (mul_zero p)
        have hlt : M' < p * M' := by
          have h := (Nat.mul_lt_mul_right
            (Nat.pos_of_ne_zero hM'0)).mpr hp.one_lt
          simpa using h
        obtain ⟨n, K, hM', hn⟩ := ih M' hlt hM'0
        refine ⟨n, K + 1, ?_, hn⟩
        rw [hM', pow_succ]
        ring
      · exact ⟨M, 0, by simp, hpM⟩
  obtain ⟨n, K, hN, hn⟩ := aux N hN0
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hN
    exact hN0 hN
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [pow_zero, mul_one] at hN
      exact absurd (hN ▸ hpN) hn
    · exact hK
  exact ⟨n, K, hN, hn, hK, hn0⟩

/-- **Prop 5.1 分配二分真实入口**：每 `p ∈ S` 恰一支——
原 `CarrierDescent60`（`Φ_p ∣ B` 支）或交换载体
（`Φ_p ∣ A` 支）；周期支不需要。层 1 分配由 60C1
`allocation60` 真给出。 -/
theorem alloc_dichotomy61 {N : ℕ} (hN : 0 < N)
    {A B : Finset (ZMod N)} (hAB : ReverseV7.TilesPair A B)
    {S : Finset ℕ} {e : ℕ → ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A)
    {p : ℕ} (hpS : p ∈ S) :
    (∃ data : CarrierDescent60 A B S e, data.p = p)
    ∨ (∃ n K : ℕ, ∃ hN' : N = n * p ^ K, ¬ p ∣ n ∧ 1 ≤ K
        ∧ ∃ P Q : Finset (ZMod n × ZMod (p ^ K)),
          SquareBatch59C.CarrierHyp59 p n K P Q
          ∧ (∃ hcop : Nat.Coprime n (p ^ K),
              ReverseV7.castSet hN' B = crtSet60 hcop P)
          ∧ (∃ hcop : Nat.Coprime n (p ^ K),
              ReverseV7.castSet hN' A = crtSet60 hcop Q)) := by
  have hp : p.Prime := hprime p hpS
  have hpN : p ∣ N :=
    prime_dvd_N_of_pure60 hp (hepos p hpS) hAB (hpure p hpS)
  have hfact : 1 ≤ N.factorization p := by
    have h := (hp.pow_dvd_iff_le_factorization hN.ne').mp
      (show p ^ 1 ∣ N by rwa [pow_one])
    exact h
  have hiff : cyclotomic p ℤ ∣ ReverseT2.mask A
      ↔ ¬ cyclotomic p ℤ ∣ ReverseT2.mask B := by
    have h := (allocation60 hp hN.ne' hAB).1 1 le_rfl hfact
    rwa [pow_one] at h
  obtain ⟨n, K, hN', hn, hK, -⟩ := exists_decomp61 hp hN.ne' hpN
  by_cases hΦA : cyclotomic p ℤ ∣ ReverseT2.mask A
  · exact Or.inr ⟨n, K, hN', hn, hK,
      swappedCarrier61 hp hn hK hN' hAB hΦA⟩
  · have hΦB : cyclotomic p ℤ ∣ ReverseT2.mask B := by
      by_contra hcon
      exact hΦA (hiff.mpr hcon)
    obtain ⟨data, hdata, -, -⟩ :=
      carrierDescent60_of_phi_p61 hpS hp hn hK hN' hAB hΦB
    exact Or.inl ⟨data, hdata⟩

/-! ## §3 层级界与交换支切片纯传递 -/

/-- **层级界（分配计数）**：铺砌 + `Φ_{q^b} ∣ mask A`、
`b ≥ 1` ⇒ `b ≤ v_q(N)`。机制：层集计数
`|levelSet| = v_q(|A|)`，若 `b` 在层集外则多一层
乘积整除给出 `q^{v_q(|A|)+1} ∣ |A|`，矛盾。 -/
theorem level_le_factorization61 {q N b : ℕ} (hq : q.Prime)
    (hN0 : N ≠ 0) {A B : Finset (ZMod N)}
    (hAB : ReverseV7.TilesPair A B) (hb : 1 ≤ b)
    (hΦ : cyclotomic (q ^ b) ℤ ∣ ReverseT2.mask A) :
    b ≤ N.factorization q := by
  classical
  haveI : NeZero N := ⟨hN0⟩
  by_contra hcon
  push Not at hcon
  have hA0 : A.card ≠ 0 := by
    have hcard : A.card * B.card = N := by
      have h := SquareBatch52C.card_mul_card_of_tilesPair52 hAB
      rwa [ZMod.card] at h
    rintro h
    rw [h, zero_mul] at hcard
    exact hN0 hcard.symm
  have hbnot : b ∉ levelSet60 q N A := by
    intro hmem
    exact absurd (mem_levelSet60.mp hmem).2.1 (not_le.mpr hcon)
  have hcard : (insert b (levelSet60 q N A)).card
      = A.card.factorization q + 1 := by
    rw [Finset.card_insert_of_notMem hbnot,
      (allocation60 hq hN0 hAB).2.1]
  have hdvd : q ^ (A.card.factorization q + 1) ∣ A.card := by
    rw [← hcard]
    apply pow_card_dvd_card60 hq
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hb
      · exact (mem_levelSet60.mp hv).1
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hΦ
      · exact (mem_levelSet60.mp hv).2.2
  have hle := (hq.pow_dvd_iff_le_factorization hA0).mp hdvd
  omega

/-- `v_p(n·p^K) = K`（`¬ p ∣ n`、`n ≠ 0`）。 -/
theorem factorization_mul_pow61 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) :
    (n * p ^ K).factorization p = K := by
  rw [Nat.factorization_mul hn0 (pow_ne_zero K hp.ne_zero)]
  simp [Nat.factorization_pow, hp.factorization,
    Nat.factorization_eq_zero_of_not_dvd hn]

/-- **交换支切片纯传递**（60C1 Prop 4.2 真消费）：
`Φ_p ∣ A` 支每切片 `L_j` 保留横截纯因子
（`q ≠ p` 层级不变，用层级界得 `q^{e q} ∣ n`）
与 `p` 层级降一（`e p ≤ K` 由层级界 + `v_p` 计算）。 -/
theorem slice_pure61 {N n p K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hK : 1 ≤ K) (hN : N = n * p ^ K)
    {A B : Finset (ZMod N)} (hAB : ReverseV7.TilesPair A B)
    (hΦA : cyclotomic p ℤ ∣ ReverseT2.mask A)
    {S : Finset ℕ} {e : ℕ → ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A)
    (hpS : p ∈ S) :
    ∀ j < p,
      (∀ q ∈ S, q ≠ p →
        cyclotomic (q ^ e q) ℤ
          ∣ ReverseT2.mask
            (sliceTransport60 hp hn (ReverseV7.castSet hN A) j))
      ∧ (2 ≤ e p →
        cyclotomic (p ^ (e p - 1)) ℤ
          ∣ ReverseT2.mask
            (sliceTransport60 hp hn (ReverseV7.castSet hN A) j)) := by
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact Nat.mul_ne_zero (by
      rintro rfl
      exact hn (dvd_zero p)) (pow_ne_zero K hp.ne_zero)
  have hprop := prop42_slice60 hp hn hK
    (ReverseV7.tilesPair_castSet hN hAB)
    ((ReverseV7.cyclotomic_dvd_mask_castSet hN hp.pos A).mpr hΦA)
  intro j hj
  constructor
  · intro q hqS hqp
    have hq : q.Prime := hprime q hqS
    have hle : e q ≤ N.factorization q :=
      level_le_factorization61 hq hN0 hAB (hepos q hqS)
        (hpure q hqS)
    have hqdvdN : q ^ e q ∣ N :=
      (hq.pow_dvd_iff_le_factorization hN0).mpr hle
    have hqdvd : q ^ e q ∣ n := by
      have hcop : Nat.Coprime (q ^ e q) (p ^ K) :=
        ((Nat.coprime_primes hq hp).mpr hqp).pow _ _
      apply hcop.dvd_of_dvd_mul_right
      rwa [← hN]
    exact hprop.2.1 q (e q) hq hqp (hepos q hqS) hqdvd
      ((ReverseV7.cyclotomic_dvd_mask_castSet hN
        (pow_pos hq.pos _) A).mpr (hpure q hqS)) j hj
  · intro hep2
    have hle : e p ≤ N.factorization p :=
      level_le_factorization61 hp hN0 hAB (hepos p hpS)
        (hpure p hpS)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero p)
    have hfact : N.factorization p = K := by
      rw [hN]
      exact factorization_mul_pow61 hp hn hn0
    exact hprop.2.2.1 (e p) hep2 (hfact ▸ hle)
      ((ReverseV7.cyclotomic_dvd_mask_castSet hN
        (pow_pos hp.pos _) A).mpr (hpure p hpS)) j hj

/-! ## §4 反例：原 `hAlloc` 形状为假 -/

/-- 反例铺砌 `{0,…,5} ⊕ {0,6} = ZMod 12`。 -/
theorem example61_tiles :
    ReverseV7.TilesPair ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
      ({0, 6} : Finset (ZMod 12)) := by
  constructor
  · intro x y hxy
    have hinj : ∀ x y : ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
          × ({0, 6} : Finset (ZMod 12)),
        x.1.val + x.2.val = y.1.val + y.2.val → x = y := by
      decide
    exact hinj x y hxy
  · intro g
    have hsurj : ∀ g : ZMod 12,
        ∃ a ∈ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)),
        ∃ b ∈ ({0, 6} : Finset (ZMod 12)), a + b = g := by
      decide
    obtain ⟨a, ha, b, hb, hab⟩ := hsurj g
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩

theorem example61_mask :
    ReverseT2.mask ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
      = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 := by
  rw [ReverseT2.mask, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [show ((0 : ZMod 12)).val = 0 from by decide,
    show ((1 : ZMod 12)).val = 1 from by decide,
    show ((2 : ZMod 12)).val = 2 from by decide,
    show ((3 : ZMod 12)).val = 3 from by decide,
    show ((4 : ZMod 12)).val = 4 from by decide,
    show ((5 : ZMod 12)).val = 5 from by decide]
  ring

/-- 反例纯因子：`Φ_2 ∣ A` 且 `Φ_3 ∣ A`（`S = {2,3}`、
`e = 1`），故两素数都在交换支。 -/
theorem example61_pure :
    cyclotomic (2 ^ 1) ℤ
        ∣ ReverseT2.mask ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
      ∧ cyclotomic (3 ^ 1) ℤ
        ∣ ReverseT2.mask ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) := by
  constructor
  · refine ⟨1 + X ^ 2 + X ^ 4, ?_⟩
    rw [example61_mask, pow_one,
      Polynomial.cyclotomic_prime ℤ 2]
    simp [Finset.sum_range_succ]
    ring
  · refine ⟨1 + X ^ 3, ?_⟩
    rw [example61_mask, pow_one,
      Polynomial.cyclotomic_prime ℤ 3]
    simp [Finset.sum_range_succ]
    ring

/-- 反例无原下降数据：任一 `CarrierDescent60` 的
`Q = κ(B)` 切片 `0` 基数 `2`、切片 `1` 基数 `0`
（`B = {0,6}` 元代表元被 `p ∈ {2,3}` 整除），
与 `hCarrier.hCeq` 矛盾。 -/
theorem example61_no_descent :
    ¬ ∃ data : CarrierDescent60
        ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
        ({0, 6} : Finset (ZMod 12)) {2, 3} (fun _ => 1), True := by
  rintro ⟨data, -⟩
  have hp : data.p = 2 ∨ data.p = 3 := by
    have h := data.hpS
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  have hpprime : data.p.Prime := data.hCarrier.hp
  have hp2 : 2 ≤ data.p := hpprime.two_le
  obtain ⟨hcop, hB⟩ := data.hB
  haveI : NeZero data.n := ⟨data.hCarrier.hn0⟩
  haveI : NeZero (data.p ^ data.K) :=
    ⟨pow_ne_zero _ hpprime.ne_zero⟩
  -- Q 的每元第二坐标低位为 0
  have hlow : ∀ y ∈ data.Q, y.2.val % data.p = 0 := by
    intro y hy
    have hx : (ZMod.chineseRemainder hcop).symm y
        ∈ ReverseV7.castSet data.hN
          ({0, 6} : Finset (ZMod 12)) := by
      rw [hB, crtSet60]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx
    have hbval : b.val = 0 ∨ b.val = 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
    have hxval : ((ZMod.chineseRemainder hcop).symm y).val
        = b.val := by
      rw [← hbx, ZMod.ringEquivCongr_val]
    have hmod := val_modEq_snd60 hcop
      ((ZMod.chineseRemainder hcop).symm y)
    rw [RingEquiv.apply_symm_apply] at hmod
    rw [hxval] at hmod
    have hpdvd : data.p ∣ y.2.val := by
      have h1 : data.p ∣ data.p ^ data.K :=
        dvd_pow_self data.p (show data.K ≠ 0 by
          have := data.hCarrier.hK; omega)
      have h2 : data.p ∣ b.val := by
        rcases hbval with h | h <;> rw [h]
        · exact dvd_zero _
        · rcases hp with h | h <;> rw [h] <;> decide
      have h3 : y.2.val ≡ b.val [MOD data.p] :=
        Nat.ModEq.of_dvd h1 hmod.symm
      exact Nat.modEq_zero_iff_dvd.mp
        (h3.trans (Nat.modEq_zero_iff_dvd.mpr h2))
    exact Nat.dvd_iff_mod_eq_zero.mp hpdvd
  -- 切片基数：0 片 = |Q| = 2，1 片 = 0，与 hCeq 矛盾
  have hQcard : data.Q.card = 2 := by
    have h1 : (crtSet60 hcop data.Q).card = data.Q.card :=
      card_crtSet60 hcop data.Q
    rw [← hB, ReverseV7.card_castSet] at h1
    rw [← h1]
    decide
  have hslice0 : (SquareBatch59C.sliceC59 data.Q 0).card = 2 := by
    show (SquareBatch56C.digitSlice56 data.Q 0).card = 2
    rw [SquareBatch56C.card_digitSlice56 hp2 data.hCarrier.hK
      data.Q 0 (by omega)]
    have hfilter : data.Q.filter (fun y => y.2.val % data.p = 0)
        = data.Q :=
      Finset.filter_true_of_mem (fun y hy => hlow y hy)
    rw [hfilter, hQcard]
  have hslice1 : (SquareBatch59C.sliceC59 data.Q 1).card = 0 := by
    show (SquareBatch56C.digitSlice56 data.Q 1).card = 0
    rw [SquareBatch56C.card_digitSlice56 hp2 data.hCarrier.hK
      data.Q 1 (by omega)]
    have hfilter : data.Q.filter (fun y => y.2.val % data.p = 1)
        = ∅ := by
      apply Finset.filter_false_of_mem
      intro y hy h1
      rw [hlow y hy] at h1
      exact one_ne_zero h1.symm
    rw [hfilter, Finset.card_empty]
  have hCeq := data.hCarrier.hCeq 0 1 (by omega) (by omega)
  rw [hslice0, hslice1] at hCeq
  exact two_ne_zero hCeq

/-- 反例无周期支：`A = {0,…,5}` 平移不变仅 `t = 0, 6`，
均被 `∏_{S} = 6` 整除。 -/
theorem example61_no_periodic :
    ¬ ∃ t : ZMod 12,
      (∏ q ∈ ({2, 3} : Finset ℕ), q ^ (fun _ => 1) q) ∣ 12
      ∧ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)).image (· + t)
        = ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
      ∧ ¬ (∏ q ∈ ({2, 3} : Finset ℕ), q ^ (fun _ => 1) q)
        ∣ t.val := by
  rintro ⟨t, -, hper, ht⟩
  apply ht
  have hprod : (∏ q ∈ ({2, 3} : Finset ℕ), q ^ (fun _ => 1) q)
      = 6 := by decide
  rw [hprod]
  have hcheck : ∀ t : ZMod 12,
      ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)).image (· + t)
        = ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
      → 6 ∣ t.val := by decide
  exact hcheck t hper

/-- **最小卡点**：60C2 `hAlloc` 的确切形状在反例上为假
（铺砌、`|S| = 2`、纯因子全满足，而下降支与周期支
均不存在），故接收器必须改下降支形状，`hAlloc`
不能靠补证得到。 -/
theorem hAlloc_counterexample61 :
    ¬ ((∃ data : CarrierDescent60
          ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
          ({0, 6} : Finset (ZMod 12)) {2, 3} (fun _ => 1), True)
        ∨ (∃ t : ZMod 12,
          (∏ q ∈ ({2, 3} : Finset ℕ), q ^ (fun _ => 1) q) ∣ 12
          ∧ ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)).image (· + t)
            = ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
          ∧ ¬ (∏ q ∈ ({2, 3} : Finset ℕ), q ^ (fun _ => 1) q)
            ∣ t.val)) := by
  rintro (h | h)
  · exact example61_no_descent h
  · exact example61_no_periodic h

/-- 真例回归（含 2）：反例上分配二分真调用，
`p = 2` 必落交换支（原支由反例排除），交换载体
真实存在。 -/
theorem example61_swapped :
    ∃ n K : ℕ, ∃ hN' : 12 = n * 2 ^ K, ¬ 2 ∣ n ∧ 1 ≤ K
      ∧ ∃ P Q : Finset (ZMod n × ZMod (2 ^ K)),
        SquareBatch59C.CarrierHyp59 2 n K P Q
        ∧ (∃ hcop : Nat.Coprime n (2 ^ K),
            ReverseV7.castSet hN' ({0, 6} : Finset (ZMod 12))
              = crtSet60 hcop P)
        ∧ (∃ hcop : Nat.Coprime n (2 ^ K),
            ReverseV7.castSet hN'
              ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12))
              = crtSet60 hcop Q) := by
  have h := alloc_dichotomy61 (N := 12) (by norm_num)
    example61_tiles
    (S := {2, 3}) (e := fun _ => 1)
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> decide)
    (by intro q _; norm_num)
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact example61_pure.1
      · exact example61_pure.2)
    (p := 2) (by simp)
  rcases h with ⟨data, -⟩ | hswapped
  · exact absurd ⟨data, trivial⟩ example61_no_descent
  · exact hswapped

#check @carrierHyp59_kappa61
#check @cast_eq_crt_kappa61
#check @carrierDescent60_of_phi_p61
#check @swappedCarrier61
#check @swapped_tiles61
#check @exists_decomp61
#check @alloc_dichotomy61
#check @level_le_factorization61
#check @factorization_mul_pow61
#check @slice_pure61
#check @example61_tiles
#check @example61_pure
#check @example61_no_descent
#check @example61_no_periodic
#check @hAlloc_counterexample61
#check @example61_swapped
#print axioms carrierHyp59_kappa61
#print axioms cast_eq_crt_kappa61
#print axioms carrierDescent60_of_phi_p61
#print axioms swappedCarrier61
#print axioms swapped_tiles61
#print axioms exists_decomp61
#print axioms alloc_dichotomy61
#print axioms level_le_factorization61
#print axioms factorization_mul_pow61
#print axioms slice_pure61
#print axioms example61_tiles
#print axioms example61_pure
#print axioms example61_no_descent
#print axioms example61_no_periodic
#print axioms hAlloc_counterexample61
#print axioms example61_swapped

end PaqBRC.SquareBatch61C2
