module

public import PaqBRC.SquareBatch61C1
public import PaqBRC.SquareBatch61C2

@[expose] public section

/-!
# 三平方 batch62 项 62C2：C2 纸面修正 + 反向集成

派单 batch62（基线 batch61 `31288aa`）C1/C2 节 C2 部分，
文献 Li arXiv:2609.14026v2 §3–§5（credit Li）。
GPT 授权修正：以 61C2 `alloc_dichotomy61`（每 `p ∈ S`
恰一支）替换为假的 60C2 `hAlloc`（反例
`N=12, A=[0..5], B={0,6}`，61C2 已真证），普通支消费
61C1 restricted 接口（`mixed_lift61` 带
`d' ∣ n·p^{K-1}`、`p ∣ d'`，`two_le_ep61` 排除
`e p = 1`），交换支（`Φ_p ∣ mask A`）补 GPT 给出的
swapped mixed transport（含 `α = 0`，无 `p ∣ d'` 要求），
强归纳得无条件 `TilingT2_60`，再接
`UpstreamSpec52 → SquareCyclicT2Spec52 →` 实际平方反向。
不依赖并行 62C1 的新 `Transfer62` 接口（61C1 已集成
接口足够）；旧 `Transfer60`/`hAlloc` 形状不改、不引用
为已证。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch62C2

open Finset Polynomial

open PaqBRC.SquareBatch60C1 PaqBRC.SquareBatch60C2
  PaqBRC.SquareBatch61C1 PaqBRC.SquareBatch61C2

/-! ## §1 辅助：不同素数幂乘积整除 -/

/-- 不同素数的幂各整除 `m` ⇒ 其乘积整除 `m`
（两两互素归纳）。 -/
theorem prod_prime_pow_dvd62 {S : Finset ℕ} {e : ℕ → ℕ}
    {m : ℕ} (hprime : ∀ q ∈ S, q.Prime)
    (hdvd : ∀ q ∈ S, q ^ e q ∣ m) :
    (∏ q ∈ S, q ^ e q) ∣ m := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime :=
      hprime a (Finset.mem_insert_self a S)
    have hcop : Nat.Coprime (a ^ e a) (∏ q ∈ S, q ^ e q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hq_prime : q.Prime :=
        hprime q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      have hcop1 : Nat.Coprime a q :=
        (Nat.coprime_primes ha_prime hq_prime).mpr hne
      exact hcop1.pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a S))
      (ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-! ## §2 交换支 mixed transport（GPT 纸面证明，含 α=0） -/

/-- **Swapped mixed lift**：`N = n·p^K`、`p ∤ n`、`K ≥ 1`、
`d' ∣ n·p^{K-1}`（**不**要求 `p ∣ d'`，覆盖 `α = 0`），
每低位切片 `L_j = sliceTransport60 (cast A) j`（`j < p`）
满足 `Φ_{d'} ∣ mask L_j` ⇒ `Φ_{p·d'} ∣ mask A`。

机制（GPT 补的纸面证明）：写 `d' = d₀·p^α`、`d₀ ∣ n`、
`0 ≤ α ≤ K-1`；取 `ξ` 本原 `d₀` 次、`λ` 本原
`p^{α+1}` 次。`ξ·λ^p` 本原 `d'` 次（`α=0` 时
`λ^p = 1` 亦然），切片 mask 在该处求值消失，经
`eval_kappa_symm_image61` 的精确 CRT 求值恒等式
（不用 `θ^p`，其横截分量被扭）得每片
`Q_j(ξ, λ^p) = 0`；父求值
`Q(ξ, λ) = ∑_j λ^j Q_j(ξ, λ^p) = 0`，
`ξ·λ` 本原 `p·d'` 次，故 `Φ_{p·d'} ∣ mask A`。 -/
theorem swapped_mixed_lift62 {N n p K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hK : 1 ≤ K) (hN : N = n * p ^ K)
    {A : Finset (ZMod N)} {d' : ℕ}
    (hdvd : d' ∣ n * p ^ (K - 1))
    (hslice : ∀ j < p, cyclotomic d' ℤ
      ∣ ReverseT2.mask
        (sliceTransport60 hp hn (ReverseV7.castSet hN A) j)) :
    cyclotomic (p * d') ℤ ∣ ReverseT2.mask A := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ (K - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd'pos : 0 < d' :=
    Nat.pos_of_dvd_of_pos hdvd
      (Nat.mul_pos (Nat.pos_of_ne_zero hn0)
        (pow_pos hp.pos _))
  set α := d'.factorization p with hαdef
  set d0 := d' / p ^ α with hd0def
  have hd'decomp : d' = p ^ α * d0 := by
    rw [hd0def, Nat.mul_div_cancel' (Nat.ordProj_dvd d' p)]
  have hd0pos : 0 < d0 := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [hd'decomp, h0, mul_zero] at hd'pos
    exact lt_irrefl 0 hd'pos
  have hpnd0 : ¬ p ∣ d0 := by
    intro hdvd0
    obtain ⟨k, hk⟩ := hdvd0
    have hpow : p ^ (α + 1) ∣ d' := by
      refine ⟨k, ?_⟩
      rw [hd'decomp, hk, pow_succ]
      ring
    have hle := (hp.pow_dvd_iff_le_factorization
      hd'pos.ne').mp hpow
    omega
  have hcop_d0_pow : ∀ j : ℕ, Nat.Coprime d0 (p ^ j) := by
    intro j
    have h := ((hp.coprime_iff_not_dvd.mpr hpnd0).pow j 1)
    rw [pow_one] at h
    exact h.symm
  have hd0n : d0 ∣ n := by
    apply (hcop_d0_pow (K - 1)).dvd_of_dvd_mul_right
    exact dvd_trans ⟨p ^ α, by rw [hd'decomp]; ring⟩ hdvd
  have hαK : α ≤ K - 1 := by
    have hcop : Nat.Coprime (p ^ α) n := by
      have h := ((hp.coprime_iff_not_dvd.mpr hn).pow α 1)
      rw [pow_one] at h
      exact h
    have hdvd1 : p ^ α ∣ n * p ^ (K - 1) :=
      dvd_trans (Nat.ordProj_dvd d' p) hdvd
    have hdvd2 : p ^ α ∣ p ^ (K - 1) :=
      hcop.dvd_of_dvd_mul_left hdvd1
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd2
  -- 根的选择：ξ 本原 d0 次，λ 本原 p^{α+1} 次（α=0 亦可）
  obtain ⟨ξ, hξ⟩ := ReverseV7.exists_primitiveRoot d0 hd0pos
  obtain ⟨lam, hlam⟩ := ReverseV7.exists_primitiveRoot
    (p ^ (α + 1)) (pow_pos hp.pos _)
  have hξn : ξ ^ n = 1 := by
    obtain ⟨k, hk⟩ := hd0n
    rw [hk, pow_mul, hξ.pow_eq_one, one_pow]
  have hlamK : lam ^ (p ^ K) = 1 := by
    obtain ⟨k, hk⟩ : p ^ (α + 1) ∣ p ^ K :=
      pow_dvd_pow p (by omega)
    rw [hk, pow_mul, hlam.pow_eq_one, one_pow]
  have hω : IsPrimitiveRoot (lam ^ p) (p ^ α) :=
    hlam.pow (pow_pos hp.pos _) (pow_succ' p α)
  have hωK1 : (lam ^ p) ^ (p ^ (K - 1)) = 1 := by
    obtain ⟨k, hk⟩ : p ^ α ∣ p ^ (K - 1) :=
      pow_dvd_pow p hαK
    rw [hk, pow_mul, hω.pow_eq_one, one_pow]
  -- 每片 Q_j(ξ, λ^p) = 0（精确 CRT 求值恒等式）
  set Q : Finset (ZMod n × ZMod (p ^ K)) :=
    (ReverseV7.castSet hN A).image
      (kappa60 hp hn K).toEquiv.toEmbedding with hQdef
  have hζ : IsPrimitiveRoot (ξ * lam ^ p) d' := by
    have h := isPrimitiveRoot_mul_coprime61 hξ hω
      (hcop_d0_pow α)
    rwa [show d0 * p ^ α = d' by rw [hd'decomp]; ring] at h
  have hslice0 : ∀ j < p,
      SquareBatch57C.sliceFourier57 Q ξ (lam ^ p) j = 0 := by
    intro j hj
    have heval : ∑ z ∈ sliceTransport60 hp hn
          (ReverseV7.castSet hN A) j, (ξ * lam ^ p) ^ z.val
        = 0 :=
      (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
        hd'pos hζ).mp (hslice j hj)
    rw [sliceTransport60,
      eval_kappa_symm_image61 hp hn
        (SquareBatch59C.sliceC59 Q j) hξn hωK1,
      sum_sliceC_pow60 hp.two_le hK Q j ξ (lam ^ p)] at heval
    exact heval
  -- 父求值 Q(ξ, λ) = ∑_j λ^j Q_j(ξ, λ^p) = 0
  have hθ : IsPrimitiveRoot (ξ * lam) (p * d') := by
    have h := isPrimitiveRoot_mul_coprime61 hξ hlam
      (hcop_d0_pow (α + 1))
    rwa [show d0 * p ^ (α + 1) = p * d' by
      rw [hd'decomp, pow_succ']; ring] at h
  apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
    (Nat.mul_pos hp.pos hd'pos) hθ).mpr
  have hcast : ∑ x ∈ ReverseV7.castSet hN A,
        (ξ * lam) ^ x.val
      = ∑ x ∈ A, (ξ * lam) ^ x.val :=
    ReverseV7.maskEval_castSet hN A (ξ * lam)
  rw [← hcast, ← eval_kappa_image60 hp hn
      (ReverseV7.castSet hN A) hξn hlamK,
    SquareBatch57C.fourier_eq_sum_slice57 hp.pos Q ξ lam]
  apply Finset.sum_eq_zero
  intro r hr
  rw [hslice0 r (Finset.mem_range.mp hr), zero_mul]

/-! ## §3 交换载体 ⇒ `Φ_p ∣ mask A` -/

/-- 交换载体数据（`CarrierHyp59 p n K P Q` +
`cast A = crt Q`）给出 `Φ_p ∣ mask A`：`Q` 切片均布
⇒ `Q` 在本原 `p` 次根处第二坐标求值消失（61C1
`two_le_ep61` 内同机制的通用导出形）。 -/
theorem phi_p_dvd_of_swapped62 {N n p K : ℕ}
    {A : Finset (ZMod N)}
    {P Q : Finset (ZMod n × ZMod (p ^ K))}
    (H : SquareBatch59C.CarrierHyp59 p n K P Q)
    (hN : N = n * p ^ K)
    (hA : ∃ hcop : Nat.Coprime n (p ^ K),
      ReverseV7.castSet hN A = crtSet60 hcop Q) :
    cyclotomic p ℤ ∣ ReverseT2.mask A := by
  classical
  have hp := H.hp
  haveI : NeZero n := ⟨H.hn0⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨lam, hlam⟩ := ReverseV7.exists_primitiveRoot p hp.pos
  have hlamK : lam ^ (p ^ K) = 1 := by
    obtain ⟨k, hk⟩ : p ^ 1 ∣ p ^ K := pow_dvd_pow p H.hK
    rw [pow_one] at hk
    rw [hk, pow_mul, hlam.pow_eq_one, one_pow]
  have hQeval : ∑ y ∈ Q, lam ^ y.2.val = 0 := by
    have hfourier := SquareBatch57C.fourier_eq_sum_slice57 hp.pos
      Q 1 lam
    simp only [one_pow, one_mul, hlam.pow_eq_one] at hfourier
    rw [hfourier]
    have hcard_slice : ∀ r < p,
        SquareBatch57C.sliceFourier57 Q 1 1 r
          = ((SquareBatch59C.sliceC59 Q 0).card : ℂ) := by
      intro r hr
      have h1 : SquareBatch57C.sliceFourier57 Q 1 1 r
          = ((Q.filter (fun x => x.2.val % p = r)).card : ℂ) := by
        rw [SquareBatch57C.sliceFourier57]
        simp
      rw [h1, ← SquareBatch56C.card_digitSlice56 hp.two_le H.hK
        Q r hr]
      exact_mod_cast H.hCeq r 0 hr hp.pos
    rw [Finset.sum_congr rfl (g := fun r =>
        ((SquareBatch59C.sliceC59 Q 0).card : ℂ) * lam ^ r)
      (fun r hr => by
        rw [hcard_slice r (Finset.mem_range.mp hr)]),
      ← Finset.mul_sum, hlam.geom_sum_eq_zero hp.one_lt,
      mul_zero]
  have hΦcast : cyclotomic p ℤ
      ∣ ReverseT2.mask (ReverseV7.castSet hN A) := by
    apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      hp.pos hlam).mpr
    obtain ⟨hcop, hAeq⟩ := hA
    rw [hAeq]
    show ∑ z ∈ Q.image
        (kappa60 hp H.hn K).symm.toAddEquiv.toEmbedding,
      lam ^ z.val = 0
    have heval := eval_kappa_symm_image61 hp H.hn Q
      (ξ := (1 : ℂ)) (ω := lam) (by simp) hlamK
    simp only [one_mul, one_pow] at heval
    rw [heval]
    exact hQeval
  exact (ReverseV7.cyclotomic_dvd_mask_castSet hN hp.pos A).mp
    hΦcast

/-! ## §4 归纳簿记：`e' = update e p (e p - 1)` 的乘积界 -/

/-- 小群阶严格下降：`n·p^{K-1} < n·p^K`（`n > 0`、
`p ≥ 2`、`K ≥ 1`）。 -/
theorem small_lt62 {n p K : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hK : 1 ≤ K) : n * p ^ (K - 1) < n * p ^ K := by
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  apply (Nat.mul_lt_mul_left hn).mpr
  calc p ^ (K - 1) < p ^ (K - 1) * p := by
        have hpos : 0 < p ^ (K - 1) := pow_pos hp.pos _
        have h := (Nat.mul_lt_mul_left hpos).mpr hp.one_lt
        simpa using h
    _ = p ^ K := by
        rw [← pow_succ]
        congr 1
        omega

/-- `e p ≥ 2` 时更新层级乘积 `d' = ∏ q^{e' q}`
（`e' p = e p - 1`）满足：`d' ∣ n·p^{K-1}`（横截幂
各整除 `n`、`e p ≤ K`）、`p ∣ d'`、
`p·d' = ∏ q^{e q}`。普通支与交换支共用。 -/
theorem prod_update62 {S : Finset ℕ} {e : ℕ → ℕ}
    {p n K : ℕ} (hp : p.Prime) (hpS : p ∈ S)
    (hprime : ∀ q ∈ S, q.Prime)
    (hbounds_ne : ∀ q ∈ S, q ≠ p → q ^ e q ∣ n)
    (hepK : e p ≤ K) (hep2 : 2 ≤ e p) :
    (∏ q ∈ S, q ^ Function.update e p (e p - 1) q)
        ∣ n * p ^ (K - 1)
      ∧ p ∣ ∏ q ∈ S, q ^ Function.update e p (e p - 1) q
      ∧ p * (∏ q ∈ S, q ^ Function.update e p (e p - 1) q)
        = ∏ q ∈ S, q ^ e q := by
  set e' : ℕ → ℕ := Function.update e p (e p - 1) with he'
  have herase : (∏ q ∈ S.erase p, q ^ e' q)
      = ∏ q ∈ S.erase p, q ^ e q := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [he', Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  have hdecomp : (∏ q ∈ S, q ^ e' q)
      = p ^ (e p - 1) * ∏ q ∈ S.erase p, q ^ e q := by
    rw [← Finset.mul_prod_erase S (fun q => q ^ e' q) hpS,
      herase]
    congr 1
    rw [he', Function.update_self]
  have hprod_erase_dvd : (∏ q ∈ S.erase p, q ^ e q) ∣ n :=
    prod_prime_pow_dvd62
      (fun q hq => hprime q (Finset.mem_of_mem_erase hq))
      (fun q hq => hbounds_ne q (Finset.mem_of_mem_erase hq)
        (Finset.ne_of_mem_erase hq))
  have hcop : Nat.Coprime (p ^ (e p - 1))
      (∏ q ∈ S.erase p, q ^ e q) := by
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    have hq_prime : q.Prime :=
      hprime q (Finset.mem_of_mem_erase hq)
    have hne : p ≠ q := fun h =>
      Finset.ne_of_mem_erase hq h.symm
    exact ((Nat.coprime_primes hp hq_prime).mpr hne).pow _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hdecomp]
    exact hcop.mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_right
        (pow_dvd_pow p (by omega : e p - 1 ≤ K - 1)) n)
      (dvd_mul_of_dvd_left hprod_erase_dvd _)
  · rw [hdecomp]
    exact dvd_mul_of_dvd_left
      (dvd_pow_self p (show e p - 1 ≠ 0 by omega)) _
  · rw [hdecomp]
    calc p * (p ^ (e p - 1) * ∏ q ∈ S.erase p, q ^ e q)
        = (p * p ^ (e p - 1)) * ∏ q ∈ S.erase p, q ^ e q := by
          ring
      _ = p ^ e p * ∏ q ∈ S.erase p, q ^ e q := by
          congr 1
          rw [← pow_succ']
          congr 1
          omega
      _ = ∏ q ∈ S, q ^ e q :=
          Finset.mul_prod_erase S (fun q => q ^ e q) hpS

/-! ## §5 强归纳：无条件 (T2)（分配二分换支） -/

/-- **Prop 5.1 任意指数 (T2) 一侧，无条件**：强归纳于
`N`。`|S| = 1` 平凡；`|S| ≥ 2` 取 `p ∈ S`，
`alloc_dichotomy61` 二分——普通支（`Φ_p ∣ B`）
`two_le_ep61` 给 `e p ≥ 2`，全部 `η` 下降集用归纳
假设 + 61C1 restricted `mixed_lift61`；交换支
（`Φ_p ∣ A`）每切片 `j < p` 是 `N/p` 阶实际铺砌因子
（`prop42_slice60` 共同补集 + `slice_pure61` 纯传递），
`e p = 1` 取 `S.erase p`、`e p ≥ 2` 更新层级，
`d' ∣ n·p^{K-1}` 由不同素数层界，`swapped_mixed_lift62`
（含 `α = 0`）提升。 -/
theorem polyT2_side62 : ∀ N : ℕ, 0 < N →
    ∀ A B : Finset (ZMod N), ReverseV7.TilesPair A B →
      SquareBatch52C.PolyT2Spec52 (ReverseT2.mask A) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N hIH =>
    intro hN A B hAB S e hSne hprime hepos hpure
    by_cases hcard1 : S.card = 1
    · exact polyT2_of_card_eq_one60 S e hcard1 hpure
    · have hcard2 : 2 ≤ S.card := by
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
        omega
      have hSne0 := hSne
      obtain ⟨p, hpS⟩ := hSne
      have hp : p.Prime := hprime p hpS
      rcases alloc_dichotomy61 hN hAB hprime hepos hpure hpS with
        ⟨data, -⟩ | ⟨n, K, hN', hn, hK, P, Q, H, -, hA'⟩
      · -- 普通支：61C1 restricted 接口 + 全部 η 归纳
        obtain ⟨hpure_ne, hpure_p, hmixed_lift, hep2,
          hbounds_ne, hepK⟩ :=
          hC1_restricted61 data hprime hepos hpure
        set e' : ℕ → ℕ :=
          Function.update e data.p (e data.p - 1) with he'
        have hmixed : ∀ η : ℕ,
            cyclotomic (∏ q ∈ S, q ^ e' q) ℤ
              ∣ ReverseT2.mask (descentSet60 data η) := by
          intro η
          obtain ⟨C, htiles⟩ := descent_tiles60 data η
          apply hIH _ (descent_card_lt60 data)
            (descent_card_pos60 data) _ C htiles S e' hSne0 hprime
          · intro q hq
            by_cases hqp : q = data.p
            · subst hqp
              rw [he', Function.update_self]
              omega
            · rw [he', Function.update_of_ne hqp]
              exact hepos q hq
          · intro q hq
            by_cases hqp : q = data.p
            · subst hqp
              rw [he', Function.update_self]
              exact hpure_p η hep2
            · rw [he', Function.update_of_ne hqp]
              exact hpure_ne η q hq hqp
        obtain ⟨hdvd', hpdvd', hprod⟩ := prod_update62
          data.hCarrier.hp data.hpS hprime hbounds_ne hepK hep2
        rw [← hprod]
        exact hmixed_lift _ hdvd' hpdvd' hmixed
      · -- 交换支：切片归纳 + swapped mixed lift
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hn (dvd_zero p)
        have hΦA : cyclotomic p ℤ ∣ ReverseT2.mask A :=
          phi_p_dvd_of_swapped62 H hN' hA'
        obtain ⟨D, hDtiles⟩ := (prop42_slice60 hp hn hK
          (ReverseV7.tilesPair_castSet hN' hAB)
          ((ReverseV7.cyclotomic_dvd_mask_castSet hN' hp.pos
            A).mpr hΦA)).1
        have hslicepure := slice_pure61 hp hn hK hN' hAB hΦA
          hprime hepos hpure hpS
        have hMlt : n * p ^ (K - 1) < N := by
          rw [hN']
          exact small_lt62 hn0 hp hK
        have hMpos : 0 < n * p ^ (K - 1) :=
          Nat.mul_pos (Nat.pos_of_ne_zero hn0)
            (pow_pos hp.pos _)
        -- 不同素数层界：q ≠ p ⇒ q^{e q} ∣ n；e p ≤ K
        have hbound : ∀ q ∈ S, q ^ e q ∣ n * p ^ K := by
          intro q hq
          rw [← hN']
          exact pow_dvd_of_cyclotomic_dvd_mask_tiles61
            (hprime q hq) (hepos q hq) hN.ne' hAB (hpure q hq)
        have hbounds_ne : ∀ q ∈ S, q ≠ p → q ^ e q ∣ n := by
          intro q hq hqp
          have hcop : Nat.Coprime (q ^ e q) (p ^ K) :=
            ((Nat.coprime_primes (hprime q hq) hp).mpr
              hqp).pow _ _
          exact hcop.dvd_of_dvd_mul_right (hbound q hq)
        have hepK : e p ≤ K := by
          have hcop := (hp.coprime_iff_not_dvd.mpr hn).pow
            (e p) 1
          rw [pow_one] at hcop
          have hdvd : p ^ e p ∣ p ^ K :=
            hcop.dvd_of_dvd_mul_left (hbound p hpS)
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
        by_cases hep1 : e p = 1
        · -- e p = 1：S' = S.erase p（非空由 |S| ≥ 2）
          have hS'ne : (S.erase p).Nonempty := by
            rw [← Finset.card_pos,
              Finset.card_erase_of_mem hpS]
            omega
          have hmixed : ∀ j < p,
              cyclotomic (∏ q ∈ S.erase p, q ^ e q) ℤ
                ∣ ReverseT2.mask (sliceTransport60 hp hn
                    (ReverseV7.castSet hN' A) j) := by
            intro j hj
            apply hIH _ hMlt hMpos _ D
              (ReverseV7.tilesPair_symm (hDtiles j hj))
              (S.erase p) e hS'ne
            · intro q hq
              exact hprime q (Finset.mem_of_mem_erase hq)
            · intro q hq
              exact hepos q (Finset.mem_of_mem_erase hq)
            · intro q hq
              exact (hslicepure j hj).1 q
                (Finset.mem_of_mem_erase hq)
                (Finset.ne_of_mem_erase hq)
          have hdvd' : (∏ q ∈ S.erase p, q ^ e q)
              ∣ n * p ^ (K - 1) :=
            dvd_mul_of_dvd_left
              (prod_prime_pow_dvd62
                (fun q hq =>
                  hprime q (Finset.mem_of_mem_erase hq))
                (fun q hq => hbounds_ne q
                  (Finset.mem_of_mem_erase hq)
                  (Finset.ne_of_mem_erase hq))) _
          have hprod : p * (∏ q ∈ S.erase p, q ^ e q)
              = ∏ q ∈ S, q ^ e q := by
            have h := Finset.mul_prod_erase S
              (fun q => q ^ e q) hpS
            rwa [hep1, pow_one] at h
          rw [← hprod]
          exact swapped_mixed_lift62 hp hn hK hN' hdvd' hmixed
        · -- e p ≥ 2：S' = S，e' 更新层级
          have hep2 : 2 ≤ e p := by
            have h1 := hepos p hpS
            omega
          set e' : ℕ → ℕ :=
            Function.update e p (e p - 1) with he'
          have hmixed : ∀ j < p,
              cyclotomic (∏ q ∈ S, q ^ e' q) ℤ
                ∣ ReverseT2.mask (sliceTransport60 hp hn
                    (ReverseV7.castSet hN' A) j) := by
            intro j hj
            apply hIH _ hMlt hMpos _ D
              (ReverseV7.tilesPair_symm (hDtiles j hj))
              S e' hSne0 hprime
            · intro q hq
              by_cases hqp : q = p
              · subst hqp
                rw [he', Function.update_self]
                omega
              · rw [he', Function.update_of_ne hqp]
                exact hepos q hq
            · intro q hq
              by_cases hqp : q = p
              · subst hqp
                rw [he', Function.update_self]
                exact (hslicepure j hj).2 hep2
              · rw [he', Function.update_of_ne hqp]
                exact (hslicepure j hj).1 q hq hqp
          obtain ⟨hdvd', -, hprod⟩ := prod_update62 hp hpS
            hprime hbounds_ne hepK hep2
          rw [← hprod]
          exact swapped_mixed_lift62 hp hn hK hN' hdvd' hmixed

/-- **任意指数铺砌 (T2) 无条件**（60C2 `TilingT2_60`
原签名，两岸对称）。 -/
theorem tilingT2_60_unconditional62 (N : ℕ) (hN : 0 < N) :
    TilingT2_60 N :=
  fun A B hAB =>
    ⟨polyT2_side62 N hN A B hAB,
      polyT2_side62 N hN B A (ReverseV7.tilesPair_symm hAB)⟩

/-! ## §6 反向连接：UpstreamSpec52 → SquareCyclicT2Spec52
→ 实际平方反向 -/

/-- **`UpstreamSpec52` 无条件**（52C 原签名）：Boolean
群环元化回有限集铺砌（52C 适配），消费无条件 (T2)。 -/
theorem upstreamSpec52_62 : SquareBatch52C.UpstreamSpec52 := by
  intro N _ A B hA hB hmul
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set A' : Finset (ZMod N) :=
    Finset.univ.filter (fun x => A.coeff x = 1) with hA'
  set B' : Finset (ZMod N) :=
    Finset.univ.filter (fun x => B.coeff x = 1) with hB'
  have hAeq : A = SquareBatch40C.elem A' :=
    SquareBatch52C.eq_elem_filter_of_boolean52 A hA
  have hBeq : B = SquareBatch40C.elem B' :=
    SquareBatch52C.eq_elem_filter_of_boolean52 B hB
  have htiles : ReverseV7.TilesPair A' B' := by
    apply SquareBatch59C.tilesPair_of_elem59_mul59
    rw [elem59_eq_elem60, elem59_eq_elem60, oneG59_eq_oneG60,
      ← hAeq, ← hBeq]
    exact hmul
  obtain ⟨hT2A, hT2B⟩ :=
    tilingT2_60_unconditional62 N hN A' B' htiles
  constructor
  · rw [hAeq, SquareBatch52C.maskPolySpec_elem52]
    exact hT2A
  · rw [hBeq, SquareBatch52C.maskPolySpec_elem52]
    exact hT2B

/-- **`SquareCyclicT2Spec52` 无条件**（52C 原签名，
经 `UpstreamSpec52` + 52C 弱化链）。 -/
theorem squareCyclicT2Spec52_62 {p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    SquareBatch52C.SquareCyclicT2Spec52 p q r :=
  SquareBatch52C.spec52_of_upstreamSpec52 hp hq hr hpq hpr hqr
    upstreamSpec52_62

/-- **三平方反向无条件**：任意三不同素数（含 2）
`X` 非空铺砌 ⇒ 存在非空谱伴 `Y`（59C
`square_reverse_of_spec59` 真消费）。 -/
theorem square_reverse_62 {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  SquareBatch59C.square_reverse_of_spec59 hp hq hr hpq hpr hqr
    (squareCyclicT2Spec52_62 hp hq hr hpq hpr hqr) hX hTiles

/-! ## §7 真例（含 2；真调用无条件顶层） -/

/-- 真例：61C2 反例 `N=12, A={0,…,5}, B={0,6}` 上
无条件 (T2) 真调用，`S={2,3}`、纯因子 `Φ_2, Φ_3`
（两素数都在交换支）⇒ `Φ_6 ∣ mask A`。 -/
theorem example62_phi6 :
    cyclotomic 6 ℤ
      ∣ ReverseT2.mask ({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) := by
  have h := polyT2_side62 12 (by norm_num) _ _
    example61_tiles {2, 3} (fun _ => 1) (by simp)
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
  rwa [show (∏ q ∈ ({2, 3} : Finset ℕ), q ^ (fun _ => 1) q)
    = 6 from by decide] at h

/-- 真例：三平方反向在 `p=2, q=3, r=5` 的无条件实例
（真调用 `square_reverse_62`，非条件形）。 -/
theorem example62_square_reverse_235
    {X : Finset (SquareBranches.Sq 2 3 5)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq 2 3 5),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  square_reverse_62 Nat.prime_two (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hX hTiles

#check @prod_prime_pow_dvd62
#check @swapped_mixed_lift62
#check @phi_p_dvd_of_swapped62
#check @small_lt62
#check @prod_update62
#check @polyT2_side62
#check @tilingT2_60_unconditional62
#check @upstreamSpec52_62
#check @squareCyclicT2Spec52_62
#check @square_reverse_62
#check @example62_phi6
#check @example62_square_reverse_235
#print axioms prod_prime_pow_dvd62
#print axioms swapped_mixed_lift62
#print axioms phi_p_dvd_of_swapped62
#print axioms small_lt62
#print axioms prod_update62
#print axioms polyT2_side62
#print axioms tilingT2_60_unconditional62
#print axioms upstreamSpec52_62
#print axioms squareCyclicT2Spec52_62
#print axioms square_reverse_62
#print axioms example62_phi6
#print axioms example62_square_reverse_235

end PaqBRC.SquareBatch62C2
