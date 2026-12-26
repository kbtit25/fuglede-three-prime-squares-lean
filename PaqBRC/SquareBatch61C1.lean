module

public import PaqBRC.SquareBatch60C1
public import PaqBRC.SquareBatch60C2

@[expose] public section

/-!
# 三平方 batch61 项 61C1：Li transfer EXACT 连接（精确范围版）

派单：batch61（基线 batch60 `b9e3e17`）61C1。
目标：把 60C1 公式与 59C actual `CarrierHyp59` 接到
`descentSet60` CRT 运输，构造 `Transfer60` 三字段，使
60C2 的 `hC1` 真得到。

## 结论先行：`mixed_lift` 原字段强过 paper，精确范围如下

`Transfer60.mixed_lift` 原签名对**任意** `d'` 断言
`(∀ η, Φ_{d'} ∣ mask (descentSet60 data η)) → Φ_{p·d'} ∣ mask A`。
此全称形为**假**，即使加上 `hC1` 的纯因子假设
（`p ∈ S`、`Φ_{p^{e p}} ∣ mask A`、`e p ≥ 2`）。两个条件各缺一
都有反例（`p=2, n=3, K=2`，`Q` 切片均布、`P ⊕ Q` 铺砌
`ZMod 3 × ZMod 4`）：

* 缺 `d' ∣ n·p^{K-1}`：`P={(0,0),(2,2)}`，`A={0,2} ⊆ ZMod 12`，
  `Φ_4 ∣ mask A`（`e p=2`），`descentSet60 data η = {0,5}`，
  `Φ_10 ∣ 1+X^5`，但 `Φ_20 ∤ 1+X^2`。此处 `p ∣ d'` 但
  `10 ∤ 6 = n·p^{K-1}`。
* 缺 `p ∣ d'`：`P={(0,0),(0,2),(1,0),(1,2),(2,1),(2,3)}`，
  `Q={(0,0),(0,1)}`，`A={0,4,5,6,10,11} ⊆ ZMod 12`，
  `Φ_4 ∣ mask A`，`descentSet60 data η = univ ⊆ ZMod 6`，
  `Φ_3 ∣ mask univ`，但 `Φ_6 ∤ mask A`
  （`ζ_6` 处求值 `2(1+ζ_3^2+ζ_6^5) = 2(1-i√3) ≠ 0`）。
  此处 `3 ∣ 6` 但 `p ∤ d'`。

本文件真证的精确范围（paper 消费形，60C2 归纳步实际需要的
`d' = ∏_{q∈S} q^{e' q}`、`e' p = e p - 1` 恰落在此范围）：

* `pure_ne`、`pure_p` 两字段**原签名全称真证**
  （`pure_ne61`、`pure_p61`），无额外假设；
* `mixed_lift` 在 `d' ∣ n·p^{K-1}` 且 `p ∣ d'` 时真证
  （`mixed_lift61`），且此二条件由上反例知一般不可删；
* `e p = 1` 支在 carrier 数据下不可能（`two_le_ep61`：
  `Φ_p` 已分配给 `B` 侧，`e p ≥ 2`），故 60C2 的
  `e p = 1` 分支空真、`e p ≥ 2` 分支的 `d'` 满足
  `p ∣ d'`，且由纯层界 `pure_bounds61`（`q≠p ⇒ q^{e q} ∣ n`、
  `e p ≤ K`）得 `d' ∣ n·p^{K-1}` 的逐素数输入。

请 GPT 把 `Transfer60.mixed_lift` 字段改为带
`d' ∣ data.n * data.p ^ (data.K - 1)` 与 `data.p ∣ d'`
两假设的形（或等价地只对消费形 `d'` 量化），则
`hC1_restricted61` 即给出修正后的 `hC1`，60C2 链条随之
只剩 `hAlloc`。在字段修正前不声称原 `Transfer60` 已构造。

## 机制

1. **纯层界**（`pow_dvd_of_cyclotomic_dvd_mask_tiles61`）：
   铺砌 `A ⊕ B = ZMod N`、`Φ_{q^a} ∣ mask A`（`q` 素数、
   `a ≥ 1`）⇒ `q^a ∣ N`。证法：`mask A · mask B` 在本原
   `q^a` 次根 `ζ` 处为零，进位分解给出
   `0 = ∑_{i<N} ζ^i + (ζ^N-1)H(ζ)`（`H ∈ ℤ[X]` 进位多项式）；
   若 `q^a ∤ N` 则 `(X-1)H+1` 在 `ζ` 处消失，
   `Φ_{q^a} ∣ (X-1)H+1`，求值于 1 得 `q ∣ 1`，矛盾。
2. `pure_ne`：层界给 `q^{e q} ∣ n`（`q ≠ p`），消费 60C1
   `carrier_pure_transfer60` + CRT 识别
   `descentSet60 = κ_{K-1}^{-1}(D59 P η)`。
3. `pure_p`：层界给 `e p ≤ K`；切片组装消失
   （59C `slice_eq_zero_of_assembly59`）⇒ 每切片 Fourier 零
   ⇒ `eval_D59` 给全部 `η` 的下降求值零。
4. `mixed_lift`（精确范围）：`d' = d_0·p^α`（`α ≥ 1`、
   `d_0 ∣ n`），取 `ξ` 本原 `d_0` 次、`lam` 本原 `p^{α+1}` 次；
   `Φ_{p d'} ∣ mask A` ⟺ `P(ξ,lam)=0`
   ⟺ `∑_r slice_r(ξ,lam^p)·lam^r = 0`；
   下降假设在 `ζ = ξ·lam^p`（本原 `d'` 次）处给
   `∀ η, ∑_r slice_r(ξ,lam^p)·((lam^p)^η)^r = 0`，
   59C `exists_eta_ne_zero59` 逆否即得组装消失。
   关键是选 `ζ = ξ·lam^p` 而非 `θ^p`，使横截分量恰为 `ξ`
   （`θ^p` 的横截分量是 `ξ^p`，差一个 Galois 共轭）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch61C1

open Finset Polynomial

open PaqBRC.SquareBatch60C1 PaqBRC.SquareBatch60C2

/-- CRT 识别：`descentSet60` 即 60C1 的运输载体
`κ_{K-1}^{-1}(D59 P η)`（互素证明项由 proof irrelevance 消去）。 -/
theorem descentSet60_eq_image61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (η : ℕ) :
    descentSet60 data η
      = (SquareBatch59C.D59 data.P η).image
        (kappa60 data.hCarrier.hp data.hCarrier.hn
          (data.K - 1)).symm.toAddEquiv.toEmbedding := rfl

/-- CRT 识别：`castSet hN A` 即运输集 `κ_K^{-1}(P)`。 -/
theorem castSet_eq_image61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e) :
    ReverseV7.castSet data.hN A
      = data.P.image
        (kappa60 data.hCarrier.hp data.hCarrier.hn
          data.K).symm.toAddEquiv.toEmbedding := by
  obtain ⟨hcop, hAeq⟩ := data.hA
  rw [hAeq]
  rfl

/-- 铺砌在 CRT 识别下：`castSet hN A ⊕ castSet hN B`。 -/
theorem tilesPair_cast61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e) :
    ReverseV7.TilesPair (ReverseV7.castSet data.hN A)
      (ReverseV7.castSet data.hN B) := by
  obtain ⟨hcopA, hAeq⟩ := data.hA
  obtain ⟨hcopB, hBeq⟩ := data.hB
  rw [hAeq, hBeq]
  exact tilesPair_crtSet60 hcopA data.hCarrier.hPQ

/-- `P = κ_K(castSet hN A)`（60C1 `carrier_pure_transfer60` 的 `hP` 形）。 -/
theorem P_eq_image_kappa61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e) :
    data.P = (ReverseV7.castSet data.hN A).image
      (kappa60 data.hCarrier.hp data.hCarrier.hn
        data.K).toEquiv.toEmbedding := by
  rw [castSet_eq_image61, Finset.image_image]
  ext y
  simp only [Finset.mem_image, Function.comp_apply,
    Equiv.toEmbedding_apply]
  constructor
  · intro hy
    exact ⟨y, hy, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- **纯层界**：铺砌一侧 mask 的素数幂分圆因子层级不超过群阶
对应赋值，即 `Φ_{q^a} ∣ mask A`（`q` 素数、`a ≥ 1`）⇒ `q^a ∣ N`。
进位多项式论证，见文件头机制 1。 -/
theorem pow_dvd_of_cyclotomic_dvd_mask_tiles61 {N q a : ℕ}
    (hq : q.Prime) (ha : 1 ≤ a) (hN : N ≠ 0)
    {A B : Finset (ZMod N)} (hAB : ReverseV7.TilesPair A B)
    (hΦ : cyclotomic (q ^ a) ℤ ∣ ReverseT2.mask A) :
    q ^ a ∣ N := by
  classical
  by_contra hndvd
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := ReverseV7.exists_primitiveRoot (q ^ a)
    (pow_pos hq.pos a)
  have hζN : ζ ^ N ≠ 1 :=
    fun h => hndvd ((hζ.pow_eq_one_iff_dvd N).mp h)
  have hAeval : ∑ x ∈ A, ζ ^ x.val = 0 :=
    (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (pow_pos hq.pos a) hζ).mp hΦ
  -- 进位多项式
  set H : ℤ[X] := ∑ p ∈ (A ×ˢ B).filter
    (fun p => N ≤ p.1.val + p.2.val), X ^ (p.1 + p.2).val with hH
  have hHeval : H.eval₂ (Int.castRingHom ℂ) ζ
      = ∑ p ∈ (A ×ˢ B).filter (fun p => N ≤ p.1.val + p.2.val),
        ζ ^ (p.1 + p.2).val := by
    simp [hH, eval₂_finsetSum]
  -- 逐项进位分解
  have hterm : ∀ x y : ZMod N,
      ζ ^ (x.val + y.val) = ζ ^ (x + y).val
        + (ζ ^ N - 1) * (if N ≤ x.val + y.val
            then ζ ^ (x + y).val else 0) := by
    intro x y
    have hx : x.val < N := ZMod.val_lt x
    have hy : y.val < N := ZMod.val_lt y
    have hxy : (x + y).val < N := ZMod.val_lt (x + y)
    have hmod : (x + y).val ≡ x.val + y.val [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
        Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    by_cases hcarry : N ≤ x.val + y.val
    · rw [if_pos hcarry]
      have heq : x.val + y.val = (x + y).val + N := by
        have h2 := hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hxy,
          Nat.mod_eq_sub_mod hcarry,
          Nat.mod_eq_of_lt (show x.val + y.val - N < N by omega)]
          at h2
        omega
      rw [heq, pow_add]
      ring
    · rw [if_neg hcarry, mul_zero, add_zero]
      have heq : x.val + y.val = (x + y).val := by
        have h2 := hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hxy,
          Nat.mod_eq_of_lt (show x.val + y.val < N by omega)] at h2
        exact h2.symm
      rw [heq]
  -- 和映射双射重排
  have hbij : ∑ p ∈ A ×ˢ B, ζ ^ (p.1 + p.2).val
      = ∑ s : ZMod N, ζ ^ s.val := by
    apply Finset.sum_bij (fun p _ => p.1 + p.2)
    · intro p _
      exact Finset.mem_univ _
    · intro p hp p' hp' heq
      obtain ⟨x, y⟩ := p
      obtain ⟨x', y'⟩ := p'
      rw [Finset.mem_product] at hp hp'
      have hinj := hAB.injective
        (a₁ := (⟨x, hp.1⟩, ⟨y, hp.2⟩))
        (a₂ := (⟨x', hp'.1⟩, ⟨y', hp'.2⟩)) heq
      exact Prod.ext (congrArg (fun t : A × B => t.1.val) hinj)
        (congrArg (fun t : A × B => t.2.val) hinj)
    · intro s _
      obtain ⟨⟨x, y⟩, hxy⟩ := hAB.surjective s
      exact ⟨(x.val, y.val),
        Finset.mem_product.mpr ⟨x.property, y.property⟩, hxy⟩
    · intro p _
      rfl
  have hpair : (∑ x ∈ A, ζ ^ x.val) * (∑ y ∈ B, ζ ^ y.val)
      = (∑ s : ZMod N, ζ ^ s.val)
        + (ζ ^ N - 1) * H.eval₂ (Int.castRingHom ℂ) ζ := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_congr rfl (g := fun p : ZMod N × ZMod N =>
        ζ ^ (p.1 + p.2).val + (ζ ^ N - 1)
          * (if N ≤ p.1.val + p.2.val
              then ζ ^ (p.1 + p.2).val else 0))
      (fun p _ => by
        rw [← pow_add]
        exact hterm p.1 p.2),
      Finset.sum_add_distrib, hbij, ← Finset.mul_sum, hHeval,
      Finset.sum_filter]
  rw [hAeval, zero_mul] at hpair
  -- 几何和乘 (ζ-1)
  have hgeom : (∑ s : ZMod N, ζ ^ s.val) * (ζ - 1) = ζ ^ N - 1 := by
    rw [sum_zmod_range60 (fun i => ζ ^ i)]
    exact geom_sum_mul ζ N
  have hfactor : (ζ ^ N - 1)
      * (1 + (ζ - 1) * H.eval₂ (Int.castRingHom ℂ) ζ) = 0 := by
    have h := congrArg (· * (ζ - 1)) hpair.symm
    rw [zero_mul, add_mul, hgeom] at h
    rw [← h]
    ring
  have hone : 1 + (ζ - 1) * H.eval₂ (Int.castRingHom ℂ) ζ = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left
      (sub_ne_zero.mpr hζN)
  -- Φ_{q^a} ∣ (X-1)H+1，求值于 1 得 q ∣ 1
  have hdvd : cyclotomic (q ^ a) ℤ ∣ (X - 1) * H + 1 := by
    apply (cyclotomic_dvd_iff_eval60 (pow_pos hq.pos a) hζ).mpr
    simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_one]
    rw [add_comm]
    exact hone
  obtain ⟨f, hf⟩ := hdvd
  have heval1 : (1 : ℤ) = q * f.eval 1 := by
    have h := congrArg (Polynomial.eval 1) hf
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one,
      sub_self, zero_mul, zero_add] at h
    rw [ReverseT1.eval_one_cyclotomic_prime_pow' hq ha] at h
    exact h
  have hqdvd : q ∣ 1 := by
    have h : (q : ℤ) ∣ 1 := ⟨f.eval 1, heval1⟩
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  have : q = 1 := Nat.dvd_one.mp hqdvd
  exact hq.ne_one this

/-- CRT 运输集的二变量求值：`ξ^n = 1`、`ω^{p^K} = 1` 时
`κ_K^{-1}(E)` 在 `ξ·ω` 处求值 = `E` 的二变量求值。 -/
theorem eval_kappa_symm_image61 {p n K : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (E : Finset (ZMod n × ZMod (p ^ K)))
    {ξ ω : ℂ} (hξ : ξ ^ n = 1) (hω : ω ^ (p ^ K) = 1) :
    (∑ z ∈ E.image
        (kappa60 hp hn K).symm.toAddEquiv.toEmbedding,
      (ξ * ω) ^ z.val)
      = ∑ y ∈ E, ξ ^ y.1.val * ω ^ y.2.val := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro y _
    set z : ZMod (n * p ^ K) := (kappa60 hp hn K).symm y with hz
    have hκz : kappa60 hp hn K z = y := by
      rw [hz]
      exact (kappa60 hp hn K).apply_symm_apply y
    have h1 : z.val ≡ y.1.val [MOD n] := by
      have h := congrArg Prod.fst hκz
      rw [kappa60_apply] at h
      dsimp only at h
      rw [← ZMod.natCast_eq_natCast_iff, h, ZMod.natCast_zmod_val]
    have h2 : z.val ≡ y.2.val [MOD p ^ K] := by
      have h := congrArg Prod.snd hκz
      rw [kappa60_apply] at h
      dsimp only at h
      rw [← ZMod.natCast_eq_natCast_iff, h, ZMod.natCast_zmod_val]
    show (ξ * ω) ^ z.val = ξ ^ y.1.val * ω ^ y.2.val
    rw [mul_pow, ReverseV7.pow_eq_of_modEq hξ h1,
      ReverseV7.pow_eq_of_modEq hω h2]
  · intro x _ y _ hxy
    exact (kappa60 hp hn K).symm.injective hxy


/-- 互素阶本原根乘积仍本原（Mathlib 无现成名时自证）。 -/
theorem isPrimitiveRoot_mul_coprime61 {ξ ω : ℂ} {m k : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hω : IsPrimitiveRoot ω k)
    (hcop : Nat.Coprime m k) :
    IsPrimitiveRoot (ξ * ω) (m * k) := by
  constructor
  · rw [mul_pow, pow_mul, hξ.pow_eq_one, one_pow, pow_mul',
      hω.pow_eq_one, one_pow, mul_one]
  · intro l hl
    have h1 : ξ ^ (l * k) = 1 := by
      have h : (ξ * ω) ^ (l * k) = 1 := by
        rw [pow_mul, hl, one_pow]
      rw [mul_pow,
        show ω ^ (l * k) = (ω ^ k) ^ l by
          rw [← pow_mul, mul_comm],
        hω.pow_eq_one, one_pow, mul_one] at h
      exact h
    have h2 : ω ^ (l * m) = 1 := by
      have h : (ξ * ω) ^ (l * m) = 1 := by
        rw [pow_mul, hl, one_pow]
      rw [mul_pow,
        show ξ ^ (l * m) = (ξ ^ m) ^ l by
          rw [← pow_mul, mul_comm],
        hξ.pow_eq_one, one_pow, one_mul] at h
      exact h
    have hm : m ∣ l :=
      hcop.dvd_of_dvd_mul_right ((hξ.pow_eq_one_iff_dvd _).mp h1)
    have hk : k ∣ l :=
      hcop.symm.dvd_of_dvd_mul_right
        ((hω.pow_eq_one_iff_dvd _).mp h2)
    obtain ⟨a, rfl⟩ := hm
    obtain ⟨b, hb⟩ := hcop.symm.dvd_of_dvd_mul_left hk
    exact ⟨b, by rw [hb]; ring⟩


/-- 纯层界的 carrier 形：`q ≠ p ⇒ q^{e q} ∣ n` 且 `e p ≤ K`
（消费层界 + `p ∤ n`）。 -/
theorem pure_bounds61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) :
    (∀ q ∈ S, q ≠ data.p → q ^ e q ∣ data.n)
      ∧ e data.p ≤ data.K := by
  have H := data.hCarrier
  have hNpos : data.n * data.p ^ data.K ≠ 0 :=
    Nat.mul_ne_zero H.hn0 (pow_ne_zero _ H.hp.ne_zero)
  have hbound : ∀ q ∈ S, q ^ e q ∣ data.n * data.p ^ data.K := by
    intro q hq
    apply pow_dvd_of_cyclotomic_dvd_mask_tiles61 (hprime q hq)
      (hepos q hq) hNpos (tilesPair_cast61 data)
    exact (ReverseV7.cyclotomic_dvd_mask_castSet data.hN
      (pow_pos (hprime q hq).pos _) A).mpr (hpure q hq)
  constructor
  · intro q hq hqp
    have hqprime := hprime q hq
    have hqndvd : ¬ q ∣ data.p := by
      intro hdvd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hqprime H.hp).mp hdvd)
    have hcop : Nat.Coprime (q ^ e q) (data.p ^ data.K) :=
      ((hqprime.coprime_iff_not_dvd.mpr hqndvd).pow _ _)
    exact hcop.dvd_of_dvd_mul_right (hbound q hq)
  · have hcop : Nat.Coprime (data.p ^ e data.p) (data.n ^ 1) :=
      ((H.hp.coprime_iff_not_dvd.mpr H.hn).pow _ _)
    rw [pow_one] at hcop
    have hdvd : data.p ^ e data.p ∣ data.p ^ data.K :=
      hcop.dvd_of_dvd_mul_left (hbound data.p data.hpS)
    exact (Nat.pow_dvd_pow_iff_le_right H.hp.one_lt).mp hdvd

/-- **`Transfer60.pure_ne` 原字段真证**：`q ≠ p` 纯因子跨 carrier
保留到全部 `η` 的下降集（层界 + 60C1 `carrier_pure_transfer60`）。 -/
theorem pure_ne61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) :
    ∀ η : ℕ, ∀ q ∈ S, q ≠ data.p →
      cyclotomic (q ^ e q) ℤ
        ∣ ReverseT2.mask (descentSet60 data η) := by
  intro η q hq hqp
  have H := data.hCarrier
  have hdivn : q ^ e q ∣ data.n :=
    (pure_bounds61 data hprime hepos hpure).1 q hq hqp
  rw [descentSet60_eq_image61]
  apply (carrier_pure_transfer60 H.hp H.hn (hprime q hq)
    (hepos q hq) hdivn H (P_eq_image_kappa61 data) η).mpr
  exact (ReverseV7.cyclotomic_dvd_mask_castSet data.hN
    (pow_pos (hprime q hq).pos _) A).mpr (hpure q hq)

/-- **`Transfer60.pure_p` 原字段真证**：`p` 层级降一保留到全部
`η` 的下降集（层界 `e p ≤ K` + 切片组装消失 + `eval_D59`）。 -/
theorem pure_p61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) :
    ∀ η : ℕ, 2 ≤ e data.p →
      cyclotomic (data.p ^ (e data.p - 1)) ℤ
        ∣ ReverseT2.mask (descentSet60 data η) := by
  intro η hep2
  have H := data.hCarrier
  have hp := H.hp
  have hepK : e data.p ≤ data.K :=
    (pure_bounds61 data hprime hepos hpure).2
  haveI : NeZero data.n := ⟨H.hn0⟩
  haveI : NeZero data.p := ⟨hp.ne_zero⟩
  haveI : NeZero (data.p ^ (data.K - 1)) :=
    ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨lam, hlam⟩ := ReverseV7.exists_primitiveRoot
    (data.p ^ e data.p) (pow_pos hp.pos _)
  have hω : IsPrimitiveRoot (lam ^ data.p)
      (data.p ^ (e data.p - 1)) :=
    hlam.pow (pow_pos hp.pos _)
      (show data.p ^ e data.p
        = data.p * data.p ^ (e data.p - 1) by
        rw [← pow_succ']
        congr 1
        omega)
  have hlamK : lam ^ (data.p ^ data.K) = 1 := by
    obtain ⟨k, hk⟩ : data.p ^ e data.p ∣ data.p ^ data.K :=
      pow_dvd_pow data.p hepK
    rw [hk, pow_mul, hlam.pow_eq_one, one_pow]
  have hωK : (lam ^ data.p) ^ (data.p ^ (data.K - 1)) = 1 := by
    rw [← pow_mul,
      show data.p * data.p ^ (data.K - 1) = data.p ^ data.K by
        rw [← pow_succ']
        congr 1
        have hK := H.hK
        omega]
    exact hlamK
  -- 切片组装消失
  have hassembly : ∑ r ∈ Finset.range data.p,
      SquareBatch57C.sliceFourier57 data.P 1 (lam ^ data.p) r
        * lam ^ r = 0 := by
    have hfourier := SquareBatch57C.fourier_eq_sum_slice57 hp.pos
      data.P 1 lam
    rw [← hfourier]
    have heval := eval_kappa_image60 hp H.hn
      (ReverseV7.castSet data.hN A) (ξ := (1 : ℂ)) (lam := lam)
      (by simp) hlamK
    rw [← P_eq_image_kappa61 data] at heval
    simp only [one_pow, one_mul] at heval
    simp only [one_pow, one_mul]
    rw [heval]
    have hΦcast : cyclotomic (data.p ^ e data.p) ℤ
        ∣ ReverseT2.mask (ReverseV7.castSet data.hN A) :=
      (ReverseV7.cyclotomic_dvd_mask_castSet data.hN
        (pow_pos hp.pos _) A).mpr (hpure data.p data.hpS)
    exact (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      (pow_pos hp.pos _) hlam).mp hΦcast
  have hslice : ∀ r : ZMod data.p,
      SquareBatch57C.sliceFourier57 data.P 1 (lam ^ data.p)
        r.val = 0 := by
    intro r
    have hlam' : IsPrimitiveRoot lam
        (data.p ^ (e data.p - 1 + 1)) := by
      rw [show e data.p - 1 + 1 = e data.p by omega]
      exact hlam
    exact SquareBatch59C.slice_eq_zero_of_assembly59 hp H.hn H.hn0
      (show 1 ≤ e data.p - 1 by omega) data.P (by simp) hlam'
      hassembly (ZMod.val_lt r)
  -- 下降求值消失
  rw [descentSet60_eq_image61]
  apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
    (pow_pos hp.pos _) hω).mpr
  have hevalD := eval_kappa_symm_image61 hp H.hn
    (SquareBatch59C.D59 data.P η) (ξ := (1 : ℂ))
    (ω := lam ^ data.p) (by simp) hωK
  simp only [one_mul, one_pow] at hevalD
  have hD := SquareBatch59C.eval_D59 H η (ξ := (1 : ℂ))
    (ω := lam ^ data.p) hωK
  simp only [one_pow, one_mul] at hD
  rw [hevalD, hD]
  apply Finset.sum_eq_zero
  intro r _
  rw [hslice r, mul_zero]


/-- **`Transfer60.mixed_lift` 精确范围版**：`d' ∣ n·p^{K-1}` 且
`p ∣ d'` 时，全部 `η` 的 `Φ_{d'} ∣ mask (descentSet60 data η)`
⇒ `Φ_{p·d'} ∣ mask A`。二条件一般不可删（文件头反例）；
60C2 消费的 `d' = ∏ q^{e' q}`（`e' p = e p - 1 ≥ 1`）满足之。
机制见文件头 4：选下降求值根 `ζ = ξ·lam^p` 使横截分量恰为 `ξ`。 -/
theorem mixed_lift61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    {d' : ℕ} (hdvd : d' ∣ data.n * data.p ^ (data.K - 1))
    (hpdvd : data.p ∣ d')
    (hdescent : ∀ η : ℕ, cyclotomic d' ℤ
      ∣ ReverseT2.mask (descentSet60 data η)) :
    cyclotomic (data.p * d') ℤ ∣ ReverseT2.mask A := by
  classical
  have H := data.hCarrier
  have hp := H.hp
  haveI : NeZero data.n := ⟨H.hn0⟩
  haveI : NeZero data.p := ⟨hp.ne_zero⟩
  haveI : NeZero (data.p ^ (data.K - 1)) :=
    ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd'pos : 0 < d' :=
    Nat.pos_of_dvd_of_pos hdvd
      (Nat.mul_pos (Nat.pos_of_ne_zero H.hn0)
        (pow_pos hp.pos _))
  set α := d'.factorization data.p with hαdef
  set d0 := d' / data.p ^ α with hd0def
  have hα1 : 1 ≤ α := by
    rw [hαdef, ← Nat.Prime.dvd_iff_one_le_factorization hp
      hd'pos.ne']
    exact hpdvd
  have hd'decomp : d' = data.p ^ α * d0 := by
    rw [hd0def, Nat.mul_div_cancel' (Nat.ordProj_dvd d' data.p)]
  have hd0pos : 0 < d0 := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [hd'decomp, h0, mul_zero] at hd'pos
    exact lt_irrefl 0 hd'pos
  have hpnd0 : ¬ data.p ∣ d0 := by
    intro hdvd0
    obtain ⟨k, hk⟩ := hdvd0
    have hpow : data.p ^ (α + 1) ∣ d' := by
      refine ⟨k, ?_⟩
      rw [hd'decomp, hk, pow_succ]
      ring
    have hle := (hp.pow_dvd_iff_le_factorization
      hd'pos.ne').mp hpow
    omega
  have hcop_d0_pow : ∀ j : ℕ,
      Nat.Coprime d0 (data.p ^ j) := by
    intro j
    have h := ((hp.coprime_iff_not_dvd.mpr hpnd0).pow j 1)
    rw [pow_one] at h
    exact h.symm
  have hd0n : d0 ∣ data.n := by
    apply (hcop_d0_pow (data.K - 1)).dvd_of_dvd_mul_right
    exact dvd_trans ⟨data.p ^ α, by rw [hd'decomp]; ring⟩ hdvd
  have hαK : α ≤ data.K - 1 := by
    have hcop : Nat.Coprime (data.p ^ α) data.n := by
      have h := ((hp.coprime_iff_not_dvd.mpr H.hn).pow α 1)
      rw [pow_one] at h
      exact h
    have hdvd1 : data.p ^ α ∣ data.n * data.p ^ (data.K - 1) :=
      dvd_trans (Nat.ordProj_dvd d' data.p) hdvd
    have hdvd2 : data.p ^ α ∣ data.p ^ (data.K - 1) :=
      hcop.dvd_of_dvd_mul_left hdvd1
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd2
  -- 根的选择：ξ 本原 d0 次，lam 本原 p^{α+1} 次
  obtain ⟨ξ, hξ⟩ := ReverseV7.exists_primitiveRoot d0 hd0pos
  obtain ⟨lam, hlam⟩ := ReverseV7.exists_primitiveRoot
    (data.p ^ (α + 1)) (pow_pos hp.pos _)
  have hξn : ξ ^ data.n = 1 := by
    obtain ⟨k, hk⟩ := hd0n
    rw [hk, pow_mul, hξ.pow_eq_one, one_pow]
  have hlamK : lam ^ (data.p ^ data.K) = 1 := by
    obtain ⟨k, hk⟩ : data.p ^ (α + 1) ∣ data.p ^ data.K :=
      pow_dvd_pow data.p (by have hK := H.hK; omega)
    rw [hk, pow_mul, hlam.pow_eq_one, one_pow]
  have hω : IsPrimitiveRoot (lam ^ data.p) (data.p ^ α) :=
    hlam.pow (pow_pos hp.pos _) (pow_succ' data.p α)
  have hωK1 : (lam ^ data.p) ^ (data.p ^ (data.K - 1)) = 1 := by
    obtain ⟨k, hk⟩ : data.p ^ α ∣ data.p ^ (data.K - 1) :=
      pow_dvd_pow data.p hαK
    rw [hk, pow_mul, hω.pow_eq_one, one_pow]
  -- 组装消失：反设非零，exists_eta 给某 η 下降求值非零，矛盾
  have hassembly : ∑ r ∈ Finset.range data.p,
      SquareBatch57C.sliceFourier57 data.P ξ (lam ^ data.p) r
        * lam ^ r = 0 := by
    by_contra hne
    obtain ⟨η, hηp, hηne⟩ := SquareBatch59C.exists_eta_ne_zero59
      hp hα1 hω hne
    apply hηne
    -- 下降集在 ζ = ξ·lam^p（本原 d' 次）处求值消失
    have hζ : IsPrimitiveRoot (ξ * lam ^ data.p) d' := by
      have h := isPrimitiveRoot_mul_coprime61 hξ hω
        (hcop_d0_pow α)
      rwa [show d0 * data.p ^ α = d' by
        rw [hd'decomp]; ring] at h
    have hdescent_eval :
        ∑ z ∈ descentSet60 data η, (ξ * lam ^ data.p) ^ z.val
          = 0 :=
      (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
        hd'pos hζ).mp (hdescent η)
    rw [descentSet60_eq_image61,
      eval_kappa_symm_image61 hp H.hn
        (SquareBatch59C.D59 data.P η) hξn hωK1,
      SquareBatch59C.eval_D59 H η hωK1] at hdescent_eval
    rw [sum_zmod_range60 (fun r =>
      (lam ^ data.p) ^ (η * r)
        * SquareBatch57C.sliceFourier57 data.P ξ
          (lam ^ data.p) r)] at hdescent_eval
    rw [← hdescent_eval]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_mul, mul_comm]
  -- 回到 A 的求值
  have hθ : IsPrimitiveRoot (ξ * lam) (data.p * d') := by
    have h := isPrimitiveRoot_mul_coprime61 hξ hlam
      (hcop_d0_pow (α + 1))
    rwa [show d0 * data.p ^ (α + 1) = data.p * d' by
      rw [hd'decomp, pow_succ']; ring] at h
  apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
    (Nat.mul_pos hp.pos hd'pos) hθ).mpr
  have hcast : ∑ x ∈ ReverseV7.castSet data.hN A,
        (ξ * lam) ^ x.val
      = ∑ x ∈ A, (ξ * lam) ^ x.val :=
    ReverseV7.maskEval_castSet data.hN A (ξ * lam)
  rw [← hcast, castSet_eq_image61,
    eval_kappa_symm_image61 hp H.hn data.P hξn hlamK,
    SquareBatch57C.fourier_eq_sum_slice57 hp.pos data.P ξ lam]
  exact hassembly

/-- `e p = 1` 支不可能：carrier 的 `Q` 切片均布给 `Φ_p ∣ mask B`，
分配计数（60C1 `allocation60`）与 `Φ_p ∣ mask A` 矛盾。
故 `hC1` 上下文下 `e p ≥ 2`，60C2 的 `e p = 1` 分支空真。 -/
theorem two_le_ep61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) :
    2 ≤ e data.p := by
  classical
  have H := data.hCarrier
  have hp := H.hp
  by_contra hlt
  have hep1 : e data.p = 1 := by
    have h1 := hepos data.p data.hpS
    omega
  have hΦA : cyclotomic data.p ℤ
      ∣ ReverseT2.mask (ReverseV7.castSet data.hN A) := by
    apply (ReverseV7.cyclotomic_dvd_mask_castSet data.hN hp.pos
      A).mpr
    have h := hpure data.p data.hpS
    rwa [hep1, pow_one] at h
  -- Φ_p ∣ mask B：Q 切片均布
  obtain ⟨lam, hlam⟩ := ReverseV7.exists_primitiveRoot data.p
    hp.pos
  have hlamK : lam ^ (data.p ^ data.K) = 1 := by
    obtain ⟨k, hk⟩ : data.p ^ 1 ∣ data.p ^ data.K :=
      pow_dvd_pow data.p H.hK
    rw [pow_one] at hk
    rw [hk, pow_mul, hlam.pow_eq_one, one_pow]
  have hQeval : ∑ y ∈ data.Q, lam ^ y.2.val = 0 := by
    have hfourier := SquareBatch57C.fourier_eq_sum_slice57 hp.pos
      data.Q 1 lam
    simp only [one_pow, one_mul, hlam.pow_eq_one] at hfourier
    rw [hfourier]
    have hcard_slice : ∀ r < data.p,
        SquareBatch57C.sliceFourier57 data.Q 1 1 r
          = ((SquareBatch59C.sliceC59 data.Q 0).card : ℂ) := by
      intro r hr
      have h1 : SquareBatch57C.sliceFourier57 data.Q 1 1 r
          = ((data.Q.filter
              (fun x => x.2.val % data.p = r)).card : ℂ) := by
        rw [SquareBatch57C.sliceFourier57]
        simp
      rw [h1, ← SquareBatch56C.card_digitSlice56 hp.two_le H.hK
        data.Q r hr]
      exact_mod_cast H.hCeq r 0 hr hp.pos
    rw [Finset.sum_congr rfl (g := fun r =>
        ((SquareBatch59C.sliceC59 data.Q 0).card : ℂ) * lam ^ r)
      (fun r hr => by
        rw [hcard_slice r (Finset.mem_range.mp hr)]),
      ← Finset.mul_sum, hlam.geom_sum_eq_zero hp.one_lt,
      mul_zero]
  have hΦB : cyclotomic data.p ℤ
      ∣ ReverseT2.mask (ReverseV7.castSet data.hN B) := by
    apply (ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
      hp.pos hlam).mpr
    obtain ⟨hcopB, hBeq⟩ := data.hB
    rw [hBeq]
    show ∑ z ∈ data.Q.image
        (kappa60 hp H.hn data.K).symm.toAddEquiv.toEmbedding,
      lam ^ z.val = 0
    have heval := eval_kappa_symm_image61 hp H.hn data.Q
      (ξ := (1 : ℂ)) (ω := lam) (by simp) hlamK
    simp only [one_mul, one_pow] at heval
    rw [heval]
    exact hQeval
  -- 分配计数矛盾
  have hNpos : data.n * data.p ^ data.K ≠ 0 :=
    Nat.mul_ne_zero H.hn0 (pow_ne_zero _ hp.ne_zero)
  have hfact : 1 ≤ (data.n * data.p ^ data.K).factorization
      data.p := by
    rw [Nat.factorization_mul H.hn0 (pow_ne_zero _ hp.ne_zero),
      Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd H.hn, zero_add,
      Nat.factorization_pow]
    simp [hp.factorization, H.hK]
  have halloc := (allocation60 hp hNpos
    (tilesPair_cast61 data)).1 1 le_rfl hfact
  rw [pow_one] at halloc
  exact (halloc.mp hΦA) hΦB

/-- **`hC1` 精确范围打包**：`pure_ne` / `pure_p` 原字段 +
`mixed_lift` 精确范围 + `e p ≥ 2` + 纯层界。
`Transfer60.mixed_lift` 字段按文件头修正后，本定理即给出 `hC1`。 -/
theorem hC1_restricted61 {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) :
    (∀ η : ℕ, ∀ q ∈ S, q ≠ data.p →
      cyclotomic (q ^ e q) ℤ
        ∣ ReverseT2.mask (descentSet60 data η))
    ∧ (∀ η : ℕ, 2 ≤ e data.p →
      cyclotomic (data.p ^ (e data.p - 1)) ℤ
        ∣ ReverseT2.mask (descentSet60 data η))
    ∧ (∀ d' : ℕ, d' ∣ data.n * data.p ^ (data.K - 1) →
      data.p ∣ d' →
      (∀ η : ℕ, cyclotomic d' ℤ
        ∣ ReverseT2.mask (descentSet60 data η)) →
      cyclotomic (data.p * d') ℤ ∣ ReverseT2.mask A)
    ∧ 2 ≤ e data.p
    ∧ (∀ q ∈ S, q ≠ data.p → q ^ e q ∣ data.n)
    ∧ e data.p ≤ data.K :=
  ⟨pure_ne61 data hprime hepos hpure,
    pure_p61 data hprime hepos hpure,
    fun d' hdvd hpdvd hdescent =>
      mixed_lift61 data hdvd hpdvd hdescent,
    two_le_ep61 data hprime hepos hpure,
    (pure_bounds61 data hprime hepos hpure).1,
    (pure_bounds61 data hprime hepos hpure).2⟩

/-- 真调用例：打包的第一分量即 `Transfer60.pure_ne` 的字面形状，
第三分量即修正后 `mixed_lift` 的字面形状。 -/
theorem example61_field_shapes {N : ℕ} {A B : Finset (ZMod N)}
    {S : Finset ℕ} {e : ℕ → ℕ} (data : CarrierDescent60 A B S e)
    (hprime : ∀ q ∈ S, q.Prime) (hepos : ∀ q ∈ S, 0 < e q)
    (hpure : ∀ q ∈ S,
      cyclotomic (q ^ e q) ℤ ∣ ReverseT2.mask A) :
    (∀ η : ℕ, ∀ q ∈ S, q ≠ data.p →
      cyclotomic (q ^ e q) ℤ
        ∣ ReverseT2.mask (descentSet60 data η))
    ∧ (∀ η : ℕ, 2 ≤ e data.p →
      cyclotomic (data.p ^ (e data.p - 1)) ℤ
        ∣ ReverseT2.mask (descentSet60 data η)) :=
  ⟨(hC1_restricted61 data hprime hepos hpure).1,
    (hC1_restricted61 data hprime hepos hpure).2.1⟩

#check @pow_dvd_of_cyclotomic_dvd_mask_tiles61
#check @pure_bounds61
#check @pure_ne61
#check @pure_p61
#check @mixed_lift61
#check @two_le_ep61
#check @hC1_restricted61
#check @example61_field_shapes
#print axioms pow_dvd_of_cyclotomic_dvd_mask_tiles61
#print axioms pure_ne61
#print axioms pure_p61
#print axioms mixed_lift61
#print axioms two_le_ep61
#print axioms hC1_restricted61


end PaqBRC.SquareBatch61C1
