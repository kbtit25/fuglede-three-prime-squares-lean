module

public import PaqBRC.SquareBatch66A2

@[expose] public section

/-!
# batch67 项 A2：66A2 primitive Fourier ⇒ TreeCond 与
# 65E additive_nat65 的实际组装（质量恒等式/非负整数势/
# 质量半群，任意选位间隔）+ Galois 单频种子 source

派单 batch67 A 节 A2。基线 batch66 合并后：
`SquareBatch66A2.treeCond_of_prim_vanish66`（原始权重
`w : Fin (q^b) → Fin (r^c) → ℕ` 在选位 `(k,l) ∈ I×J`
的 primitive mixed 频率 Fourier 和为零 ⇒ 选位直方图
`hist66 I J w` 满足 65E `TreeCond65`）与
`SquareBatch65E.additive_nat65`（`TreeCond65` ⇒
`M = a + b` 非负整数势、质量公式、orientation、
边际读出）此前从未组装（66A2 文件头第 4 项明说未做）。
本文件做这一步组装并真调用两者，不重证任一本体，
不弱化原签名：`q r` 任意素数（Galois 步另需 `q ≠ r`
显式假设）、`b c` 任意指数、`I J` 任意选位集
（间隔任意，含空集/单点；`|I| = I.card`）。

## 真证内容
1. **质量恒等式** `mass_hist67`：
   `∑ α β, hist66 hq hr I J w α β = ∑ x y, w x y`
   （同步投影不丢质量；逐点唯一 digit 图表）。
2. **主组装** `additive_hist_of_prim_vanish67`：
   66A2 的 primitive 消失假设 `hw`（原签名逐字）⇒
   存在非负整数势 `a b`（`min a = 0` 归一，
   `hist66 = a + b` 逐点），且
   `∑ x y, w x y = r^|J| · ∑ a + q^|I| · ∑ b`，
   特别总质量 `∈ q^|I|·ℕ + r^|J|·ℕ`（显式见证
   `m = ∑ b, n = ∑ a`）；总质量 `< q^|I| + r^|J|`
   ⇒ 至少一个 orientation 贡献为零；`hist66` 的
   `q` 边际均匀 ⇒ `a ≡ 0`，`r` 边际均匀 ⇒ `b` 常数。
3. **mask 版** `additive_mask_of_prim_vanish67`：
   `w` 为有限集 `S ⊆ Fin (q^b) × Fin (r^c)` 的
   0/1 指示时总质量即 `S.card`，同结论
   （`S.card ∈ q^|I|·ℕ + r^|J|·ℕ` 等）。
4. **Galois/conductor source**
   `prim_vanish_of_seed67` /
   `additive_hist_of_seed67`：`q ≠ r` 时，每个选位
   `(k,l)` 只需**一个** primitive 种子频率
   `(u₀,v₀)`（`q ∤ u₀, r ∤ v₀`）处 Fourier 和为零，
   即得该选位全部 primitive mixed 频率消失
   （65A2 `galois_vanish65` 整系数共轭 + CRT 乘子
   `W ≡ u/u₀ [MOD q^(k+1)]`、`W ≡ v/v₀ [MOD r^(l+1)]`，
   `W` 与 `q^b r^c` 互素；conductor 恰为
   `q^(k+1) r^(l+1)`，不靠重复投影/implicit mask），
   再接主组装。这是 actual source 的共轭步；
   种子本身的来源见残余。

## 新旧定义对照
* 无新定义（除证明内局部记号）。`hist66/digit66`
  为 66A2 原定义，`TreeCond65/additive_nat65` 为
  65E 原签名，`galois_vanish65` 为 65A2 原签名，
  均原样消费、未替换、未弱化。`Fintype.card {i // i ∈ I}`
  在结论中写成字面 `I.card`（`Fintype.card_coe`）。

## 精确残余（纸稿缺口，未伪造、不打包）
* **选位与种子来源**：`I J` 及每选位一个 primitive
  种子频率消失，在本文件是显式假设（逐字写出，
  非新造 supply Prop）。由原始谱对/CM 切片推出
  「哪些 digit 被选、为何种子频率消失」是 A1/B 的桥，
  本文件不声称已给。最小卡点签名（待上游供）：
  `∀ k ∈ I, ∀ l ∈ J, ∃ u₀ : Fin (q^(k+1)),
   ∃ v₀ : Fin (r^(l+1)), ¬ q ∣ u₀.val ∧ ¬ r ∣ v₀.val ∧
   ∑ x y, (w x y : ℂ) * ζb^(u₀.val * q^(b-k-1) * x.val)
     * ηc^(v₀.val * r^(c-l-1) * y.val) = 0`
  中 `I J w ζb ηc` 由谱对/selected chart 实际构造
  的那一步（本文件只消费此形状）。
* **P_q/P_r/F simultaneous induction**：digit 归纳
  组装、压缩 `ν_Q/ν_R` 与 gauge 消去仍未闭
  （65A2/66A2 文件头同一残余）。本文件供其所需的
  质量半群/势分解与 Galois source 步，不声称
  P_q/P_r/F 顶层闭合，不标双向过 Lean。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch67A2

open Finset

open PaqBRC.SquareBatch65A2 PaqBRC.SquareBatch65E
  PaqBRC.SquareBatch66A2

/-! ## 1. 质量恒等式：同步投影不丢质量 -/

/-- **质量恒等式**：选位直方图总质量 = 原始总质量。
逐点 `(x,y)` 恰落入唯一图表 `(α₀,β₀)`，
`α₀ i = digit66 q i x`、`β₀ j = digit66 r j y`。 -/
theorem mass_hist67 {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) :
    (∑ α, ∑ β, hist66 hq hr I J w α β) = ∑ x, ∑ y, w x y := by
  have hswap : (∑ α, ∑ β, hist66 hq hr I J w α β)
      = ∑ x : Fin (q ^ b), ∑ y : Fin (r ^ c),
          ∑ α : {i // i ∈ I} → Fin q, ∑ β : {j // j ∈ J} → Fin r,
          if (∀ i, digit66 q i.1.val hq x = α i)
              ∧ (∀ j, digit66 r j.1.val hr y = β j)
            then w x y else 0 :=
    sum_swap66 (fun (α : {i // i ∈ I} → Fin q)
        (β : {j // j ∈ J} → Fin r)
        (x : Fin (q ^ b)) (y : Fin (r ^ c)) =>
      if (∀ i, digit66 q i.1.val hq x = α i)
          ∧ (∀ j, digit66 r j.1.val hr y = β j)
        then w x y else 0)
  rw [hswap]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  set α₀ : {i // i ∈ I} → Fin q :=
    fun i => digit66 q i.1.val hq x with hα₀
  set β₀ : {j // j ∈ J} → Fin r :=
    fun j => digit66 r j.1.val hr y with hβ₀
  rw [Finset.sum_eq_single α₀]
  · rw [Finset.sum_eq_single β₀]
    · rw [if_pos ⟨fun i => rfl, fun j => rfl⟩]
    · intro β _ hβ
      rw [if_neg (fun h => hβ (funext fun j => (h.2 j).symm))]
    · simp
  · intro α _ hα
    apply Finset.sum_eq_zero
    intro β _
    rw [if_neg (fun h => hα (funext fun i => (h.1 i).symm))]
  · simp

/-! ## 2. 主组装：66A2 TreeCond ∘ 65E additive_nat65 -/

/-- **主组装**：原始权重在选位 primitive mixed 频率
消失（66A2 `hw` 原签名）⇒ `hist66 = a + b` 非负
整数势（`min a = 0`）、总质量
`= r^|J|·∑a + q^|I|·∑b ∈ q^|I|·ℕ + r^|J|·ℕ`、
小质量 orientation、边际读出。任意选位间隔。 -/
theorem additive_hist_of_prim_vanish67 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hw : ∀ k ∈ I, ∀ l ∈ J,
      ∀ u : Fin (q ^ (k.val + 1)), ∀ v : Fin (r ^ (l.val + 1)),
      ¬ q ∣ u.val → ¬ r ∣ v.val →
      ∑ x, ∑ y, (w x y : ℂ)
        * ζb ^ (u.val * q ^ (b - k.val - 1) * x.val)
        * ηc ^ (v.val * r ^ (c - l.val - 1) * y.val) = 0) :
    ∃ a : ({i // i ∈ I} → Fin q) → ℕ,
    ∃ bpot : ({j // j ∈ J} → Fin r) → ℕ,
      (∃ α0, a α0 = 0)
      ∧ (∀ α β, hist66 hq.pos hr.pos I J w α β = a α + bpot β)
      ∧ (∑ x, ∑ y, w x y)
          = r ^ J.card * (∑ α, a α) + q ^ I.card * (∑ β, bpot β)
      ∧ (∃ m n : ℕ, (∑ x, ∑ y, w x y)
          = q ^ I.card * m + r ^ J.card * n)
      ∧ ((∑ x, ∑ y, w x y) < q ^ I.card + r ^ J.card
          → (∀ α, a α = 0) ∨ (∀ β, bpot β = 0))
      ∧ ((∀ α α', (∑ β, hist66 hq.pos hr.pos I J w α β)
            = ∑ β, hist66 hq.pos hr.pos I J w α' β)
          → ∀ α, a α = 0)
      ∧ ((∀ β β', (∑ α, hist66 hq.pos hr.pos I J w α β)
            = ∑ α, hist66 hq.pos hr.pos I J w α β')
          → ∀ β β', bpot β = bpot β') := by
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  haveI : NeZero r := ⟨hr.pos.ne'⟩
  obtain ⟨a, bpot, hmin, hdecomp, hmass, horient, hmargq, hmargr⟩ :=
    additive_nat65 (hist66 hq.pos hr.pos I J w)
      (treeCond_of_prim_vanish66 hq hr I J w hζb hηc hw)
  rw [Fintype.card_coe, Fintype.card_coe] at hmass horient
  rw [mass_hist67 hq.pos hr.pos I J w] at hmass horient
  exact ⟨a, bpot, hmin, hdecomp, hmass,
    ⟨∑ β, bpot β, ∑ α, a α, by rw [hmass]; ring⟩,
    horient, hmargq, hmargr⟩

/-- **mask 版**：`w` 为 `S` 的 0/1 指示时总质量
`= S.card`，同组装结论（质量半群以 `S.card` 写）。 -/
theorem additive_mask_of_prim_vanish67 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (S : Finset (Fin (q ^ b) × Fin (r ^ c)))
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hw : ∀ k ∈ I, ∀ l ∈ J,
      ∀ u : Fin (q ^ (k.val + 1)), ∀ v : Fin (r ^ (l.val + 1)),
      ¬ q ∣ u.val → ¬ r ∣ v.val →
      ∑ x, ∑ y, ((if (x, y) ∈ S then 1 else 0 : ℕ) : ℂ)
        * ζb ^ (u.val * q ^ (b - k.val - 1) * x.val)
        * ηc ^ (v.val * r ^ (c - l.val - 1) * y.val) = 0) :
    ∃ a : ({i // i ∈ I} → Fin q) → ℕ,
    ∃ bpot : ({j // j ∈ J} → Fin r) → ℕ,
      (∃ α0, a α0 = 0)
      ∧ (∀ α β, hist66 hq.pos hr.pos I J
            (fun x y => if (x, y) ∈ S then 1 else 0) α β
          = a α + bpot β)
      ∧ S.card
          = r ^ J.card * (∑ α, a α) + q ^ I.card * (∑ β, bpot β)
      ∧ (∃ m n : ℕ, S.card = q ^ I.card * m + r ^ J.card * n)
      ∧ (S.card < q ^ I.card + r ^ J.card
          → (∀ α, a α = 0) ∨ (∀ β, bpot β = 0)) := by
  obtain ⟨a, bpot, hmin, hdecomp, hmass, hmem, horient, -, -⟩ :=
    additive_hist_of_prim_vanish67 hq hr I J
      (fun x y => if (x, y) ∈ S then 1 else 0) hζb hηc hw
  have hcard : (∑ x, ∑ y, (if (x, y) ∈ S then 1 else 0 : ℕ))
      = S.card := by
    calc (∑ x, ∑ y, (if (x, y) ∈ S then 1 else 0 : ℕ))
        = ∑ p : Fin (q ^ b) × Fin (r ^ c),
            (if p ∈ S then 1 else 0 : ℕ) :=
          (Fintype.sum_prod_type (fun p : Fin (q ^ b) × Fin (r ^ c) =>
            if p ∈ S then 1 else 0)).symm
      _ = S.card := by simp
  rw [hcard] at hmass hmem horient
  exact ⟨a, bpot, hmin, hdecomp, hmass, hmem, horient⟩

/-! ## 3. Galois/conductor source：单频种子 ⇒ 全 primitive 频率 -/

/-- 互素阶原始根之积为原始根（阶为乘积）。 -/
theorem primRoot_mul67 {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (hcop : Nat.Coprime m n) {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hη : IsPrimitiveRoot η n) :
    IsPrimitiveRoot (ζ * η) (m * n) := by
  refine ⟨?_, ?_⟩
  · rw [mul_pow, pow_mul ζ m n, hζ.pow_eq_one, one_pow,
      show m * n = n * m from Nat.mul_comm m n, pow_mul η n m,
      hη.pow_eq_one, one_pow, mul_one]
  · intro l hl
    have hmul : ζ ^ l * η ^ l = 1 := by
      rw [← mul_pow]; exact hl
    have h1 : ζ ^ l = (η ^ l)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    have h1' : η ^ l = (ζ ^ l)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hm_dvd : m ∣ l := by
      have h2 : ζ ^ (n * l) = 1 := by
        calc ζ ^ (n * l) = (ζ ^ l) ^ n := by
              rw [Nat.mul_comm n l, pow_mul]
          _ = ((η ^ l)⁻¹) ^ n := by rw [h1]
          _ = ((η ^ n) ^ l)⁻¹ := by
              rw [inv_pow, ← pow_mul, Nat.mul_comm l n, pow_mul]
          _ = 1 := by rw [hη.pow_eq_one, one_pow, inv_one]
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop
        (hζ.dvd_of_pow_eq_one _ h2)
    have hn_dvd : n ∣ l := by
      have h2 : η ^ (m * l) = 1 := by
        calc η ^ (m * l) = (η ^ l) ^ m := by
              rw [Nat.mul_comm m l, pow_mul]
          _ = ((ζ ^ l)⁻¹) ^ m := by rw [h1']
          _ = ((ζ ^ m) ^ l)⁻¹ := by
              rw [inv_pow, ← pow_mul, Nat.mul_comm l m, pow_mul]
          _ = 1 := by rw [hζ.pow_eq_one, one_pow, inv_one]
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop.symm
        (hη.dvd_of_pow_eq_one _ h2)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hm_dvd hn_dvd

/-- 指数模阶同余 ⇒ 原始根幂相等。 -/
theorem pow_modEq67 {ζ : ℂ} {M : ℕ} (h : ζ ^ M = 1)
    {a b : ℕ} (hab : a ≡ b [MOD M]) : ζ ^ a = ζ ^ b := by
  calc ζ ^ a = ζ ^ (a % M) := by
        simpa using (pow_mod66 h 1 a).symm
    _ = ζ ^ (b % M) := by rw [hab]
    _ = ζ ^ b := by simpa using pow_mod66 h 1 b


/-- 互素数模逆元存在（`u * s ≡ 1 [MOD N]`）。 -/
theorem exists_inv_modEq67 {s N : ℕ} (h : Nat.Coprime s N) :
    ∃ u, u * s ≡ 1 [MOD N] := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hs : s = 1 := by simpa using h
    exact ⟨1, by simp [hs]⟩
  haveI : NeZero N := ⟨hN⟩
  let u := (ZMod.unitOfCoprime s h)⁻¹
  refine ⟨(u : ZMod N).val, ?_⟩
  have hu : ((u : ZMod N).val : ZMod N) * (s : ZMod N) = 1 := by
    rw [ZMod.natCast_zmod_val]
    have h2 := congrArg (fun t : (ZMod N)ˣ => (t : ZMod N))
      (inv_mul_cancel u)
    simpa [u, ZMod.coe_unitOfCoprime] using h2
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact hu

set_option maxHeartbeats 800000 in
/-- **Galois 乘子步**：整数权重 Fourier 和在频率
`(U,V)` 消失 ⇒ 在一切 `(W·U, W·V)` 消失，
`W` 与全 conductor `q^b·r^c` 互素。证法：合并
原始根 `θ = ζb·ηc`（阶 `q^b r^c`），CRT 指数编码
`e(x,y) = s·r^c·(U x) + t·q^b·(V y)`
（`s r^c ≡ 1 [MOD q^b]`、`t q^b ≡ 1 [MOD r^c]`）
使 `θ^(e) = ζb^(U x) ηc^(V y)`，再用 65A2
`galois_vanish65` 共轭到 `θ^W`。 -/
theorem fourier_mul67 {q r b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c)) (U V W : ℕ)
    (hW : Nat.Coprime W (q ^ b * r ^ c))
    (h : ∑ x, ∑ y, (w x y : ℂ) * ζb ^ (U * x.val)
        * ηc ^ (V * y.val) = 0) :
    ∑ x, ∑ y, (w x y : ℂ) * ζb ^ ((W * U) * x.val)
        * ηc ^ ((W * V) * y.val) = 0 := by
  have hcop_qr : Nat.Coprime q r :=
    (Nat.coprime_primes hq hr).mpr hqr
  have hcop_pow : Nat.Coprime (q ^ b) (r ^ c) := hcop_qr.pow b c
  obtain ⟨s, hs⟩ := exists_inv_modEq67 hcop_pow.symm
  obtain ⟨t, ht⟩ := exists_inv_modEq67 hcop_pow
  -- hs : s * r^c ≡ 1 [MOD q^b]，ht : t * q^b ≡ 1 [MOD r^c]
  set θ : ℂ := ζb * ηc with hθdef
  have hθ : IsPrimitiveRoot θ (q ^ b * r ^ c) :=
    primRoot_mul67 (pow_pos hq.pos b) (pow_pos hr.pos c)
      hcop_pow hζb hηc
  have key : ∀ (A B : ℕ) (x : Fin (q ^ b)) (y : Fin (r ^ c)),
      θ ^ (s * r ^ c * (A * x.val) + t * q ^ b * (B * y.val))
        = ζb ^ (A * x.val) * ηc ^ (B * y.val) := by
    intro A B x y
    have heq_q : s * r ^ c * (A * x.val) + t * q ^ b * (B * y.val)
        ≡ A * x.val [MOD q ^ b] := by
      have h1 : s * r ^ c * (A * x.val) ≡ A * x.val [MOD q ^ b] := by
        have := hs.mul_right (A * x.val)
        rwa [one_mul] at this
      have h2 : t * q ^ b * (B * y.val) ≡ 0 [MOD q ^ b] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨t * (B * y.val), by ring⟩
      simpa using h1.add h2
    have heq_r : s * r ^ c * (A * x.val) + t * q ^ b * (B * y.val)
        ≡ B * y.val [MOD r ^ c] := by
      have h1 : s * r ^ c * (A * x.val) ≡ 0 [MOD r ^ c] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨s * (A * x.val), by ring⟩
      have h2 : t * q ^ b * (B * y.val) ≡ B * y.val [MOD r ^ c] := by
        have := ht.mul_right (B * y.val)
        rwa [one_mul] at this
      simpa using h1.add h2
    rw [hθdef, mul_pow, pow_modEq67 hζb.pow_eq_one heq_q,
      pow_modEq67 hηc.pow_eq_one heq_r]
  set e : Fin (q ^ b) × Fin (r ^ c) → ℕ :=
    fun p => s * r ^ c * (U * p.1.val) + t * q ^ b * (V * p.2.val)
    with hedef
  have hseed : ∑ p, ((w p.1 p.2 : ℤ) : ℂ) * θ ^ (e p) = 0 := by
    rw [Fintype.sum_prod_type]
    rw [← h]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hedef]
    simp only []
    rw [key U V x y]
    push_cast
    ring
  have hgal := galois_vanish65
    (mul_pos (pow_pos hq.pos b) (pow_pos hr.pos c)) hθ
    (fun p => (w p.1 p.2 : ℤ)) e hseed hW
  calc ∑ x, ∑ y, (w x y : ℂ) * ζb ^ ((W * U) * x.val)
          * ηc ^ ((W * V) * y.val)
      = ∑ p, ((w p.1 p.2 : ℤ) : ℂ) * (θ ^ W) ^ (e p) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        have hexp : W * e (x, y)
            = s * r ^ c * ((W * U) * x.val)
              + t * q ^ b * ((W * V) * y.val) := by
          rw [hedef]; simp only []; ring
        rw [← pow_mul, hexp, key (W * U) (W * V) x y]
        push_cast
        ring
    _ = 0 := hgal


set_option maxHeartbeats 800000 in
/-- **单频种子 ⇒ 全 primitive 消失**：`q ≠ r` 时，
每选位 `(k,l)` 一个 primitive 种子频率消失即得
66A2 的 `hw` 全形。乘子 `W` 由 CRT 取
`W ≡ u·u₀⁻¹ [MOD q^(k+1)]`、`W ≡ v·v₀⁻¹ [MOD r^(l+1)]`，
故 `W` 与 `q^b r^c` 互素（conductor 恰
`q^(k+1) r^(l+1)`），`fourier_mul67` 共轭种子到
目标频率，指数模 `q^b`/`r^c` 约化。 -/
theorem prim_vanish_of_seed67 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hseed : ∀ k ∈ I, ∀ l ∈ J,
      ∃ u0 : Fin (q ^ (k.val + 1)), ∃ v0 : Fin (r ^ (l.val + 1)),
      ¬ q ∣ u0.val ∧ ¬ r ∣ v0.val ∧
      ∑ x, ∑ y, (w x y : ℂ)
        * ζb ^ (u0.val * q ^ (b - k.val - 1) * x.val)
        * ηc ^ (v0.val * r ^ (c - l.val - 1) * y.val) = 0) :
    ∀ k ∈ I, ∀ l ∈ J,
      ∀ u : Fin (q ^ (k.val + 1)), ∀ v : Fin (r ^ (l.val + 1)),
      ¬ q ∣ u.val → ¬ r ∣ v.val →
      ∑ x, ∑ y, (w x y : ℂ)
        * ζb ^ (u.val * q ^ (b - k.val - 1) * x.val)
        * ηc ^ (v.val * r ^ (c - l.val - 1) * y.val) = 0 := by
  intro k hk l hl u v hu hv
  obtain ⟨u0, v0, hu0, hv0, hsum0⟩ := hseed k hk l hl
  have hcop : ∀ {p : ℕ} (hp : p.Prime) {a e : ℕ},
      ¬ p ∣ a → Nat.Coprime a (p ^ (e + 1)) := by
    intro p hp a e ha
    exact (Nat.coprime_pow_right_iff (Nat.succ_pos e) a p).mpr
      (hp.coprime_iff_not_dvd.mpr ha).symm
  obtain ⟨u0inv, hu0inv⟩ :=
    exists_inv_modEq67 (hcop hq hu0)
  obtain ⟨v0inv, hv0inv⟩ :=
    exists_inv_modEq67 (hcop hr hv0)
  set a : ℕ := u.val * u0inv with hadef
  set bb : ℕ := v.val * v0inv with hbdef
  have hcop_a : Nat.Coprime a (q ^ (k.val + 1)) :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop hq hu,
      Nat.coprime_of_mul_modEq_one u0.val hu0inv⟩
  have hcop_bb : Nat.Coprime bb (r ^ (l.val + 1)) :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop hr hv,
      Nat.coprime_of_mul_modEq_one v0.val hv0inv⟩
  have hcop_kl : Nat.Coprime (q ^ (k.val + 1)) (r ^ (l.val + 1)) :=
    ((Nat.coprime_primes hq hr).mpr hqr).pow _ _
  obtain ⟨W, hWa, hWbb⟩ := Nat.chineseRemainder hcop_kl a bb
  have hWcop_q : Nat.Coprime W (q ^ (k.val + 1)) := by
    obtain ⟨ainv, hainv⟩ := exists_inv_modEq67 hcop_a
    apply Nat.coprime_of_mul_modEq_one ainv
    calc W * ainv ≡ a * ainv [MOD q ^ (k.val + 1)] :=
          hWa.mul_right ainv
      _ = ainv * a := mul_comm a ainv
      _ ≡ 1 [MOD q ^ (k.val + 1)] := hainv
  have hWcop_r : Nat.Coprime W (r ^ (l.val + 1)) := by
    obtain ⟨binv, hbinv⟩ := exists_inv_modEq67 hcop_bb
    apply Nat.coprime_of_mul_modEq_one binv
    calc W * binv ≡ bb * binv [MOD r ^ (l.val + 1)] :=
          hWbb.mul_right binv
      _ = binv * bb := mul_comm bb binv
      _ ≡ 1 [MOD r ^ (l.val + 1)] := hbinv
  have hWcop : Nat.Coprime W (q ^ b * r ^ c) :=
    ((hWcop_q.coprime_dvd_right
        (dvd_pow_self q (Nat.succ_ne_zero k.val))).pow_right b).mul_right
      ((hWcop_r.coprime_dvd_right
        (dvd_pow_self r (Nat.succ_ne_zero l.val))).pow_right c)
  -- W * u0 ≡ u [MOD q^(k+1)]，W * v0 ≡ v [MOD r^(l+1)]
  have hWu0 : W * u0.val ≡ u.val [MOD q ^ (k.val + 1)] := by
    calc W * u0.val ≡ a * u0.val [MOD q ^ (k.val + 1)] :=
          hWa.mul_right u0.val
      _ = u.val * (u0inv * u0.val) := by rw [hadef]; ring
      _ ≡ u.val * 1 [MOD q ^ (k.val + 1)] :=
          Nat.ModEq.mul_left u.val hu0inv
      _ = u.val := mul_one u.val
  have hWv0 : W * v0.val ≡ v.val [MOD r ^ (l.val + 1)] := by
    calc W * v0.val ≡ bb * v0.val [MOD r ^ (l.val + 1)] :=
          hWbb.mul_right v0.val
      _ = v.val * (v0inv * v0.val) := by rw [hbdef]; ring
      _ ≡ v.val * 1 [MOD r ^ (l.val + 1)] :=
          Nat.ModEq.mul_left v.val hv0inv
      _ = v.val := mul_one v.val
  -- 种子和改写为 fourier_mul67 的 (U,V) 形
  have hseed' : ∑ x, ∑ y, (w x y : ℂ)
        * ζb ^ ((u0.val * q ^ (b - k.val - 1)) * x.val)
        * ηc ^ ((v0.val * r ^ (c - l.val - 1)) * y.val) = 0 :=
    hsum0
  have hmul := fourier_mul67 hq hr hqr w hζb hηc
    (u0.val * q ^ (b - k.val - 1)) (v0.val * r ^ (c - l.val - 1))
    W hWcop hseed'
  rw [← hmul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hexp_q : (W * (u0.val * q ^ (b - k.val - 1))) * x.val
      ≡ u.val * q ^ (b - k.val - 1) * x.val [MOD q ^ b] := by
    have h1 := (hWu0.mul_right' (q ^ (b - k.val - 1))).mul_right x.val
    rw [← pow_add, show k.val + 1 + (b - k.val - 1) = b from by
      have := k.isLt; omega] at h1
    convert h1 using 2 <;> ring
  have hexp_r : (W * (v0.val * r ^ (c - l.val - 1))) * y.val
      ≡ v.val * r ^ (c - l.val - 1) * y.val [MOD r ^ c] := by
    have h1 := (hWv0.mul_right' (r ^ (c - l.val - 1))).mul_right y.val
    rw [← pow_add, show l.val + 1 + (c - l.val - 1) = c from by
      have := l.isLt; omega] at h1
    convert h1 using 2 <;> ring
  rw [pow_modEq67 hζb.pow_eq_one hexp_q,
    pow_modEq67 hηc.pow_eq_one hexp_r]

/-- **seed 版主组装**：每选位单频种子消失
（显式假设，来源见文件头残余）⇒ 与
`additive_hist_of_prim_vanish67` 相同结论。 -/
theorem additive_hist_of_seed67 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hseed : ∀ k ∈ I, ∀ l ∈ J,
      ∃ u0 : Fin (q ^ (k.val + 1)), ∃ v0 : Fin (r ^ (l.val + 1)),
      ¬ q ∣ u0.val ∧ ¬ r ∣ v0.val ∧
      ∑ x, ∑ y, (w x y : ℂ)
        * ζb ^ (u0.val * q ^ (b - k.val - 1) * x.val)
        * ηc ^ (v0.val * r ^ (c - l.val - 1) * y.val) = 0) :
    ∃ a : ({i // i ∈ I} → Fin q) → ℕ,
    ∃ bpot : ({j // j ∈ J} → Fin r) → ℕ,
      (∃ α0, a α0 = 0)
      ∧ (∀ α β, hist66 hq.pos hr.pos I J w α β = a α + bpot β)
      ∧ (∑ x, ∑ y, w x y)
          = r ^ J.card * (∑ α, a α) + q ^ I.card * (∑ β, bpot β)
      ∧ (∃ m n : ℕ, (∑ x, ∑ y, w x y)
          = q ^ I.card * m + r ^ J.card * n)
      ∧ ((∑ x, ∑ y, w x y) < q ^ I.card + r ^ J.card
          → (∀ α, a α = 0) ∨ (∀ β, bpot β = 0))
      ∧ ((∀ α α', (∑ β, hist66 hq.pos hr.pos I J w α β)
            = ∑ β, hist66 hq.pos hr.pos I J w α' β)
          → ∀ α, a α = 0)
      ∧ ((∀ β β', (∑ α, hist66 hq.pos hr.pos I J w α β)
            = ∑ α, hist66 hq.pos hr.pos I J w α β')
          → ∀ β β', bpot β = bpot β') :=
  additive_hist_of_prim_vanish67 hq hr I J w hζb hηc
    (prim_vanish_of_seed67 hq hr hqr I J w hζb hηc hseed)

/-! ## 4. 回归例（真调用主组装）与公理检查 -/

/-- 回归：`q=2, r=3, b=c=1`，全选位，零权重。
真调用 `additive_hist_of_prim_vanish67`
（经 66A2 TreeCond + 65E additive_nat65）。 -/
theorem example67 :
    ∃ a : ({i // i ∈ (Finset.univ : Finset (Fin 1))} → Fin 2) → ℕ,
    ∃ bpot : ({j // j ∈ (Finset.univ : Finset (Fin 1))} → Fin 3) → ℕ,
      (∀ α β, hist66 (by norm_num) (by norm_num)
          Finset.univ Finset.univ (fun _ _ => 0) α β
        = a α + bpot β)
      ∧ (0 : ℕ) = 3 ^ 1 * (∑ α, a α) + 2 ^ 1 * (∑ β, bpot β) := by
  have hζ : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / 2)) (2 ^ 1) := by
    simpa using Complex.isPrimitiveRoot_exp 2 (by norm_num)
  have hη : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / 3)) (3 ^ 1) := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨a, bpot, -, hdecomp, hmass, -, -, -, -⟩ :=
    additive_hist_of_prim_vanish67 (by norm_num : Nat.Prime 2)
      (by norm_num : Nat.Prime 3)
      Finset.univ Finset.univ (fun _ _ => 0) hζ hη (by simp)
  refine ⟨a, bpot, hdecomp, ?_⟩
  simpa only [Finset.sum_const_zero, Finset.card_univ,
    Fintype.card_fin] using hmass

#check @mass_hist67
#check @additive_hist_of_prim_vanish67
#check @additive_mask_of_prim_vanish67
#check @fourier_mul67
#check @prim_vanish_of_seed67
#check @additive_hist_of_seed67
#print axioms mass_hist67
#print axioms additive_hist_of_prim_vanish67
#print axioms additive_mask_of_prim_vanish67
#print axioms primRoot_mul67
#print axioms fourier_mul67
#print axioms prim_vanish_of_seed67
#print axioms additive_hist_of_seed67
#print axioms example67


end PaqBRC.SquareBatch67A2
