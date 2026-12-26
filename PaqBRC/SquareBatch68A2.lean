module

public import PaqBRC.SquareBatch67A2

@[expose] public section

/-!
# batch68 项 A2：actual source of I,J and primitive seeds

派单 batch68 A 节 A2。基线 batch67 合并后： `SquareBatch67A2` 已有 mass assembly
（`additive_hist_of_prim_vanish67`）、单频种子 ⇒ 全 primitive 消失（`prim_vanish_of_seed67`，Galois 共轭 + CRT
乘子）与 seed 版组装 （`additive_hist_of_seed67`）；`I J` 与每选位种子消失 在 67 是显式假设，文件头残余明说来源桥未给。 本文件推进 actual
source 的可真证部分，不改原签名、 不 assert global source：

## 真证内容 1. **relative coefficient grouping on Galois unit-invariant actual Fourier graph**
（§1）：整权重按指数模 conductor 分组 `groupCoeff68`，Fourier 和只依赖分组系数 （`fourier_eq_grouped68` /
`fourier_eq_of_groupCoeff_eq68`），分组和在 unit 共轭下消失不变（`grouped_galois_vanish68`， 65A2
`galois_vanish65`）；actual 频率图上消失 沿 unit 乘子双向不变（`vanish_iff_unit_mul68`， 67 `fourier_mul67` +
模逆元）；同一选位任意两个 primitive 种子消失等价（`seed_vanish_iff68`）， 故种子选择无关。 2. **actual profile 与矩形消费者**（§2）：
`profile68` = 存在 primitive 种子消失的选位对 `(k,l)` 的实际集合（由 `w ζb ηc` 字面构造， 非假设打包）；`(k,l) ∈ profile68` ⇔
该选位全部 primitive 频率消失。67 组装需要的是矩形 `I × J ⊆ profile68`（`additive_of_rectangle_profile68` 真调用 67
seed 组装）。profile 一般不是矩形 （`profile_not_rectangle68` 有限反例形状）， 这正是 rank/profiles 纸面缺口的精确位置： 由谱对推出
profile 含大矩形（或等价的 rank/selected-profile 输入）不在本文件声称。 3. **common SINGLE mark selector on every H
fiber** （§3）：每条 H fiber 给出 mark 集 `M h ⊆ Fin n`， 总缺失 `∑ h, (n - |M h|) < n` ⇒ 存在单个 common mark
属于每条 fiber（计数证法，非仅 global pure mark 假设）；selector 形与 antitone 链形。 4. **explicit q target
predecessor/child multiplicities**（§4）：66A2 `fiber66` 的 predecessor 表 = 其 `q·r` 个 child 表之和
（`fiber66_eq_sum_children68`，child 索引 `a + s·q^(k+1)` 字面构造）；fiber 总质量守恒； 均匀权重时 predecessor 重数恰
`q^(b-k-1)·r^(c-l-1)`。 5. **column gauge cancellation + reciprocal phase erase**（§5）：gauge
相位与其倒数在列内积中 精确消去；`ζ^N = 1` 时 `conj (ζ^e) = (ζ^e)⁻¹` 且 `ζ^e · conj (ζ^e) = 1`（正确倒数相位， 非形式占位）。 6.
**digit carry lemma + exact matrix Gram consumer**（§6）：`x + q^i` 的 digit 进位公式 （本位 `(d+1) % q`、进位
`(d+1)/q` 入高位）； Gram 条目精确公式与 column gauge 下 Gram 不变。

## 精确残余（纸稿缺口，未伪造、不打包） * **profile 矩形 / rank 输入**：由原始谱对/CM 切片 推出 `profile68` 含所需矩形 `I × J`（等价地
selected profile 的 rank 输入）仍是上游桥； 本文件只消费显式矩形假设并形式化登记非矩形 形状，不 assert global source。 * **common
mark 的 Fourier 输入**：§3 的 `M h` 与缺失界是显式输入；由 actual H fiber 的 Fourier/rank 数据推出缺失界（common-pivot §2
的 rank 步）未在此声称。 * **P_q/P_r/F b+c induction**：未写——纸稿 induction 步（压缩 `ν_Q/ν_R` 与 gauge 组装） 在本地无
research 原文可核对原 statement， 按派单「只在能真证时写、不改原 statement」 暂缓；本文件供其所需的 grouping/selector/ child
重数/gauge/carry/Gram 部件。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch68A2

open Finset
open scoped Matrix

open PaqBRC.SquareBatch65A2 PaqBRC.SquareBatch65E
  PaqBRC.SquareBatch66A2 PaqBRC.SquareBatch67A2

/-! ## 1. relative coefficient grouping 与 Galois unit 不变图 -/

/-- **分组系数**：整权重 `a` 按指数 `e i` 模 conductor `N` 的余数分组求和。 -/
def groupCoeff68 {ι : Type*} [Fintype ι] (N : ℕ)
    (a : ι → ℤ) (e : ι → ℕ) (t : Fin N) : ℤ :=
  ∑ i, if e i % N = t.val then a i else 0

/-- **Fourier 和只依赖分组系数**：`θ^N = 1` 时 `∑ i, a i · θ^(e i) = ∑ t, G t · θ^t`， `G = groupCoeff68 N a
e`。 -/
theorem fourier_eq_grouped68 {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) {θ : ℂ} (hθ : θ ^ N = 1)
    (a : ι → ℤ) (e : ι → ℕ) :
    (∑ i, (a i : ℂ) * θ ^ (e i))
      = ∑ t : Fin N, (groupCoeff68 N a e t : ℂ) * θ ^ t.val := by
  calc (∑ i, (a i : ℂ) * θ ^ (e i))
      = ∑ i, ∑ t : Fin N,
          if e i % N = t.val then (a i : ℂ) * θ ^ t.val else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single ⟨e i % N, Nat.mod_lt _ hN⟩]
        · rw [ite_eq_left rfl, pow_modEq67 hθ (Nat.mod_modEq (e i) N)]
        · intro t _ ht
          have hne : ¬ (e i % N = t.val) := by
            intro h
            exact ht (Fin.ext h.symm)
          rw [ite_eq_right hne]
        · simp
    _ = ∑ t : Fin N, ∑ i,
          if e i % N = t.val then (a i : ℂ) * θ ^ t.val else 0 :=
        Finset.sum_comm
    _ = ∑ t : Fin N, (groupCoeff68 N a e t : ℂ) * θ ^ t.val := by
        apply Finset.sum_congr rfl
        intro t _
        rw [groupCoeff68, Int.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : e i % N = t.val <;> simp [h]

/-- **relative grouping**：两组整权重/指数若分组 系数逐余数相等，则一切 `θ`（`θ^N = 1`，含全部 Galois 共轭 `θ^w`）处 Fourier
和相等。相对系数 只通过分组进入 Fourier 图。 -/
theorem fourier_eq_of_groupCoeff_eq68 {ι κ : Type*}
    [Fintype ι] [Fintype κ] {N : ℕ} (hN : 0 < N)
    {θ : ℂ} (hθ : θ ^ N = 1)
    (a : ι → ℤ) (e : ι → ℕ) (a' : κ → ℤ) (e' : κ → ℕ)
    (hG : ∀ t : Fin N, groupCoeff68 N a e t
      = groupCoeff68 N a' e' t) :
    (∑ i, (a i : ℂ) * θ ^ (e i))
      = ∑ j, (a' j : ℂ) * θ ^ (e' j) := by
  rw [fourier_eq_grouped68 hN hθ a e,
    fourier_eq_grouped68 hN hθ a' e']
  exact Finset.sum_congr rfl (fun t _ => by rw [hG t])

/-- **分组和 unit 不变**：分组 Fourier 和在 primitive `θ` 处消失 ⇒ 在一切 unit 共轭 `θ^w` （`w` 与 conductor 互素）处消失。65A2
`galois_vanish65` 作用于分组系数本身。 -/
theorem grouped_galois_vanish68 {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) {θ : ℂ}
    (hθ : IsPrimitiveRoot θ N) (a : ι → ℤ) (e : ι → ℕ)
    (h : ∑ t : Fin N, (groupCoeff68 N a e t : ℂ) * θ ^ t.val = 0)
    {w : ℕ} (hw : Nat.Coprime w N) :
    ∑ t : Fin N, (groupCoeff68 N a e t : ℂ) * (θ ^ w) ^ t.val = 0 :=
  galois_vanish65 hN hθ (groupCoeff68 N a e) (fun t => t.val) h hw

/-- **actual Fourier 图 unit 不变（双向）**：原始权重 Fourier 和在频率 `(U,V)` 消失 ⇔ 在 unit 乘子 `(W·U, W·V)` 消失（`W` 与全
conductor `q^b·r^c` 互素）。正向 67 `fourier_mul67`， 反向用模逆元乘子回到原频率。 -/
theorem vanish_iff_unit_mul68 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c)) (U V W : ℕ)
    (hW : Nat.Coprime W (q ^ b * r ^ c)) :
    (∑ x, ∑ y, (w x y : ℂ) * ζb ^ (U * x.val)
        * ηc ^ (V * y.val) = 0)
      ↔ (∑ x, ∑ y, (w x y : ℂ) * ζb ^ ((W * U) * x.val)
        * ηc ^ ((W * V) * y.val) = 0) := by
  constructor
  · intro h
    exact fourier_mul67 hq hr hqr w hζb hηc U V W hW h
  · intro h
    obtain ⟨W', hW'⟩ := exists_inv_modEq67 hW
    -- hW' : W' * W ≡ 1 [MOD q^b * r^c]
    have hW'cop : Nat.Coprime W' (q ^ b * r ^ c) :=
      Nat.coprime_of_mul_modEq_one W hW'
    have hback := fourier_mul67 hq hr hqr w hζb hηc
      (W * U) (W * V) W' hW'cop h
    rw [← hback]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hW'q : W' * W ≡ 1 [MOD q ^ b] :=
      Nat.ModEq.of_dvd (dvd_mul_right _ _) hW'
    have hW'r : W' * W ≡ 1 [MOD r ^ c] :=
      Nat.ModEq.of_dvd (dvd_mul_left _ _) hW'
    have hexp_q : (W' * (W * U)) * x.val ≡ U * x.val [MOD q ^ b] := by
      calc (W' * (W * U)) * x.val = (W' * W) * (U * x.val) := by ring
        _ ≡ 1 * (U * x.val) [MOD q ^ b] := hW'q.mul_right _
        _ = U * x.val := one_mul _
    have hexp_r : (W' * (W * V)) * y.val ≡ V * y.val [MOD r ^ c] := by
      calc (W' * (W * V)) * y.val = (W' * W) * (V * y.val) := by ring
        _ ≡ 1 * (V * y.val) [MOD r ^ c] := hW'r.mul_right _
        _ = V * y.val := one_mul _
    rw [pow_modEq67 hζb.pow_eq_one hexp_q,
      pow_modEq67 hηc.pow_eq_one hexp_r]

/-! ## 2. actual profile：种子消失选位集与矩形消费者 -/

/-- **选位种子消失（字面定义）**：选位 `(k,l)` 存在 primitive 种子频率 `(u₀,v₀)` 使原始 Fourier 和 为零。这正是 67 `hseed`
的逐选位形状，未打包 任何未证目标——它是由 `w ζb ηc` 判定的性质。 -/
def seedVanishAt68 {q r b c : ℕ}
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) (ζb ηc : ℂ)
    (k : Fin b) (l : Fin c) : Prop :=
  ∃ u0 : Fin (q ^ (k.val + 1)), ∃ v0 : Fin (r ^ (l.val + 1)),
    ¬ q ∣ u0.val ∧ ¬ r ∣ v0.val ∧
    ∑ x, ∑ y, (w x y : ℂ)
      * ζb ^ (u0.val * q ^ (b - k.val - 1) * x.val)
      * ηc ^ (v0.val * r ^ (c - l.val - 1) * y.val) = 0

/-- **种子选择无关**：选位 `(k,l)` 任一 primitive 频率消失 ⇔ 存在 primitive 种子消失 （`seedVanishAt68`）。反向即 67
`prim_vanish_of_seed67` 在单点选位集上的特化。 -/
theorem seed_vanish_iff68 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (k : Fin b) (l : Fin c)
    (u : Fin (q ^ (k.val + 1))) (v : Fin (r ^ (l.val + 1)))
    (hu : ¬ q ∣ u.val) (hv : ¬ r ∣ v.val) :
    (∑ x, ∑ y, (w x y : ℂ)
        * ζb ^ (u.val * q ^ (b - k.val - 1) * x.val)
        * ηc ^ (v.val * r ^ (c - l.val - 1) * y.val) = 0)
      ↔ seedVanishAt68 w ζb ηc k l := by
  constructor
  · intro h
    exact ⟨u, v, hu, hv, h⟩
  · intro h
    exact prim_vanish_of_seed67 hq hr hqr {k} {l} w hζb hηc
      (fun k' hk' l' hl' => by
        rw [Finset.mem_singleton] at hk' hl'
        subst hk'; subst hl'
        exact h)
      k (Finset.mem_singleton_self k) l (Finset.mem_singleton_self l)
      u v hu hv

/-- **actual profile**：存在 primitive 种子消失的 全部选位对，由原始数据字面构造的有限集。 -/
noncomputable def profile68 {q r b c : ℕ}
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) (ζb ηc : ℂ) :
    Finset (Fin b × Fin c) := by
  classical
  exact Finset.univ.filter
    (fun p => seedVanishAt68 w ζb ηc p.1 p.2)

theorem mem_profile68 {q r b c : ℕ}
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) (ζb ηc : ℂ)
    (k : Fin b) (l : Fin c) :
    (k, l) ∈ profile68 w ζb ηc ↔ seedVanishAt68 w ζb ηc k l := by
  classical
  simp [profile68]

/-- **profile 成员 ⇔ 全 primitive 消失**：`(k,l)` 在 actual profile 中 iff 该选位每个 primitive 频率 Fourier
和为零（66A2 `hw` 的逐选位形状）。 -/
theorem mem_profile_iff_all_prim68 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (k : Fin b) (l : Fin c) :
    (k, l) ∈ profile68 w ζb ηc
      ↔ ∀ u : Fin (q ^ (k.val + 1)),
        ∀ v : Fin (r ^ (l.val + 1)),
        ¬ q ∣ u.val → ¬ r ∣ v.val →
        ∑ x, ∑ y, (w x y : ℂ)
          * ζb ^ (u.val * q ^ (b - k.val - 1) * x.val)
          * ηc ^ (v.val * r ^ (c - l.val - 1) * y.val) = 0 := by
  rw [mem_profile68]
  constructor
  · intro h u v hu hv
    exact (seed_vanish_iff68 hq hr hqr w hζb hηc k l u v hu hv).mpr h
  · intro h
    -- 取种子 u₀ = v₀ = 1（q, r 素数故不整除 1）
    have hq1 : 1 < q ^ (k.val + 1) :=
      lt_of_lt_of_le hq.one_lt (by
        simpa using Nat.pow_le_pow_right hq.pos
          (Nat.le_add_left 1 k.val))
    have hr1 : 1 < r ^ (l.val + 1) :=
      lt_of_lt_of_le hr.one_lt (by
        simpa using Nat.pow_le_pow_right hr.pos
          (Nat.le_add_left 1 l.val))
    have hu1 : ¬ q ∣ (⟨1, hq1⟩ : Fin (q ^ (k.val + 1))).val := by
      intro hd
      have hd1 : q ∣ 1 := hd
      have h1 := Nat.dvd_one.mp hd1
      have h2 := hq.one_lt
      omega
    have hv1 : ¬ r ∣ (⟨1, hr1⟩ : Fin (r ^ (l.val + 1))).val := by
      intro hd
      have hd1 : r ∣ 1 := hd
      have h1 := Nat.dvd_one.mp hd1
      have h2 := hr.one_lt
      omega
    exact ⟨⟨1, hq1⟩, ⟨1, hr1⟩, hu1, hv1, h ⟨1, hq1⟩ ⟨1, hr1⟩ hu1 hv1⟩

/-- **矩形消费者**：actual profile 含矩形 `I × J` （显式假设，来源见文件头残余）⇒ 67 seed 组装 的全部结论（势分解/质量半群/orientation/边际）。
真调用 `additive_hist_of_seed67`。 -/
theorem additive_of_rectangle_profile68 {q r b c : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (I : Finset (Fin b)) (J : Finset (Fin c))
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    {ζb ηc : ℂ} (hζb : IsPrimitiveRoot ζb (q ^ b))
    (hηc : IsPrimitiveRoot ηc (r ^ c))
    (hrect : ∀ k ∈ I, ∀ l ∈ J, (k, l) ∈ profile68 w ζb ηc) :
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
  additive_hist_of_seed67 hq hr hqr I J w hζb hηc
    (fun k hk l hl =>
      (mem_profile68 w ζb ηc k l).mp (hrect k hk l hl))

/-- **profile 一般非矩形（缺口形状登记）**：选位对集 的两个投影都满，并不推出它含全矩形。故 「profile 投影满 ⇒ 可取 I,J 为投影」为假形状， rank/profile
输入必须真供矩形（或等价信息）， 不能由投影基数替代。此例只是集合形状， 不声称 Fourier 实现。 -/
theorem profile_not_rectangle68 :
    ∃ P : Finset (Fin 2 × Fin 2),
      P.image Prod.fst = Finset.univ
      ∧ P.image Prod.snd = Finset.univ
      ∧ ¬ (∀ k l : Fin 2, (k, l) ∈ P) := by
  refine ⟨{(0, 1), (1, 0)}, by decide, by decide, ?_⟩
  decide

/-! ## 3. common SINGLE mark selector on every H fiber -/

/-- **common mark 计数定理**：每条 H fiber `h` 给出 mark 集 `M h ⊆ Fin n`；总缺失 `∑ h, (n - |M h|) < n` ⇒ 存在单个
mark `m` 属于每条 fiber。证法：若无 common mark， `Fin n` 被各 fiber 补集覆盖，基数矛盾。 这是 selector 接口的显式输入形：缺失界须由
actual Fourier/rank 数据供（见文件头残余）， 不在此假设 global pure mark。 -/
theorem commonMark_of_missing_lt68 {H : Type*} [Fintype H]
    {n : ℕ} (M : H → Finset (Fin n))
    (hmiss : (∑ h, (n - (M h).card)) < n) :
    ∃ m : Fin n, ∀ h, m ∈ M h := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin n))
      ⊆ Finset.univ.biUnion (fun h => (M h)ᶜ) := by
    intro m _
    obtain ⟨h, hh⟩ := hcon m
    exact Finset.mem_biUnion.mpr
      ⟨h, Finset.mem_univ h, Finset.mem_compl.mpr hh⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hle := Finset.card_biUnion_le
    (s := (Finset.univ : Finset H)) (t := fun h => (M h)ᶜ)
  have hcompl : ∀ h : H, ((M h)ᶜ).card = n - (M h).card := by
    intro h
    rw [Finset.card_compl, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun h _ => hcompl h)] at hle
  omega

/-- **selector 形**：缺失界 ⇒ 存在常值 selector， 每条 H fiber 选出的都是同一个 common mark。 -/
theorem commonSelector_of_missing_lt68 {H : Type*} [Fintype H]
    {n : ℕ} (M : H → Finset (Fin n))
    (hmiss : (∑ h, (n - (M h).card)) < n) :
    ∃ sel : H → Fin n, ∃ m : Fin n,
      ∀ h, sel h = m ∧ m ∈ M h := by
  obtain ⟨m, hm⟩ := commonMark_of_missing_lt68 M hmiss
  exact ⟨fun _ => m, m, fun h => ⟨rfl, hm h⟩⟩

/-- **antitone 链形**：mark 集沿 fiber 链单调递减 且末端非空 ⇒ common mark（末端任一 mark 属于每条 fiber）。 -/
theorem commonMark_of_antitone68 {n t : ℕ}
    (M : Fin (t + 1) → Finset (Fin n))
    (hanti : ∀ i j : Fin (t + 1), i ≤ j → M j ⊆ M i)
    (hne : (M (Fin.last t)).Nonempty) :
    ∃ m : Fin n, ∀ i, m ∈ M i := by
  obtain ⟨m, hm⟩ := hne
  exact ⟨m, fun i => hanti i (Fin.last t) (Fin.le_last i) hm⟩

/-- **缺失界的逐 fiber 充分形**：fiber 数 `|H|` 满足 `|H| · d < n` 且每条 fiber 至多缺 `d` 个 mark ⇒ common mark。 -/
theorem commonMark_of_each_missing_le68 {H : Type*} [Fintype H]
    {n d : ℕ} (M : H → Finset (Fin n))
    (hd : ∀ h, n - (M h).card ≤ d)
    (hbound : Fintype.card H * d < n) :
    ∃ m : Fin n, ∀ h, m ∈ M h := by
  apply commonMark_of_missing_lt68 M
  calc (∑ h, (n - (M h).card)) ≤ ∑ _h : H, d :=
        Finset.sum_le_sum (fun h _ => hd h)
    _ = Fintype.card H * d := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ < n := hbound

/-! ## 4. explicit q target predecessor/child multiplicities -/

/-- **child 索引**：predecessor `a : Fin (q^(k+1))` 的第 `s` 个 child `a + s·q^(k+1) : Fin (q^(k+2))`，
字面构造（`s` 即第 `k+1` 位 digit）。 -/
def childIdx68 {q k : ℕ} (_hq : 0 < q)
    (a : Fin (q ^ (k + 1))) (s : Fin q) : Fin (q ^ (k + 1 + 1)) :=
  ⟨a.val + s.val * q ^ (k + 1), by
    calc a.val + s.val * q ^ (k + 1)
        < q ^ (k + 1) + s.val * q ^ (k + 1) :=
          Nat.add_lt_add_right a.isLt _
      _ = (s.val + 1) * q ^ (k + 1) := by ring
      _ ≤ q * q ^ (k + 1) := Nat.mul_le_mul_right _ s.isLt
      _ = q ^ (k + 1 + 1) := (pow_succ' q (k + 1)).symm⟩

theorem childIdx68_val {q k : ℕ} (_hq : 0 < q)
    (a : Fin (q ^ (k + 1))) (s : Fin q) :
    (childIdx68 _hq a s).val = a.val + s.val * q ^ (k + 1) := rfl

/-- **predecessor/child 模分解**： `x % q^(k+2) = x % q^(k+1) + digit_{k+1}(x)·q^(k+1)` （66A2
`prefix_succ_val66` 的字面读出）。 -/
theorem mod_succ68 {q b : ℕ} (hq : 0 < q) (k : ℕ)
    (x : Fin (q ^ b)) :
    x.val % q ^ (k + 1 + 1)
      = x.val % q ^ (k + 1)
        + (digit66 q (k + 1) hq x).val * q ^ (k + 1) := by
  have h := prefix_succ_val66 hq (k + 1) x
  rwa [prefix66_val, prefix66_val] at h

/-- **child 决定 predecessor 与 digit**： `x % q^(k+2) = a + s·q^(k+1)`（`a < q^(k+1)`、 `s < q`）⇒ `x %
q^(k+1) = a` 且 `s = digit_{k+1}(x)`。 -/
theorem parent_digit_of_child68 {q b : ℕ} (hq : 0 < q)
    (k : ℕ) (x : Fin (q ^ b)) (a : Fin (q ^ (k + 1)))
    (s : Fin q)
    (h : x.val % q ^ (k + 1 + 1) = (childIdx68 hq a s).val) :
    x.val % q ^ (k + 1) = a.val
      ∧ s = digit66 q (k + 1) hq x := by
  rw [childIdx68_val, mod_succ68 hq k x] at h
  have hpar : x.val % q ^ (k + 1) = a.val := by
    have h1 : (x.val % q ^ (k + 1)
        + (digit66 q (k + 1) hq x).val * q ^ (k + 1))
        % q ^ (k + 1) = a.val := by
      rw [h, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt a.isLt]
    rwa [Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hq (k + 1)))] at h1
  refine ⟨hpar, ?_⟩
  apply Fin.ext
  have h2 : (digit66 q (k + 1) hq x).val * q ^ (k + 1)
      = s.val * q ^ (k + 1) := by
    rw [hpar] at h
    exact Nat.add_left_cancel h
  exact (Nat.mul_right_cancel (pow_pos hq (k + 1)) h2).symm

set_option maxHeartbeats 800000 in
/-- **predecessor 表 = child 表之和**：66A2 `fiber66 k l w a b`（固定 `x ≡ a [MOD q^(k+1)]`、 `y ≡ b [MOD
r^(l+1)]` 的质量）恰为其全部 `q·r` 个 child `fiber66 (k+1) (l+1)` 表之和， child 索引 `a + s·q^(k+1)`、`b +
t·r^(l+1)`。 每点恰落入唯一 child（digit 决定），无重无漏： explicit predecessor/child multiplicity。 -/
theorem fiber66_eq_sum_children68 {q r b c : ℕ}
    (hq : 0 < q) (hr : 0 < r) (k l : ℕ)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ)
    (a : Fin (q ^ (k + 1))) (b' : Fin (r ^ (l + 1))) :
    fiber66 k l w a b'
      = ∑ s : Fin q, ∑ t : Fin r,
          fiber66 (k + 1) (l + 1) w
            (childIdx68 hq a s) (childIdx68 hr b' t) := by
  have hswap : (∑ s : Fin q, ∑ t : Fin r,
        fiber66 (k + 1) (l + 1) w
          (childIdx68 hq a s) (childIdx68 hr b' t))
      = ∑ x, ∑ y, ∑ s : Fin q, ∑ t : Fin r,
          if x.val % q ^ (k + 1 + 1) = (childIdx68 hq a s).val
              ∧ y.val % r ^ (l + 1 + 1) = (childIdx68 hr b' t).val
            then w x y else 0 :=
    sum_swap66 (fun (s : Fin q) (t : Fin r)
        (x : Fin (q ^ b)) (y : Fin (r ^ c)) =>
      if x.val % q ^ (k + 1 + 1) = (childIdx68 hq a s).val
          ∧ y.val % r ^ (l + 1 + 1) = (childIdx68 hr b' t).val
        then w x y else 0)
  rw [hswap]
  unfold fiber66
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hpar : x.val % q ^ (k + 1) = a.val
      ∧ y.val % r ^ (l + 1) = b'.val
  · rw [ite_eq_left hpar]
    set s0 := digit66 q (k + 1) hq x with hs0
    set t0 := digit66 r (l + 1) hr y with ht0
    rw [Finset.sum_eq_single s0]
    · rw [Finset.sum_eq_single t0]
      · rw [ite_eq_left ⟨by
          rw [childIdx68_val, mod_succ68 hq k x, hpar.1],
          by rw [childIdx68_val, mod_succ68 hr l y, hpar.2]⟩]
      · intro t _ ht
        rw [ite_eq_right]
        rintro ⟨-, hy⟩
        exact ht (parent_digit_of_child68 hr l y b' t hy).2
      · simp
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro t _
      rw [ite_eq_right]
      rintro ⟨hx, -⟩
      exact hs (parent_digit_of_child68 hq k x a s hx).2
    · simp
  · rw [ite_eq_right hpar]
    symm
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro t _
    rw [ite_eq_right]
    rintro ⟨hx, hy⟩
    exact hpar ⟨(parent_digit_of_child68 hq k x a s hx).1,
      (parent_digit_of_child68 hr l y b' t hy).1⟩

/-- **fiber 总质量守恒**：全部 predecessor 表质量 之和 = 原始总质量（每点恰属唯一 predecessor）。 -/
theorem fiber66_total_mass68 {q r b c : ℕ}
    (hq : 0 < q) (hr : 0 < r) (k l : ℕ)
    (w : Fin (q ^ b) → Fin (r ^ c) → ℕ) :
    (∑ a, ∑ b', fiber66 k l w a b') = ∑ x, ∑ y, w x y := by
  have hswap : (∑ a : Fin (q ^ (k + 1)),
        ∑ b' : Fin (r ^ (l + 1)), fiber66 k l w a b')
      = ∑ x, ∑ y, ∑ a : Fin (q ^ (k + 1)),
          ∑ b' : Fin (r ^ (l + 1)),
          if x.val % q ^ (k + 1) = a.val
              ∧ y.val % r ^ (l + 1) = b'.val
            then w x y else 0 :=
    sum_swap66 (fun (a : Fin (q ^ (k + 1)))
        (b' : Fin (r ^ (l + 1)))
        (x : Fin (q ^ b)) (y : Fin (r ^ c)) =>
      if x.val % q ^ (k + 1) = a.val
          ∧ y.val % r ^ (l + 1) = b'.val
        then w x y else 0)
  rw [hswap]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single
    ⟨x.val % q ^ (k + 1), Nat.mod_lt _ (pow_pos hq _)⟩]
  · rw [Finset.sum_eq_single
      ⟨y.val % r ^ (l + 1), Nat.mod_lt _ (pow_pos hr _)⟩]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro b' _ hb
      rw [ite_eq_right (fun h : x.val % q ^ (k + 1) = x.val % q ^ (k + 1)
          ∧ y.val % r ^ (l + 1) = b'.val => hb (Fin.ext h.2.symm))]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b' _
    rw [ite_eq_right (fun h : x.val % q ^ (k + 1) = a.val
          ∧ y.val % r ^ (l + 1) = b'.val => ha (Fin.ext h.1.symm))]
  · simp

/-- **均匀权重 predecessor 重数**：`w ≡ 1`、 `k+1 ≤ b`、`l+1 ≤ c` 时每条 predecessor fiber 恰有
`q^(b-k-1)·r^(c-l-1)` 个点 （66A2 `card_prefix_fiber66` 两轴乘积）。 -/
theorem fiber66_uniform68 {q r b c : ℕ}
    (hq : 0 < q) (hr : 0 < r) {k l : ℕ}
    (hk : k + 1 ≤ b) (hl : l + 1 ≤ c)
    (a : Fin (q ^ (k + 1))) (b' : Fin (r ^ (l + 1))) :
    @fiber66 q r b c k l (fun _ _ => 1) a b'
      = q ^ (b - (k + 1)) * r ^ (c - (l + 1)) := by
  have hcount : ∀ {p e f : ℕ} (hp : 0 < p) (hf : f ≤ e)
      (a0 : Fin (p ^ f)),
      (∑ x : Fin (p ^ e),
        if x.val % p ^ f = a0.val then 1 else 0)
        = p ^ (e - f) := by
    intro p e f hp hf a0
    rw [Finset.sum_boole]
    have hfilter : (Finset.univ.filter
          (fun x : Fin (p ^ e) => x.val % p ^ f = a0.val))
        = Finset.univ.filter
          (fun x : Fin (p ^ e) => prefix66 p f hp x = a0) := by
      apply Finset.filter_congr
      intro x _
      simp [prefix66_val, Fin.ext_iff]
    rw [hfilter, ← Fintype.card_subtype]
    exact card_prefix_fiber66 hp hf a0
  unfold fiber66
  have hterm : ∀ (x : Fin (q ^ b)) (y : Fin (r ^ c)),
      (if x.val % q ^ (k + 1) = a.val
          ∧ y.val % r ^ (l + 1) = b'.val then 1 else 0)
        = (if x.val % q ^ (k + 1) = a.val then 1 else 0)
          * (if y.val % r ^ (l + 1) = b'.val then 1 else 0) := by
    intro x y
    by_cases hx : x.val % q ^ (k + 1) = a.val <;>
      by_cases hy : y.val % r ^ (l + 1) = b'.val <;> simp [hx, hy]
  rw [Finset.sum_congr rfl (fun x _ =>
    Finset.sum_congr rfl (fun y _ => hterm x y)),
    ← Finset.sum_mul_sum, hcount hq hk a, hcount hr hl b']

/-! ## 5. column gauge cancellation 与 reciprocal phase erase -/

/-- **单位模相位自消**：`‖z‖ = 1 ⇒ z · conj z = 1`。 -/
theorem mul_conj_of_norm_one68 {z : ℂ} (hz : ‖z‖ = 1) :
    z * (starRingEnd ℂ) z = 1 := by
  simp [Complex.mul_conj', hz]

/-- **correct reciprocal phase erase**：`ζ^N = 1` （`N ≠ 0`）⇒ 每条频率相位 `ζ^e` 的共轭恰为其 倒数，且 `ζ^e · conj
(ζ^e) = 1`。这是把 reciprocal phase 从列内积中精确擦除的恒等式， 方向不可反（`conj (ζ^e) = (ζ^e)⁻¹`，非 `ζ^e`）。 -/
theorem reciprocal_phase_erase68 {ζ : ℂ} {N : ℕ}
    (hζ : ζ ^ N = 1) (hN : N ≠ 0) (e : ℕ) :
    ζ ^ e * (starRingEnd ℂ) (ζ ^ e) = 1
      ∧ (starRingEnd ℂ) (ζ ^ e) = (ζ ^ e)⁻¹ := by
  have hnorm : ‖ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hζ hN
  have hnorme : ‖ζ ^ e‖ = 1 := by
    rw [norm_pow, hnorm, one_pow]
  have h1 := mul_conj_of_norm_one68 hnorme
  exact ⟨h1, eq_inv_of_mul_eq_one_right h1⟩

/-- **column gauge cancellation（共轭形）**：两列同乘 单位模 gauge `g i` 后内积不变——gauge 相位与 其共轭逐项精确消去。 -/
theorem gauge_inner_cancel68 {ι : Type*} [Fintype ι]
    (a b g : ι → ℂ) (hg : ∀ i, ‖g i‖ = 1) :
    (∑ i, (g i * a i) * (starRingEnd ℂ) (g i * b i))
      = ∑ i, a i * (starRingEnd ℂ) (b i) := by
  apply Finset.sum_congr rfl
  intro i _
  calc (g i * a i) * (starRingEnd ℂ) (g i * b i)
      = (g i * (starRingEnd ℂ) (g i))
          * (a i * (starRingEnd ℂ) (b i)) := by
        rw [map_mul]; ring
    _ = a i * (starRingEnd ℂ) (b i) := by
        rw [mul_conj_of_norm_one68 (hg i), one_mul]

/-- **column gauge cancellation（倒数形）**：一列乘 `g i`、另一列乘 `(g i)⁻¹`（`g i ≠ 0`）后双线性 配对不变。 -/
theorem gauge_reciprocal_cancel68 {ι : Type*} [Fintype ι]
    (a b g : ι → ℂ) (hg : ∀ i, g i ≠ 0) :
    (∑ i, (g i * a i) * ((g i)⁻¹ * b i))
      = ∑ i, a i * b i := by
  apply Finset.sum_congr rfl
  intro i _
  calc (g i * a i) * ((g i)⁻¹ * b i)
      = (g i * (g i)⁻¹) * (a i * b i) := by ring
    _ = a i * b i := by
        rw [mul_inv_cancel₀ (hg i), one_mul]

/-! ## 6. digit carry lemma 与 exact matrix Gram consumer -/

/-- **digit carry lemma**：`x + q^i` 在第 `i` 位的 digit 为 `(digit_i(x) + 1) % q`，进位 `(digit_i(x) + 1) /
q ∈ {0,1}` 进入高位商 `x / q^(i+1)`。自然数形（无溢出截断）。 -/
theorem carry_add_pow68 {q : ℕ} (hq : 0 < q) (i x : ℕ) :
    ((x + q ^ i) / q ^ i) % q = ((x / q ^ i) % q + 1) % q
      ∧ (x + q ^ i) / q ^ (i + 1)
        = x / q ^ (i + 1) + ((x / q ^ i) % q + 1) / q := by
  set A := q ^ i with hA
  set d := (x / A) % q with hd
  set t := (x / A) / q with ht
  set L := x % A with hL
  have hApos : 0 < A := pow_pos hq i
  have hdecomp : x = L + d * A + q ^ (i + 1) * t := by
    have h1 : x = A * (x / A) + L := (Nat.div_add_mod x A).symm
    have h2 : x / A = q * t + d := (Nat.div_add_mod (x / A) q).symm
    calc x = A * (x / A) + L := h1
      _ = L + d * A + q ^ (i + 1) * t := by
          nth_rewrite 1 [h2]; rw [pow_succ]; ring
  have ht_eq : t = x / q ^ (i + 1) := by
    rw [ht, Nat.div_div_eq_div_mul, pow_succ]
  have hd1 : d + 1 = q * ((d + 1) / q) + (d + 1) % q :=
    (Nat.div_add_mod (d + 1) q).symm
  constructor
  · have hexp : x + A = L + A * (d + 1 + q * t) := by
      rw [hdecomp, pow_succ]; ring
    have hdiv : (x + A) / A = d + 1 + q * t := by
      rw [hexp, Nat.add_mul_div_left _ _ hApos,
        Nat.div_eq_of_lt (Nat.mod_lt _ hApos), zero_add]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · have hexp : x + A
        = (L + ((d + 1) % q) * A) + q ^ (i + 1) * (t + (d + 1) / q) := by
      have h3 : (d + 1) * A
          = ((d + 1) % q) * A + q ^ (i + 1) * ((d + 1) / q) := by
        nth_rewrite 1 [hd1]; rw [pow_succ]; ring
      calc x + A = L + (d + 1) * A + q ^ (i + 1) * t := by
            rw [hdecomp]; ring
        _ = (L + ((d + 1) % q) * A)
            + q ^ (i + 1) * (t + (d + 1) / q) := by
            rw [h3]; ring
    have hlt : L + ((d + 1) % q) * A < q ^ (i + 1) := by
      rw [pow_succ]
      have hLlt : L < A := Nat.mod_lt _ hApos
      have hAlt : (d + 1) % q < q := Nat.mod_lt _ hq
      nlinarith [hApos]
    rw [hexp, Nat.add_mul_div_left _ _ (pow_pos hq (i + 1)),
      Nat.div_eq_of_lt hlt, zero_add, ht_eq]

/-- **digit 形 carry**：`x + q^i` 不溢出时，第 `i` 位 digit（66A2 `digit66`）恰为 `(digit_i(x) + 1) % q`。 -/
theorem digit_add_pow68 {q b : ℕ} (hq : 0 < q) (i : ℕ)
    (x : Fin (q ^ b)) (hx : x.val + q ^ i < q ^ b) :
    (digit66 q i hq ⟨x.val + q ^ i, hx⟩).val
      = ((digit66 q i hq x).val + 1) % q := by
  rw [digit66_val, digit66_val]
  exact (carry_add_pow68 hq i x.val).1

/-- **exact Gram 条目**：`(M Mᴴ) i j` 的字面展开， 无归一化常数藏匿。 -/
theorem gram_apply68 {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℂ) (i j : ι) :
    (M * Mᴴ) i j
      = ∑ k, M i k * (starRingEnd ℂ) (M j k) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **Gram 对角精确形**：`(M Mᴴ) i i = ∑ k, ‖M i k‖²` （实数嵌入 ℂ）。 -/
theorem gram_diag68 {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℂ) (i : ι) :
    (M * Mᴴ) i i = ∑ k, ((‖M i k‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram_apply68]
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_conj']

/-- **Gram column gauge 不变**：每列同乘单位模 gauge `g k` 后 Gram 矩阵不变（§5 gauge 消去的 矩阵消费者）。 -/
theorem gram_gauge68 {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℂ) (g : κ → ℂ) (hg : ∀ k, ‖g k‖ = 1) :
    (Matrix.of (fun i k => M i k * g k))
        * (Matrix.of (fun i k => M i k * g k))ᴴ
      = M * Mᴴ := by
  ext i j
  rw [gram_apply68, gram_apply68]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.of_apply]
  calc (M i k * g k) * (starRingEnd ℂ) (M j k * g k)
      = (g k * (starRingEnd ℂ) (g k))
          * (M i k * (starRingEnd ℂ) (M j k)) := by
        rw [map_mul]; ring
    _ = M i k * (starRingEnd ℂ) (M j k) := by
        rw [mul_conj_of_norm_one68 (hg k), one_mul]

/-! ## 7. 回归例（真调用主定理，非空实例） -/

/-- 回归：common mark 计数定理真调用。 三条 fiber mark 集 `{0,1}, {1}, {0,1} ⊆ Fin 2`， 总缺失 `1 < 2`，common mark
存在（实为 `1`）。 -/
theorem example68_commonMark :
    ∃ m : Fin 2, ∀ h : Fin 3,
      m ∈ ![({0, 1} : Finset (Fin 2)), {1}, {0, 1}] h :=
  commonMark_of_missing_lt68 _ (by decide)

/-- 回归：矩形消费者真调用。`q=2, r=3, b=c=1`， 全选位矩形、零权重 ⇒ 势分解与质量公式 （经 profile 矩形 → 67 seed 组装 → 66A2/65E）。 -/
theorem example68_rectangle :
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
    additive_of_rectangle_profile68 (by norm_num : Nat.Prime 2)
      (by norm_num : Nat.Prime 3) (by norm_num)
      Finset.univ Finset.univ (fun _ _ => 0) hζ hη (by
        intro k _ l _
        rw [mem_profile68]
        have hb1 : 1 < 2 ^ (k.val + 1) :=
          lt_of_lt_of_le (by norm_num)
            (Nat.le_self_pow (Nat.succ_ne_zero k.val) 2)
        have hb2 : 1 < 3 ^ (l.val + 1) :=
          lt_of_lt_of_le (by norm_num)
            (Nat.le_self_pow (Nat.succ_ne_zero l.val) 3)
        exact ⟨⟨1, hb1⟩, ⟨1, hb2⟩, by decide +revert, by decide +revert, by simp⟩)
  refine ⟨a, bpot, hdecomp, ?_⟩
  simpa only [Finset.sum_const_zero, Finset.card_univ,
    Fintype.card_fin] using hmass

/-- 回归：均匀 predecessor 重数真调用。 `q=2, r=3, b=c=1, k=l=0`，均匀权重每条 predecessor fiber 恰 1 点。 -/
theorem example68_fiber (a : Fin (2 ^ (0 + 1)))
    (b' : Fin (3 ^ (0 + 1))) :
    @fiber66 2 3 1 1 0 0 (fun _ _ => 1) a b' = 1 := by
  have h := fiber66_uniform68 (q := 2) (r := 3) (b := 1) (c := 1)
    (k := 0) (l := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) a b'
  simpa using h

/-- 回归：digit carry 真调用（`q=2, i=1, x=5`： digit₁ 由 0 进到 1，高位商不变）。 -/
theorem example68_carry :
    ((5 + 2 ^ 1) / 2 ^ 1) % 2 = ((5 / 2 ^ 1) % 2 + 1) % 2
      ∧ (5 + 2 ^ 1) / 2 ^ (1 + 1)
        = 5 / 2 ^ (1 + 1) + ((5 / 2 ^ 1) % 2 + 1) / 2 :=
  carry_add_pow68 (by norm_num) 1 5

/-- 回归：grouping + Galois 真调用。`N=3`， 权重 `a = ![1, -1, 0]`、指数 `e = ![0, 3, 1]`： 分组系数在余数 0 处合并 `1 +
(-1) = 0`， 故 Fourier 和为零且 unit 共轭下仍零。 -/
theorem example68_grouping :
    (∑ i : Fin 3, ((![1, -1, 0] i : ℤ) : ℂ)
        * (Complex.exp (2 * Real.pi * Complex.I / 3))
          ^ (![0, 3, 1] i))
      = 0 := by
  have hζ : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [fourier_eq_grouped68 (by norm_num) hζ.pow_eq_one]
  simp [groupCoeff68, Fin.sum_univ_three]

#check @fourier_eq_grouped68
#check @fourier_eq_of_groupCoeff_eq68
#check @grouped_galois_vanish68
#check @vanish_iff_unit_mul68
#check @seed_vanish_iff68
#check @mem_profile_iff_all_prim68
#check @additive_of_rectangle_profile68
#check @profile_not_rectangle68
#check @commonMark_of_missing_lt68
#check @commonSelector_of_missing_lt68
#check @fiber66_eq_sum_children68
#check @fiber66_total_mass68
#check @fiber66_uniform68
#check @reciprocal_phase_erase68
#check @gauge_inner_cancel68
#check @carry_add_pow68
#check @gram_apply68
#check @gram_gauge68
#print axioms fourier_eq_grouped68
#print axioms fourier_eq_of_groupCoeff_eq68
#print axioms grouped_galois_vanish68
#print axioms vanish_iff_unit_mul68
#print axioms seed_vanish_iff68
#print axioms mem_profile68
#print axioms mem_profile_iff_all_prim68
#print axioms additive_of_rectangle_profile68
#print axioms profile_not_rectangle68
#print axioms commonMark_of_missing_lt68
#print axioms commonSelector_of_missing_lt68
#print axioms commonMark_of_antitone68
#print axioms commonMark_of_each_missing_le68
#print axioms childIdx68
#print axioms mod_succ68
#print axioms parent_digit_of_child68
#print axioms fiber66_eq_sum_children68
#print axioms fiber66_total_mass68
#print axioms fiber66_uniform68
#print axioms mul_conj_of_norm_one68
#print axioms reciprocal_phase_erase68
#print axioms gauge_inner_cancel68
#print axioms gauge_reciprocal_cancel68
#print axioms carry_add_pow68
#print axioms digit_add_pow68
#print axioms gram_apply68
#print axioms gram_diag68
#print axioms gram_gauge68
#print axioms example68_commonMark
#print axioms example68_rectangle
#print axioms example68_fiber
#print axioms example68_carry
#print axioms example68_grouping

end PaqBRC.SquareBatch68A2
