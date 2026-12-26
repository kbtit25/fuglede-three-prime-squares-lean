module

public import PaqBRC.SquareBatch59A1
public import PaqBRC.ReverseV7

@[expose] public section

/-!
# 三平方 batch60 项 60A1：Bell 真周期本体（Thm 10.11，`n = 2^a 3^b` reduced 形）

派单：batch60（`61a29ec`）60A1，基线 batch59 `741f0d2`。
文献：Alexander Okezue Bell, arXiv:2611.00307v1 §10.3
（Lemma 10.8 纯行存在与纯阶标记唯一、Lemma 10.9 单位行、
Lemma 10.10 collapsing prime、Theorem 10.11 六点二分）。
本文件按原文论证独立形式化，不复制外部代码；原文 §10.3
已逐段核对（reduced pair、(G)/(R)、kind (I)/(II)/(6)/(III)）。

## 已真证（本文件目标签名）

`n = 2^a * 3^b`（即 Bell 的 `m = 1` 情形，此时 `5 ∤ n`，
exotic 行由 58A1 指数排除真消费，不必重证 Thm 10.7 的
`30 ∣ n` 情形），`(D, S)` 为 Bell reduced 六点对：
`|D| = |S| = 6`、`0 ∈ D ∩ S`、两岸 primitive
（55C `IsPrimitive55`，差集生成全群）、真实谱对
（56A `IsCyclicSpectralPair D S`）。则

* `bell_10_11_reduced23`：`D` 有二阶周期元或三阶周期元
  （`D + t = D`，`t + t = 0, t ≠ 0` 或 `t + t + t = 0, t ≠ 0`，
  即原文 `D + n/2 = D` 或 `D + n/3 = D`）；
* 对偶岸 `S` 同理（谱对转置真消费）。

论证按原文：行 `l ∈ (S-S)\{0}` 的指数多重集 `lD` 只有
三对对径（kind A）/ 两三角形（kind T）两类（57A 分类 +
58A1 exotic 排除）；kind A 行给出 `Φ_{2^α} ∣ mask D`
（`α = v₂(addOrderOf l) ≥ 1`，Lemma 10.6 的分圆机制，
消费 ReverseT2 mask 桥），kind T 行给出 `Φ_{3^β} ∣ mask D`；
`|D| = 6` 在 `1` 处求值迫使 `α`（resp. `β`）在一切
kind A（resp. T）行上恒定（Lemma 10.8 唯一性），且纯 A、
纯 T 行皆存在（否则锚定行与同余鸽巢矛盾），故 `a, b ≥ 1`。
若一切奇行皆 T，collapsing prime `q = 2`（Lemma 10.10(a)）
给三阶周期；若一切与 3 互素行皆 A，`q = 3`
（Lemma 10.10(b)，`(4,2)` 型由 T 行排除）给二阶周期；
否则有奇纯 A 行与互素 3 纯 T 行，标记恒定迫使
`S` 模 6 完全剩余系，出现单位行，Lemma 10.9 给周期。

## 残余登记（未证，不冒充）

* 一般 `n`（`m > 1`，含 `q ∣ m` 的 collapsing 与
  `v₅(n) ≥ 2` 时 Thm 10.7 本体）未覆盖；本文件是
  `m = 1` 的 reduced 本体。primitive 原始对经 Lemma 10.2
  约化到 reduced 对的回提（谱伙伴周期 `N/2`/`N/3`）亦
  不在本文件——约化后的模数 `n ∣ N` 一般带 `m` 部分，
  需一般 `n` 版才能回提。
* Thm 10.13 一致标记、10.14 证书存在性不在本文件
  （60A2）；Odd23 基数 6 无条件替换仍未闭合。
  顶层双向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch60A1

open Finset Polynomial
open PaqBRC.SquareMissing

/-! ## §1 行的 kind（指数多重集形）与分类消费 -/

/-- kind A（三对对径）：指数多重集 `lD` 是三对
`{xᵢ, xᵢ + h}`，`h` 二阶元。 -/
def KindA {N : ℕ} (D : Finset (ZMod N)) (l : ZMod N) : Prop :=
  ∃ h x₁ x₂ x₃ : ZMod N, h + h = 0 ∧ h ≠ 0 ∧
    D.val.map (l * ·) = {x₁, x₁ + h, x₂, x₂ + h, x₃, x₃ + h}

/-- kind T（两三角形）：指数多重集 `lD` 是两个
`{yᵢ, yᵢ + t, yᵢ + 2t}`，`t` 三阶元。 -/
def KindT {N : ℕ} (D : Finset (ZMod N)) (l : ZMod N) : Prop :=
  ∃ t y₁ y₂ : ZMod N, t + t + t = 0 ∧ t ≠ 0 ∧
    D.val.map (l * ·)
      = {y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t, y₂ + 2 * t}

/-- 二阶元的字符值是 `-1`。 -/
theorem stdAddChar_eq_neg_one {N : ℕ} [NeZero N] {h : ZMod N}
    (h2 : h + h = 0) (h0 : h ≠ 0) :
    ZMod.stdAddChar h = -1 := by
  have hsq : (ZMod.stdAddChar h) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have : (2 : ℕ) • h = 0 := by
      rw [two_nsmul]; exact h2
    rw [this]; simp
  have hne : ZMod.stdAddChar h ≠ 1 := by
    intro e
    apply h0
    apply ZMod.injective_stdAddChar
    rw [e]; simp
  have hfact : (ZMod.stdAddChar h - 1)
      * (ZMod.stdAddChar h + 1) = 0 := by
    have he : (ZMod.stdAddChar h - 1)
        * (ZMod.stdAddChar h + 1)
        = (ZMod.stdAddChar h) ^ 2 - 1 := by ring
    rw [he, hsq, sub_self]
  rcases mul_eq_zero.mp hfact with e | e
  · exact absurd (sub_eq_zero.mp e) hne
  · exact eq_neg_of_add_eq_zero_left e

/-- 三阶元的字符值满足 `θ² + θ + 1 = 0`、`θ ≠ 1`。 -/
theorem stdAddChar_order_three {N : ℕ} [NeZero N] {t : ZMod N}
    (h3 : t + t + t = 0) (h0 : t ≠ 0) :
    (ZMod.stdAddChar t) ^ 2 + ZMod.stdAddChar t + 1 = 0
      ∧ ZMod.stdAddChar t ≠ 1 := by
  have hcube : (ZMod.stdAddChar t) ^ 3 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have : (3 : ℕ) • t = 0 := by
      rw [show (3 : ℕ) • t = t + t + t by module]; exact h3
    rw [this]; simp
  have hne : ZMod.stdAddChar t ≠ 1 := by
    intro e
    apply h0
    apply ZMod.injective_stdAddChar
    rw [e]; simp
  refine ⟨?_, hne⟩
  have hfact : (ZMod.stdAddChar t - 1)
      * ((ZMod.stdAddChar t) ^ 2 + ZMod.stdAddChar t + 1) = 0 := by
    have he : (ZMod.stdAddChar t - 1)
        * ((ZMod.stdAddChar t) ^ 2 + ZMod.stdAddChar t + 1)
        = (ZMod.stdAddChar t) ^ 3 - 1 := by ring
    rw [he, hcube, sub_self]
  rcases mul_eq_zero.mp hfact with e | e
  · exact absurd (sub_eq_zero.mp e) hne
  · exact e

/-- 指数多重集在单射字符下的像决定原多重集
（`stdAddChar` 单射的多重集版）。 -/
theorem multiset_eq_of_map_stdAddChar_eq {N : ℕ} [NeZero N]
    {M₁ M₂ : Multiset (ZMod N)}
    (h : M₁.map ZMod.stdAddChar = M₂.map ZMod.stdAddChar) :
    M₁ = M₂ := by
  induction M₁ using Multiset.induction generalizing M₂ with
  | empty =>
    have hc := congrArg Multiset.card h
    simp only [Multiset.map_zero, Multiset.card_zero,
      Multiset.card_map] at hc
    exact (Multiset.card_eq_zero.mp hc.symm).symm
  | cons x M₁ ih =>
    rw [Multiset.map_cons] at h
    have hmem : ZMod.stdAddChar x ∈ M₂.map ZMod.stdAddChar := by
      rw [← h]; simp
    rw [Multiset.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have hyx' : y = x := ZMod.injective_stdAddChar hyx
    rw [hyx'] at hy
    obtain ⟨M₂', rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons] at h
    classical
    have h' := congrArg
      (Multiset.erase · (ZMod.stdAddChar x)) h
    simp only [Multiset.erase_cons_head] at h'
    rw [ih h']

/-- 行分类（指数形）：`5 ∤ N` 时真实谱对的每行
kind A 或 kind T。消费 58A1 `shore_six_pattern_no_exotic`
（57A 分类 + exotic 指数排除），再经 `stdAddChar` 单射
把字符值模式提升为指数多重集模式。 -/
theorem kindA_or_kindT {N : ℕ} [NeZero N] (h5 : ¬ 5 ∣ N)
    {D S : Finset (ZMod N)} (hD : D.card = 6)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S)
    {s s' : ZMod N} (hs : s ∈ S) (hs' : s' ∈ S) (hne : s ≠ s') :
    KindA D (s' - s) ∨ KindT D (s' - s) := by
  set l := s' - s with hl
  have hpat := SquareBatch58A1.shore_six_pattern_no_exotic
    h5 hD hspec hs hs' hne
  have hmap : (D.val.map (l * ·)).map ZMod.stdAddChar
      = D.val.map (SquareBatch56A.cycChar l) := by
    rw [Multiset.map_map]
    rfl
  rcases hpat with ⟨a, b, c, ha, _hb, _hc, hV⟩
    | ⟨a, b, θ₁, θ₂, ha, hb, hθ₁, hθ₂, hV⟩
  · -- 对径对：取 a 的原像 x₁ 与 -a 的原像，差即二阶元 h
    rw [← hl] at hV
    left
    have ha_mem : a ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    have hna_mem : -a ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    have hb_mem : b ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    have hnb_mem : -b ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    have hc_mem : c ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    have hnc_mem : -c ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    rw [Multiset.mem_map] at ha_mem
    rw [Multiset.mem_map] at hna_mem
    rw [Multiset.mem_map] at hb_mem
    rw [Multiset.mem_map] at hnb_mem
    rw [Multiset.mem_map] at hc_mem
    rw [Multiset.mem_map] at hnc_mem
    obtain ⟨x₁, -, hx₁⟩ := ha_mem
    obtain ⟨x₁', -, hx₁'⟩ := hna_mem
    obtain ⟨x₂, -, hx₂⟩ := hb_mem
    obtain ⟨x₂', -, hx₂'⟩ := hnb_mem
    obtain ⟨x₃, -, hx₃⟩ := hc_mem
    obtain ⟨x₃', -, hx₃'⟩ := hnc_mem
    set h := x₁' - x₁ with hh
    have hchar : ZMod.stdAddChar h = -1 := by
      have e1 : ZMod.stdAddChar x₁' = - ZMod.stdAddChar x₁ := by
        rw [hx₁', hx₁]
      have e2 : ZMod.stdAddChar x₁'
          = ZMod.stdAddChar x₁ * ZMod.stdAddChar h := by
        have ex : x₁' = x₁ + h := by rw [hh]; abel
        rw [ex, AddChar.map_add_eq_mul]
      rw [e1] at e2
      have hne0 : ZMod.stdAddChar x₁ ≠ 0 := by
        rw [hx₁]; exact ha
      have := mul_left_cancel₀ hne0
        (show ZMod.stdAddChar x₁ * (-1)
          = ZMod.stdAddChar x₁ * ZMod.stdAddChar h by
          rw [mul_neg, mul_one]; exact e2)
      exact this.symm
    have hh2 : h + h = 0 := by
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_add_eq_mul, hchar]
      simp
    have hh0 : h ≠ 0 := by
      intro e
      rw [e] at hchar
      simp only [AddChar.map_zero_eq_one] at hchar
      norm_num at hchar
    -- xᵢ' = xᵢ + h：字符值同为 -（原值）
    have hshift : ∀ {u u' : ZMod N} {v : ℂ},
        ZMod.stdAddChar u = v → ZMod.stdAddChar u' = -v →
        u' = u + h := by
      intro u u' v hu hu'
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_add_eq_mul, hchar, hu', hu, mul_neg,
        mul_one]
    have e₁ : x₁' = x₁ + h := hshift hx₁ hx₁'
    have e₂ : x₂' = x₂ + h := hshift hx₂ hx₂'
    have e₃ : x₃' = x₃ + h := hshift hx₃ hx₃'
    refine ⟨h, x₁, x₂, x₃, hh2, hh0, ?_⟩
    apply multiset_eq_of_map_stdAddChar_eq
    rw [hmap, hV]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    rw [hx₁, hx₂, hx₃, ← e₁, ← e₂, ← e₃, hx₁', hx₂', hx₃']
  · -- 两三角形：θ₁ 的原像差即三阶元 t；θ₂ = θ₁ 或 θ₁²
    rw [← hl] at hV
    right
    have ha_mem : a ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    have haθ_mem : a * θ₁ ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    have hb_mem : b ∈ (D.val.map (l * ·)).map
        ZMod.stdAddChar := by
      rw [hmap, hV]; simp
    rw [Multiset.mem_map] at ha_mem
    rw [Multiset.mem_map] at haθ_mem
    rw [Multiset.mem_map] at hb_mem
    obtain ⟨y₁, -, hy₁⟩ := ha_mem
    obtain ⟨y₁', -, hy₁'⟩ := haθ_mem
    obtain ⟨y₂, -, hy₂⟩ := hb_mem
    set t := y₁' - y₁ with ht
    have hθchar : ZMod.stdAddChar t = θ₁ := by
      have e2 : ZMod.stdAddChar y₁'
          = ZMod.stdAddChar y₁ * ZMod.stdAddChar t := by
        have ex : y₁' = y₁ + t := by rw [ht]; abel
        rw [ex, AddChar.map_add_eq_mul]
      rw [hy₁', hy₁] at e2
      exact mul_left_cancel₀ ha e2.symm
    have hθ₁facts := SquareBatch59A1.cube_prim_facts hθ₁
    have ht3 : t + t + t = 0 := by
      apply ZMod.injective_stdAddChar
      have e : ZMod.stdAddChar (t + t + t)
          = (ZMod.stdAddChar t) ^ 3 := by
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        ring
      rw [e, hθchar, hθ₁facts.2.2.2.2.1]
      simp
    have ht0 : t ≠ 0 := by
      intro e
      rw [e] at hθchar
      simp at hθchar
      exact hθ₁facts.2.1 hθchar.symm
    -- θ₂ ∈ {θ₁, θ₁²}：两三角形同用 t 或 2t 生成
    have hθ₂cases : θ₂ = θ₁ ∨ θ₂ = θ₁ ^ 2 := by
      have hfact : (θ₂ - θ₁) * (θ₂ - θ₁ ^ 2) = 0 := by
        linear_combination hθ₂ - θ₂ * hθ₁ + hθ₁facts.2.2.2.2.1
      rcases mul_eq_zero.mp hfact with e | e
      · exact Or.inl (sub_eq_zero.mp e)
      · exact Or.inr (sub_eq_zero.mp e)
    refine ⟨t, y₁, y₂, ht3, ht0, ?_⟩
    apply multiset_eq_of_map_stdAddChar_eq
    rw [hmap, hV]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    have e1 : ZMod.stdAddChar (y₁ + t) = a * θ₁ := by
      rw [AddChar.map_add_eq_mul, hy₁, hθchar]
    have e2 : ZMod.stdAddChar (y₁ + 2 * t) = a * θ₁ ^ 2 := by
      rw [show y₁ + 2 * t = y₁ + t + t by ring,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        hy₁, hθchar]
      ring
    have e3 : ZMod.stdAddChar (y₂ + t) = b * θ₁ := by
      rw [AddChar.map_add_eq_mul, hy₂, hθchar]
    have e4 : ZMod.stdAddChar (y₂ + 2 * t) = b * θ₁ ^ 2 := by
      rw [show y₂ + 2 * t = y₂ + t + t by ring,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        hy₂, hθchar]
      ring
    rw [hy₁, e1, e2, hy₂]
    rcases hθ₂cases with rfl | rfl
    · rw [e3, e4]
    · -- θ₂ = θ₁² 时第二三角形是 {b, bθ₁², bθ₁}，多重集同
      have hθ₁cube : θ₁ ^ 3 = 1 := hθ₁facts.2.2.2.2.1
      have e3' : b * (θ₁ ^ 2) ^ 2 = b * θ₁ := by
        have : (θ₁ ^ 2) ^ 2 = θ₁ := by
          rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num,
            pow_add, hθ₁cube, one_mul, pow_one]
        rw [this]
      rw [e3, e4, e3']
      rw [Multiset.ext]
      intro z
      simp only [Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega

/-! ## §2 纯阶标记：kind 行给出分圆整除，标记唯一
（Bell Lemma 10.6 + Lemma 10.8 唯一性） -/

/-- 字符和 `μ̂_D(l) = ∑_{d∈D} ζ^{ld}`。 -/
noncomputable def mu {N : ℕ} [NeZero N] (D : Finset (ZMod N))
    (l : ZMod N) : ℂ :=
  ∑ d ∈ D, ZMod.stdAddChar (l * d)

theorem mu_eq_multiset_sum {N : ℕ} [NeZero N]
    (D : Finset (ZMod N)) (l : ZMod N) :
    mu D l = ((D.val.map (l * ·)).map ZMod.stdAddChar).sum := by
  rw [mu, Finset.sum, Multiset.map_map]
  rfl

/-- kind A 行的奇数倍字符和消失：对径对逐对抵消。 -/
theorem mu_eq_zero_of_kindA_odd_mul {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {l : ZMod N} (hA : KindA D l)
    {m : ℕ} (hm : Odd m) :
    mu D ((m : ZMod N) * l) = 0 := by
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  have hmh : (m : ZMod N) * h = h := by
    obtain ⟨k, rfl⟩ := hm
    have h2h : (2 : ZMod N) * h = 0 := by
      rw [show (2 : ZMod N) = 1 + 1 by norm_num, add_mul,
        one_mul, hh2]
    push_cast
    linear_combination (k : ZMod N) * h2h
  have hM' : D.val.map (((m : ZMod N) * l) * ·)
      = {(m : ZMod N) * x₁, (m : ZMod N) * x₁ + h,
        (m : ZMod N) * x₂, (m : ZMod N) * x₂ + h,
        (m : ZMod N) * x₃, (m : ZMod N) * x₃ + h} := by
    have e : D.val.map (((m : ZMod N) * l) * ·)
        = (D.val.map (l * ·)).map ((m : ZMod N) * ·) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro d _
      exact mul_assoc _ _ _
    rw [e, hM]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    rw [mul_add, mul_add, mul_add, hmh]
  rw [mu_eq_multiset_sum, hM']
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]
  have hneg : ∀ u : ZMod N,
      ZMod.stdAddChar (u + h) = - ZMod.stdAddChar u := by
    intro u
    rw [AddChar.map_add_eq_mul,
      stdAddChar_eq_neg_one hh2 hh0, mul_neg, mul_one]
  rw [hneg, hneg, hneg]
  ring

/-- kind T 行的不被 3 整除倍字符和消失：三角形逐个抵消。 -/
theorem mu_eq_zero_of_kindT_mul {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {l : ZMod N} (hT : KindT D l)
    {m : ℕ} (hm : ¬ 3 ∣ m) :
    mu D ((m : ZMod N) * l) = 0 := by
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  set t' := (m : ZMod N) * t with ht'
  have ht'3 : t' + t' + t' = 0 := by
    rw [ht', ← mul_add, ← mul_add, ht3, mul_zero]
  have ht'0 : t' ≠ 0 := by
    intro e
    apply hm
    -- m • t = 0 且 addOrderOf t = 3 ⇒ 3 ∣ m
    have hord : addOrderOf t = 3 := by
      apply dvd_antisymm
      · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
        rw [show (3 : ℕ) • t = t + t + t by module]
        exact ht3
      · by_contra hnd
        have hdvd : addOrderOf t ∣ 3 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
            rw [show (3 : ℕ) • t = t + t + t by module]
            exact ht3)
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp
          hdvd with h1 | h1
        · exact ht0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
        · exact hnd (by rw [h1])
    have : m • t = 0 := by
      rw [nsmul_eq_mul]
      exact e
    rw [← hord]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr this
  have hM' : D.val.map (((m : ZMod N) * l) * ·)
      = {(m : ZMod N) * y₁, (m : ZMod N) * y₁ + t',
        (m : ZMod N) * y₁ + 2 * t', (m : ZMod N) * y₂,
        (m : ZMod N) * y₂ + t', (m : ZMod N) * y₂ + 2 * t'} := by
    have e : D.val.map (((m : ZMod N) * l) * ·)
        = (D.val.map (l * ·)).map ((m : ZMod N) * ·) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro d _
      exact mul_assoc _ _ _
    rw [e, hM]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    rw [mul_add, mul_add, mul_add, mul_add]
    have e2t : (m : ZMod N) * (2 * t) = 2 * t' := by
      rw [ht']; ring
    rw [e2t]
  rw [mu_eq_multiset_sum, hM']
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]
  have hθ := stdAddChar_order_three ht'3 ht'0
  have htri : ∀ u : ZMod N, ZMod.stdAddChar u
      + ZMod.stdAddChar (u + t')
      + ZMod.stdAddChar (u + 2 * t') = 0 := by
    intro u
    have e1 : ZMod.stdAddChar (u + t')
        = ZMod.stdAddChar u * ZMod.stdAddChar t' := by
      rw [AddChar.map_add_eq_mul]
    have e2 : ZMod.stdAddChar (u + 2 * t')
        = ZMod.stdAddChar u * (ZMod.stdAddChar t') ^ 2 := by
      rw [show u + 2 * t' = u + t' + t' by ring,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    rw [e1, e2]
    have : ZMod.stdAddChar u
        + ZMod.stdAddChar u * ZMod.stdAddChar t'
        + ZMod.stdAddChar u * (ZMod.stdAddChar t') ^ 2
        = ZMod.stdAddChar u
          * ((ZMod.stdAddChar t') ^ 2
            + ZMod.stdAddChar t' + 1) := by ring
    rw [this, hθ.1, mul_zero]
  have h1 := htri ((m : ZMod N) * y₁)
  have h2 := htri ((m : ZMod N) * y₂)
  linear_combination h1 + h2

/-- `μ̂_D(l) = 0` 且 `addOrderOf l = e` ⇒ `Φ_e ∣ mask D`
（ReverseT2 mask 桥真消费）。 -/
theorem cyclotomic_dvd_mask_of_mu_eq_zero {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} {l : ZMod N} {e : ℕ}
    (he : addOrderOf l = e) (hmu : mu D l = 0) :
    cyclotomic e ℤ ∣ ReverseT2.mask D := by
  have he0 : 0 < e := by
    rw [← he]
    exact (addOrderOf_pos _)
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar l) e := by
    rw [← he]
    exact SupportTiling.stdAddChar_isPrimitiveRoot_addOrder l
  rw [ReverseT2.cyclotomic_dvd_mask_iff_eval_sum_eq_zero
    he0 hprim]
  rw [mu] at hmu
  rw [← hmu]
  apply Finset.sum_congr rfl
  intro d _
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- kind A 行的纯 2 标记：`α = v₂(addOrderOf l) ≥ 1` 且
`Φ_{2^α} ∣ mask D`（Bell Lemma 10.6(b) 的 2 部分）。
需 `0 ∈ D` 使二阶元落在 `lD` 中。 -/
theorem kindA_cyclotomic_dvd {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} (h0D : 0 ∈ D) {l : ZMod N}
    (hA : KindA D l) :
    1 ≤ (addOrderOf l).factorization 2
      ∧ cyclotomic (2 ^ (addOrderOf l).factorization 2) ℤ
        ∣ ReverseT2.mask D := by
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  -- h ∈ lD
  have h0mem : (0 : ZMod N) ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨0, h0D, by simp⟩
  rw [hM] at h0mem
  have hhmem : h ∈ D.val.map (l * ·) := by
    rw [hM]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at h0mem ⊢
    rcases h0mem with e | e | e | e | e | e
    · exact Or.inr (Or.inl (by rw [← e, zero_add]))
    · -- x₁ + h = 0 ⇒ x₁ = h
      refine Or.inl ?_
      have : x₁ = h := by linear_combination -e - hh2
      exact this.symm
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (by rw [← e, zero_add]))))
    · refine Or.inr (Or.inr (Or.inl ?_))
      have : x₂ = h := by linear_combination -e - hh2
      exact this.symm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by rw [← e, zero_add])))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      have : x₃ = h := by linear_combination -e - hh2
      exact this.symm
  rw [Multiset.mem_map] at hhmem
  obtain ⟨d, -, hd⟩ := hhmem
  -- 2 ∣ addOrderOf l
  have h2dvd : 2 ∣ addOrderOf l := by
    have hordh : addOrderOf h = 2 := by
      apply dvd_antisymm
      · rw [addOrderOf_dvd_iff_nsmul_eq_zero, two_nsmul]
        exact hh2
      · by_contra hnd
        have hdvd : addOrderOf h ∣ 2 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
            rw [two_nsmul]; exact hh2)
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp
          hdvd with h1 | h1
        · exact hh0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
        · exact hnd (by rw [h1])
    rw [← hordh, addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← hd, nsmul_eq_mul, ← mul_assoc]
    have : (addOrderOf l : ZMod N) * l = 0 := by
      rw [← nsmul_eq_mul]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [this, zero_mul]
  have hα : 1 ≤ (addOrderOf l).factorization 2 := by
    rw [← Nat.Prime.dvd_iff_one_le_factorization
      (by norm_num : Nat.Prime 2)
      (Nat.pos_iff_ne_zero.mp (addOrderOf_pos _))]
    exact h2dvd
  refine ⟨hα, ?_⟩
  -- l' = m • l，m 为 addOrderOf l 的奇部分
  set α := (addOrderOf l).factorization 2 with hαdef
  set m := addOrderOf l / 2 ^ α with hmdef
  have hdecomp : addOrderOf l = 2 ^ α * m := by
    rw [hmdef, Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
  have hmpos : 0 < m := by
    rw [hmdef]
    exact Nat.div_pos (Nat.le_of_dvd (addOrderOf_pos _)
      (Nat.ordProj_dvd _ _)) (pow_pos (by norm_num) α)
  have hmodd : Odd m := by
    rw [Nat.odd_iff]
    by_contra heven
    push_neg at heven
    have h2m : 2 ∣ m := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have : 2 ^ (α + 1) ∣ addOrderOf l := by
      rw [hdecomp, pow_succ]
      exact mul_dvd_mul (dvd_refl _) h2m
    have hle : α + 1 ≤ α := by
      rw [hαdef, ← Nat.Prime.pow_dvd_iff_le_factorization
        (by norm_num : Nat.Prime 2)
        (Nat.pos_iff_ne_zero.mp (addOrderOf_pos _))]
      exact this
    omega
  have hord' : addOrderOf ((m : ZMod N) * l) = 2 ^ α := by
    have e : (m : ZMod N) * l = m • l := by
      rw [nsmul_eq_mul]
    rw [e, addOrderOf_nsmul]
    rw [hdecomp]
    have hgcd : Nat.gcd (2 ^ α * m) m = m :=
      Nat.gcd_eq_right (Dvd.intro_left _ rfl)
    rw [hgcd, Nat.mul_div_cancel _ hmpos]
  exact cyclotomic_dvd_mask_of_mu_eq_zero hord'
    (mu_eq_zero_of_kindA_odd_mul ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ hmodd)

/-- kind T 行的纯 3 标记：`β = v₃(addOrderOf l) ≥ 1` 且
`Φ_{3^β} ∣ mask D`（Bell Lemma 10.6(b) 的 3 部分）。 -/
theorem kindT_cyclotomic_dvd {N : ℕ} [NeZero N]
    {D : Finset (ZMod N)} (h0D : 0 ∈ D) {l : ZMod N}
    (hT : KindT D l) :
    1 ≤ (addOrderOf l).factorization 3
      ∧ cyclotomic (3 ^ (addOrderOf l).factorization 3) ℤ
        ∣ ReverseT2.mask D := by
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  have h0mem : (0 : ZMod N) ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨0, h0D, by simp⟩
  rw [hM] at h0mem
  have htmem : t ∈ D.val.map (l * ·) := by
    rw [hM]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at h0mem ⊢
    have h2t : (2 : ZMod N) * t = -t := by
      have : t + t + t = 0 := ht3
      linear_combination this
    rcases h0mem with e | e | e | e | e | e
    · right; left; rw [← e, zero_add]
    · right; right; left; linear_combination e
    · left; linear_combination e + ht3
    · right; right; right; right; left; rw [← e, zero_add]
    · right; right; right; right; right
      linear_combination e
    · right; right; right; left; linear_combination e + ht3
  rw [Multiset.mem_map] at htmem
  obtain ⟨d, -, hd⟩ := htmem
  have h3dvd : 3 ∣ addOrderOf l := by
    have hordt : addOrderOf t = 3 := by
      apply dvd_antisymm
      · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
        rw [show (3 : ℕ) • t = t + t + t by module]
        exact ht3
      · by_contra hnd
        have hdvd : addOrderOf t ∣ 3 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
            rw [show (3 : ℕ) • t = t + t + t by module]
            exact ht3)
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp
          hdvd with h1 | h1
        · exact ht0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
        · exact hnd (by rw [h1])
    rw [← hordt, addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← hd, nsmul_eq_mul, ← mul_assoc]
    have : (addOrderOf l : ZMod N) * l = 0 := by
      rw [← nsmul_eq_mul]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [this, zero_mul]
  have hβ : 1 ≤ (addOrderOf l).factorization 3 := by
    rw [← Nat.Prime.dvd_iff_one_le_factorization
      (by norm_num : Nat.Prime 3)
      (Nat.pos_iff_ne_zero.mp (addOrderOf_pos _))]
    exact h3dvd
  refine ⟨hβ, ?_⟩
  set β := (addOrderOf l).factorization 3 with hβdef
  set m := addOrderOf l / 3 ^ β with hmdef
  have hdecomp : addOrderOf l = 3 ^ β * m := by
    rw [hmdef, Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
  have hmpos : 0 < m := by
    rw [hmdef]
    exact Nat.div_pos (Nat.le_of_dvd (addOrderOf_pos _)
      (Nat.ordProj_dvd _ _)) (pow_pos (by norm_num) β)
  have hm3 : ¬ 3 ∣ m := by
    intro h3m
    have : 3 ^ (β + 1) ∣ addOrderOf l := by
      rw [hdecomp, pow_succ]
      exact mul_dvd_mul (dvd_refl _) h3m
    have hle : β + 1 ≤ β := by
      rw [hβdef, ← Nat.Prime.pow_dvd_iff_le_factorization
        (by norm_num : Nat.Prime 3)
        (Nat.pos_iff_ne_zero.mp (addOrderOf_pos _))]
      exact this
    omega
  have hord' : addOrderOf ((m : ZMod N) * l) = 3 ^ β := by
    have e : (m : ZMod N) * l = m • l := by
      rw [nsmul_eq_mul]
    rw [e, addOrderOf_nsmul, hdecomp]
    have hgcd : Nat.gcd (3 ^ β * m) m = m :=
      Nat.gcd_eq_right (Dvd.intro_left _ rfl)
    rw [hgcd, Nat.mul_div_cancel _ hmpos]
  exact cyclotomic_dvd_mask_of_mu_eq_zero hord'
    (mu_eq_zero_of_kindT_mul ⟨t, y₁, y₂, ht3, ht0, hM⟩ hm3)

/-- 标记唯一性：`|D| = 6` 时两个不同纯 `p` 幂分圆
（`p = 2` 或 `3`）不能同时整除 `mask D`
（在 `1` 处求值 `p² ∣ 6` 不可能）。 -/
theorem not_two_cyclotomic_dvd_mask_six {N p α α' : ℕ}
    (hp : p.Prime) (hpp : ¬ p * p ∣ 6)
    {D : Finset (ZMod N)} (hD : D.card = 6)
    (hα : 1 ≤ α) (hα' : 1 ≤ α') (hne : α ≠ α')
    (h1 : cyclotomic (p ^ α) ℤ ∣ ReverseT2.mask D)
    (h2 : cyclotomic (p ^ α') ℤ ∣ ReverseT2.mask D) :
    False := by
  have hne_pow : p ^ α ≠ p ^ α' :=
    fun e => hne (Nat.pow_right_injective hp.two_le e)
  have hprod : cyclotomic (p ^ α) ℤ * cyclotomic (p ^ α') ℤ
      ∣ ReverseT2.mask D :=
    (SupportTiling.cyclotomic_isRelPrime_int
      (pow_pos hp.pos α) (pow_pos hp.pos α') hne_pow).mul_dvd
      h1 h2
  obtain ⟨F, hF⟩ := hprod
  have heval := congrArg (fun f : ℤ[X] => f.eval 1) hF
  rw [eval_mul, eval_mul,
    ReverseT1.eval_one_cyclotomic_prime_pow' hp hα,
    ReverseT1.eval_one_cyclotomic_prime_pow' hp hα',
    ReverseT2.mask_eval_one, hD] at heval
  have hdvd : (p * p : ℤ) ∣ 6 := ⟨F.eval 1, by
    push_cast
    exact heval⟩
  exact hpp (by exact_mod_cast hdvd)

/-! ## §3 `n = 2^a 3^b` 的估值、锚定行与纯行存在
（Bell Lemma 10.8） -/

section Reduced23

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- 行：`S` 的非零差。 -/
def IsRow (S : Finset (ZMod (2 ^ a * 3 ^ b)))
    (l : ZMod (2 ^ a * 3 ^ b)) : Prop :=
  ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ l = s' - s

theorem neZero23 : NeZero (2 ^ a * 3 ^ b) :=
  ⟨by positivity⟩

/-- `α(l) = v₂(addOrderOf l) ≤ a`。 -/
theorem factorization_two_addOrderOf_le (l : ZMod (2 ^ a * 3 ^ b)) :
    (addOrderOf l).factorization 2 ≤ a := by
  haveI := neZero23 (a := a) (b := b)
  have hdvd : addOrderOf l ∣ 2 ^ a * 3 ^ b := by
    have h := addOrderOf_dvd_card (x := l)
    rwa [ZMod.card] at h
  have hle := Nat.factorization_le_iff_dvd
    (Nat.pos_iff_ne_zero.mp (addOrderOf_pos l))
    (by positivity : (2 ^ a * 3 ^ b) ≠ 0) |>.mpr hdvd
  have h2 := hle 2
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.Prime.factorization_pow
      (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)] at h2
  simp at h2
  omega

/-- `β(l) = v₃(addOrderOf l) ≤ b`。 -/
theorem factorization_three_addOrderOf_le
    (l : ZMod (2 ^ a * 3 ^ b)) :
    (addOrderOf l).factorization 3 ≤ b := by
  haveI := neZero23 (a := a) (b := b)
  have hdvd : addOrderOf l ∣ 2 ^ a * 3 ^ b := by
    have h := addOrderOf_dvd_card (x := l)
    rwa [ZMod.card] at h
  have hle := Nat.factorization_le_iff_dvd
    (Nat.pos_iff_ne_zero.mp (addOrderOf_pos l))
    (by positivity : (2 ^ a * 3 ^ b) ≠ 0) |>.mpr hdvd
  have h3 := hle 3
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.Prime.factorization_pow
      (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)] at h3
  simp at h3
  omega

/-- `addOrderOf l` 的 `p` 估值公式（`p = 2, 3` 共用）：
`v_p(addOrderOf l) = v_p(n) - min (v_p(n)) (v_p(l.val))`
（`l ≠ 0`）。经 `ZMod.addOrderOf_coe` 与 gcd 估值。 -/
theorem factorization_addOrderOf {p e : ℕ} (hp : p.Prime)
    (hN : (2 ^ a * 3 ^ b).factorization p = e)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : l ≠ 0) :
    (addOrderOf l).factorization p
      = e - min e (l.val.factorization p) := by
  haveI := neZero23 (a := a) (b := b)
  have hval : l.val ≠ 0 := by
    intro hv
    apply hl
    rw [← ZMod.natCast_zmod_val l, hv]
    simp
  have hord : addOrderOf l
      = (2 ^ a * 3 ^ b) / Nat.gcd (2 ^ a * 3 ^ b) l.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val l]
    rw [ZMod.addOrderOf_coe _ (by positivity)]
  rw [hord, Nat.factorization_div
    (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply, hN,
    Nat.factorization_gcd (by positivity) hval,
    Finsupp.inf_apply, hN]

theorem factorization_two_N :
    (2 ^ a * 3 ^ b).factorization 2 = a := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.Prime.factorization_pow
      (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
  simp

theorem factorization_three_N :
    (2 ^ a * 3 ^ b).factorization 3 = b := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.Prime.factorization_pow
      (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
  simp

/-- 奇行锚定：`a ≥ 1`、`l` 奇（`2 ∤ l.val`）⇒ `α(l) = a`；
`l` 偶非零 ⇒ `α(l) < a`。 -/
theorem factorization_two_eq_a_of_odd (ha : 1 ≤ a)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 2 ∣ l.val) :
    (addOrderOf l).factorization 2 = a := by
  have hl0 : l ≠ 0 := by
    intro e
    apply hl
    rw [e]
    simp
  rw [factorization_addOrderOf (by norm_num)
    factorization_two_N hl0]
  have : l.val.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hl
  rw [this]
  simp

theorem factorization_two_lt_a_of_even (ha : 1 ≤ a)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl0 : l ≠ 0)
    (hl : 2 ∣ l.val) :
    (addOrderOf l).factorization 2 < a := by
  rw [factorization_addOrderOf (by norm_num)
    factorization_two_N hl0]
  have hval : l.val ≠ 0 := by
    intro hv
    apply hl0
    rw [← ZMod.natCast_zmod_val l, hv]
    simp
  have h1 : 1 ≤ l.val.factorization 2 := by
    rw [← Nat.Prime.dvd_iff_one_le_factorization
      (by norm_num : Nat.Prime 2) hval]
    exact hl
  omega

/-- 与 3 互素行锚定：`b ≥ 1`、`3 ∤ l.val` ⇒ `β(l) = b`；
`3 ∣ l.val` 非零 ⇒ `β(l) < b`。 -/
theorem factorization_three_eq_b_of_not_dvd (hb : 1 ≤ b)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 3 ∣ l.val) :
    (addOrderOf l).factorization 3 = b := by
  have hl0 : l ≠ 0 := by
    intro e
    apply hl
    rw [e]
    simp
  rw [factorization_addOrderOf (by norm_num)
    factorization_three_N hl0]
  have : l.val.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hl
  rw [this]
  simp

theorem factorization_three_lt_b_of_dvd (hb : 1 ≤ b)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl0 : l ≠ 0)
    (hl : 3 ∣ l.val) :
    (addOrderOf l).factorization 3 < b := by
  rw [factorization_addOrderOf (by norm_num)
    factorization_three_N hl0]
  have hval : l.val ≠ 0 := by
    intro hv
    apply hl0
    rw [← ZMod.natCast_zmod_val l, hv]
    simp
  have h1 : 1 ≤ l.val.factorization 3 := by
    rw [← Nat.Prime.dvd_iff_one_le_factorization
      (by norm_num : Nat.Prime 3) hval]
    exact hl
  omega

end Reduced23

section Anchors

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- 约化映射 `Z_n → Z_q`（`q ∣ n`）在 `l` 处的值。 -/
theorem castHom_apply_val60 {q : ℕ} (hq : q ∣ 2 ^ a * 3 ^ b)
    (l : ZMod (2 ^ a * 3 ^ b)) :
    ZMod.castHom hq (ZMod q) l = (l.val : ZMod q) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val l]
  rw [map_natCast]

theorem dvd_val_iff_castHom_eq_zero {q : ℕ} [NeZero q]
    (hq : q ∣ 2 ^ a * 3 ^ b) (l : ZMod (2 ^ a * 3 ^ b)) :
    q ∣ l.val ↔ ZMod.castHom hq (ZMod q) l = 0 := by
  rw [castHom_apply_val60]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    rw [hk]
    simp [Nat.cast_mul, ZMod.natCast_self]
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv

/-- primitive 集不能全落在 `q` 的核里：有元不被 `q` 整除
（Bell (G) 的锚定形）。 -/
theorem exists_mem_not_dvd_of_primitive {q : ℕ} (hq1 : 1 < q)
    (hq : q ∣ 2 ^ a * 3 ^ b)
    (hSprim : SquareBatch55C.IsPrimitive55 S) :
    ∃ s ∈ S, ¬ q ∣ s.val := by
  haveI : NeZero q := ⟨by omega⟩
  by_contra hcon
  push Not at hcon
  set φ := ZMod.castHom hq (ZMod q) with hφ
  have hker : AddSubgroup.closure
        {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d}
      ≤ AddMonoidHom.ker φ.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    rintro d ⟨x, hx, y, hy, rfl⟩
    have hφx : φ x = 0 :=
      (dvd_val_iff_castHom_eq_zero hq x).mp (hcon x hx)
    have hφy : φ y = 0 :=
      (dvd_val_iff_castHom_eq_zero hq y).mp (hcon y hy)
    exact AddMonoidHom.mem_ker.mpr (by
      show φ (x - y) = 0
      rw [map_sub, hφx, hφy, sub_self])
  rw [hSprim] at hker
  have h1mem : (1 : ZMod (2 ^ a * 3 ^ b))
      ∈ AddMonoidHom.ker φ.toAddMonoidHom :=
    hker (AddSubgroup.mem_top 1)
  rw [AddMonoidHom.mem_ker] at h1mem
  change φ 1 = 0 at h1mem
  rw [map_one] at h1mem
  have : (1 : ZMod q) ≠ 0 := by
    intro e
    haveI : Fact (1 < q) := ⟨hq1⟩
    have hv := congrArg ZMod.val e
    rw [ZMod.val_one, ZMod.val_zero] at hv
    simp at hv
  exact this h1mem

/-- 鸽巢：六点集模 `q ≤ 3` 有同余两点，差被 `q` 整除。 -/
theorem exists_row_dvd {q : ℕ} (hq1 : 1 < q) (hq3 : q ≤ 3)
    (hq : q ∣ 2 ^ a * 3 ^ b) (hS : S.card = 6) :
    ∃ l, IsRow S l ∧ q ∣ l.val := by
  haveI : NeZero q := ⟨by omega⟩
  set φ := ZMod.castHom hq (ZMod q) with hφ
  obtain ⟨s, hs, s', hs', hne, hφeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := S) (t := Finset.univ) (f := φ)
      (by rw [hS, Finset.card_univ, ZMod.card]; omega)
      (fun s _ => Finset.mem_univ (φ s))
  refine ⟨s' - s, ⟨s, hs, s', hs', hne, rfl⟩, ?_⟩
  rw [dvd_val_iff_castHom_eq_zero hq, map_sub, hφeq, sub_self]

/-- 标记恒定（kind A）：一切 kind A 行的 `α` 相同。 -/
theorem kindA_factorization_eq (hD : D.card = 6)
    (h0D : 0 ∈ D) {l l' : ZMod (2 ^ a * 3 ^ b)}
    (hA : KindA D l) (hA' : KindA D l') :
    (addOrderOf l).factorization 2
      = (addOrderOf l').factorization 2 := by
  haveI := neZero23 (a := a) (b := b)
  by_contra hne
  obtain ⟨hα, hdvd⟩ := kindA_cyclotomic_dvd h0D hA
  obtain ⟨hα', hdvd'⟩ := kindA_cyclotomic_dvd h0D hA'
  exact not_two_cyclotomic_dvd_mask_six (by norm_num)
    (by norm_num) hD hα hα' hne hdvd hdvd'

/-- 标记恒定（kind T）：一切 kind T 行的 `β` 相同。 -/
theorem kindT_factorization_eq (hD : D.card = 6)
    (h0D : 0 ∈ D) {l l' : ZMod (2 ^ a * 3 ^ b)}
    (hT : KindT D l) (hT' : KindT D l') :
    (addOrderOf l).factorization 3
      = (addOrderOf l').factorization 3 := by
  haveI := neZero23 (a := a) (b := b)
  by_contra hne
  obtain ⟨hβ, hdvd⟩ := kindT_cyclotomic_dvd h0D hT
  obtain ⟨hβ', hdvd'⟩ := kindT_cyclotomic_dvd h0D hT'
  exact not_two_cyclotomic_dvd_mask_six (by norm_num)
    (by norm_num) hD hβ hβ' hne hdvd hdvd'

/-- 行分类在 reduced 形：每行 kind A 或 kind T
（`5 ∤ 2^a 3^b`）。 -/
theorem row_kindA_or_kindT (hD : D.card = 6)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : IsRow S l) :
    KindA D l ∨ KindT D l := by
  haveI := neZero23 (a := a) (b := b)
  obtain ⟨s, hs, s', hs', hne, rfl⟩ := hl
  have h5 : ¬ 5 ∣ 2 ^ a * 3 ^ b := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h
      with h1 | h1
    · have := (Nat.Prime.dvd_of_dvd_pow
        (by norm_num : Nat.Prime 5) h1)
      norm_num at this
    · have := (Nat.Prime.dvd_of_dvd_pow
        (by norm_num : Nat.Prime 5) h1)
      norm_num at this
  exact kindA_or_kindT h5 hD hspec hs hs' hne

/-- **纯 A 行存在**（Lemma 10.8 前半）：否则每行 kind T，
锚定行 `β = b` 与模 3 鸽巢行 `β < b` 与标记恒定矛盾。 -/
theorem exists_pure_kindA_row (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    ∃ l, IsRow S l ∧ KindA D l ∧ ¬ KindT D l := by
  by_contra hcon
  push Not at hcon
  -- 每行 kind T
  have hallT : ∀ l, IsRow S l → KindT D l := by
    intro l hl
    rcases row_kindA_or_kindT hD hspec hl with hA | hT
    · exact hcon l hl hA
    · exact hT
  -- 任一行
  have hexrow : ∃ l, IsRow S l := by
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
      by_contra hcon2
      push Not at hcon2
      have : S ⊆ {0} := by
        intro x hx
        simp only [Finset.mem_singleton]
        exact hcon2 x hx
      have := Finset.card_le_card this
      rw [hS] at this
      simp at this
    exact ⟨s - 0, 0, h0S, s, hs, fun e => hs0 e.symm, rfl⟩
  obtain ⟨l₀, hl₀⟩ := hexrow
  have hb : 1 ≤ b := by
    have hβ := (kindT_cyclotomic_dvd h0D (hallT l₀ hl₀)).1
    have hle := factorization_three_addOrderOf_le (a := a)
      (b := b) l₀
    omega
  have h3dvdN : 3 ∣ 2 ^ a * 3 ^ b := by
    apply dvd_mul_of_dvd_right _ _
    exact dvd_pow_self 3 (by omega : b ≠ 0)
  -- 锚定行 β = b
  obtain ⟨s₁, hs₁, hs₁3⟩ := exists_mem_not_dvd_of_primitive
    (q := 3) (by norm_num) h3dvdN hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e
    apply hs₁3
    rw [e]
    simp
  have hrow₁ : IsRow S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  have hβ₁ : (addOrderOf s₁).factorization 3 = b :=
    factorization_three_eq_b_of_not_dvd hb hs₁3
  -- 鸽巢行 β < b
  obtain ⟨l₂, hl₂, hl₂3⟩ := exists_row_dvd (q := 3)
    (by norm_num) (by norm_num) h3dvdN hS
  have hl₂0 : l₂ ≠ 0 := by
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hl₂
    intro e
    apply hxy
    exact (eq_of_sub_eq_zero e).symm
  have hβ₂ : (addOrderOf l₂).factorization 3 < b :=
    factorization_three_lt_b_of_dvd hb hl₂0 hl₂3
  have heq := kindT_factorization_eq hD h0D
    (hallT s₁ hrow₁) (hallT l₂ hl₂)
  omega

/-- **纯 T 行存在**（Lemma 10.8 后半）：对称论证。 -/
theorem exists_pure_kindT_row (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    ∃ l, IsRow S l ∧ KindT D l ∧ ¬ KindA D l := by
  by_contra hcon
  push Not at hcon
  have hallA : ∀ l, IsRow S l → KindA D l := by
    intro l hl
    rcases row_kindA_or_kindT hD hspec hl with hA | hT
    · exact hA
    · exact hcon l hl hT
  have hexrow : ∃ l, IsRow S l := by
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
      by_contra hcon2
      push Not at hcon2
      have : S ⊆ {0} := by
        intro x hx
        simp only [Finset.mem_singleton]
        exact hcon2 x hx
      have := Finset.card_le_card this
      rw [hS] at this
      simp at this
    exact ⟨s - 0, 0, h0S, s, hs, fun e => hs0 e.symm, rfl⟩
  obtain ⟨l₀, hl₀⟩ := hexrow
  have ha : 1 ≤ a := by
    have hα := (kindA_cyclotomic_dvd h0D (hallA l₀ hl₀)).1
    have hle := factorization_two_addOrderOf_le (a := a)
      (b := b) l₀
    omega
  have h2dvdN : 2 ∣ 2 ^ a * 3 ^ b := by
    apply dvd_mul_of_dvd_left _ _
    exact dvd_pow_self 2 (by omega : a ≠ 0)
  obtain ⟨s₁, hs₁, hs₁2⟩ := exists_mem_not_dvd_of_primitive
    (q := 2) (by norm_num) h2dvdN hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e
    apply hs₁2
    rw [e]
    simp
  have hrow₁ : IsRow S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  have hα₁ : (addOrderOf s₁).factorization 2 = a :=
    factorization_two_eq_a_of_odd ha hs₁2
  obtain ⟨l₂, hl₂, hl₂2⟩ := exists_row_dvd (q := 2)
    (by norm_num) (by norm_num) h2dvdN hS
  have hl₂0 : l₂ ≠ 0 := by
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hl₂
    intro e
    apply hxy
    exact (eq_of_sub_eq_zero e).symm
  have hα₂ : (addOrderOf l₂).factorization 2 < a :=
    factorization_two_lt_a_of_even ha hl₂0 hl₂2
  have heq := kindA_factorization_eq hD h0D
    (hallA s₁ hrow₁) (hallA l₂ hl₂)
  omega

/-- `a, b ≥ 1`（纯行存在 + 标记界）。 -/
theorem one_le_a_b (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    1 ≤ a ∧ 1 ≤ b := by
  obtain ⟨l₁, -, hA, -⟩ := exists_pure_kindA_row hD hS h0D h0S
    hSprim hspec
  obtain ⟨l₂, -, hT, -⟩ := exists_pure_kindT_row hD hS h0D h0S
    hSprim hspec
  have hα := (kindA_cyclotomic_dvd h0D hA).1
  have hβ := (kindT_cyclotomic_dvd h0D hT).1
  have hle1 := factorization_two_addOrderOf_le (a := a)
    (b := b) l₁
  have hle2 := factorization_three_addOrderOf_le (a := a)
    (b := b) l₂
  omega

end Anchors

/-! ## §4 collapsing prime 基础设施（Bell Lemma 10.10） -/

section Collapsing

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- 标准三阶元 `n/3`。 -/
def t0 (a b : ℕ) : ZMod (2 ^ a * 3 ^ b) :=
  ((2 ^ a * 3 ^ (b - 1) : ℕ) : ZMod (2 ^ a * 3 ^ b))

/-- 标准二阶元 `n/2`。 -/
def h0 (a b : ℕ) : ZMod (2 ^ a * 3 ^ b) :=
  ((3 ^ b * 2 ^ (a - 1) : ℕ) : ZMod (2 ^ a * 3 ^ b))

theorem t0_add_self_add_self (hb : 1 ≤ b) :
    t0 a b + t0 a b + t0 a b = 0 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : (3 : ZMod (2 ^ a * 3 ^ (b' + 1))) * t0 a (b' + 1)
      = 0 := by
    rw [t0]
    simp only [Nat.add_sub_cancel]
    have hcast : ((3 * (2 ^ a * 3 ^ b') : ℕ) :
        ZMod (2 ^ a * 3 ^ (b' + 1))) = 0 := by
      have he : 3 * (2 ^ a * 3 ^ b') = 2 ^ a * 3 ^ (b' + 1) := by
        rw [pow_succ]; ring
      rw [he, ZMod.natCast_self]
    push_cast at hcast
    push_cast
    exact hcast
  have : t0 a (b' + 1) + t0 a (b' + 1) + t0 a (b' + 1)
      = 3 * t0 a (b' + 1) := by ring
  rw [this, e]

theorem t0_ne_zero (hb : 1 ≤ b) : t0 a b ≠ 0 := by
  intro e
  have hv := congrArg ZMod.val e
  rw [t0, ZMod.val_natCast, ZMod.val_zero] at hv
  have hlt : 2 ^ a * 3 ^ (b - 1) < 2 ^ a * 3 ^ b := by
    apply (Nat.mul_lt_mul_left
      (pow_pos (by norm_num : (0:ℕ) < 2) a)).mpr
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  rw [Nat.mod_eq_of_lt hlt] at hv
  simp at hv

theorem h0_add_self (ha : 1 ≤ a) : h0 a b + h0 a b = 0 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have e : (2 : ZMod (2 ^ (a' + 1) * 3 ^ b)) * h0 (a' + 1) b
      = 0 := by
    rw [h0]
    simp only [Nat.add_sub_cancel]
    have hcast : ((2 * (3 ^ b * 2 ^ a') : ℕ) :
        ZMod (2 ^ (a' + 1) * 3 ^ b)) = 0 := by
      have he : 2 * (3 ^ b * 2 ^ a') = 2 ^ (a' + 1) * 3 ^ b := by
        rw [pow_succ]; ring
      rw [he, ZMod.natCast_self]
    push_cast at hcast
    push_cast
    exact hcast
  have : h0 (a' + 1) b + h0 (a' + 1) b
      = 2 * h0 (a' + 1) b := by ring
  rw [this, e]

theorem h0_ne_zero (ha : 1 ≤ a) : h0 a b ≠ 0 := by
  intro e
  have hv := congrArg ZMod.val e
  rw [h0, ZMod.val_natCast, ZMod.val_zero] at hv
  have hlt : 3 ^ b * 2 ^ (a - 1) < 2 ^ a * 3 ^ b := by
    rw [mul_comm (2 ^ a) (3 ^ b)]
    apply (Nat.mul_lt_mul_left
      (pow_pos (by norm_num : (0:ℕ) < 3) b)).mpr
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  rw [Nat.mod_eq_of_lt hlt] at hv
  simp at hv

/-- 三阶元只有 `t0, 2t0`。 -/
theorem eq_t0_or_two_t0 (hb : 1 ≤ b)
    {t : ZMod (2 ^ a * 3 ^ b)}
    (h3 : t + t + t = 0) (h0t : t ≠ 0) :
    t = t0 a b ∨ t = 2 * t0 a b := by
  haveI := neZero23 (a := a) (b := b)
  -- n ∣ 3 * t.val
  have hdvd : 2 ^ a * 3 ^ b ∣ 3 * t.val := by
    have e : ((3 * t.val : ℕ) : ZMod (2 ^ a * 3 ^ b)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have : (3 : ZMod (2 ^ a * 3 ^ b)) * t = t + t + t := by
        ring
      rw [this, h3]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hN : 2 ^ a * 3 ^ b = 3 * (2 ^ a * 3 ^ (b - 1)) := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  have hdvd2 : 3 * (2 ^ a * 3 ^ (b - 1)) ∣ 3 * t.val := by
    simpa only [hN] using hdvd
  have hdvd' : 2 ^ a * 3 ^ (b - 1) ∣ t.val :=
    (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hdvd2
  obtain ⟨k, hk⟩ := hdvd'
  have hklt : k < 3 := by
    have h1 : t.val < 3 * (2 ^ a * 3 ^ (b - 1)) := by
      have := ZMod.val_lt t
      simpa only [hN] using this
    rw [hk] at h1
    have hpos : 0 < 2 ^ a * 3 ^ (b - 1) := by positivity
    nlinarith [h1, hpos]
  have hk0 : k ≠ 0 := by
    intro e
    apply h0t
    rw [← ZMod.natCast_zmod_val t, hk, e]
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  interval_cases k
  · left
    calc t = ((t.val : ℕ) : ZMod (2 ^ a * 3 ^ b)) :=
          (ZMod.natCast_zmod_val t).symm
    _ = t0 a b := congrArg (fun k : ℕ =>
          (k : ZMod (2 ^ a * 3 ^ b))) (by rw [hk]; simp)
  · right
    calc t = ((t.val : ℕ) : ZMod (2 ^ a * 3 ^ b)) :=
          (ZMod.natCast_zmod_val t).symm
    _ = 2 * t0 a b := by
          have e := congrArg (fun k : ℕ =>
            (k : ZMod (2 ^ a * 3 ^ b))) hk
          rw [t0]
          push_cast at e ⊢
          linear_combination e

/-- 二阶元只有 `h0`。 -/
theorem eq_h0 (ha : 1 ≤ a)
    {h : ZMod (2 ^ a * 3 ^ b)}
    (h2 : h + h = 0) (h0h : h ≠ 0) :
    h = h0 a b := by
  haveI := neZero23 (a := a) (b := b)
  have hdvd : 2 ^ a * 3 ^ b ∣ 2 * h.val := by
    have e : ((2 * h.val : ℕ) : ZMod (2 ^ a * 3 ^ b)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have : (2 : ZMod (2 ^ a * 3 ^ b)) * h = h + h := by ring
      rw [this, h2]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hN : 2 ^ a * 3 ^ b = 2 * (3 ^ b * 2 ^ (a - 1)) := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  have hdvd2 : 2 * (3 ^ b * 2 ^ (a - 1)) ∣ 2 * h.val := by
    simpa only [hN] using hdvd
  have hdvd' : 3 ^ b * 2 ^ (a - 1) ∣ h.val :=
    (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd2
  obtain ⟨k, hk⟩ := hdvd'
  have hklt : k < 2 := by
    have h1 : h.val < 2 * (3 ^ b * 2 ^ (a - 1)) := by
      have := ZMod.val_lt h
      simpa only [hN] using this
    rw [hk] at h1
    have hpos : 0 < 3 ^ b * 2 ^ (a - 1) := by positivity
    nlinarith [h1, hpos]
  have hk0 : k ≠ 0 := by
    intro e
    apply h0h
    rw [← ZMod.natCast_zmod_val h, hk, e]
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  interval_cases k
  calc h = ((h.val : ℕ) : ZMod (2 ^ a * 3 ^ b)) :=
        (ZMod.natCast_zmod_val h).symm
  _ = h0 a b := congrArg (fun k : ℕ =>
        (k : ZMod (2 ^ a * 3 ^ b))) (by rw [hk]; simp)

/-- 三阶子群 `T₃ = ⟨t0⟩`。 -/
def U3 (a b : ℕ) : AddSubgroup (ZMod (2 ^ a * 3 ^ b)) :=
  AddSubgroup.closure {t0 a b}

theorem t0_mem_U3 : t0 a b ∈ U3 a b :=
  AddSubgroup.subset_closure rfl

theorem mem_U3_iff (hb : 1 ≤ b) {x : ZMod (2 ^ a * 3 ^ b)} :
    x ∈ U3 a b ↔ x = 0 ∨ x = t0 a b ∨ x = 2 * t0 a b := by
  constructor
  · intro hx
    -- 闭包归纳：生成元的倍数
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      right; left; exact hy
    | zero => left; rfl
    | add y z _ _ ihy ihz =>
      have h3 := t0_add_self_add_self (a := a) hb
      rcases ihy with rfl | rfl | rfl <;>
        rcases ihz with rfl | rfl | rfl <;>
        (try simp only [zero_add, add_zero]) <;>
        (solve
          | (left; linear_combination h3)
          | (left; simp)
          | (right; left; linear_combination h3)
          | (right; left; simp)
          | (right; right; linear_combination h3)
          | (right; right; ring)
          | (right; right; simp))
    | neg y _ ihy =>
      have h3 := t0_add_self_add_self (a := a) hb
      rcases ihy with rfl | rfl | rfl <;>
        (try simp only [neg_zero]) <;>
        (solve
          | (left; simp)
          | (right; right; linear_combination -h3)
          | (right; left; linear_combination -h3))
  · rintro (rfl | rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact t0_mem_U3
    · have : (2 : ZMod (2 ^ a * 3 ^ b)) * t0 a b
          = t0 a b + t0 a b := by ring
      rw [this]
      exact AddSubgroup.add_mem _ t0_mem_U3 t0_mem_U3

/-- **(R) 原理**：与 `q` 互素的行差生成全群；
`l * x ∈ U` 对一切这种行成立 ⇒ `x ∈ U`。 -/
theorem mem_of_forall_row_mul_mem {q : ℕ} (hq1 : 1 < q)
    (hq : q ∣ 2 ^ a * 3 ^ b)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    {U : AddSubgroup (ZMod (2 ^ a * 3 ^ b))}
    {x : ZMod (2 ^ a * 3 ^ b)}
    (h : ∀ l, IsRow S l → ¬ q ∣ l.val → l * x ∈ U) :
    x ∈ U := by
  haveI : NeZero q := ⟨by omega⟩
  set φ := ZMod.castHom hq (ZMod q) with hφ
  -- H = {l | l * x ∈ U} 是子群
  set H : AddSubgroup (ZMod (2 ^ a * 3 ^ b)) :=
    { carrier := {l | l * x ∈ U}
      add_mem' := by
        intro l₁ l₂ h₁ h₂
        show (l₁ + l₂) * x ∈ U
        rw [add_mul]
        exact AddSubgroup.add_mem _ h₁ h₂
      zero_mem' := by
        show (0 : ZMod (2 ^ a * 3 ^ b)) * x ∈ U
        rw [zero_mul]
        exact AddSubgroup.zero_mem _
      neg_mem' := by
        intro l hl
        show (-l) * x ∈ U
        rw [neg_mul]
        exact AddSubgroup.neg_mem _ hl } with hH
  -- 差集 ⊆ H
  have hdiff : ∀ u ∈ S, ∀ v ∈ S, (u - v) ∈ H := by
    intro u hu v hv
    by_cases hqdv : q ∣ (u - v).val
    · -- 找与 u 不同余类的 s₂
      obtain ⟨s₂, hs₂, hs₂ne⟩ :
          ∃ s₂ ∈ S, φ s₂ ≠ φ u := by
        by_contra hcon
        push Not at hcon
        -- 一切 φ s = φ u，差在 ker φ，primitive 矛盾
        have hker : AddSubgroup.closure
              {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d}
            ≤ AddMonoidHom.ker φ.toAddMonoidHom := by
          rw [AddSubgroup.closure_le]
          rintro d ⟨p, hp, r, hr, rfl⟩
          exact AddMonoidHom.mem_ker.mpr (by
            show φ (p - r) = 0
            rw [map_sub, hcon p hp, hcon r hr, sub_self])
        rw [hSprim] at hker
        have h1mem := hker (AddSubgroup.mem_top
          (1 : ZMod (2 ^ a * 3 ^ b)))
        rw [AddMonoidHom.mem_ker] at h1mem
        change φ 1 = 0 at h1mem
        rw [map_one] at h1mem
        have h1ne : (1 : ZMod q) ≠ 0 := by
          intro e
          haveI : Fact (1 < q) := ⟨hq1⟩
          have hv := congrArg ZMod.val e
          rw [ZMod.val_one, ZMod.val_zero] at hv
          simp at hv
        exact h1ne h1mem
      have hφu : φ u = φ v := by
        have : φ (u - v) = 0 :=
          (dvd_val_iff_castHom_eq_zero hq (u - v)).mp hqdv
        rw [map_sub, sub_eq_zero] at this
        exact this
      have h1 : ¬ q ∣ (u - s₂).val := by
        rw [dvd_val_iff_castHom_eq_zero hq, map_sub,
          sub_eq_zero]
        exact fun e => hs₂ne e.symm
      have h2 : ¬ q ∣ (v - s₂).val := by
        rw [dvd_val_iff_castHom_eq_zero hq, map_sub,
          sub_eq_zero, ← hφu]
        exact fun e => hs₂ne e.symm
      have hu2 : u ≠ s₂ := by
        intro e
        apply hs₂ne
        rw [e]
      have hv2 : v ≠ s₂ := by
        intro e
        apply hs₂ne
        rw [hφu, e]
      have hm1 : (u - s₂) * x ∈ U :=
        h (u - s₂) ⟨s₂, hs₂, u, hu, fun e => hu2 e.symm, rfl⟩ h1
      have hm2 : (v - s₂) * x ∈ U :=
        h (v - s₂) ⟨s₂, hs₂, v, hv, fun e => hv2 e.symm, rfl⟩ h2
      show (u - v) * x ∈ U
      have e : (u - v) * x = (u - s₂) * x - (v - s₂) * x := by
        ring
      rw [e]
      exact AddSubgroup.sub_mem _ hm1 hm2
    · by_cases huv : u = v
      · subst huv
        show (u - u) * x ∈ U
        rw [sub_self, zero_mul]
        exact AddSubgroup.zero_mem _
      · exact h (u - v) ⟨v, hv, u, hu, fun e => huv e.symm, rfl⟩ hqdv
  have hle : AddSubgroup.closure
        {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d} ≤ H := by
    rw [AddSubgroup.closure_le]
    rintro d ⟨u, hu, v, hv, rfl⟩
    exact hdiff u hu v hv
  rw [hSprim] at hle
  have h1H : (1 : ZMod (2 ^ a * 3 ^ b)) ∈ H :=
    hle (AddSubgroup.mem_top 1)
  have : (1 : ZMod (2 ^ a * 3 ^ b)) * x ∈ U := h1H
  rwa [one_mul] at this

end Collapsing

section Fibers

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- 多重集计数 = 纤维基数。 -/
theorem count_map_eq_card_filter {M : ℕ}
    (f : ZMod (2 ^ a * 3 ^ b) → ZMod M) (v : ZMod M) :
    (D.val.map f).count v
      = (D.filter (fun d => f d = v)).card := by
  classical
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map, ← Finset.filter_val]
  exact congrArg Finset.card
    (Finset.filter_congr (fun d _ => eq_comm))

/-- 纤维基数转移：`ρ l` 单位时 `ρ` 纤维基数 =
`ρ(lD)` 中 `ρ l * w` 的计数。 -/
theorem fiber_card_eq_count {M : ℕ} [NeZero M]
    (ρ : ZMod (2 ^ a * 3 ^ b) →+* ZMod M)
    {l : ZMod (2 ^ a * 3 ^ b)} (hunit : IsUnit (ρ l))
    (w : ZMod M) :
    (D.filter (fun d => ρ d = w)).card
      = ((D.val.map (l * ·)).map ρ).count (ρ l * w) := by
  classical
  rw [Multiset.map_map, count_map_eq_card_filter]
  congr 1
  apply Finset.filter_congr
  intro d _
  show ρ d = w ↔ ρ (l * d) = ρ l * w
  rw [map_mul]
  constructor
  · intro e; rw [e]
  · intro e
    obtain ⟨u, hu⟩ := hunit
    have := congrArg (fun z => ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * z) e
    simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul] at this
    exact this

/-- `ρ₂ = castHom` 到 `ZMod (2^a)`。 -/
noncomputable def ρ2 (a b : ℕ) :
    ZMod (2 ^ a * 3 ^ b) →+* ZMod (2 ^ a) :=
  ZMod.castHom (dvd_mul_right _ _) _

/-- `ρ₃ = castHom` 到 `ZMod (3^b)`。 -/
noncomputable def ρ3 (a b : ℕ) :
    ZMod (2 ^ a * 3 ^ b) →+* ZMod (3 ^ b) :=
  ZMod.castHom (dvd_mul_left _ _) _

theorem ρ2_apply (l : ZMod (2 ^ a * 3 ^ b)) :
    ρ2 a b l = (l.val : ZMod (2 ^ a)) :=
  castHom_apply_val60 _ l

theorem ρ3_apply (l : ZMod (2 ^ a * 3 ^ b)) :
    ρ3 a b l = (l.val : ZMod (3 ^ b)) :=
  castHom_apply_val60 _ l

theorem isUnit_ρ2_of_odd (ha : 1 ≤ a)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 2 ∣ l.val) :
    IsUnit (ρ2 a b l) := by
  rw [ρ2_apply, ZMod.isUnit_iff_coprime]
  rw [Nat.coprime_pow_right_iff (by omega : 0 < a)]
  exact ((Nat.Prime.coprime_iff_not_dvd
    (by norm_num : Nat.Prime 2)).mpr hl).symm

theorem isUnit_ρ3_of_not_dvd (hb : 1 ≤ b)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 3 ∣ l.val) :
    IsUnit (ρ3 a b l) := by
  rw [ρ3_apply, ZMod.isUnit_iff_coprime]
  rw [Nat.coprime_pow_right_iff (by omega : 0 < b)]
  exact ((Nat.Prime.coprime_iff_not_dvd
    (by norm_num : Nat.Prime 3)).mpr hl).symm

/-- 三阶元在 `ρ₂` 下消失（3 在 `ZMod (2^a)` 单位）。 -/
theorem ρ2_eq_zero_of_order_three (ha : 1 ≤ a)
    {t : ZMod (2 ^ a * 3 ^ b)} (h3 : t + t + t = 0) :
    ρ2 a b t = 0 := by
  have h3t : (3 : ZMod (2 ^ a)) * ρ2 a b t = 0 := by
    have e : ρ2 a b (t + t + t) = 0 := by rw [h3]; simp
    rw [map_add, map_add] at e
    have : (3 : ZMod (2 ^ a)) * ρ2 a b t
        = ρ2 a b t + ρ2 a b t + ρ2 a b t := by ring
    rw [this, e]
  have hunit : IsUnit (3 : ZMod (2 ^ a)) := by
    rw [show (3 : ZMod (2 ^ a)) = ((3 : ℕ) : ZMod (2 ^ a)) by
      norm_num, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (by omega : 0 < a)]
    decide
  obtain ⟨u, hu⟩ := hunit
  have := congrArg (fun z => ((u⁻¹ : (ZMod (2 ^ a))ˣ) : ZMod (2 ^ a)) * z) h3t
  simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
    mul_zero] at this
  exact this

/-- 二阶元在 `ρ₃` 下消失（2 在 `ZMod (3^b)` 单位）。 -/
theorem ρ3_eq_zero_of_order_two (hb : 1 ≤ b)
    {h : ZMod (2 ^ a * 3 ^ b)} (h2 : h + h = 0) :
    ρ3 a b h = 0 := by
  have h2h : (2 : ZMod (3 ^ b)) * ρ3 a b h = 0 := by
    have e : ρ3 a b (h + h) = 0 := by rw [h2]; simp
    rw [map_add] at e
    have : (2 : ZMod (3 ^ b)) * ρ3 a b h
        = ρ3 a b h + ρ3 a b h := by ring
    rw [this, e]
  have hunit : IsUnit (2 : ZMod (3 ^ b)) := by
    rw [show (2 : ZMod (3 ^ b)) = ((2 : ℕ) : ZMod (3 ^ b)) by
      norm_num, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (by omega : 0 < b)]
    decide
  obtain ⟨u, hu⟩ := hunit
  have := congrArg (fun z => ((u⁻¹ : (ZMod (3 ^ b))ˣ) : ZMod (3 ^ b)) * z) h2h
  simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
    mul_zero] at this
  exact this

theorem ρ2_t0 (ha : 1 ≤ a) (hb : 1 ≤ b) : ρ2 a b (t0 a b) = 0 :=
  ρ2_eq_zero_of_order_three ha (t0_add_self_add_self hb)

theorem ρ3_t0_ne_zero (hb : 1 ≤ b) : ρ3 a b (t0 a b) ≠ 0 := by
  rw [ρ3_apply, t0]
  have hval : ((2 ^ a * 3 ^ (b - 1) : ℕ) :
      ZMod (2 ^ a * 3 ^ b)).val = 2 ^ a * 3 ^ (b - 1) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    apply (Nat.mul_lt_mul_left
      (pow_pos (by norm_num : (0:ℕ) < 2) a)).mpr
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  rw [hval]
  intro e
  have hv := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  have hdvd : 3 ^ b ∣ 2 ^ a * 3 ^ (b - 1) :=
    Nat.dvd_of_mod_eq_zero hv
  have hle := Nat.factorization_le_iff_dvd
    (by positivity : (3 ^ b) ≠ 0)
    (by positivity : (2 ^ a * 3 ^ (b - 1)) ≠ 0) |>.mpr hdvd
  have h3 := hle 3
  rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3),
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.Prime.factorization_pow
      (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
    at h3
  simp at h3
  omega

/-- kind T 奇行 ⇒ `ρ₂` 纤维基数被 3 整除。 -/
theorem three_dvd_fiber_card_ρ2 (ha : 1 ≤ a)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 2 ∣ l.val)
    (hT : KindT D l) (w : ZMod (2 ^ a)) :
    3 ∣ (D.filter (fun d => ρ2 a b d = w)).card := by
  haveI : NeZero (2 ^ a) := ⟨by positivity⟩
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  rw [fiber_card_eq_count (ρ2 a b)
    (isUnit_ρ2_of_odd ha hl) w, hM]
  have hρt : ρ2 a b t = 0 := ρ2_eq_zero_of_order_three ha ht3
  have hρ2t : ρ2 a b (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have hmap : ({y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t,
        y₂ + 2 * t} : Multiset (ZMod (2 ^ a * 3 ^ b))).map
        (ρ2 a b)
      = {ρ2 a b y₁, ρ2 a b y₁, ρ2 a b y₁, ρ2 a b y₂,
        ρ2 a b y₂, ρ2 a b y₂} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, map_mul, hρt, mul_zero,
      add_zero]
  rw [hmap]
  classical
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> omega

/-- kind A 互素 3 行 ⇒ `ρ₃` 纤维基数偶。 -/
theorem two_dvd_fiber_card_ρ3 (hb : 1 ≤ b)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 3 ∣ l.val)
    (hA : KindA D l) (w : ZMod (3 ^ b)) :
    2 ∣ (D.filter (fun d => ρ3 a b d = w)).card := by
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  rw [fiber_card_eq_count (ρ3 a b)
    (isUnit_ρ3_of_not_dvd hb hl) w, hM]
  have hρh : ρ3 a b h = 0 := ρ3_eq_zero_of_order_two hb hh2
  have hmap : ({x₁, x₁ + h, x₂, x₂ + h, x₃, x₃ + h} :
        Multiset (ZMod (2 ^ a * 3 ^ b))).map (ρ3 a b)
      = {ρ3 a b x₁, ρ3 a b x₁, ρ3 a b x₂, ρ3 a b x₂,
        ρ3 a b x₃, ρ3 a b x₃} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, hρh, add_zero]
  rw [hmap]
  classical
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> omega

/-- primitive 集在非平凡同态下不全消失。 -/
theorem exists_mem_map_ne_zero_of_primitive
    {R : Type*} [CommRing R]
    (φ : ZMod (2 ^ a * 3 ^ b) →+* R) (hφ1 : φ 1 ≠ 0)
    (hprim : SquareBatch55C.IsPrimitive55 D) :
    ∃ d ∈ D, φ d ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hker : AddSubgroup.closure
        {d | ∃ x ∈ D, ∃ y ∈ D, x - y = d}
      ≤ AddMonoidHom.ker φ.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    rintro d ⟨p, hp, r, hr, rfl⟩
    exact AddMonoidHom.mem_ker.mpr (by
      show φ (p - r) = 0
      rw [map_sub, hcon p hp, hcon r hr, sub_self])
  rw [hprim] at hker
  have h1mem := hker (AddSubgroup.mem_top
    (1 : ZMod (2 ^ a * 3 ^ b)))
  rw [AddMonoidHom.mem_ker] at h1mem
  change φ 1 = 0 at h1mem
  exact hφ1 h1mem

end Fibers

section PeriodThree

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

theorem one_ne_zero_zmod_pow_two (ha : 1 ≤ a) :
    (1 : ZMod (2 ^ a)) ≠ 0 := by
  haveI : Fact (1 < 2 ^ a) := ⟨by
    calc 1 < 2 := by norm_num
    _ ≤ 2 ^ a := Nat.le_self_pow (by omega) 2⟩
  exact one_ne_zero

theorem one_ne_zero_zmod_pow_three (hb : 1 ≤ b) :
    (1 : ZMod (3 ^ b)) ≠ 0 := by
  haveI : Fact (1 < 3 ^ b) := ⟨by
    calc 1 < 3 := by norm_num
    _ ≤ 3 ^ b := Nat.le_self_pow (by omega) 3⟩
  exact one_ne_zero

/-- 周期不变 ⇒ 双向周期（三阶）。 -/
theorem period_iff_of_invariant_three {D : Finset (ZMod (2 ^ a * 3 ^ b))}
    {t : ZMod (2 ^ a * 3 ^ b)} (h3 : t + t + t = 0)
    (hinv : ∀ x ∈ D, x + t ∈ D) :
    ∀ x, x ∈ D ↔ x + t ∈ D := by
  intro x
  constructor
  · exact hinv x
  · intro hx
    have h1 := hinv (x + t) hx
    have h2 := hinv (x + t + t) h1
    have e : x + t + t + t = x := by
      linear_combination h3
    rwa [e] at h2

/-- 周期不变 ⇒ 双向周期（二阶）。 -/
theorem period_iff_of_invariant_two {D : Finset (ZMod (2 ^ a * 3 ^ b))}
    {t : ZMod (2 ^ a * 3 ^ b)} (h2 : t + t = 0)
    (hinv : ∀ x ∈ D, x + t ∈ D) :
    ∀ x, x ∈ D ↔ x + t ∈ D := by
  intro x
  constructor
  · exact hinv x
  · intro hx
    have h1 := hinv (x + t) hx
    have e : x + t + t = x := by linear_combination h2
    rwa [e] at h1

/-- `ρ₂` 纤维基数恰 3。 -/
theorem fiber_card_ρ2_eq_three (ha : 1 ≤ a)
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 2 ∣ l.val)
    (hT : KindT D l) {x : ZMod (2 ^ a * 3 ^ b)} (hx : x ∈ D) :
    (D.filter (fun d => ρ2 a b d = ρ2 a b x)).card = 3 := by
  classical
  have hdvd := three_dvd_fiber_card_ρ2 ha hl hT (ρ2 a b x)
  have hpos : 0 < (D.filter (fun d => ρ2 a b d = ρ2 a b x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, by simp [hx]⟩
  have hle : (D.filter (fun d => ρ2 a b d = ρ2 a b x)).card ≤ 6 := by
    calc _ ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 6 := hD
  have hne6 : (D.filter (fun d => ρ2 a b d = ρ2 a b x)).card ≠ 6 := by
    intro h6
    have hfilter : D.filter (fun d => ρ2 a b d = ρ2 a b x) = D :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hD, h6])
    have hall : ∀ d ∈ D, ρ2 a b d = ρ2 a b x := by
      intro d hd
      have : d ∈ D.filter (fun d => ρ2 a b d = ρ2 a b x) := by
        rw [hfilter]; exact hd
      exact (Finset.mem_filter.mp this).2
    have hx0 : ρ2 a b x = 0 := by
      have := hall 0 h0D
      simpa using this.symm
    obtain ⟨d, hd, hd0⟩ := exists_mem_map_ne_zero_of_primitive
      (ρ2 a b) (by rw [map_one]; exact one_ne_zero_zmod_pow_two ha)
      hDprim
    exact hd0 (by rw [hall d hd, hx0])
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- kind T 行的两个三角形 `ρ₂` 值不同。 -/
theorem ρ2_triangles_ne (ha : 1 ≤ a) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 2 ∣ l.val)
    {t y₁ y₂ : ZMod (2 ^ a * 3 ^ b)}
    (ht3 : t + t + t = 0)
    (hM : D.val.map (l * ·)
      = {y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t, y₂ + 2 * t}) :
    ρ2 a b y₁ ≠ ρ2 a b y₂ := by
  intro hv
  have hρt : ρ2 a b t = 0 := ρ2_eq_zero_of_order_three ha ht3
  have hρ2t : ρ2 a b (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have hall : ∀ d ∈ D, ρ2 a b d = 0 := by
    intro d hd
    have hmem : l * d ∈ D.val.map (l * ·) := by
      rw [Multiset.mem_map]
      exact ⟨d, hd, rfl⟩
    rw [hM] at hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hmem
    have hρld : ρ2 a b (l * d) = ρ2 a b y₁ := by
      rcases hmem with e | e | e | e | e | e <;>
        have := congrArg (ρ2 a b) e <;>
        simp only [map_add, map_mul, hρt, mul_zero, add_zero]
          at this ⊢ <;>
        (solve
          | exact this
          | rw [this, hv])
    have hρy₁ : ρ2 a b y₁ = 0 := by
      have hmem0 : l * (0 : ZMod (2 ^ a * 3 ^ b))
          ∈ D.val.map (l * ·) := by
        rw [Multiset.mem_map]
        exact ⟨0, h0D, rfl⟩
      rw [hM] at hmem0
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hmem0
      rcases hmem0 with e | e | e | e | e | e <;>
        have := congrArg (ρ2 a b) e <;>
        simp only [mul_zero, map_zero, map_add, map_mul, hρt,
          mul_zero, add_zero] at this <;>
        (solve
          | exact this.symm
          | rw [hv]; exact this.symm)
    rw [hρy₁] at hρld
    rw [map_mul] at hρld
    have hunit := isUnit_ρ2_of_odd ha hl
    haveI : Nontrivial (ZMod (2 ^ a)) := by
      haveI : Fact (1 < 2 ^ a) := ⟨by
        calc 1 < 2 := by norm_num
        _ ≤ 2 ^ a := Nat.le_self_pow (by omega) 2⟩
      infer_instance
    obtain ⟨u, hu⟩ := hunit
    have hcan := congrArg
      (fun z => ((u⁻¹ : (ZMod (2 ^ a))ˣ) : ZMod (2 ^ a)) * z)
      hρld
    simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
      mul_zero] at hcan
    exact hcan
  obtain ⟨d, hd, hd0⟩ := exists_mem_map_ne_zero_of_primitive
    (ρ2 a b) (by rw [map_one]; exact one_ne_zero_zmod_pow_two ha)
    hDprim
  exact hd0 (hall d hd)

/-- 奇行 kind T：`ρ₂` 核内点的像落在 `T₃`。 -/
theorem mul_mem_U3_of_odd_row (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 2 ∣ l.val)
    (hT : KindT D l) {d : ZMod (2 ^ a * 3 ^ b)}
    (hd : d ∈ D) (hd0 : ρ2 a b d = 0) :
    l * d ∈ U3 a b := by
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  have hvne := ρ2_triangles_ne ha h0D hDprim hl ht3 hM
  have hρt : ρ2 a b t = 0 := ρ2_eq_zero_of_order_three ha ht3
  have hρ2t : ρ2 a b (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have htU : t ∈ U3 a b := by
    rcases eq_t0_or_two_t0 hb ht3 ht0 with rfl | rfl
    · exact t0_mem_U3
    · exact (mem_U3_iff hb).mpr (Or.inr (Or.inr rfl))
  have hρld : ρ2 a b (l * d) = 0 := by
    rw [map_mul, hd0, mul_zero]
  have hmem : l * d ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d, hd, rfl⟩
  rw [hM] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem
  have hmem0 : (0 : ZMod (2 ^ a * 3 ^ b))
      ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨0, h0D, by simp⟩
  rw [hM] at hmem0
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem0
  rcases hmem with e | e | e | e | e | e <;>
    rcases hmem0 with e0 | e0 | e0 | e0 | e0 | e0
  · suffices hld : l * d = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (-2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · suffices hld : l * d = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · suffices hld : l * d = (2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · suffices hld : l * d = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (-2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · suffices hld : l * d = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e0
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρld
  · suffices hld : l * d = (2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0
  · suffices hld : l * d = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e0

/-- 奇行 kind T：同一 `ρ₂` 纤维两点的差像落在 `T₃`。 -/
theorem mul_sub_mem_U3_of_odd_row (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 2 ∣ l.val)
    (hT : KindT D l) {d d' : ZMod (2 ^ a * 3 ^ b)}
    (hd : d ∈ D) (hd' : d' ∈ D)
    (hρeq : ρ2 a b d = ρ2 a b d') :
    l * (d - d') ∈ U3 a b := by
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  have hvne := ρ2_triangles_ne ha h0D hDprim hl ht3 hM
  have hρt : ρ2 a b t = 0 := ρ2_eq_zero_of_order_three ha ht3
  have hρ2t : ρ2 a b (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have htU : t ∈ U3 a b := by
    rcases eq_t0_or_two_t0 hb ht3 ht0 with rfl | rfl
    · exact t0_mem_U3
    · exact (mem_U3_iff hb).mpr (Or.inr (Or.inr rfl))
  have hρeq' : ρ2 a b (l * d) = ρ2 a b (l * d') := by
    rw [map_mul, map_mul, hρeq]
  have hmem : l * d ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d, hd, rfl⟩
  rw [hM] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem
  have hmem' : l * d' ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d', hd', rfl⟩
  rw [hM] at hmem'
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem'
  rcases hmem with e | e | e | e | e | e <;>
    rcases hmem' with e' | e' | e' | e' | e' | e'
  · suffices hld : l * (d - d') = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (-2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · suffices hld : l * (d - d') = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · suffices hld : l * (d - d') = (2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · suffices hld : l * (d - d') = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (-2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · suffices hld : l * (d - d') = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (-1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hvne
    have e1 := congrArg (ρ2 a b) e
    have e2 := congrArg (ρ2 a b) e'
    try simp only [map_add, hρt, hρ2t, add_zero,
      map_zero] at e1 e2
    linear_combination e1 - e2 - hρeq'
  · suffices hld : l * (d - d') = (2 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (1 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'
  · suffices hld : l * (d - d') = (0 : ℤ) • t by
      rw [hld]; exact zsmul_mem htU _
    linear_combination e - e'

end PeriodThree

section CollapsingTwo

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- **Lemma 10.10(a)（q = 2）**：一切奇行 kind T
⇒ `D` 有三阶周期。 -/
theorem period_three_of_forall_odd_row_kindT
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S)
    (hT : ∀ l, IsRow S l → ¬ 2 ∣ l.val → KindT D l) :
    ∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D ↔ x + t ∈ D := by
  classical
  haveI := neZero23 (a := a) (b := b)
  -- 锚定奇行
  have h2dvdN : 2 ∣ 2 ^ a * 3 ^ b :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  obtain ⟨s₁, hs₁, hs₁2⟩ := exists_mem_not_dvd_of_primitive
    (q := 2) (by norm_num) h2dvdN hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e; apply hs₁2; rw [e]; simp
  have hrow₁ : IsRow S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  -- 纤维 D0、D1
  set D0 := D.filter (fun d => ρ2 a b d = 0) with hD0def
  have hD0card : D0.card = 3 := by
    have h := fiber_card_ρ2_eq_three ha hD h0D hDprim hs₁2
      (hT s₁ hrow₁ hs₁2) h0D
    simpa [hD0def] using h
  obtain ⟨d₁, hd₁, hd₁0⟩ := exists_mem_map_ne_zero_of_primitive
    (ρ2 a b) (by rw [map_one]; exact one_ne_zero_zmod_pow_two ha)
    hDprim
  set v := ρ2 a b d₁ with hvdef
  set D1 := D.filter (fun d => ρ2 a b d = v) with hD1def
  have hD1card : D1.card = 3 :=
    fiber_card_ρ2_eq_three ha hD h0D hDprim hs₁2
      (hT s₁ hrow₁ hs₁2) hd₁
  have hd₁D1 : d₁ ∈ D1 := by simp [hD1def, hd₁, hvdef]
  have hdisj : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    have e0 : ρ2 a b y = 0 := (Finset.mem_filter.mp hy0).2
    have e1 : ρ2 a b y = v := (Finset.mem_filter.mp hy1).2
    exact hd₁0 (by rw [← e1, e0])
  have hunion : D0 ∪ D1 = D := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset
        (by rw [hD0def]; exact Finset.filter_subset _ _)
        (by rw [hD1def]; exact Finset.filter_subset _ _)
    · rw [hD, Finset.card_union_of_disjoint hdisj, hD0card,
        hD1card]
  -- U3 的 Finset 形
  set U3fin : Finset (ZMod (2 ^ a * 3 ^ b)) :=
    {0, t0 a b, 2 * t0 a b} with hU3findef
  have ht0ne : t0 a b ≠ 0 := t0_ne_zero hb
  have h2t0ne : 2 * t0 a b ≠ 0 := by
    intro e
    apply ht0ne
    have h3 := t0_add_self_add_self (a := a) hb
    linear_combination h3 - e
  have ht02t0 : t0 a b ≠ 2 * t0 a b := by
    intro e
    apply ht0ne
    linear_combination -e
  have hU3card : U3fin.card = 3 := by
    rw [hU3findef]
    simp [Finset.card_insert_of_notMem, ht0ne, h2t0ne, ht02t0,
      Ne.symm ht0ne, Ne.symm h2t0ne, Ne.symm ht02t0]
  have hmemU3fin : ∀ x, x ∈ U3fin ↔ x ∈ U3 a b := by
    intro x
    rw [hU3findef, mem_U3_iff hb]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  -- D0 = U3fin：(R) 给 D0 ⊆ U3
  have hD0sub : D0 ⊆ U3fin := by
    intro d hd
    rw [hmemU3fin]
    have hdD : d ∈ D := Finset.mem_filter.mp hd |>.1
    have hd0 : ρ2 a b d = 0 := (Finset.mem_filter.mp hd).2
    exact mem_of_forall_row_mul_mem (q := 2) (by norm_num)
      h2dvdN hSprim (fun l hlrow hlodd =>
        mul_mem_U3_of_odd_row ha hb h0D hDprim hlodd
          (hT l hlrow hlodd) hdD hd0)
  have hD0eq : D0 = U3fin :=
    Finset.eq_of_subset_of_card_le hD0sub
      (by rw [hU3card, hD0card])
  -- D1 = d₁ + U3fin
  have hD1sub : D1 ⊆ U3fin.image (d₁ + ·) := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hxv : ρ2 a b x = v := (Finset.mem_filter.mp hx).2
    have hdiffU : x - d₁ ∈ U3 a b :=
      mem_of_forall_row_mul_mem (q := 2) (by norm_num)
        h2dvdN hSprim (fun l hlrow hlodd =>
          mul_sub_mem_U3_of_odd_row ha hb h0D hDprim hlodd
            (hT l hlrow hlodd) hxD hd₁ (by rw [hxv]))
    rw [Finset.mem_image]
    exact ⟨x - d₁, (hmemU3fin _).mpr hdiffU, by abel⟩
  have himagecard : (U3fin.image (d₁ + ·)).card = 3 := by
    rw [Finset.card_image_of_injective _ (fun x y h =>
      add_left_cancel h), hU3card]
  have hD1eq : D1 = U3fin.image (d₁ + ·) :=
    Finset.eq_of_subset_of_card_le hD1sub
      (by rw [himagecard, hD1card])
  -- 周期不变
  refine ⟨t0 a b, t0_add_self_add_self hb, ht0ne, ?_⟩
  apply period_iff_of_invariant_three (t0_add_self_add_self hb)
  intro x hx
  have hx01 : x ∈ D0 ∪ D1 := by rw [hunion]; exact hx
  rcases Finset.mem_union.mp hx01 with hx0 | hx1
  · have hxU : x ∈ U3 a b := (hmemU3fin x).mp (by
      rw [← hD0eq]; exact hx0)
    have : x + t0 a b ∈ D0 := by
      rw [hD0eq]
      exact (hmemU3fin _).mpr
        (AddSubgroup.add_mem _ hxU t0_mem_U3)
    exact Finset.mem_filter.mp this |>.1
  · rw [hD1eq, Finset.mem_image] at hx1
    obtain ⟨u, hu, rfl⟩ := hx1
    have huU : u ∈ U3 a b := (hmemU3fin u).mp hu
    have hmem : d₁ + u + t0 a b ∈ D1 := by
      rw [hD1eq, Finset.mem_image]
      exact ⟨u + t0 a b,
        (hmemU3fin _).mpr
          (AddSubgroup.add_mem _ huU t0_mem_U3), by abel⟩
    exact Finset.mem_filter.mp hmem |>.1

end CollapsingTwo

section CollapsingThree

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- kind T 多重集在 `+t` 平移下不变。 -/
theorem kindT_map_add_self {l t y₁ y₂ : ZMod (2 ^ a * 3 ^ b)}
    (ht3 : t + t + t = 0)
    (hM : D.val.map (l * ·)
      = {y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t, y₂ + 2 * t}) :
    (D.val.map (l * ·)).map (· + t) = D.val.map (l * ·) := by
  classical
  rw [hM]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton]
  have e1 : y₁ + 2 * t + t = y₁ := by linear_combination ht3
  have e2 : y₂ + 2 * t + t = y₂ := by linear_combination ht3
  have e3 : y₁ + t + t = y₁ + 2 * t := by ring
  have e4 : y₂ + t + t = y₂ + 2 * t := by ring
  rw [e1, e2, e3, e4]
  rw [Multiset.ext]
  intro z
  simp only [Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

/-- 计数在平移下不变。 -/
theorem count_map_add {M : Multiset (ZMod (3 ^ b))}
    (z c : ZMod (3 ^ b)) :
    (M.map (· + c)).count (z + c) = M.count z := by
  classical
  induction M using Multiset.induction with
  | empty => simp
  | cons x M ih =>
    simp only [Multiset.map_cons, Multiset.count_cons]
    by_cases hxz : x = z
    · subst hxz
      simp [ih]
    · have hne : x + c ≠ z + c :=
        fun e => hxz (add_right_cancel e)
      simp [hxz, hne, ih]

/-- `ρ₃` 纤维基数恰 2（`(4,2)` 型由 kind T 行排除，
Bell Lemma 10.10(b) 的型排除）。 -/
theorem fiber_card_ρ3_eq_two (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 3 ∣ l.val)
    (hA : KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b)} (hT : KindT D l')
    {x : ZMod (2 ^ a * 3 ^ b)} (hx : x ∈ D) :
    (D.filter (fun d => ρ3 a b d = ρ3 a b x)).card = 2 := by
  classical
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  have hdvd := two_dvd_fiber_card_ρ3 hb hl hA (ρ3 a b x)
  have hpos : 0 < (D.filter (fun d => ρ3 a b d = ρ3 a b x)).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, by simp [hx]⟩
  have hle : (D.filter (fun d => ρ3 a b d = ρ3 a b x)).card ≤ 6 := by
    calc _ ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 6 := hD
  have hne6 : (D.filter (fun d => ρ3 a b d = ρ3 a b x)).card ≠ 6 := by
    intro h6
    have hfilter : D.filter (fun d => ρ3 a b d = ρ3 a b x) = D :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hD, h6])
    have hall : ∀ d ∈ D, ρ3 a b d = ρ3 a b x := by
      intro d hd
      have : d ∈ D.filter (fun d => ρ3 a b d = ρ3 a b x) := by
        rw [hfilter]; exact hd
      exact (Finset.mem_filter.mp this).2
    have hx0 : ρ3 a b x = 0 := by
      have := hall 0 h0D
      simpa using this.symm
    obtain ⟨d, hd, hd0⟩ := exists_mem_map_ne_zero_of_primitive
      (ρ3 a b)
      (by rw [map_one]; exact one_ne_zero_zmod_pow_three hb)
      hDprim
    exact hd0 (by rw [hall d hd, hx0])
  -- 排除 4
  have hne4 : (D.filter (fun d => ρ3 a b d = ρ3 a b x)).card ≠ 4 := by
    intro h4
    obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
    -- ρ₃ t 三阶
    have hρt_ne : ρ3 a b t ≠ 0 := by
      rcases eq_t0_or_two_t0 hb ht3 ht0 with rfl | rfl
      · exact ρ3_t0_ne_zero hb
      · rw [map_mul]
        have hρ2 : ρ3 a b (2 : ZMod (2 ^ a * 3 ^ b)) = 2 :=
          map_ofNat _ _
        rw [hρ2]
        intro e
        have hunit : IsUnit (2 : ZMod (3 ^ b)) := by
          rw [show (2 : ZMod (3 ^ b))
              = ((2 : ℕ) : ZMod (3 ^ b)) by norm_num,
            ZMod.isUnit_iff_coprime,
            Nat.coprime_pow_right_iff (by omega : 0 < b)]
          decide
        haveI : Nontrivial (ZMod (3 ^ b)) := by
          haveI : Fact (1 < 3 ^ b) := ⟨by
            calc 1 < 3 := by norm_num
            _ ≤ 3 ^ b := Nat.le_self_pow (by omega) 3⟩
          infer_instance
        apply ρ3_t0_ne_zero hb
        obtain ⟨u, hu⟩ := hunit
        have hcan := congrArg
          (fun z => ((u⁻¹ : (ZMod (3 ^ b))ˣ) : ZMod (3 ^ b)) * z)
          e
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
          mul_zero] at hcan
        exact hcan
    set M := (D.val.map (l' * ·)).map (ρ3 a b) with hMdef
    set z := ρ3 a b l' * ρ3 a b x with hzdef
    -- count z ≥ 4
    have hcount_ge : 4 ≤ M.count z := by
      rw [hMdef, Multiset.map_map, count_map_eq_card_filter]
      calc 4 = (D.filter (fun d => ρ3 a b d = ρ3 a b x)).card := h4.symm
      _ ≤ (D.filter (fun d => ρ3 a b (l' * d) = z)).card := by
          apply Finset.card_le_card
          intro d hd
          rw [Finset.mem_filter] at hd ⊢
          refine ⟨hd.1, ?_⟩
          rw [map_mul, hd.2, hzdef]
    -- count 在 +ρ₃t 下不变
    have hcount_shift : ∀ w : ZMod (3 ^ b),
        M.count (w + ρ3 a b t) = M.count w := by
      intro w
      have e : M.map (· + ρ3 a b t) = M := by
        calc M.map (· + ρ3 a b t)
            = ((D.val.map (l' * ·)).map (· + t)).map (ρ3 a b) := by
              rw [hMdef, Multiset.map_map, Multiset.map_map]
              conv_rhs => rw [Multiset.map_map, Multiset.map_map]
              apply Multiset.map_congr rfl
              intro d _
              simp [map_add]
        _ = M := by
              rw [hMdef, kindT_map_add_self ht3 hM]
      calc M.count (w + ρ3 a b t)
          = (M.map (· + ρ3 a b t)).count (w + ρ3 a b t) := by
            rw [e]
      _ = M.count w := count_map_add w (ρ3 a b t)
    have hc1 : M.count (z + ρ3 a b t) = M.count z :=
      hcount_shift z
    have hc2 : M.count (z + 2 * ρ3 a b t) = M.count z := by
      have e : z + 2 * ρ3 a b t = (z + ρ3 a b t) + ρ3 a b t := by
        ring
      rw [e, hcount_shift, hc1]
    -- 三个不同值的计数和 ≤ 6
    have hdistinct : z ≠ z + ρ3 a b t ∧ z ≠ z + 2 * ρ3 a b t
        ∧ z + ρ3 a b t ≠ z + 2 * ρ3 a b t := by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        apply hρt_ne
        have : z + ρ3 a b t = z + 0 := by rw [← e, add_zero]
        exact add_left_cancel this
      · intro e
        have h2 : (2 : ZMod (3 ^ b)) * ρ3 a b t = 0 := by
          have : z + 2 * ρ3 a b t = z + 0 := by
            rw [← e, add_zero]
          exact add_left_cancel this
        have hunit : IsUnit (2 : ZMod (3 ^ b)) := by
          rw [show (2 : ZMod (3 ^ b))
              = ((2 : ℕ) : ZMod (3 ^ b)) by norm_num,
            ZMod.isUnit_iff_coprime,
            Nat.coprime_pow_right_iff (by omega : 0 < b)]
          decide
        haveI : Nontrivial (ZMod (3 ^ b)) := by
          haveI : Fact (1 < 3 ^ b) := ⟨by
            calc 1 < 3 := by norm_num
            _ ≤ 3 ^ b := Nat.le_self_pow (by omega) 3⟩
          infer_instance
        apply hρt_ne
        obtain ⟨u, hu⟩ := hunit
        have hcan := congrArg
          (fun z => ((u⁻¹ : (ZMod (3 ^ b))ˣ) : ZMod (3 ^ b)) * z)
          h2
        simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul,
          mul_zero] at hcan
        exact hcan
      · intro e
        apply hρt_ne
        have : (z + ρ3 a b t) + ρ3 a b t
            = (z + ρ3 a b t) + 0 := by
          rw [add_zero]
          linear_combination -e
        exact add_left_cancel this
    have hsum_le : M.count z + M.count (z + ρ3 a b t)
        + M.count (z + 2 * ρ3 a b t) ≤ 6 := by
      have hcardM : M.card = 6 := by
        rw [hMdef, Multiset.card_map, Multiset.card_map]
        exact hD
      have hsum := Multiset.toFinset_sum_count_eq M
      rw [hcardM] at hsum
      have hsub : ({z, z + ρ3 a b t, z + 2 * ρ3 a b t} :
          Finset (ZMod (3 ^ b))) ⊆ M.toFinset := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [Multiset.mem_toFinset, ← Multiset.count_pos]
        rcases hw with rfl | rfl | rfl
        · omega
        · rw [hc1]; omega
        · rw [hc2]; omega
      calc M.count z + M.count (z + ρ3 a b t)
            + M.count (z + 2 * ρ3 a b t)
          = ∑ w ∈ ({z, z + ρ3 a b t, z + 2 * ρ3 a b t} :
              Finset (ZMod (3 ^ b))), M.count w := by
            rw [Finset.sum_insert (by
              simp [hdistinct.1, hdistinct.2.1]),
              Finset.sum_insert (by simp [hdistinct.2.2]),
              Finset.sum_singleton]
            ring
      _ ≤ ∑ w ∈ M.toFinset, M.count w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun w _ _ => Nat.zero_le _)
      _ = 6 := hsum
    omega
  obtain ⟨k, hk⟩ := hdvd
  omega

end CollapsingThree

section PeriodTwo

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- `ρ₃(lD)` 中每个值计数恰为纤维基数 2 或 0。 -/
theorem count_ρ3_le_two (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 3 ∣ l.val)
    (hA : KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b)} (hT : KindT D l')
    (z : ZMod (3 ^ b)) :
    ((D.val.map (l * ·)).map (ρ3 a b)).count z ≤ 2 := by
  classical
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  by_cases hz : z ∈ (D.val.map (l * ·)).map (ρ3 a b)
  · rw [Multiset.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [Multiset.mem_map] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    have hcount : ((D.val.map (l * ·)).map (ρ3 a b)).count
          (ρ3 a b (l * d)) = 2 := by
      rw [map_mul, ← fiber_card_eq_count (ρ3 a b)
        (isUnit_ρ3_of_not_dvd hb hl) (ρ3 a b d)]
      exact fiber_card_ρ3_eq_two ha hb hD h0D hDprim hl hA hT hd
    rw [hcount]
  · rw [Multiset.count_eq_zero_of_notMem hz]
    exact Nat.zero_le 2

/-- kind A 行的三个对径对 `ρ₃` 值两两不同。 -/
theorem ρ3_pairs_ne (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 3 ∣ l.val)
    {h x₁ x₂ x₃ : ZMod (2 ^ a * 3 ^ b)}
    (hh2 : h + h = 0) (hh0 : h ≠ 0)
    (hM : D.val.map (l * ·)
      = {x₁, x₁ + h, x₂, x₂ + h, x₃, x₃ + h})
    {l' : ZMod (2 ^ a * 3 ^ b)} (hT : KindT D l') :
    ρ3 a b x₁ ≠ ρ3 a b x₂ ∧ ρ3 a b x₁ ≠ ρ3 a b x₃
      ∧ ρ3 a b x₂ ≠ ρ3 a b x₃ := by
  classical
  haveI : NeZero (3 ^ b) := ⟨by positivity⟩
  have hA : KindA D l := ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩
  have hρh : ρ3 a b h = 0 := ρ3_eq_zero_of_order_two hb hh2
  have hmap : (D.val.map (l * ·)).map (ρ3 a b)
      = {ρ3 a b x₁, ρ3 a b x₁, ρ3 a b x₂, ρ3 a b x₂,
        ρ3 a b x₃, ρ3 a b x₃} := by
    rw [hM]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, hρh, add_zero]
  have hcount_le := fun z => count_ρ3_le_two ha hb hD h0D
    hDprim hl hA hT z
  refine ⟨?_, ?_, ?_⟩ <;> intro hv
  · have hge : 4 ≤ ((D.val.map (l * ·)).map (ρ3 a b)).count
        (ρ3 a b x₁) := by
      rw [hmap]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have := hcount_le (ρ3 a b x₁)
    omega
  · have hge : 4 ≤ ((D.val.map (l * ·)).map (ρ3 a b)).count
        (ρ3 a b x₁) := by
      rw [hmap]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have := hcount_le (ρ3 a b x₁)
    omega
  · have hge : 4 ≤ ((D.val.map (l * ·)).map (ρ3 a b)).count
        (ρ3 a b x₂) := by
      rw [hmap]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have := hcount_le (ρ3 a b x₂)
    omega

/-- 互素 3 行 kind A：同一 `ρ₃` 纤维两点差的二倍像为零。 -/
theorem mul_two_sub_eq_zero_of_not_dvd3_row
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod (2 ^ a * 3 ^ b)} (hl : ¬ 3 ∣ l.val)
    (hA : KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b)} (hT : KindT D l')
    {d d' : ZMod (2 ^ a * 3 ^ b)}
    (hd : d ∈ D) (hd' : d' ∈ D)
    (hρeq : ρ3 a b d = ρ3 a b d') :
    l * (2 * (d - d')) = 0 := by
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  obtain ⟨hv12, hv13, hv23⟩ := ρ3_pairs_ne ha hb hD h0D
    hDprim hl hh2 hh0 hM hT
  have hρh : ρ3 a b h = 0 := ρ3_eq_zero_of_order_two hb hh2
  have hρ2h : ρ3 a b (2 * h) = 0 := by
    rw [map_mul, hρh, mul_zero]
  have hρeq' : ρ3 a b (l * d) = ρ3 a b (l * d') := by
    rw [map_mul, map_mul, hρeq]
  have hmem : l * d ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d, hd, rfl⟩
  rw [hM] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem
  have hmem' : l * d' ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d', hd', rfl⟩
  rw [hM] at hmem'
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem'
  rcases hmem with e | e | e | e | e | e <;>
    rcases hmem' with e' | e' | e' | e' | e' | e'
  · linear_combination 2 * e - 2 * e'
  · linear_combination 2 * e - 2 * e' - hh2
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · linear_combination 2 * e - 2 * e' + hh2
  · linear_combination 2 * e - 2 * e'
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · linear_combination 2 * e - 2 * e'
  · linear_combination 2 * e - 2 * e' - hh2
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv12
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · linear_combination 2 * e - 2 * e' + hh2
  · linear_combination 2 * e - 2 * e'
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination -e1 + e2 + hρeq'
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · linear_combination 2 * e - 2 * e'
  · linear_combination 2 * e - 2 * e' - hh2
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv13
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · exfalso; apply hv23
    have e1 := congrArg (ρ3 a b) e
    have e2 := congrArg (ρ3 a b) e'
    try simp only [map_add, hρh, hρ2h, add_zero]
      at e1 e2
    linear_combination e1 - e2 - hρeq'
  · linear_combination 2 * e - 2 * e' + hh2
  · linear_combination 2 * e - 2 * e'

/-- **Lemma 10.10(b)（q = 3）**：一切互素 3 行 kind A
（且有 kind T 行排除 `(4,2)` 型）⇒ `D` 有二阶周期。 -/
theorem period_two_of_forall_not_dvd3_row_kindA
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S)
    (hA : ∀ l, IsRow S l → ¬ 3 ∣ l.val → KindA D l)
    {l' : ZMod (2 ^ a * 3 ^ b)} (hl'row : IsRow S l')
    (hT : KindT D l') :
    ∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D ↔ x + t ∈ D := by
  classical
  haveI := neZero23 (a := a) (b := b)
  have h3dvdN : 3 ∣ 2 ^ a * 3 ^ b :=
    dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  obtain ⟨s₁, hs₁, hs₁3⟩ := exists_mem_not_dvd_of_primitive
    (q := 3) (by norm_num) h3dvdN hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e; apply hs₁3; rw [e]; simp
  have hrow₁ : IsRow S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  refine ⟨h0 a b, h0_add_self ha, h0_ne_zero ha, ?_⟩
  apply period_iff_of_invariant_two (h0_add_self ha)
  intro x hx
  -- 纤维基数 2，取另一点 x'
  set F := D.filter (fun d => ρ3 a b d = ρ3 a b x) with hFdef
  have hFcard : F.card = 2 :=
    fiber_card_ρ3_eq_two ha hb hD h0D hDprim hs₁3
      (hA s₁ hrow₁ hs₁3) hT hx
  have hxF : x ∈ F := by simp [hFdef, hx]
  obtain ⟨x', hx'F, hx'ne⟩ : ∃ x' ∈ F, x' ≠ x := by
    by_contra hcon
    push Not at hcon
    have hsub : F ⊆ {x} := by
      intro y hy
      simp only [Finset.mem_singleton]
      exact hcon y hy
    have := Finset.card_le_card hsub
    rw [hFcard] at this
    simp at this
  have hx'D : x' ∈ D := (Finset.mem_filter.mp hx'F).1
  have hρeq : ρ3 a b x = ρ3 a b x' :=
    ((Finset.mem_filter.mp hx'F).2).symm
  -- (R)：2 * (x - x') = 0
  have h2sub : (2 : ZMod (2 ^ a * 3 ^ b)) * (x - x') = 0 := by
    have hmem := mem_of_forall_row_mul_mem (q := 3)
      (by norm_num) h3dvdN hSprim
      (U := (⊥ : AddSubgroup (ZMod (2 ^ a * 3 ^ b))))
      (x := 2 * (x - x'))
      (fun l hlrow hl3 => by
        rw [AddSubgroup.mem_bot]
        exact mul_two_sub_eq_zero_of_not_dvd3_row ha hb hD h0D
          hDprim hl3 (hA l hlrow hl3) hT hx hx'D hρeq)
    rwa [AddSubgroup.mem_bot] at hmem
  have hsub_ne : x - x' ≠ 0 := by
    intro e
    exact hx'ne (eq_of_sub_eq_zero e).symm
  have hsub_eq : x - x' = h0 a b := by
    apply eq_h0 ha _ hsub_ne
    linear_combination h2sub
  have e : x + h0 a b = x' := by
    have hh := h0_add_self (a := a) (b := b) ha
    linear_combination hsub_eq + hh
  rw [e]
  exact hx'D

end PeriodTwo

section UnitRow

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- **Lemma 10.9（kind A）**：单位行 kind A ⇒ 二阶周期。 -/
theorem period_two_of_unit_row_kindA
    {l : ZMod (2 ^ a * 3 ^ b)} (hunit : IsUnit l)
    (hA : KindA D l) :
    ∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D ↔ x + t ∈ D := by
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  obtain ⟨u, hu⟩ := hunit
  set t := ((u⁻¹ : (ZMod (2 ^ a * 3 ^ b))ˣ) : ZMod (2 ^ a * 3 ^ b)) * h with htdef
  have hlt : l * t = h := by
    rw [htdef, ← hu]
    simp [mul_assoc]
  refine ⟨t, by
    rw [htdef, ← mul_add, hh2, mul_zero], by
    intro e
    apply hh0
    rw [← hlt, e, mul_zero], ?_⟩
  apply period_iff_of_invariant_two (by
    rw [htdef, ← mul_add, hh2, mul_zero])
  intro x hx
  have hmem : l * x ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨x, hx, rfl⟩
  rw [hM] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem
  have hmem' : l * x + h ∈ D.val.map (l * ·) := by
    rw [hM]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    rcases hmem with e | e | e | e | e | e
    · right; left; rw [e]
    · left; linear_combination e + hh2
    · right; right; right; left; rw [e]
    · right; right; left; linear_combination e + hh2
    · right; right; right; right; right; rw [e]
    · right; right; right; right; left
      linear_combination e + hh2
  rw [Multiset.mem_map] at hmem'
  obtain ⟨x', hx', hx'eq⟩ := hmem'
  have e : x + t = x' := by
    have hkey : l * (x + t) = l * x' := by
      calc l * (x + t) = l * x + h := by
            rw [mul_add, hlt]
      _ = l * x' := hx'eq.symm
    have hcan := congrArg
      (fun z => ((u⁻¹ : (ZMod (2 ^ a * 3 ^ b))ˣ) :
        ZMod (2 ^ a * 3 ^ b)) * z) hkey
    simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      at hcan
    exact hcan
  rw [e]
  exact hx'

/-- **Lemma 10.9（kind T）**：单位行 kind T ⇒ 三阶周期。 -/
theorem period_three_of_unit_row_kindT
    {l : ZMod (2 ^ a * 3 ^ b)} (hunit : IsUnit l)
    (hT : KindT D l) :
    ∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D ↔ x + t ∈ D := by
  obtain ⟨t₀, y₁, y₂, ht3, ht0, hM⟩ := hT
  obtain ⟨u, hu⟩ := hunit
  set t := ((u⁻¹ : (ZMod (2 ^ a * 3 ^ b))ˣ) : ZMod (2 ^ a * 3 ^ b)) * t₀ with htdef
  have hlt : l * t = t₀ := by
    rw [htdef, ← hu]
    simp [mul_assoc]
  have ht3' : t + t + t = 0 := by
    rw [htdef, ← mul_add, ← mul_add, ht3, mul_zero]
  refine ⟨t, ht3', by
    intro e
    apply ht0
    rw [← hlt, e, mul_zero], ?_⟩
  apply period_iff_of_invariant_three ht3'
  intro x hx
  have hmem : l * x ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨x, hx, rfl⟩
  rw [hM] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem
  have hmem' : l * x + t₀ ∈ D.val.map (l * ·) := by
    rw [hM]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    rcases hmem with e | e | e | e | e | e
    · right; left; rw [e]
    · right; right; left
      rw [e]; ring
    · left; linear_combination e + ht3
    · right; right; right; right; left; rw [e]
    · right; right; right; right; right
      rw [e]; ring
    · right; right; right; left
      linear_combination e + ht3
  rw [Multiset.mem_map] at hmem'
  obtain ⟨x', hx', hx'eq⟩ := hmem'
  have e : x + t = x' := by
    have hkey : l * (x + t) = l * x' := by
      calc l * (x + t) = l * x + t₀ := by
            rw [mul_add, hlt]
      _ = l * x' := hx'eq.symm
    have hcan := congrArg
      (fun z => ((u⁻¹ : (ZMod (2 ^ a * 3 ^ b))ˣ) :
        ZMod (2 ^ a * 3 ^ b)) * z) hkey
    simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      at hcan
    exact hcan
  rw [e]
  exact hx'

end UnitRow

/-! ## §5 主定理：Bell Thm 10.11（`n = 2^a 3^b` reduced 形） -/

section Main

variable {a b : ℕ} {D S : Finset (ZMod (2 ^ a * 3 ^ b))}

/-- **Bell Theorem 10.11（六点二分，`m = 1` 形）**：
reduced 六点对 `(D, S)` 在 `ZMod (2^a * 3^b)` 中，
`D` 有二阶周期或三阶周期。 -/
theorem bell_10_11_reduced23
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ D ↔ x + t ∈ D)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ D ↔ x + t ∈ D) := by
  haveI := neZero23 (a := a) (b := b)
  obtain ⟨ha, hb⟩ := one_le_a_b hD hS h0D h0S hSprim hspec
  by_cases hcase1 : ∀ l, IsRow S l → ¬ 2 ∣ l.val → KindT D l
  · right
    exact period_three_of_forall_odd_row_kindT ha hb hD hS
      h0D h0S hDprim hSprim hspec hcase1
  · by_cases hcase2 : ∀ l, IsRow S l → ¬ 3 ∣ l.val → KindA D l
    · left
      obtain ⟨l', hl'row, hT, -⟩ := exists_pure_kindT_row
        hD hS h0D h0S hSprim hspec
      exact period_two_of_forall_not_dvd3_row_kindA ha hb hD hS
        h0D h0S hDprim hSprim hspec hcase2 hl'row hT
    · -- 单位行存在（Lemma 10.9 收尾）
      have h2dvdN : 2 ∣ 2 ^ a * 3 ^ b :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h3dvdN : 3 ∣ 2 ^ a * 3 ^ b :=
        dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      obtain ⟨s₂, hs₂, hs₂2⟩ := exists_mem_not_dvd_of_primitive
        (q := 2) (by norm_num) h2dvdN hSprim
      obtain ⟨s₃, hs₃, hs₃3⟩ := exists_mem_not_dvd_of_primitive
        (q := 3) (by norm_num) h3dvdN hSprim
      -- 找单位行 l
      obtain ⟨l, hlrow, hl2, hl3⟩ :
          ∃ l, IsRow S l ∧ ¬ 2 ∣ l.val ∧ ¬ 3 ∣ l.val := by
        by_cases h23 : ¬ 3 ∣ s₂.val
        · have hs₂0 : s₂ ≠ 0 := by
            intro e; apply hs₂2; rw [e]; simp
          exact ⟨s₂, ⟨0, h0S, s₂, hs₂,
            fun e => hs₂0 e.symm, by simp⟩, hs₂2, h23⟩
        · by_cases h32 : ¬ 2 ∣ s₃.val
          · have hs₃0 : s₃ ≠ 0 := by
              intro e; apply hs₃3; rw [e]; simp
            exact ⟨s₃, ⟨0, h0S, s₃, hs₃,
              fun e => hs₃0 e.symm, by simp⟩, h32, hs₃3⟩
          · push Not at h23 h32
            -- l = s₂ - s₃：奇且不被 3 整除
            have hs₂s₃ : s₂ ≠ s₃ := by
              intro e
              apply hs₂2
              rw [e]
              exact h32
            refine ⟨s₂ - s₃, ⟨s₃, hs₃, s₂, hs₂, fun e => hs₂s₃ e.symm,
              rfl⟩, ?_, ?_⟩
            · rw [dvd_val_iff_castHom_eq_zero h2dvdN, map_sub,
                sub_eq_zero]
              intro e
              have e2 : ZMod.castHom h2dvdN (ZMod 2) s₃ = 0 :=
                (dvd_val_iff_castHom_eq_zero h2dvdN s₃).mp h32
              rw [← e] at e2
              exact hs₂2
                ((dvd_val_iff_castHom_eq_zero h2dvdN s₂).mpr e2)
            · rw [dvd_val_iff_castHom_eq_zero h3dvdN, map_sub,
                sub_eq_zero]
              intro e
              have e3 : ZMod.castHom h3dvdN (ZMod 3) s₂ = 0 :=
                (dvd_val_iff_castHom_eq_zero h3dvdN s₂).mp h23
              rw [e] at e3
              exact hs₃3
                ((dvd_val_iff_castHom_eq_zero h3dvdN s₃).mpr e3)
      have hunit : IsUnit l := by
        rw [← ZMod.natCast_zmod_val l, ZMod.isUnit_iff_coprime,
          Nat.coprime_mul_iff_right]
        constructor
        · rw [Nat.coprime_pow_right_iff (by omega : 0 < a)]
          exact ((Nat.Prime.coprime_iff_not_dvd
            (by norm_num : Nat.Prime 2)).mpr hl2).symm
        · rw [Nat.coprime_pow_right_iff (by omega : 0 < b)]
          exact ((Nat.Prime.coprime_iff_not_dvd
            (by norm_num : Nat.Prime 3)).mpr hl3).symm
      rcases row_kindA_or_kindT hD hspec hlrow with hA | hT
      · left
        exact period_two_of_unit_row_kindA hunit hA
      · right
        exact period_three_of_unit_row_kindT hunit hT

/-- 对偶岸 `S` 同理（谱对转置真消费）。 -/
theorem bell_10_11_reduced23_dual
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ S ↔ x + t ∈ S)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ S ↔ x + t ∈ S) := by
  haveI := neZero23 (a := a) (b := b)
  have hspec' : SquareBatch56A.IsCyclicSpectralPair S D := by
    have ht := hspec.transpose (fun x _ y _ => by
      unfold SquareBatch56A.cycChar
      simp [ZMod.stdAddChar_apply, Circle.norm_coe])
    have he : (fun y x : ZMod (2 ^ a * 3 ^ b) =>
        SquareBatch56A.cycChar x y)
        = SquareBatch56A.cycChar := by
      funext y x
      unfold SquareBatch56A.cycChar
      congr 1
      exact mul_comm x y
    rw [he] at ht
    exact ht
  exact bell_10_11_reduced23 hS hD h0S h0D hSprim hDprim hspec'

end Main

/-! ## §6 真例：`n = 6` 全群 reduced 对 -/

section Example6

theorem primitive_univ6 :
    SquareBatch55C.IsPrimitive55
      (Finset.univ : Finset (ZMod (2 ^ 1 * 3 ^ 1))) := by
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro x
  have h1mem : (1 : ZMod (2 ^ 1 * 3 ^ 1))
      ∈ AddSubgroup.closure
        {d | ∃ x ∈ (Finset.univ : Finset (ZMod (2 ^ 1 * 3 ^ 1))),
          ∃ y ∈ (Finset.univ : Finset (ZMod (2 ^ 1 * 3 ^ 1))),
          x - y = d} :=
    AddSubgroup.subset_closure
      ⟨1, Finset.mem_univ 1, 0, Finset.mem_univ 0, by simp⟩
  have e : x = x.val • (1 : ZMod (2 ^ 1 * 3 ^ 1)) := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  rw [e]
  exact AddSubgroup.nsmul_mem _ h1mem _

theorem spectral_univ6 :
    SquareBatch56A.IsCyclicSpectralPair
      (Finset.univ : Finset (ZMod (2 ^ 1 * 3 ^ 1)))
      (Finset.univ : Finset (ZMod (2 ^ 1 * 3 ^ 1))) := by
  refine ⟨rfl, ?_⟩
  intro a _ a' _ hne
  unfold Selector.gram
  have hterm : ∀ x : ZMod (2 ^ 1 * 3 ^ 1),
      star (SquareBatch56A.cycChar x a)
        * SquareBatch56A.cycChar x a'
        = ZMod.stdAddChar (x * (a' - a)) := by
    intro x
    unfold SquareBatch56A.cycChar
    rw [SquareBatch56A.star_cycChar_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hc : a' - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h := AddChar.sum_mulShift (a' - a)
    (ZMod.isPrimitive_stdAddChar (2 ^ 1 * 3 ^ 1))
  simpa [hc] using h

/-- 真例真调用主定理：`D = S = Z₆` 有二阶或三阶周期
（事实上两者皆有）。 -/
theorem example6_period :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ (Finset.univ : Finset (ZMod (2 ^ 1 * 3 ^ 1)))
        ↔ x + t ∈ Finset.univ)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ (Finset.univ : Finset (ZMod (2 ^ 1 * 3 ^ 1)))
          ↔ x + t ∈ Finset.univ) := by
  have hcard : (Finset.univ :
      Finset (ZMod (2 ^ 1 * 3 ^ 1))).card = 6 := by
    rw [Finset.card_univ, ZMod.card]
    norm_num
  exact bell_10_11_reduced23 hcard hcard (Finset.mem_univ 0)
    (Finset.mem_univ 0) primitive_univ6 primitive_univ6
    spectral_univ6

end Example6

/-! ## 验收登记

* 已真证：行 kind 分类（指数形，消费 57A/58A1）、
  kind 行纯阶分圆标记与唯一性（Lemma 10.6/10.8 机制，
  消费 ReverseT2 mask 桥）、纯 A/T 行存在与 `a, b ≥ 1`
  （Lemma 10.8）、collapsing prime `q = 2`（Lemma 10.10(a)，
  纤维基数 3 + (R) 原理）与 `q = 3`（Lemma 10.10(b)，
  纤维基数 2、`(4,2)` 型由 kind T 行计数排除 + (R)）、
  单位行周期（Lemma 10.9）、**Thm 10.11 本体
  （`n = 2^a 3^b` reduced 形，两岸）**、真例 `Z₆`。
* 未证（精确残余）：一般 `n`（`m > 1` 的 `q ∣ m`
  collapsing、`v₅(n) ≥ 2` 的 Thm 10.7 本体）、
  Lemma 10.2 primitive 约化回提、Thm 10.13/10.14
  （60A2）。Odd23 基数 6 无条件替换仍未闭合，
  顶层双向仍条件，不标过 Lean。
-/

#check @kindA_or_kindT
#check @kindA_cyclotomic_dvd
#check @kindT_cyclotomic_dvd
#check @exists_pure_kindA_row
#check @exists_pure_kindT_row
#check @period_three_of_forall_odd_row_kindT
#check @period_two_of_forall_not_dvd3_row_kindA
#check @period_two_of_unit_row_kindA
#check @period_three_of_unit_row_kindT
#check @bell_10_11_reduced23
#check @bell_10_11_reduced23_dual
#check @example6_period
#print axioms kindA_or_kindT
#print axioms kindA_cyclotomic_dvd
#print axioms kindT_cyclotomic_dvd
#print axioms exists_pure_kindA_row
#print axioms exists_pure_kindT_row
#print axioms period_three_of_forall_odd_row_kindT
#print axioms period_two_of_forall_not_dvd3_row_kindA
#print axioms period_two_of_unit_row_kindA
#print axioms period_three_of_unit_row_kindT
#print axioms bell_10_11_reduced23
#print axioms bell_10_11_reduced23_dual
#print axioms example6_period

end PaqBRC.SquareBatch60A1
