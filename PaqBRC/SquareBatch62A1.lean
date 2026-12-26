module

public import PaqBRC.SquareBatch61A1

@[expose] public section

/-!
# 三平方 batch62 项 62A1：Bell 10.11 三残余闭合

派单：batch62（`89ce6ff`）A1，基线 batch61 `31288aa`。
文献：Alexander Okezue Bell, arXiv:2611.00307v1 §10.3
（Lemma 10.2 primitive 约化、Theorem 10.7 exotic 排除、
Lemma 10.10 collapsing prime、Theorem 10.11 六点周期二分）。
本文件独立形式化，不复制外部代码；真消费 59A1 乘积形
exotic 排除、60A1 kind 分类/模式提升骨架、61A1 一般 `N`
基础设施（(R) 原理、纤维计数、primitive 锚定）与
`bell_10_11_general61` 接口形状，不重复已证 reduced23
（`m = 1`）与 Red `p ≠ 2, 3, 5`。

## 新论证（一般 collapsing prime）

61A1 的残余是 `5 ∣ N`、`a = 1` 或 `b = 1` 且 `m > 1`、
伙伴非 primitive。本文件用一般素数 `q ∣ N` 的 collapsing
同时处理前两项：取 `ρ = castHom` 到 `ZMod q`。若
`q ∣ N / 2`，kind A 行（`q ∤ l`）的对径对在 `ρ` 下塌缩，
`ρ` 纤维基数皆偶；若 `q ∣ N / 3`，kind T 行（`q ∤ l`）的
三角形在 `ρ` 下塌缩，纤维基数皆被 3 整除。两条件同时
成立时 `q ∤ l` 的行不能两 kind 并存（纤维基数同被 2、3
整除 ⇒ `ρ` 在 `D` 上恒定，与 primitive 矛盾）。取
`q = p ∣ m`（`m > 1`、`p ∤ 6`）则两条件自动成立，
故一切 `p ∤ l` 行同 kind，collapsing（纤维基数 3 的
(R) 原理 / 纤维基数 2 的对径对论证）直接给三阶或二阶
周期——`a, b ≥ 1` 即可，不需要 case3 的 `σ/τ` 纤维矛盾
（那是 `q = 2, 3` 时 `a, b ≥ 2` 才有的奢侈）。
`5 ∣ N` 由 59A1 乘积形 pattern 经 CRT 搬运到循环形
（`v₅(m) ≤ 1`，即 `¬ 25 ∣ m`；`p = 5` 的 Red 形含在内）。
伙伴非 primitive 由 Lemma 10.2 约化：伙伴差全被素数
`q ∣ N` 整除时降到模数 `N / q`（固定岸投影仍 primitive、
谱对保持），对 `N` 强归纳回提周期。

## 已真证（本文件目标签名）

* `bell_10_11_general62` / `_dual`：`1 ≤ a`、`1 ≤ b`、
  `1 < m`、`Coprime m 6`、`¬ 25 ∣ m`，reduced 六点对
  两岸 primitive ⇒ 两岸各有二阶或三阶周期。
  （61A1 是 `2 ≤ a, 2 ≤ b, ¬ 5 ∣ N`；此处 `a = b = 1`、
  `5 ∣ m` 皆覆盖。）
* `bell_10_11_red23_62`：Red `2 3 p` 形 `p` 素、`p ≠ 2, 3`
  （含 `p = 5`），两岸 primitive ⇒ 两岸周期
  `(2, 0, 0)` 或 `(0, 3, 0)`。
* `bell_10_11_partner62`：固定岸 primitive、伙伴任意
  （Lemma 10.2 回提）⇒ 伙伴有二阶或三阶周期。

## 残余登记（未证，不冒充）

* `25 ∣ m`（`v₅ ≥ 2`）：59A1 标签提取只用 5-轴一层，
  exotic 排除未搬运；主定理以 `¬ 25 ∣ m` 为显式假设。
  Red 形 `p` 素不受影响。
* Thm 10.13/10.14 不在本文件（62A2）；Odd23 基数 6
  无条件替换仍未闭合，顶层双向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch62A1

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch61A1

/-! ## §1 一般 `N`：标准二阶/三阶元与 `ρ_q` 纤维 -/

section Generic62

variable {N q : ℕ} [NeZero N] {D S : Finset (ZMod N)}

/-- 标准二阶元 `N / 2`（`2 ∣ N` 时）。 -/
def half62 (N : ℕ) : ZMod N := ((N / 2 : ℕ) : ZMod N)

/-- 标准三阶元 `N / 3`（`3 ∣ N` 时）。 -/
def third62 (N : ℕ) : ZMod N := ((N / 3 : ℕ) : ZMod N)

theorem half62_val (h2 : 2 ∣ N) : (half62 N).val = N / 2 := by
  rw [half62, ZMod.val_natCast, Nat.mod_eq_of_lt]
  obtain ⟨k, hk⟩ := h2
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    interval_cases k
    simp at hk
    exact NeZero.ne N hk
  omega

theorem half62_add_self (h2 : 2 ∣ N) :
    half62 N + half62 N = 0 := by
  obtain ⟨k, hk⟩ := h2
  subst hk
  have e : half62 (2 * k) = (k : ZMod (2 * k)) := by
    rw [half62, Nat.mul_div_cancel_left k (by norm_num)]
  rw [e]
  have e2 : (k : ZMod (2 * k)) + (k : ZMod (2 * k))
      = ((2 * k : ℕ) : ZMod (2 * k)) := by push_cast; ring
  rw [e2, ZMod.natCast_self]

theorem half62_ne_zero (h2 : 2 ∣ N) : half62 N ≠ 0 := by
  intro e
  have hv := congrArg ZMod.val e
  rw [half62_val h2, ZMod.val_zero] at hv
  obtain ⟨k, hk⟩ := h2
  subst hk
  rw [Nat.mul_div_cancel_left k (by norm_num)] at hv
  have hne := NeZero.ne (2 * k)
  simp [hv] at hne

theorem third62_val (h3 : 3 ∣ N) : (third62 N).val = N / 3 := by
  rw [third62, ZMod.val_natCast, Nat.mod_eq_of_lt]
  obtain ⟨k, hk⟩ := h3
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    interval_cases k
    simp at hk
    exact NeZero.ne N hk
  omega

theorem third62_add_self (h3 : 3 ∣ N) :
    third62 N + third62 N + third62 N = 0 := by
  obtain ⟨k, hk⟩ := h3
  subst hk
  have e : third62 (3 * k) = (k : ZMod (3 * k)) := by
    rw [third62, Nat.mul_div_cancel_left k (by norm_num)]
  rw [e]
  have e2 : (k : ZMod (3 * k)) + (k : ZMod (3 * k))
        + (k : ZMod (3 * k))
      = ((3 * k : ℕ) : ZMod (3 * k)) := by push_cast; ring
  rw [e2, ZMod.natCast_self]

theorem third62_ne_zero (h3 : 3 ∣ N) : third62 N ≠ 0 := by
  intro e
  have hv := congrArg ZMod.val e
  rw [third62_val h3, ZMod.val_zero] at hv
  obtain ⟨k, hk⟩ := h3
  subst hk
  rw [Nat.mul_div_cancel_left k (by norm_num)] at hv
  have hne := NeZero.ne (3 * k)
  simp [hv] at hne

/-- 二阶元唯一：`h = N / 2`。 -/
theorem eq_half62 (h2 : 2 ∣ N) {h : ZMod N}
    (hh : h + h = 0) (h0 : h ≠ 0) : h = half62 N := by
  have hdvd : N ∣ 2 * h.val := by
    have e : ((2 * h.val : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h2' : (2 : ZMod N) * h = h + h := by ring
      rw [h2', hh]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hval0 : h.val ≠ 0 := by
    intro hv
    apply h0
    rw [← ZMod.natCast_zmod_val h, hv]
    simp
  have hlt : h.val < N := ZMod.val_lt h
  obtain ⟨k, hk⟩ := hdvd
  have hklt : k < 2 := by nlinarith [hlt, NeZero.pos N]
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [mul_zero] at hk
      omega
    · exact hpos
  interval_cases k
  have hval : h.val = N / 2 := by
    obtain ⟨j, hj⟩ := h2
    omega
  calc h = ((h.val : ℕ) : ZMod N) :=
        (ZMod.natCast_zmod_val h).symm
  _ = half62 N := by rw [half62, hval]

/-- 三阶元只有 `N / 3, 2N / 3`。 -/
theorem eq_third62_or_two (h3 : 3 ∣ N) {t : ZMod N}
    (ht : t + t + t = 0) (h0 : t ≠ 0) :
    t = third62 N ∨ t = 2 * third62 N := by
  have hdvd : N ∣ 3 * t.val := by
    have e : ((3 * t.val : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h3' : (3 : ZMod N) * t = t + t + t := by ring
      rw [h3', ht]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hval0 : t.val ≠ 0 := by
    intro hv
    apply h0
    rw [← ZMod.natCast_zmod_val t, hv]
    simp
  have hlt : t.val < N := ZMod.val_lt t
  obtain ⟨k, hk⟩ := hdvd
  have hklt : k < 3 := by nlinarith [hlt, NeZero.pos N]
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [mul_zero] at hk
      omega
    · exact hpos
  interval_cases k
  · left
    have hval : t.val = N / 3 := by
      obtain ⟨j, hj⟩ := h3
      omega
    calc t = ((t.val : ℕ) : ZMod N) :=
          (ZMod.natCast_zmod_val t).symm
    _ = third62 N := by rw [third62, hval]
  · right
    have hval : t.val = 2 * (N / 3) := by
      obtain ⟨j, hj⟩ := h3
      omega
    calc t = ((t.val : ℕ) : ZMod N) :=
          (ZMod.natCast_zmod_val t).symm
    _ = 2 * third62 N := by
          rw [third62, hval]
          push_cast
          ring

/-- `q ∣ N / 2 ⇒ ρ_q(N / 2) = 0`。 -/
theorem castHom_half62_eq_zero (hq : q ∣ N) (hq2 : q ∣ N / 2)
    (h2 : 2 ∣ N) :
    ZMod.castHom hq (ZMod q) (half62 N) = 0 := by
  haveI : NeZero q := ⟨fun e => by
    rw [e] at hq
    simp at hq
    exact NeZero.ne N hq⟩
  rw [castHom_apply_val61 hq, half62_val h2]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hq2

/-- `q ∣ N / 3 ⇒ ρ_q(N / 3) = 0`。 -/
theorem castHom_third62_eq_zero (hq : q ∣ N) (hq3 : q ∣ N / 3)
    (h3 : 3 ∣ N) :
    ZMod.castHom hq (ZMod q) (third62 N) = 0 := by
  haveI : NeZero q := ⟨fun e => by
    rw [e] at hq
    simp at hq
    exact NeZero.ne N hq⟩
  rw [castHom_apply_val61 hq, third62_val h3]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hq3

/-- `ρ_q l` 单位（`q` 素、`q ∤ l`）。 -/
theorem isUnit_castHom62 (hqprime : q.Prime) (hq : q ∣ N)
    {l : ZMod N} (hl : ¬ q ∣ l.val) :
    IsUnit (ZMod.castHom hq (ZMod q) l) := by
  haveI : NeZero q := ⟨hqprime.pos.ne'⟩
  rw [castHom_apply_val61 hq, ZMod.isUnit_iff_coprime]
  exact ((Nat.Prime.coprime_iff_not_dvd hqprime).mpr hl).symm

/-- `ρ_q(1) ≠ 0`（`q` 素）。 -/
theorem castHom_one_ne_zero62 (hqprime : q.Prime) (hq : q ∣ N) :
    ZMod.castHom hq (ZMod q) 1 ≠ 0 := by
  haveI : Fact (1 < q) := ⟨hqprime.one_lt⟩
  rw [map_one]
  exact one_ne_zero

/-- kind A 行（`q ∤ l`、`q ∣ N / 2`）⇒ `ρ_q` 纤维基数偶。 -/
theorem fiber_even62 (hqprime : q.Prime) (hq : q ∣ N)
    (hq2 : q ∣ N / 2) (h2 : 2 ∣ N)
    {l : ZMod N} (hl : ¬ q ∣ l.val)
    (hA : SquareBatch60A1.KindA D l) (w : ZMod q) :
    2 ∣ (D.filter
      (fun d => ZMod.castHom hq (ZMod q) d = w)).card := by
  classical
  haveI : NeZero q := ⟨hqprime.pos.ne'⟩
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  set ρ := ZMod.castHom hq (ZMod q) with hρdef
  rw [fiber_card_eq_count61 ρ (isUnit_castHom62 hqprime hq hl) w,
    hM]
  have hρh : ρ h = 0 := by
    rw [eq_half62 h2 hh2 hh0]
    exact castHom_half62_eq_zero hq hq2 h2
  have hmap : ({x₁, x₁ + h, x₂, x₂ + h, x₃, x₃ + h} :
        Multiset (ZMod N)).map ρ
      = {ρ x₁, ρ x₁, ρ x₂, ρ x₂, ρ x₃, ρ x₃} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, hρh, add_zero]
  rw [hmap]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> omega

/-- kind T 行（`q ∤ l`、`q ∣ N / 3`）⇒ `ρ_q` 纤维基数被 3 整除。 -/
theorem fiber_three_dvd62 (hqprime : q.Prime) (hq : q ∣ N)
    (hq3 : q ∣ N / 3) (h3 : 3 ∣ N)
    {l : ZMod N} (hl : ¬ q ∣ l.val)
    (hT : SquareBatch60A1.KindT D l) (w : ZMod q) :
    3 ∣ (D.filter
      (fun d => ZMod.castHom hq (ZMod q) d = w)).card := by
  classical
  haveI : NeZero q := ⟨hqprime.pos.ne'⟩
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  set ρ := ZMod.castHom hq (ZMod q) with hρdef
  rw [fiber_card_eq_count61 ρ (isUnit_castHom62 hqprime hq hl) w,
    hM]
  have hρt : ρ t = 0 := by
    rcases eq_third62_or_two h3 ht3 ht0 with rfl | rfl
    · exact castHom_third62_eq_zero hq hq3 h3
    · rw [map_mul, castHom_third62_eq_zero hq hq3 h3, mul_zero]
  have hρ2t : ρ (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have hmap : ({y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t,
        y₂ + 2 * t} : Multiset (ZMod N)).map ρ
      = {ρ y₁, ρ y₁, ρ y₁, ρ y₂, ρ y₂, ρ y₂} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, map_add, map_mul, hρt, hρ2t,
      mul_zero, add_zero]
  rw [hmap]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  split_ifs <;> omega

/-- `q ∤ l` 行不能两 kind 并存（`q ∣ N/2` 且 `q ∣ N/3`）。 -/
theorem not_both_kinds62 (hqprime : q.Prime) (hq : q ∣ N)
    (hq2 : q ∣ N / 2) (hq3 : q ∣ N / 3)
    (h2 : 2 ∣ N) (h3 : 3 ∣ N)
    (hD : D.card = 6) (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l l' : ZMod N} (hl : ¬ q ∣ l.val) (hl' : ¬ q ∣ l'.val)
    (hA : SquareBatch60A1.KindA D l)
    (hT : SquareBatch60A1.KindT D l') : False := by
  classical
  set ρ := ZMod.castHom hq (ZMod q) with hρdef
  set F := D.filter (fun d => ρ d = 0) with hFdef
  have h2dvd : 2 ∣ F.card :=
    fiber_even62 hqprime hq hq2 h2 hl hA 0
  have h3dvd : 3 ∣ F.card :=
    fiber_three_dvd62 hqprime hq hq3 h3 hl' hT 0
  have hpos : 0 < F.card := by
    apply Finset.card_pos.mpr
    exact ⟨0, by simp [hFdef, h0D]⟩
  have hle : F.card ≤ 6 := by
    calc F.card ≤ D.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
    _ = 6 := hD
  have hF6 : F.card = 6 := by omega
  have hfilter : F = D :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [hD, hF6])
  obtain ⟨d, hd, hd0⟩ :=
    exists_mem_map_ne_zero_of_primitive61 ρ
      (castHom_one_ne_zero62 hqprime hq) hDprim
  apply hd0
  have hdF : d ∈ F := by rw [hfilter]; exact hd
  exact (Finset.mem_filter.mp hdF).2

/-- **单位行 kind A ⇒ 二阶周期**：`l` 单位、kind A、奇行
⇒ `D` 在 `N / 2` 下不变（对径对在 `+N/2` 下不变，
`l * (N/2) = N/2`，单位行把不变性拉回 `D`）。 -/
theorem period_two_of_unit_row62 (h2 : 2 ∣ N)
    {l : ZMod N} (hlunit : IsUnit l) (hlodd : ¬ 2 ∣ l.val)
    (hA : SquareBatch60A1.KindA D l) :
    ∀ x, x ∈ D ↔ x + half62 N ∈ D := by
  obtain ⟨h, x₁, x₂, x₃, hh2, hh0, hM⟩ := hA
  have hh : h = half62 N := eq_half62 h2 hh2 hh0
  have hlhalf : l * half62 N = half62 N := by
    obtain ⟨k, hk⟩ : ∃ k, l.val = 2 * k + 1 :=
      ⟨l.val / 2, by omega⟩
    have hlval : l = ((2 * k + 1 : ℕ) : ZMod N) := by
      rw [← ZMod.natCast_zmod_val l, hk]
    rw [hlval]
    have e : ((2 * k + 1 : ℕ) : ZMod N) * half62 N
        = k • (half62 N + half62 N) + half62 N := by
      push_cast
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [e, half62_add_self h2]
    simp
  apply period_iff_of_invariant_two61 (half62_add_self h2)
  intro x hx
  have hmem : l * x ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨x, hx, rfl⟩
  rw [hM] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem
  have hmem2 : l * (x + half62 N) ∈ D.val.map (l * ·) := by
    rw [hM, mul_add, hlhalf, ← hh]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    rcases hmem with e | e | e | e | e | e <;> rw [e]
    · exact Or.inr (Or.inl rfl)
    · left
      have : x₁ + h + h = x₁ := by
        rw [add_assoc, hh2, add_zero]
      exact this
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · right; right; left
      have : x₂ + h + h = x₂ := by
        rw [add_assoc, hh2, add_zero]
      exact this
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · right; right; right; right; left
      have : x₃ + h + h = x₃ := by
        rw [add_assoc, hh2, add_zero]
      exact this
  rw [Multiset.mem_map] at hmem2
  obtain ⟨d, hd, hd_eq⟩ := hmem2
  have hdeq : d = x + half62 N := by
    obtain ⟨u, hu⟩ := hlunit
    have hcan := congrArg
      (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) hd_eq
    simp only [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      at hcan
    exact hcan
  rw [← hdeq]
  exact hd

/-- 三阶子群 `⟨N / 3⟩`。 -/
def U362 (N : ℕ) : AddSubgroup (ZMod N) :=
  AddSubgroup.closure {third62 N}

theorem third62_mem_U362 : third62 N ∈ U362 N :=
  AddSubgroup.subset_closure rfl

theorem mem_U362_iff (h3 : 3 ∣ N) {x : ZMod N} :
    x ∈ U362 N
      ↔ x = 0 ∨ x = third62 N ∨ x = 2 * third62 N := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      right; left; exact hy
    | zero => left; rfl
    | add y z _ _ ihy ihz =>
      have h3' := third62_add_self h3 (N := N)
      rcases ihy with rfl | rfl | rfl <;>
        rcases ihz with rfl | rfl | rfl <;>
        (try simp only [zero_add, add_zero]) <;>
        (solve
          | (left; linear_combination h3')
          | (left; simp)
          | (right; left; linear_combination h3')
          | (right; left; simp)
          | (right; right; linear_combination h3')
          | (right; right; ring)
          | (right; right; simp))
    | neg y _ ihy =>
      have h3' := third62_add_self h3 (N := N)
      rcases ihy with rfl | rfl | rfl <;>
        (try simp only [neg_zero]) <;>
        (solve
          | (left; simp)
          | (right; right; linear_combination -h3')
          | (right; left; linear_combination -h3'))
  · rintro (rfl | rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact third62_mem_U362
    · have h2t : (2 : ZMod N) * third62 N
          = third62 N + third62 N := by ring
      rw [h2t]
      exact AddSubgroup.add_mem _ third62_mem_U362
        third62_mem_U362

/-- kind T 行（`q ∤ l`）：两三角形 `ρ_q` 值不同。 -/
theorem triangles_ne62 (hqprime : q.Prime) (hq : q ∣ N)
    (hq3 : q ∣ N / 3) (h3 : 3 ∣ N)
    (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l t y₁ y₂ : ZMod N} (hl : ¬ q ∣ l.val)
    (ht3 : t + t + t = 0)
    (hM : D.val.map (l * ·)
      = {y₁, y₁ + t, y₁ + 2 * t, y₂, y₂ + t, y₂ + 2 * t}) :
    ZMod.castHom hq (ZMod q) y₁
      ≠ ZMod.castHom hq (ZMod q) y₂ := by
  intro hv
  set ρ := ZMod.castHom hq (ZMod q) with hρdef
  have hρt : ρ t = 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]; simp
    · rcases eq_third62_or_two h3 ht3 ht0 with rfl | rfl
      · exact castHom_third62_eq_zero hq hq3 h3
      · rw [map_mul, castHom_third62_eq_zero hq hq3 h3,
          mul_zero]
  have hρ2t : ρ (2 * t) = 0 := by
    rw [map_mul, hρt, mul_zero]
  have hall : ∀ d ∈ D, ρ d = 0 := by
    intro d hd
    have hmem : l * d ∈ D.val.map (l * ·) := by
      rw [Multiset.mem_map]
      exact ⟨d, hd, rfl⟩
    rw [hM] at hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hmem
    have hρld : ρ (l * d) = ρ y₁ := by
      rcases hmem with e | e | e | e | e | e <;>
        have hce := congrArg ρ e <;>
        simp only [map_add, map_mul, hρt, hρ2t, mul_zero,
          add_zero] at hce ⊢ <;>
        (solve
          | exact hce
          | rw [hce, hv])
    have hρy₁ : ρ y₁ = 0 := by
      have hmem0 : l * (0 : ZMod N) ∈ D.val.map (l * ·) := by
        rw [Multiset.mem_map]
        exact ⟨0, h0D, rfl⟩
      rw [hM] at hmem0
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hmem0
      rcases hmem0 with e | e | e | e | e | e <;>
        have hce := congrArg ρ e <;>
        simp only [mul_zero, map_zero, map_add, map_mul, hρt,
          hρ2t, add_zero] at hce <;>
        (solve
          | exact hce.symm
          | rw [hv]; exact hce.symm)
    rw [hρy₁, map_mul] at hρld
    exact (isUnit_castHom62 hqprime hq hl).mul_right_eq_zero.mp
      hρld
  obtain ⟨d, hd, hd0⟩ :=
    exists_mem_map_ne_zero_of_primitive61 ρ
      (castHom_one_ne_zero62 hqprime hq) hDprim
  exact hd0 (hall d hd)

/-- kind T 行（`q ∤ l`）：同一 `ρ_q` 纤维两点差的像落在
三阶子群（同三角形论证）。 -/
theorem mul_sub_mem_U362 (hqprime : q.Prime) (hq : q ∣ N)
    (hq3 : q ∣ N / 3) (h3 : 3 ∣ N)
    (h0D : 0 ∈ D)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    {l : ZMod N} (hl : ¬ q ∣ l.val)
    (hT : SquareBatch60A1.KindT D l)
    {d d' : ZMod N} (hd : d ∈ D) (hd' : d' ∈ D)
    (hρeq : ZMod.castHom hq (ZMod q) d
      = ZMod.castHom hq (ZMod q) d') :
    l * (d - d') ∈ U362 N := by
  obtain ⟨t, y₁, y₂, ht3, ht0, hM⟩ := hT
  set ρ := ZMod.castHom hq (ZMod q) with hρdef
  have hvne := triangles_ne62 hqprime hq hq3 h3 h0D hDprim hl
    ht3 hM
  have hρt : ρ t = 0 := by
    rcases eq_third62_or_two h3 ht3 ht0 with rfl | rfl
    · exact castHom_third62_eq_zero hq hq3 h3
    · rw [map_mul, castHom_third62_eq_zero hq hq3 h3, mul_zero]
  have htU : t ∈ U362 N := by
    rcases eq_third62_or_two h3 ht3 ht0 with rfl | rfl
    · exact third62_mem_U362
    · exact (mem_U362_iff h3).mpr (Or.inr (Or.inr rfl))
  have hrep : ∀ z ∈ D.val.map (l * ·),
      (∃ k : ℤ, z = y₁ + k • t) ∨ (∃ k : ℤ, z = y₂ + k • t) := by
    intro z hz
    rw [hM] at hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp⟩
    · refine Or.inl ⟨2, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      ring
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · refine Or.inr ⟨2, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      ring
  have hρrep : ∀ {z y : ZMod N} {k : ℤ},
      z = y + k • t → ρ z = ρ y := by
    intro z y k hz
    rw [hz, map_add, map_zsmul, hρt, smul_zero, add_zero]
  have hmem : l * d ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d, hd, rfl⟩
  have hmem' : l * d' ∈ D.val.map (l * ·) := by
    rw [Multiset.mem_map]
    exact ⟨d', hd', rfl⟩
  have hρeq' : ρ (l * d) = ρ (l * d') := by
    rw [map_mul, map_mul, hρeq]
  rcases hrep _ hmem with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    rcases hrep _ hmem' with ⟨k', hk'⟩ | ⟨k', hk'⟩
  · have e : l * (d - d') = (k - k') • t := by
      have h1 : l * d - l * d' = (k - k') • t := by
        rw [hk, hk']
        module
      calc l * (d - d') = l * d - l * d' := by ring
      _ = (k - k') • t := h1
    rw [e]
    exact zsmul_mem htU _
  · exfalso
    apply hvne
    rw [← hρrep hk, hρeq', hρrep hk']
  · exfalso
    apply hvne
    rw [← hρrep hk', ← hρeq', hρrep hk]
  · have e : l * (d - d') = (k - k') • t := by
      have h1 : l * d - l * d' = (k - k') • t := by
        rw [hk, hk']
        module
      calc l * (d - d') = l * d - l * d' := by ring
      _ = (k - k') • t := h1
    rw [e]
    exact zsmul_mem htU _

/-- **collapsing（一般 `q`，kind T 侧）**：一切 `q ∤ l` 行
kind T ⇒ `D` 有三阶周期 `N / 3`。 -/
theorem period_three_of_forall62 (hqprime : q.Prime) (hq : q ∣ N)
    (hq3 : q ∣ N / 3) (h3 : 3 ∣ N)
    (hD : D.card = 6) (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hT : ∀ l, IsRow61 S l → ¬ q ∣ l.val →
      SquareBatch60A1.KindT D l) :
    ∀ x, x ∈ D ↔ x + third62 N ∈ D := by
  classical
  set ρ := ZMod.castHom hq (ZMod q) with hρdef
  obtain ⟨s₁, hs₁, hs₁q⟩ := exists_mem_not_dvd_of_primitive61
    (q := q) hqprime.one_lt hq hSprim
  have hs₁0 : s₁ ≠ 0 := by
    intro e; apply hs₁q; rw [e]; simp
  have hrow₁ : IsRow61 S s₁ :=
    ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
  have hfiber3 : ∀ x ∈ D,
      (D.filter (fun d => ρ d = ρ x)).card = 3 := by
    intro x hx
    have hdvd : 3 ∣ (D.filter (fun d => ρ d = ρ x)).card :=
      fiber_three_dvd62 hqprime hq hq3 h3 hs₁q
        (hT s₁ hrow₁ hs₁q) (ρ x)
    have hpos : 0 < (D.filter (fun d => ρ d = ρ x)).card := by
      apply Finset.card_pos.mpr
      exact ⟨x, by simp [hx]⟩
    have hle : (D.filter (fun d => ρ d = ρ x)).card ≤ 6 := by
      calc _ ≤ D.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
      _ = 6 := hD
    have hne6 : (D.filter (fun d => ρ d = ρ x)).card ≠ 6 := by
      intro h6
      have hfilter : D.filter (fun d => ρ d = ρ x) = D :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [hD, h6])
      have hall : ∀ d ∈ D, ρ d = ρ x := by
        intro d hd
        have hdmem : d ∈ D.filter (fun d => ρ d = ρ x) := by
          rw [hfilter]; exact hd
        exact (Finset.mem_filter.mp hdmem).2
      have hx0 : ρ x = 0 := by
        have h0 := hall 0 h0D
        simpa using h0.symm
      obtain ⟨d, hd, hd0⟩ :=
        exists_mem_map_ne_zero_of_primitive61 ρ
          (castHom_one_ne_zero62 hqprime hq) hDprim
      exact hd0 (by rw [hall d hd, hx0])
    omega
  set D0 := D.filter (fun d => ρ d = 0) with hD0def
  have hD0card : D0.card = 3 := by
    have h := hfiber3 0 h0D
    simpa [hD0def] using h
  obtain ⟨d₁, hd₁, hd₁0⟩ :=
    exists_mem_map_ne_zero_of_primitive61 ρ
      (castHom_one_ne_zero62 hqprime hq) hDprim
  set D1 := D.filter (fun d => ρ d = ρ d₁) with hD1def
  have hD1card : D1.card = 3 := hfiber3 d₁ hd₁
  have hdisj : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    have e0 : ρ y = 0 := (Finset.mem_filter.mp hy0).2
    have e1 : ρ y = ρ d₁ := (Finset.mem_filter.mp hy1).2
    exact hd₁0 (by rw [← e1, e0])
  have hunion : D0 ∪ D1 = D := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset
        (by rw [hD0def]; exact Finset.filter_subset _ _)
        (by rw [hD1def]; exact Finset.filter_subset _ _)
    · rw [hD, Finset.card_union_of_disjoint hdisj, hD0card,
        hD1card]
  set U3fin : Finset (ZMod N) :=
    {0, third62 N, 2 * third62 N} with hU3findef
  have ht0ne : third62 N ≠ 0 := third62_ne_zero h3
  have h2t0ne : 2 * third62 N ≠ 0 := by
    intro e
    apply ht0ne
    have h3' := third62_add_self h3 (N := N)
    linear_combination h3' - e
  have ht02t0 : third62 N ≠ 2 * third62 N := by
    intro e
    apply ht0ne
    linear_combination -e
  have hU3card : U3fin.card = 3 := by
    rw [hU3findef]
    simp [Finset.card_insert_of_notMem, ht0ne, h2t0ne, ht02t0,
      Ne.symm ht0ne, Ne.symm h2t0ne, Ne.symm ht02t0]
  have hmemU3fin : ∀ x, x ∈ U3fin ↔ x ∈ U362 N := by
    intro x
    rw [hU3findef, mem_U362_iff h3]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hD0sub : D0 ⊆ U3fin := by
    intro d hd
    rw [hmemU3fin]
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    have hd0 : ρ d = 0 := (Finset.mem_filter.mp hd).2
    have h := mem_of_forall_row_mul_mem61 (q := q)
      hqprime.one_lt hq hSprim
      (U := U362 N) (x := d)
      (fun l hlrow hlq => by
        have hsub := mul_sub_mem_U362 hqprime hq hq3 h3 h0D
          hDprim hlq (hT l hlrow hlq) hdD h0D
          (by rw [hd0]; simp)
        simpa using hsub)
    exact h
  have hD0eq : D0 = U3fin :=
    Finset.eq_of_subset_of_card_le hD0sub
      (by rw [hU3card, hD0card])
  have hD1sub : D1 ⊆ U3fin.image (d₁ + ·) := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hxv : ρ x = ρ d₁ := (Finset.mem_filter.mp hx).2
    have hdiffU : x - d₁ ∈ U362 N :=
      mem_of_forall_row_mul_mem61 (q := q) hqprime.one_lt hq
        hSprim
        (fun l hlrow hlq =>
          mul_sub_mem_U362 hqprime hq hq3 h3 h0D hDprim hlq
            (hT l hlrow hlq) hxD hd₁ hxv)
    rw [Finset.mem_image]
    exact ⟨x - d₁, (hmemU3fin _).mpr hdiffU, by abel⟩
  have himagecard : (U3fin.image (d₁ + ·)).card = 3 := by
    rw [Finset.card_image_of_injective _
      (fun x y h => add_left_cancel h), hU3card]
  have hD1eq : D1 = U3fin.image (d₁ + ·) :=
    Finset.eq_of_subset_of_card_le hD1sub
      (by rw [himagecard, hD1card])
  apply period_iff_of_invariant_three61 (third62_add_self h3)
  intro x hx
  have hx01 : x ∈ D0 ∪ D1 := by rw [hunion]; exact hx
  rcases Finset.mem_union.mp hx01 with hx0 | hx1
  · have hxU : x ∈ U362 N := (hmemU3fin x).mp (by
      rw [← hD0eq]; exact hx0)
    have hxD0 : x + third62 N ∈ D0 := by
      rw [hD0eq]
      exact (hmemU3fin _).mpr
        (AddSubgroup.add_mem _ hxU third62_mem_U362)
    exact (Finset.mem_filter.mp hxD0).1
  · rw [hD1eq, Finset.mem_image] at hx1
    obtain ⟨u, hu, rfl⟩ := hx1
    have huU : u ∈ U362 N := (hmemU3fin u).mp hu
    have hmem : d₁ + u + third62 N ∈ D1 := by
      rw [hD1eq, Finset.mem_image]
      exact ⟨u + third62 N,
        (hmemU3fin _).mpr
          (AddSubgroup.add_mem _ huU third62_mem_U362), by abel⟩
    exact (Finset.mem_filter.mp hmem).1

end Generic62

/-! ## §2 模式提升与 `p = 5` pattern transport -/

section Pattern62

variable {N : ℕ} [NeZero N] {D : Finset (ZMod N)}

/-- **模式 ⇒ kind**（60A1 `kindA_or_kindT` 后半的独立形）：
字符值多重集为三对对径 / 两三角形 ⇒ 指数多重集 `lD`
为 kind A / kind T（`stdAddChar` 单射提升）。 -/
theorem kind_of_pattern62 {l : ZMod N}
    (hpat : SquareBatch58A1.SixPatternNoExotic
      (D.val.map (SquareBatch56A.cycChar l))) :
    SquareBatch60A1.KindA D l ∨ SquareBatch60A1.KindT D l := by
  have hmap : (D.val.map (l * ·)).map ZMod.stdAddChar
      = D.val.map (SquareBatch56A.cycChar l) := by
    rw [Multiset.map_map]
    rfl
  have hmem : ∀ v ∈ D.val.map (SquareBatch56A.cycChar l),
      ∃ x ∈ D, ZMod.stdAddChar (l * x) = v := by
    intro v hv
    rw [Multiset.mem_map] at hv
    obtain ⟨x, hx, hxv⟩ := hv
    exact ⟨x, Finset.mem_val.mp hx, hxv⟩
  rcases hpat with ⟨a, b, c, ha, hb, hc, hV⟩
    | ⟨a, b, θ₁, θ₂, ha, hb, hθ₁, hθ₂, hV⟩
  · left
    obtain ⟨x₁, -, hx₁⟩ := hmem a (by rw [hV]; simp)
    obtain ⟨x₁', -, hx₁'⟩ := hmem (-a) (by rw [hV]; simp)
    obtain ⟨x₂, -, hx₂⟩ := hmem b (by rw [hV]; simp)
    obtain ⟨x₂', -, hx₂'⟩ := hmem (-b) (by rw [hV]; simp)
    obtain ⟨x₃, -, hx₃⟩ := hmem c (by rw [hV]; simp)
    obtain ⟨x₃', -, hx₃'⟩ := hmem (-c) (by rw [hV]; simp)
    set y₁ := l * x₁ with hy₁
    set y₂ := l * x₂ with hy₂
    set y₃ := l * x₃ with hy₃
    set h := l * x₁' - y₁ with hh
    have hchar : ZMod.stdAddChar h = -1 := by
      have e2 : ZMod.stdAddChar (l * x₁')
          = ZMod.stdAddChar y₁ * ZMod.stdAddChar h := by
        have ex : l * x₁' = y₁ + h := by rw [hh]; abel
        rw [ex, AddChar.map_add_eq_mul]
      rw [hx₁', hx₁] at e2
      have := mul_left_cancel₀ ha
        (show a * (-1) = a * ZMod.stdAddChar h by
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
    have hshift : ∀ {u : ZMod N} {v : ℂ},
        ZMod.stdAddChar u = v →
        ZMod.stdAddChar (u + h) = -v := by
      intro u v hu
      rw [AddChar.map_add_eq_mul, hchar, hu, mul_neg, mul_one]
    refine ⟨h, y₁, y₂, y₃, hh2, hh0, ?_⟩
    apply SquareBatch60A1.multiset_eq_of_map_stdAddChar_eq
    rw [hmap, hV]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    rw [hx₁, hshift hx₁, hx₂, hshift hx₂, hx₃, hshift hx₃]
  · right
    obtain ⟨x₁, -, hx₁⟩ := hmem a (by rw [hV]; simp)
    obtain ⟨x₁', -, hx₁'⟩ := hmem (a * θ₁) (by rw [hV]; simp)
    obtain ⟨x₂, -, hx₂⟩ := hmem b (by rw [hV]; simp)
    set y₁ := l * x₁ with hy₁
    set y₂ := l * x₂ with hy₂
    set t := l * x₁' - y₁ with ht
    have hθchar : ZMod.stdAddChar t = θ₁ := by
      have e2 : ZMod.stdAddChar (l * x₁')
          = ZMod.stdAddChar y₁ * ZMod.stdAddChar t := by
        have ex : l * x₁' = y₁ + t := by rw [ht]; abel
        rw [ex, AddChar.map_add_eq_mul]
      rw [hx₁', hx₁] at e2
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
    have hθ₂cases : θ₂ = θ₁ ∨ θ₂ = θ₁ ^ 2 := by
      have hfact : (θ₂ - θ₁) * (θ₂ - θ₁ ^ 2) = 0 := by
        linear_combination hθ₂ - θ₂ * hθ₁
          + hθ₁facts.2.2.2.2.1
      rcases mul_eq_zero.mp hfact with e | e
      · exact Or.inl (sub_eq_zero.mp e)
      · exact Or.inr (sub_eq_zero.mp e)
    refine ⟨t, y₁, y₂, ht3, ht0, ?_⟩
    apply SquareBatch60A1.multiset_eq_of_map_stdAddChar_eq
    rw [hmap, hV]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    have e1 : ZMod.stdAddChar (y₁ + t) = a * θ₁ := by
      rw [AddChar.map_add_eq_mul, hx₁, hθchar]
    have e2 : ZMod.stdAddChar (y₁ + 2 * t) = a * θ₁ ^ 2 := by
      rw [show y₁ + 2 * t = y₁ + t + t by ring,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        hx₁, hθchar]
      ring
    have e3 : ZMod.stdAddChar (y₂ + t) = b * θ₁ := by
      rw [AddChar.map_add_eq_mul, hx₂, hθchar]
    have e4 : ZMod.stdAddChar (y₂ + 2 * t) = b * θ₁ ^ 2 := by
      rw [show y₂ + 2 * t = y₂ + t + t by ring,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        hx₂, hθchar]
      ring
    rw [hx₁, e1, e2, hx₂]
    rcases hθ₂cases with rfl | rfl
    · rw [e3, e4]
    · have hθ₁cube : θ₁ ^ 3 = 1 := hθ₁facts.2.2.2.2.1
      have e3' : b * (θ₁ ^ 2) ^ 2 = b * θ₁ := by
        have hpow : (θ₁ ^ 2) ^ 2 = θ₁ := by
          rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num,
            pow_add, hθ₁cube, one_mul, pow_one]
        rw [hpow]
      rw [e3, e4, e3']
      rw [Multiset.ext]
      intro z
      simp only [Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega

end Pattern62

section RowKind62

variable {a b m : ℕ} [NeZero m]
  {D S : Finset (ZMod (2 ^ a * 3 ^ b * m))}

/-- **行分类（`v₅(m) ≤ 1`）**：真实谱对每行 kind A 或
kind T。`5 ∤ m` 走 60A1；`5 ∣ m` 时 `m = 5m'`、`5 ∤ m'`，
经 CRT 搬运到乘积形 `ZMod M × ZMod 1 × ZMod 5`
（`M = 2^a 3^b m'`）真消费 59A1 exotic 排除，再搬回。 -/
theorem row_kind62 (hmcop : Nat.Coprime m 6) (hm25 : ¬ 25 ∣ m)
    (hD : D.card = 6)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S)
    {s s' : ZMod (2 ^ a * 3 ^ b * m)}
    (hs : s ∈ S) (hs' : s' ∈ S) (hne : s ≠ s') :
    SquareBatch60A1.KindA D (s' - s)
      ∨ SquareBatch60A1.KindT D (s' - s) := by
  classical
  have hmpos : 0 < m := by
    by_contra h
    push Not at h
    interval_cases m
    simp [Nat.Coprime] at hmcop
  haveI : NeZero (2 ^ a * 3 ^ b * m) := ⟨by positivity⟩
  by_cases h5 : 5 ∣ m
  · obtain ⟨m', hm'⟩ := h5
    subst hm'
    have h5m' : ¬ 5 ∣ m' := by
      intro h
      apply hm25
      obtain ⟨k, hk⟩ := h
      use k
      rw [hk]
      ring
    have hm'cop : Nat.Coprime m' 6 :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_left m' 5) hmcop
    have hm'pos : 0 < m' := by
      by_contra h
      push Not at h
      interval_cases m'
      simp at hmpos
    set M := 2 ^ a * 3 ^ b * m' with hMdef
    have hMpos : 0 < M := by positivity
    haveI : NeZero M := ⟨hMpos.ne'⟩
    have h5M : ¬ 5 ∣ M := by
      intro h
      rw [hMdef] at h
      rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h1 | h1
      · rcases (Nat.Prime.dvd_mul (by norm_num)).mp h1
          with h2 | h2
        · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h2)
          norm_num at this
        · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h2)
          norm_num at this
      · exact h5m' h1
    have hcopM5 : Nat.Coprime M 5 := by
      rw [hMdef, Nat.coprime_mul_iff_left]
      constructor
      · rw [Nat.coprime_mul_iff_left]
        exact ⟨Nat.Coprime.pow_left a (by decide),
          Nat.Coprime.pow_left b (by decide)⟩
      · exact ((Nat.Prime.coprime_iff_not_dvd
          (by norm_num)).mpr h5m').symm
    -- 模数重排 `2^a 3^b (5m') = M * 5`
    set e := ZMod.ringEquivCongr
      (show 2 ^ a * 3 ^ b * (5 * m') = M * 5 by
        rw [hMdef]; ring) with hedef
    have hcyc_e : ∀ x y : ZMod (2 ^ a * 3 ^ b * (5 * m')),
        SquareBatch56A.cycChar (e x) (e y)
          = SquareBatch56A.cycChar x y := by
      intro x y
      have heq : (2 ^ a * 3 ^ b * (5 * m') : ℕ) = M * 5 := by
        rw [hMdef]; ring
      have hstd : ∀ (n : ℕ) [NeZero n] (k : ℕ),
          ZMod.stdAddChar (k • (1 : ZMod n))
            = Complex.exp (2 * Real.pi * Complex.I * k / n) := by
        intro n _ k
        rw [nsmul_eq_mul, mul_one,
          show ((k : ℕ) : ZMod n) = (((k : ℤ)) : ZMod n) by
            push_cast
            ring,
          ZMod.stdAddChar_coe]
        push_cast
        ring_nf
      unfold SquareBatch56A.cycChar
      rw [← map_mul]
      have hz : ∀ z : ZMod (2 ^ a * 3 ^ b * (5 * m')),
          z = z.val • (1 : ZMod (2 ^ a * 3 ^ b * (5 * m'))) := by
        intro z
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hz (x * y), map_nsmul, map_one, hstd, hstd]
      congr 1
      rw [show ((2 ^ a * 3 ^ b * (5 * m') : ℕ) : ℂ)
          = ((M * 5 : ℕ) : ℂ) by exact_mod_cast heq]
    set Φ := CRTBridge.crtPhi hcopM5 with hΦdef
    set Ψ := CRTBridge.crtPsi hcopM5 with hΨdef
    set f : ZMod (M * 5) → ZMod M × ZMod 1 × ZMod 5 :=
      fun x => ((Φ x).1, 0, (Φ x).2) with hfdef
    set g : ZMod (M * 5) → ZMod M × ZMod 1 × ZMod 5 :=
      fun y => ((Ψ y).1, 0, (Ψ y).2) with hgdef
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply Φ.injective
      apply Prod.ext
      · exact congrArg (fun z : ZMod M × ZMod 1 × ZMod 5 => z.1)
          hxy
      · exact congrArg (fun z : ZMod M × ZMod 1 × ZMod 5 => z.2.2)
          hxy
    have hg_inj : Function.Injective g := by
      intro x y hxy
      apply Ψ.injective
      apply Prod.ext
      · exact congrArg (fun z : ZMod M × ZMod 1 × ZMod 5 => z.1)
          hxy
      · exact congrArg (fun z : ZMod M × ZMod 1 × ZMod 5 => z.2.2)
          hxy
    have hchar_fg : ∀ x y : ZMod (M * 5),
        productChar (f x) (g y)
          = SquareBatch56A.cycChar x y := by
      intro x y
      have h := CRTBridge.productChar₂_crtPhi_crtPsi hcopM5 x y
      unfold productChar SquareBatch56A.cycChar at *
      rw [hfdef, hgdef]
      simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
      exact h
    set D' := (D.image e).image f with hD'def
    set S' := (S.image e).image g with hS'def
    have hspec' : IsSpectralPair D' S' := by
      have h1 : SquareBatch56A.IsCyclicSpectralPair
          (D.image e) (S.image e) :=
        hspec.image e e
          (fun x _ y _ h => e.injective h)
          (fun x _ y _ h => e.injective h)
          (fun x _ y _ => hcyc_e x y)
      exact h1.image f g
        (fun x _ y _ h => hf_inj h)
        (fun x _ y _ h => hg_inj h)
        (fun x _ y _ => hchar_fg x y)
    have hcardD' : D'.card = 6 := by
      rw [hD'def, Finset.card_image_of_injective _ hf_inj,
        Finset.card_image_of_injective _ e.injective, hD]
    have hmemS' : ∀ z ∈ S, g (e z) ∈ S' := by
      intro z hz
      rw [hS'def, Finset.mem_image]
      exact ⟨e z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, rfl⟩
    have hne' : g (e s) ≠ g (e s') := by
      intro hcon
      apply hne
      exact e.injective (hg_inj hcon)
    have hpat := SquareBatch59A1.six_pattern_no_exotic59
      h5M (by norm_num) hcardD' hspec'
      (hmemS' s hs) (hmemS' s' hs') hne'
    apply kind_of_pattern62
    have hvals : SquareBatch59A1.vals D' (g (e s') - g (e s))
        = D.val.map (SquareBatch56A.cycChar (s' - s)) := by
      have hsub : g (e s') - g (e s) = g (e (s' - s)) := by
        rw [map_sub]
        apply Prod.ext
        · simp [hgdef, map_sub]
        · apply Prod.ext <;> simp [hgdef, map_sub]
      have hval_image : (D.image (f ∘ e)).val
          = D.val.map (f ∘ e) :=
        Multiset.dedup_eq_self.mpr
          (D.nodup.map (fun x y h => e.injective (hf_inj h)))
      rw [hsub, SquareBatch59A1.vals, hD'def,
        Finset.image_image, hval_image, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro x _
      show productChar (f (e x)) (g (e (s' - s))) = _
      rw [hchar_fg, hcyc_e]
      unfold SquareBatch56A.cycChar
      rw [mul_comm x]
    rw [← hvals]
    exact hpat
  · have h5N : ¬ 5 ∣ 2 ^ a * 3 ^ b * m := by
      intro h
      rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h1 | h1
      · rcases (Nat.Prime.dvd_mul (by norm_num)).mp h1
          with h2 | h2
        · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h2)
          norm_num at this
        · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h2)
          norm_num at this
      · exact h5 h1
    exact SquareBatch60A1.kindA_or_kindT h5N hD hspec hs hs' hne

end RowKind62


/-! ## §3 一般 collapsing 主定理（两岸 primitive） -/

section Marker62

variable {N : ℕ} [NeZero N] {D : Finset (ZMod N)}

/-- 标记恒定（kind A，一般 `N`）：真消费 60A1 分圆标记。 -/
theorem kindA_factorization_eq62 (hD : D.card = 6)
    (h0D : 0 ∈ D) {l l' : ZMod N}
    (hA : SquareBatch60A1.KindA D l)
    (hA' : SquareBatch60A1.KindA D l') :
    (addOrderOf l).factorization 2
      = (addOrderOf l').factorization 2 := by
  by_contra hne
  obtain ⟨hα, hdvd⟩ :=
    SquareBatch60A1.kindA_cyclotomic_dvd h0D hA
  obtain ⟨hα', hdvd'⟩ :=
    SquareBatch60A1.kindA_cyclotomic_dvd h0D hA'
  exact SquareBatch60A1.not_two_cyclotomic_dvd_mask_six
    (by norm_num) (by norm_num) hD hα hα' hne hdvd hdvd'

/-- kind A 行 ⇒ `2 ∣ N`（二阶元存在）。 -/
theorem two_dvd_of_kindA62 {l : ZMod N}
    (hA : SquareBatch60A1.KindA D l) : 2 ∣ N := by
  obtain ⟨h, -, -, -, hh2, hh0, -⟩ := hA
  by_contra h2
  have hcop : Nat.Coprime N 2 :=
    ((Nat.Prime.coprime_iff_not_dvd
      (by norm_num : Nat.Prime 2)).mpr h2).symm
  have hdvd : N ∣ 2 * h.val := by
    have e : ((2 * h.val : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h2' : (2 : ZMod N) * h = h + h := by ring
      rw [h2', hh2]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hdvd' : N ∣ h.val :=
    hcop.dvd_of_dvd_mul_left hdvd
  have hval0 : h.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt h)
  apply hh0
  rw [← ZMod.natCast_zmod_val h, hval0]
  simp

/-- kind T 行 ⇒ `3 ∣ N`（三阶元存在）。 -/
theorem three_dvd_of_kindT62 {l : ZMod N}
    (hT : SquareBatch60A1.KindT D l) : 3 ∣ N := by
  obtain ⟨t, -, -, ht3, ht0, -⟩ := hT
  by_contra h3
  have hcop : Nat.Coprime N 3 :=
    ((Nat.Prime.coprime_iff_not_dvd
      (by norm_num : Nat.Prime 3)).mpr h3).symm
  have hdvd : N ∣ 3 * t.val := by
    have e : ((3 * t.val : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h3' : (3 : ZMod N) * t = t + t + t := by ring
      rw [h3', ht3]
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  have hdvd' : N ∣ t.val :=
    hcop.dvd_of_dvd_mul_left hdvd
  have hval0 : t.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt t)
  apply ht0
  rw [← ZMod.natCast_zmod_val t, hval0]
  simp

end Marker62


section Main62

variable {a b m : ℕ} [NeZero m]
  {D S : Finset (ZMod (2 ^ a * 3 ^ b * m))}

/-- **Bell Theorem 10.11（一般形）**：reduced 六点对两岸
primitive，`Coprime m 6`、`¬ 25 ∣ m`（`a, b ≥ 0`、`m ≥ 1`
皆可；`a = 0` 时只能三阶周期，`b = 0` 时只能二阶周期），
`D` 有二阶或三阶周期。论证：`m > 1` 时取素数 `p ∣ m`，
`p ∤ l` 行单 kind（两 kind 并存与纤维计数矛盾）；
kind T 侧 collapsing 给三阶周期；kind A 侧若某素数
`r ∣ m` 的 `r ∤ l` 行皆 kind T 亦 collapsing，否则一切
`r ∤ l` 行 kind A、模 `r` 类奇偶恒定，奇且互素 3 的行
必为单位行，kind A 单位行给二阶周期。`m = 1` 时
`q = 2`（`a ≥ 2`）/ `q = 3`（`b ≥ 2`）同法，
`a, b ≤ 1` 时 `N = 6` 平凡。 -/
theorem bell_period62 (hmcop : Nat.Coprime m 6)
    (hm25 : ¬ 25 ∣ m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ D ↔ x + t ∈ D)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ D ↔ x + t ∈ D) := by
  classical
  have hmpos : 0 < m := NeZero.pos m
  haveI : NeZero (2 ^ a * 3 ^ b * m) := ⟨by positivity⟩
  have hnot2m : ¬ 2 ∣ m := by
    intro h
    have hdvd : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by norm_num)
    rw [hmcop] at hdvd
    norm_num at hdvd
  have hnot3m : ¬ 3 ∣ m := by
    intro h
    have hdvd : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by norm_num)
    rw [hmcop] at hdvd
    norm_num at hdvd
  have h2N : 1 ≤ a → 2 ∣ 2 ^ a * 3 ^ b * m := fun ha =>
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
  have h3N : 1 ≤ b → 3 ∣ 2 ^ a * 3 ^ b * m := fun hb =>
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _
  have hclass : ∀ l, IsRow61 S l →
      SquareBatch60A1.KindA D l
        ∨ SquareBatch60A1.KindT D l := by
    intro l hl
    obtain ⟨s, hs, s', hs', hne, rfl⟩ := hl
    exact row_kind62 hmcop hm25 hD hspec hs hs' hne
  -- 结论包装：单位行 kind A ⇒ 二阶周期
  have period2_of_unit : ∀ {l : ZMod (2 ^ a * 3 ^ b * m)},
      IsUnit l → ¬ 2 ∣ l.val →
      SquareBatch60A1.KindA D l →
      (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ D ↔ x + t ∈ D)
        ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
          ∀ x, x ∈ D ↔ x + t ∈ D) := by
    intro l hlunit hlodd hA
    have ha : 1 ≤ a := by
      by_contra hcon
      push Not at hcon
      interval_cases a
      have h2dvd := two_dvd_of_kindA62 hA
      simp only [pow_zero, one_mul] at h2dvd
      rcases (Nat.Prime.dvd_mul (by norm_num)).mp h2dvd
        with h1 | h1
      · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h1
        norm_num at this
      · exact hnot2m h1
    exact Or.inl ⟨half62 _, half62_add_self (h2N ha),
      half62_ne_zero (h2N ha),
      period_two_of_unit_row62 (h2N ha) hlunit hlodd hA⟩
  -- 结论包装：collapsing kind T ⇒ 三阶周期
  have period3_of_collapsing :
      ∀ {q : ℕ}, q.Prime → q ∣ 2 ^ a * 3 ^ b * m →
        q ∣ (2 ^ a * 3 ^ b * m) / 3 → 3 ∣ 2 ^ a * 3 ^ b * m →
        (∀ l, IsRow61 S l → ¬ q ∣ l.val →
          SquareBatch60A1.KindT D l) →
        (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ D ↔ x + t ∈ D)
          ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
            ∀ x, x ∈ D ↔ x + t ∈ D) := by
    intro q hqprime hq hq3 h3 hT
    exact Or.inr ⟨third62 _, third62_add_self h3,
      third62_ne_zero h3,
      period_three_of_forall62 hqprime hq hq3 h3 hD h0D h0S
        hDprim hSprim hT⟩
  -- 单 kind 判定（`q ∣ N/2` 且 `q ∣ N/3` 时）
  have single_kind : ∀ {q : ℕ}, q.Prime →
      q ∣ 2 ^ a * 3 ^ b * m →
      q ∣ (2 ^ a * 3 ^ b * m) / 2 →
      q ∣ (2 ^ a * 3 ^ b * m) / 3 →
      1 ≤ a → 1 ≤ b →
      (∀ l, IsRow61 S l → ¬ q ∣ l.val →
        SquareBatch60A1.KindT D l)
      ∨ (∀ l, IsRow61 S l → ¬ q ∣ l.val →
        SquareBatch60A1.KindA D l) := by
    intro q hqprime hq hq2 hq3 ha hb
    obtain ⟨s₁, hs₁, hs₁q⟩ := exists_mem_not_dvd_of_primitive61
      (q := q) hqprime.one_lt hq hSprim
    have hs₁0 : s₁ ≠ 0 := by
      intro e; apply hs₁q; rw [e]; simp
    have hrow₁ : IsRow61 S s₁ :=
      ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
    rcases hclass s₁ hrow₁ with hA | hT
    · right
      intro l hlrow hlq
      rcases hclass l hlrow with hA' | hT'
      · exact hA'
      · exact absurd (not_both_kinds62 hqprime hq hq2 hq3
          (h2N ha) (h3N hb) hD h0D hDprim hs₁q hlq hA hT')
          (by simp)
    · left
      intro l hlrow hlq
      rcases hclass l hlrow with hA' | hT'
      · exact absurd (not_both_kinds62 hqprime hq hq2 hq3
          (h2N ha) (h3N hb) hD h0D hDprim hlq hs₁q hA' hT)
          (by simp)
      · exact hT'
  -- 奇且互素 3 的行存在（`a, b ≥ 1`）
  have exists_odd_coprime3_row : 1 ≤ a → 1 ≤ b →
      ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ ¬ 2 ∣ (s' - s).val
        ∧ ¬ 3 ∣ (s' - s).val := by
    intro ha hb
    obtain ⟨s₁, hs₁, hs₁2⟩ := exists_mem_not_dvd_of_primitive61
      (q := 2) (by norm_num) (h2N ha) hSprim
    by_cases h3s₁ : 3 ∣ s₁.val
    · obtain ⟨s₂, hs₂, hs₂3⟩ :=
        exists_mem_not_dvd_of_primitive61
          (q := 3) (by norm_num) (h3N hb) hSprim
      by_cases h2s₂ : 2 ∣ s₂.val
      · refine ⟨s₂, hs₂, s₁, hs₁, ?_, ?_, ?_⟩
        · intro e
          apply hs₁2
          rw [← e]
          exact h2s₂
        · rw [dvd_val_iff_castHom_eq_zero61 (h2N ha), map_sub,
            sub_eq_zero]
          intro e
          have e1 : ZMod.castHom (h2N ha) (ZMod 2) s₁ ≠ 0 :=
            fun hcon =>
              hs₁2 ((dvd_val_iff_castHom_eq_zero61 (h2N ha)
                s₁).mpr hcon)
          have e2 : ZMod.castHom (h2N ha) (ZMod 2) s₂ = 0 :=
            (dvd_val_iff_castHom_eq_zero61 (h2N ha) s₂).mp h2s₂
          rw [e, e2] at e1
          exact e1 rfl
        · rw [dvd_val_iff_castHom_eq_zero61 (h3N hb), map_sub,
            sub_eq_zero]
          intro e
          have e1 : ZMod.castHom (h3N hb) (ZMod 3) s₁ = 0 :=
            (dvd_val_iff_castHom_eq_zero61 (h3N hb) s₁).mp h3s₁
          have e2 : ZMod.castHom (h3N hb) (ZMod 3) s₂ ≠ 0 :=
            fun hcon =>
              hs₂3 ((dvd_val_iff_castHom_eq_zero61 (h3N hb)
                s₂).mpr hcon)
          rw [← e, e1] at e2
          exact e2 rfl
      · refine ⟨0, h0S, s₂, hs₂, ?_, ?_, ?_⟩
        · intro e
          apply h2s₂
          rw [← e]
          simp
        · simpa using h2s₂
        · simpa using hs₂3
    · refine ⟨0, h0S, s₁, hs₁, ?_, ?_, ?_⟩
      · intro e
        apply hs₁2
        rw [← e]
        simp
      · simpa using hs₁2
      · simpa using h3s₁

  -- 奇 kind A 行 ⇒ 一切 kind A 行奇（标记 α = a）
  have hAodd_of_oddA : 1 ≤ a →
      (∃ l₀, IsRow61 S l₀ ∧ ¬ 2 ∣ l₀.val
        ∧ SquareBatch60A1.KindA D l₀) →
      ∀ l, IsRow61 S l → SquareBatch60A1.KindA D l →
        ¬ 2 ∣ l.val := by
    intro ha ⟨l₀, hl₀row, hl₀odd, hA₀⟩ l hlrow hlA
    have hfactN2 : (2 ^ a * 3 ^ b * m).factorization 2 = a := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3),
        Nat.factorization_eq_zero_of_not_dvd hnot2m]
      simp
    have hα₀ : (addOrderOf l₀).factorization 2 = a := by
      have hl₀0 : l₀ ≠ 0 := by
        intro e; apply hl₀odd; rw [e]; simp
      rw [factorization_addOrderOf61 (by norm_num) hfactN2 hl₀0,
        Nat.factorization_eq_zero_of_not_dvd hl₀odd]
      simp
    by_contra h2dvd
    have hl0 : l ≠ 0 := by
      obtain ⟨s, -, s', -, hne, rfl⟩ := hlrow
      intro e
      exact hne (eq_of_sub_eq_zero e).symm
    have hαl : (addOrderOf l).factorization 2 = a := by
      rw [kindA_factorization_eq62 hD h0D hlA hA₀, hα₀]
    have hval0 : l.val ≠ 0 := by
      intro hv
      apply hl0
      rw [← ZMod.natCast_zmod_val l, hv]
      simp
    have h1 : 1 ≤ l.val.factorization 2 := by
      rw [← Nat.Prime.dvd_iff_one_le_factorization
        (by norm_num : Nat.Prime 2) hval0]
      exact h2dvd
    rw [factorization_addOrderOf61 (by norm_num) hfactN2 hl0]
      at hαl
    omega
  -- 单位行收尾：一切 `r ∣ m` 的 `r ∤ l` 行 kind A 且
  -- kind A 行皆奇 ⇒ 模 r 类奇偶恒定，奇行必单位行
  have unit_finish : 1 ≤ a → 1 < m →
      (∀ r, r.Prime → r ∣ m → ∀ l, IsRow61 S l →
        ¬ r ∣ l.val → SquareBatch60A1.KindA D l) →
      (∀ l, IsRow61 S l → SquareBatch60A1.KindA D l →
        ¬ 2 ∣ l.val) →
      (∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ ¬ 2 ∣ (s' - s).val
        ∧ (1 ≤ b → ¬ 3 ∣ (s' - s).val)) →
      (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ D ↔ x + t ∈ D)
        ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
          ∀ x, x ∈ D ↔ x + t ∈ D) := by
    intro ha hm1 hallA hAodd ⟨s, hs, s', hs', hne, hodd, hcop3⟩
    have hparity : ∀ r, r.Prime → ∀ hrm : r ∣ m,
        ∀ u ∈ S, ∀ v ∈ S,
          ZMod.castHom (dvd_mul_of_dvd_right hrm (2 ^ a * 3 ^ b))
              (ZMod r) u
            = ZMod.castHom (dvd_mul_of_dvd_right hrm (2 ^ a * 3 ^ b))
              (ZMod r) v →
          ZMod.castHom (h2N ha) (ZMod 2) u
            = ZMod.castHom (h2N ha) (ZMod 2) v := by
      intro r hrprime hrm u hu v hv hr_eq
      haveI : NeZero r := ⟨hrprime.ne_zero⟩
      set hrN : r ∣ 2 ^ a * 3 ^ b * m :=
        dvd_mul_of_dvd_right hrm _ with hrNdef
      by_contra h2ne
      obtain ⟨w, hw, hwne⟩ : ∃ w ∈ S,
          ZMod.castHom hrN (ZMod r) w
            ≠ ZMod.castHom hrN (ZMod r) u := by
        by_contra hall
        push Not at hall
        have hker : AddSubgroup.closure
              {d | ∃ x ∈ S, ∃ y ∈ S, x - y = d}
            ≤ AddMonoidHom.ker
              (ZMod.castHom hrN (ZMod r)).toAddMonoidHom := by
          rw [AddSubgroup.closure_le]
          rintro d ⟨x, hx, y, hy, rfl⟩
          exact AddMonoidHom.mem_ker.mpr (by
            show ZMod.castHom hrN (ZMod r) (x - y) = 0
            rw [map_sub, hall x hx, hall y hy, sub_self])
        rw [hSprim] at hker
        have h1mem := hker (AddSubgroup.mem_top
          (1 : ZMod (2 ^ a * 3 ^ b * m)))
        rw [AddMonoidHom.mem_ker] at h1mem
        change ZMod.castHom hrN (ZMod r) 1 = 0 at h1mem
        exact castHom_one_ne_zero62 hrprime hrN h1mem
      have hrow1 : IsRow61 S (w - u) :=
        ⟨u, hu, w, hw, fun e => hwne (by rw [e]), rfl⟩
      have hrow2 : IsRow61 S (w - v) :=
        ⟨v, hv, w, hw, fun e => hwne (by rw [← e]; exact hr_eq.symm), rfl⟩
      have hr1 : ¬ r ∣ (w - u).val := by
        rw [dvd_val_iff_castHom_eq_zero61 hrN, map_sub,
          sub_eq_zero]
        exact hwne
      have hr2 : ¬ r ∣ (w - v).val := by
        rw [dvd_val_iff_castHom_eq_zero61 hrN, map_sub,
          sub_eq_zero]
        intro e
        exact hwne (e.trans hr_eq.symm)
      have hodd1 : ¬ 2 ∣ (w - u).val :=
        hAodd _ hrow1 (hallA r hrprime hrm _ hrow1 hr1)
      have hodd2 : ¬ 2 ∣ (w - v).val :=
        hAodd _ hrow2 (hallA r hrprime hrm _ hrow2 hr2)
      have hφ1 : ZMod.castHom (h2N ha) (ZMod 2) w
          ≠ ZMod.castHom (h2N ha) (ZMod 2) u := by
        intro e
        apply hodd1
        rw [dvd_val_iff_castHom_eq_zero61 (h2N ha), map_sub, e,
          sub_self]
      have hφ2 : ZMod.castHom (h2N ha) (ZMod 2) w
          ≠ ZMod.castHom (h2N ha) (ZMod 2) v := by
        intro e
        apply hodd2
        rw [dvd_val_iff_castHom_eq_zero61 (h2N ha), map_sub, e,
          sub_self]
      apply h2ne
      have hdecide : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y := by
        decide
      exact hdecide _ _ _ (Ne.symm hφ1) (Ne.symm hφ2)
    -- 单位行
    set l := s' - s with hldef
    have hlrow : IsRow61 S l := ⟨s, hs, s', hs', hne, rfl⟩
    have hlunit : IsUnit l := by
      rw [← ZMod.natCast_zmod_val l, ZMod.isUnit_iff_coprime]
      apply Nat.coprime_of_dvd
      intro k hkprime hkval hkN
      haveI : NeZero k := ⟨hkprime.ne_zero⟩
      rcases (Nat.Prime.dvd_mul hkprime).mp hkN with hk1 | hkm
      · rcases (Nat.Prime.dvd_mul hkprime).mp hk1
          with hk2 | hk3
        · have hk_eq : k = 2 :=
            (Nat.prime_dvd_prime_iff_eq hkprime
              (by norm_num)).mp
              (hkprime.dvd_of_dvd_pow hk2)
          rw [hk_eq] at hkval
          exact hodd hkval
        · by_cases hb : 1 ≤ b
          · have hk_eq : k = 3 :=
              (Nat.prime_dvd_prime_iff_eq hkprime
                (by norm_num)).mp
                (hkprime.dvd_of_dvd_pow hk3)
            rw [hk_eq] at hkval
            exact hcop3 hb hkval
          · interval_cases b
            simp at hk3
            exact hkprime.ne_one hk3
      · have hcast_eq :
            ZMod.castHom (dvd_mul_of_dvd_right hkm (2 ^ a * 3 ^ b))
                (ZMod k) s'
              = ZMod.castHom
                (dvd_mul_of_dvd_right hkm (2 ^ a * 3 ^ b))
                (ZMod k) s := by
          have h := (dvd_val_iff_castHom_eq_zero61
            (dvd_mul_of_dvd_right hkm (2 ^ a * 3 ^ b)) l).mp hkval
          rw [hldef, map_sub, sub_eq_zero] at h
          exact h
        have hφ := hparity k hkprime hkm s' hs' s hs hcast_eq
        apply hodd
        rw [dvd_val_iff_castHom_eq_zero61 (h2N ha), map_sub, hφ,
          sub_self]
    obtain ⟨p, hpprime, hpm⟩ := Nat.exists_prime_and_dvd
      (show m ≠ 1 by omega)
    haveI : NeZero p := ⟨hpprime.ne_zero⟩
    have hpl : ¬ p ∣ l.val := by
      intro hpval
      have hcast_eq :
          ZMod.castHom (dvd_mul_of_dvd_right hpm (2 ^ a * 3 ^ b))
              (ZMod p) s'
            = ZMod.castHom
              (dvd_mul_of_dvd_right hpm (2 ^ a * 3 ^ b))
              (ZMod p) s := by
        have h := (dvd_val_iff_castHom_eq_zero61
          (dvd_mul_of_dvd_right hpm (2 ^ a * 3 ^ b)) l).mp hpval
        rw [hldef, map_sub, sub_eq_zero] at h
        exact h
      have hφ := hparity p hpprime hpm s' hs' s hs hcast_eq
      apply hodd
      rw [dvd_val_iff_castHom_eq_zero61 (h2N ha), map_sub, hφ,
        sub_self]
    have hlA : SquareBatch60A1.KindA D l :=
      hallA p hpprime hpm l hlrow hpl
    exact period2_of_unit hlunit hodd hlA
  by_cases hm1 : 1 < m
  · -- `m > 1`：取素数 `p ∣ m`
    obtain ⟨p, hpprime, hpm⟩ := Nat.exists_prime_and_dvd
      (show m ≠ 1 by omega)
    have hp2 : p ≠ 2 := by
      rintro rfl; exact hnot2m hpm
    have hp3 : p ≠ 3 := by
      rintro rfl; exact hnot3m hpm
    have hpN : p ∣ 2 ^ a * 3 ^ b * m :=
      dvd_mul_of_dvd_right hpm _
    have hpN2 : 1 ≤ a → p ∣ (2 ^ a * 3 ^ b * m) / 2 := by
      intro ha
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have heq : (2 ^ (a' + 1) * 3 ^ b * m) / 2
          = 2 ^ a' * 3 ^ b * m := by
        rw [pow_succ]
        have : 2 ^ a' * 2 * 3 ^ b * m
            = 2 * (2 ^ a' * 3 ^ b * m) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [heq]
      exact dvd_mul_of_dvd_right hpm _
    have hpN3 : 1 ≤ b → p ∣ (2 ^ a * 3 ^ b * m) / 3 := by
      intro hb
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have heq : (2 ^ a * 3 ^ (b' + 1) * m) / 3
          = 2 ^ a * 3 ^ b' * m := by
        rw [pow_succ]
        have : 2 ^ a * (3 ^ b' * 3) * m
            = 3 * (2 ^ a * 3 ^ b' * m) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [heq]
      exact dvd_mul_of_dvd_right hpm _
    by_cases ha : 1 ≤ a
    · by_cases hb : 1 ≤ b
      · rcases single_kind hpprime hpN (hpN2 ha) (hpN3 hb) ha hb
          with hT | hA
        · exact period3_of_collapsing hpprime hpN (hpN3 hb)
            (h3N hb) hT
        · -- kind A 侧：查其它素数 `r ∣ m`
          by_cases hex : ∃ r, r.Prime ∧ r ∣ m ∧
              ∀ l, IsRow61 S l → ¬ r ∣ l.val →
                SquareBatch60A1.KindT D l
          · obtain ⟨r, hrprime, hrm, hrT⟩ := hex
            have hr3 : r ≠ 3 := by
              rintro rfl; exact hnot3m hrm
            have hrN : r ∣ 2 ^ a * 3 ^ b * m :=
              dvd_mul_of_dvd_right hrm _
            have hrN3 : r ∣ (2 ^ a * 3 ^ b * m) / 3 := by
              obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 :=
                ⟨b - 1, by omega⟩
              have heq : (2 ^ a * 3 ^ (b' + 1) * m) / 3
                  = 2 ^ a * 3 ^ b' * m := by
                rw [pow_succ]
                have : 2 ^ a * (3 ^ b' * 3) * m
                    = 3 * (2 ^ a * 3 ^ b' * m) := by ring
                rw [this, Nat.mul_div_cancel_left _
                  (by norm_num)]
              rw [heq]
              exact dvd_mul_of_dvd_right hrm _
            exact period3_of_collapsing hrprime hrN hrN3
              (h3N hb) hrT
          · -- 一切 `r ∣ m` 的 `r ∤ l` 行 kind A
            have hallA : ∀ r, r.Prime → r ∣ m →
                ∀ l, IsRow61 S l → ¬ r ∣ l.val →
                  SquareBatch60A1.KindA D l := by
              intro r hrprime hrm
              have hr2 : r ≠ 2 := by
                rintro rfl; exact hnot2m hrm
              have hrN : r ∣ 2 ^ a * 3 ^ b * m :=
                dvd_mul_of_dvd_right hrm _
              have hrN2 : r ∣ (2 ^ a * 3 ^ b * m) / 2 := by
                obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 :=
                  ⟨a - 1, by omega⟩
                have heq : (2 ^ (a' + 1) * 3 ^ b * m) / 2
                    = 2 ^ a' * 3 ^ b * m := by
                  rw [pow_succ]
                  have : 2 ^ a' * 2 * 3 ^ b * m
                      = 2 * (2 ^ a' * 3 ^ b * m) := by ring
                  rw [this, Nat.mul_div_cancel_left _
                    (by norm_num)]
                rw [heq]
                exact dvd_mul_of_dvd_right hrm _
              have hrN3 : r ∣ (2 ^ a * 3 ^ b * m) / 3 := by
                obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 :=
                  ⟨b - 1, by omega⟩
                have heq : (2 ^ a * 3 ^ (b' + 1) * m) / 3
                    = 2 ^ a * 3 ^ b' * m := by
                  rw [pow_succ]
                  have : 2 ^ a * (3 ^ b' * 3) * m
                      = 3 * (2 ^ a * 3 ^ b' * m) := by ring
                  rw [this, Nat.mul_div_cancel_left _
                    (by norm_num)]
                rw [heq]
                exact dvd_mul_of_dvd_right hrm _
              rcases single_kind hrprime hrN hrN2 hrN3 ha hb
                with hrT | hrA
              · exact absurd ⟨r, hrprime, hrm, hrT⟩ hex
              · exact hrA
            -- 奇 kind A 行或 collapsing q=2
            by_cases halloddT : ∀ l, IsRow61 S l →
                ¬ 2 ∣ l.val → SquareBatch60A1.KindT D l
            · have h2N3 : 2 ∣ (2 ^ a * 3 ^ b * m) / 3 := by
                obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 :=
                  ⟨b - 1, by omega⟩
                have heq : (2 ^ a * 3 ^ (b' + 1) * m) / 3
                    = 2 ^ a * 3 ^ b' * m := by
                  rw [pow_succ]
                  have : 2 ^ a * (3 ^ b' * 3) * m
                      = 3 * (2 ^ a * 3 ^ b' * m) := by ring
                  rw [this, Nat.mul_div_cancel_left _
                    (by norm_num)]
                rw [heq]
                exact dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_left
                    (dvd_pow_self 2 (by omega)) _) _
              exact period3_of_collapsing (by norm_num) (h2N ha)
                h2N3 (h3N hb) halloddT
            · push Not at halloddT
              obtain ⟨l₀, hl₀row, hl₀odd, hl₀notT⟩ := halloddT
              have hA₀ : SquareBatch60A1.KindA D l₀ := by
                rcases hclass l₀ hl₀row with h | h
                · exact h
                · exact absurd h hl₀notT
              exact unit_finish ha hm1 hallA
                (hAodd_of_oddA ha ⟨l₀, hl₀row, hl₀odd, hA₀⟩)
                (by
                  obtain ⟨s, hs, s', hs', hne, hodd, hcop3⟩ :=
                    exists_odd_coprime3_row ha hb
                  exact ⟨s, hs, s', hs', hne, hodd,
                    fun _ => hcop3⟩)
      · -- b = 0（a ≥ 1）：kind T 不可能，一切行 kind A
        have hb0 : b = 0 := by omega
        subst hb0
        have hnoT : ∀ l, IsRow61 S l →
            SquareBatch60A1.KindA D l := by
          intro l hlrow
          rcases hclass l hlrow with h | h
          · exact h
          · exfalso
            have h3dvd := three_dvd_of_kindT62 h
            simp only [pow_zero, mul_one] at h3dvd
            rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3dvd
              with h1 | h1
            · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h1
              norm_num at this
            · exact hnot3m h1
        obtain ⟨s₁, hs₁, hs₁2⟩ :=
          exists_mem_not_dvd_of_primitive61
            (q := 2) (by norm_num) (h2N ha) hSprim
        have hs₁0 : s₁ ≠ 0 := by
          intro e; apply hs₁2; rw [e]; simp
        have hrow₁ : IsRow61 S s₁ :=
          ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
        exact unit_finish ha hm1
          (fun r _ _ l hlrow _ => hnoT l hlrow)
          (hAodd_of_oddA ha
            ⟨s₁, hrow₁, by simpa using hs₁2, hnoT s₁ hrow₁⟩)
          ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm,
            by simpa using hs₁2, fun hb => by omega⟩
    · -- a = 0：kind A 不可能，p ∤ l 行皆 kind T，collapsing
      have ha0 : a = 0 := by omega
      subst ha0
      have hnoA : ∀ l, IsRow61 S l →
          SquareBatch60A1.KindT D l := by
        intro l hlrow
        rcases hclass l hlrow with h | h
        · exfalso
          have h2dvd := two_dvd_of_kindA62 h
          simp only [pow_zero, one_mul] at h2dvd
          rcases (Nat.Prime.dvd_mul (by norm_num)).mp h2dvd
            with h1 | h1
          · have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h1
            norm_num at this
          · exact hnot2m h1
        · exact h
      obtain ⟨s₁, hs₁, hs₁p⟩ :=
        exists_mem_not_dvd_of_primitive61
          (q := p) hpprime.one_lt hpN hSprim
      have hs₁0 : s₁ ≠ 0 := by
        intro e; apply hs₁p; rw [e]; simp
      have hrow₁ : IsRow61 S s₁ :=
        ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
      have hb : 1 ≤ b := by
        by_contra hbcon
        push Not at hbcon
        interval_cases b
        have h3dvd := three_dvd_of_kindT62 (hnoA s₁ hrow₁)
        simp only [pow_zero, one_mul, mul_one] at h3dvd
        exact hnot3m h3dvd
      exact period3_of_collapsing hpprime hpN (hpN3 hb) (h3N hb)
        (fun l hlrow _ => hnoA l hlrow)
  · -- m = 1
    have hm_eq : m = 1 := by omega
    subst hm_eq
    -- 单位行 gcd（素因子只能 2、3）
    have unit_of_odd_coprime3 :
        ∀ l : ZMod (2 ^ a * 3 ^ b * 1), ¬ 2 ∣ l.val →
          (1 ≤ b → ¬ 3 ∣ l.val) → IsUnit l := by
      intro l hl2 hl3
      rw [← ZMod.natCast_zmod_val l, ZMod.isUnit_iff_coprime]
      apply Nat.coprime_of_dvd
      intro k hkprime hkval hkN
      rw [mul_one] at hkN
      rcases (Nat.Prime.dvd_mul hkprime).mp hkN with hk1 | hk2
      · have hk_eq : k = 2 :=
          (Nat.prime_dvd_prime_iff_eq hkprime
            (by norm_num)).mp (hkprime.dvd_of_dvd_pow hk1)
        rw [hk_eq] at hkval
        exact hl2 hkval
      · by_cases hb : 1 ≤ b
        · have hk_eq : k = 3 :=
            (Nat.prime_dvd_prime_iff_eq hkprime
              (by norm_num)).mp (hkprime.dvd_of_dvd_pow hk2)
          rw [hk_eq] at hkval
          exact hl3 hb hkval
        · interval_cases b
          simp at hk2
          exact hkprime.ne_one hk2
    by_cases ha2 : 2 ≤ a
    · by_cases hb : 1 ≤ b
      · have h2N2 : 2 ∣ (2 ^ a * 3 ^ b * 1) / 2 := by
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 :=
            ⟨a - 2, by omega⟩
          have heq : (2 ^ (a' + 2) * 3 ^ b * 1) / 2
              = 2 ^ (a' + 1) * 3 ^ b := by
            rw [mul_one, pow_succ]
            have : 2 ^ (a' + 1) * 2 * 3 ^ b
                = 2 * (2 ^ (a' + 1) * 3 ^ b) := by ring
            rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
          rw [heq]
          exact dvd_mul_of_dvd_left
            (dvd_pow_self 2 (by omega)) _
        have h2N3 : 2 ∣ (2 ^ a * 3 ^ b * 1) / 3 := by
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 :=
            ⟨b - 1, by omega⟩
          have heq : (2 ^ a * 3 ^ (b' + 1) * 1) / 3
              = 2 ^ a * 3 ^ b' := by
            rw [mul_one, pow_succ]
            have : 2 ^ a * (3 ^ b' * 3)
                = 3 * (2 ^ a * 3 ^ b') := by ring
            rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
          rw [heq]
          exact dvd_mul_of_dvd_left
            (dvd_pow_self 2 (by omega)) _
        rcases single_kind (by norm_num) (h2N (by omega)) h2N2
            h2N3 (by omega) hb with hT | hA
        · exact period3_of_collapsing (by norm_num)
            (h2N (by omega)) h2N3 (h3N hb) hT
        · obtain ⟨s, hs, s', hs', hne, hodd, hcop3⟩ :=
            exists_odd_coprime3_row (by omega) hb
          exact period2_of_unit
            (unit_of_odd_coprime3 _ hodd (fun _ => hcop3)) hodd
            (hA _ ⟨s, hs, s', hs', hne, rfl⟩ hodd)
      · -- b = 0, a ≥ 2：kind T 不可能，奇行 kind A 单位行
        have hb0 : b = 0 := by omega
        subst hb0
        obtain ⟨s₁, hs₁, hs₁2⟩ :=
          exists_mem_not_dvd_of_primitive61
            (q := 2) (by norm_num) (h2N (by omega)) hSprim
        have hs₁0 : s₁ ≠ 0 := by
          intro e; apply hs₁2; rw [e]; simp
        have hrow₁ : IsRow61 S s₁ :=
          ⟨0, h0S, s₁, hs₁, fun e => hs₁0 e.symm, by simp⟩
        have hA₁ : SquareBatch60A1.KindA D s₁ := by
          rcases hclass s₁ hrow₁ with h | h
          · exact h
          · exfalso
            have h3dvd := three_dvd_of_kindT62 h
            simp only [pow_zero, mul_one] at h3dvd
            have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h3dvd
            norm_num at this
        exact period2_of_unit
          (unit_of_odd_coprime3 _ (by simpa using hs₁2)
            (fun hb => by omega))
          (by simpa using hs₁2) hA₁
    · by_cases hb2 : 2 ≤ b
      · by_cases ha : 1 ≤ a
        · have h3N2 : 3 ∣ (2 ^ a * 3 ^ b * 1) / 2 := by
            obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 :=
              ⟨a - 1, by omega⟩
            have heq : (2 ^ (a' + 1) * 3 ^ b * 1) / 2
                = 2 ^ a' * 3 ^ b := by
              rw [mul_one, pow_succ]
              have : 2 ^ a' * 2 * 3 ^ b
                  = 2 * (2 ^ a' * 3 ^ b) := by ring
              rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
            rw [heq]
            exact dvd_mul_of_dvd_right
              (dvd_pow_self 3 (by omega)) _
          have h3N3 : 3 ∣ (2 ^ a * 3 ^ b * 1) / 3 := by
            obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 :=
              ⟨b - 2, by omega⟩
            have heq : (2 ^ a * 3 ^ (b' + 2) * 1) / 3
                = 2 ^ a * 3 ^ (b' + 1) := by
              rw [mul_one, pow_succ]
              have : 2 ^ a * (3 ^ (b' + 1) * 3)
                  = 3 * (2 ^ a * 3 ^ (b' + 1)) := by ring
              rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
            rw [heq]
            exact dvd_mul_of_dvd_right
              (dvd_pow_self 3 (by omega)) _
          rcases single_kind (by norm_num) (h3N (by omega)) h3N2
              h3N3 ha (by omega) with hT | hA
          · exact period3_of_collapsing (by norm_num)
              (h3N (by omega)) h3N3 (h3N (by omega)) hT
          · obtain ⟨s, hs, s', hs', hne, hodd, hcop3⟩ :=
              exists_odd_coprime3_row ha (by omega)
            exact period2_of_unit
              (unit_of_odd_coprime3 _ hodd (fun _ => hcop3)) hodd
              (hA _ ⟨s, hs, s', hs', hne, rfl⟩ hcop3)
        · -- a = 0, b ≥ 2：kind A 不可能，互素 3 行 collapsing
          have ha0 : a = 0 := by omega
          subst ha0
          have h3N3 : 3 ∣ (2 ^ 0 * 3 ^ b * 1) / 3 := by
            obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 :=
              ⟨b - 2, by omega⟩
            have heq : (2 ^ 0 * 3 ^ (b' + 2) * 1) / 3
                = 3 ^ (b' + 1) := by
              simp only [pow_zero, one_mul, mul_one, pow_succ]
              rw [Nat.mul_div_cancel _ (by norm_num)]
            rw [heq]
            exact dvd_pow_self 3 (by omega)
          have hnoA : ∀ l, IsRow61 S l →
              SquareBatch60A1.KindT D l := by
            intro l hlrow
            rcases hclass l hlrow with h | h
            · exfalso
              have h2dvd := two_dvd_of_kindA62 h
              simp only [pow_zero, one_mul, mul_one] at h2dvd
              have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h2dvd
              norm_num at this
            · exact h
          exact period3_of_collapsing (by norm_num)
            (h3N (by omega)) h3N3 (h3N (by omega))
            (fun l hlrow _ => hnoA l hlrow)
      · -- a ≤ 1, b ≤ 1, m = 1：N = 6，D = univ
        have hNle : 2 ^ a * 3 ^ b * 1 ≤ 6 := by
          interval_cases a <;> interval_cases b <;> norm_num
        have hcardle : D.card ≤ 2 ^ a * 3 ^ b * 1 := by
          calc D.card ≤ Fintype.card (ZMod (2 ^ a * 3 ^ b * 1)) :=
                Finset.card_le_univ D
            _ = 2 ^ a * 3 ^ b * 1 := ZMod.card _
        have hN6 : 2 ^ a * 3 ^ b * 1 = 6 := by omega
        have hDuniv : D = Finset.univ :=
          Finset.eq_univ_of_card D (by rw [hD, ZMod.card, hN6])
        exact Or.inl ⟨half62 _, half62_add_self (by
            rw [hN6]; norm_num),
          half62_ne_zero (by rw [hN6]; norm_num),
          fun x => by simp [hDuniv]⟩

end Main62


/-! ## §4 接口导出：general62 / dual -/

section Export62

variable {a b m : ℕ} [NeZero m]
  {D S : Finset (ZMod (2 ^ a * 3 ^ b * m))}

/-- 谱对转置（一般参数形，消费 `IsSpectralTable.transpose`）。 -/
theorem spectral_transpose62
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    SquareBatch56A.IsCyclicSpectralPair S D := by
  haveI : NeZero (2 ^ a * 3 ^ b * m) := ⟨by
    have hm : 0 < m := NeZero.pos m
    positivity⟩
  have ht := hspec.transpose (fun x _ y _ => by
    unfold SquareBatch56A.cycChar
    simp [ZMod.stdAddChar_apply, Circle.norm_coe])
  have he : (fun y x : ZMod (2 ^ a * 3 ^ b * m) =>
      SquareBatch56A.cycChar x y)
      = SquareBatch56A.cycChar := by
    funext y x
    unfold SquareBatch56A.cycChar
    congr 1
    exact mul_comm x y
  rw [he] at ht
  exact ht

/-- **Bell 10.11 general62**：`1 ≤ a`、`1 ≤ b`、`1 < m`、
`Coprime m 6`、`¬ 25 ∣ m`（含 `5 ∣ m`），两岸 primitive
⇒ `D` 二阶或三阶周期。 -/
theorem bell_10_11_general62 (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 1 < m) (hmcop : Nat.Coprime m 6)
    (hm25 : ¬ 25 ∣ m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ D ↔ x + t ∈ D)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ D ↔ x + t ∈ D) :=
  bell_period62 hmcop hm25 hD hS h0D h0S hDprim hSprim hspec

/-- **Bell 10.11 general62 对偶岸**：`S` 二阶或三阶周期。 -/
theorem bell_10_11_general62_dual (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 1 < m) (hmcop : Nat.Coprime m 6)
    (hm25 : ¬ 25 ∣ m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ S ↔ x + t ∈ S)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ S ↔ x + t ∈ S) :=
  bell_period62 hmcop hm25 hS hD h0S h0D hSprim hDprim
    (spectral_transpose62 hspec)

end Export62

/-! ## §5 primitive 素数判据（Lemma 10.2 约化入口） -/

section PrimCrit62

variable {N : ℕ} [NeZero N] {T : Finset (ZMod N)}

/-- 整数线性组合实现 `Finset.gcd`：`∑ c t • t = gcd`。 -/
theorem exists_zsmul_combo_gcd62 (T : Finset (ZMod N)) :
    ∃ c : ZMod N → ℤ,
      ∑ t ∈ T, c t • t
        = ((Finset.gcd T ZMod.val : ℕ) : ZMod N) := by
  induction T using Finset.induction with
  | empty =>
      exact ⟨fun _ => 0, by simp⟩
  | insert a T ha ih =>
      obtain ⟨c, hc⟩ := ih
      set d := Finset.gcd T ZMod.val with hd
      refine ⟨fun t => if t = a then Nat.gcdA a.val d
        else Nat.gcdB a.val d * c t, ?_⟩
      rw [Finset.sum_insert ha]
      dsimp only
      rw [if_pos rfl]
      have hsum : ∑ t ∈ T,
            (if t = a then Nat.gcdA a.val d
              else Nat.gcdB a.val d * c t) • t
          = Nat.gcdB a.val d • ∑ t ∈ T, c t • t := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [if_neg (fun e : t = a => ha (e ▸ ht)), mul_zsmul]
      rw [hsum, hc, Finset.gcd_insert]
      have hbez : (Nat.gcd a.val d : ℤ)
          = a.val * Nat.gcdA a.val d
            + d * Nat.gcdB a.val d :=
        Nat.gcd_eq_gcd_ab a.val d
      have hcast : ((Nat.gcd a.val d : ℕ) : ZMod N)
          = Nat.gcdA a.val d • a
            + Nat.gcdB a.val d • ((d : ℕ) : ZMod N) := by
        have h1 : ((Nat.gcd a.val d : ℕ) : ZMod N)
            = ((Nat.gcd a.val d : ℤ) : ZMod N) := by
          rw [Int.cast_natCast]
        rw [h1, hbez]
        push_cast
        rw [zsmul_eq_mul, zsmul_eq_mul, ← ZMod.natCast_zmod_val a]
        simp only [ZMod.val_natCast,
          Nat.mod_eq_of_lt (ZMod.val_lt a)]
        ring
      exact hcast.symm

/-- **primitive 二分**：`0 ∈ T` 时，或存在素数 `q ∣ N`
整除一切 `t ∈ T` 的 `val`，或 `T` primitive。
（`d = gcd(N, vals)`：`d = 1` 时 Bézout 给 `1 ∈ ⟨T-T⟩`；
`d > 1` 时取素因子。） -/
theorem prime_dvd_all_or_primitive62 (h0T : 0 ∈ T) :
    (∃ q, q.Prime ∧ q ∣ N ∧ ∀ t ∈ T, q ∣ t.val)
      ∨ SquareBatch55C.IsPrimitive55 T := by
  classical
  set d := Finset.gcd T ZMod.val with hd
  set g := Nat.gcd N d with hg
  have hNpos : 0 < N := NeZero.pos N
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d hNpos
  by_cases hg1 : g = 1
  · right
    obtain ⟨c, hc⟩ := exists_zsmul_combo_gcd62 T
    have hmemT : ∀ t ∈ T, t ∈ AddSubgroup.closure
        {d | ∃ x ∈ T, ∃ y ∈ T, x - y = d} := by
      intro t ht
      have h := AddSubgroup.subset_closure
        (show t ∈ {d | ∃ x ∈ T, ∃ y ∈ T, x - y = d} from
          ⟨t, ht, 0, h0T, sub_zero t⟩)
      exact h
    have hcombo : ∑ t ∈ T, c t • t ∈ AddSubgroup.closure
        {d | ∃ x ∈ T, ∃ y ∈ T, x - y = d} :=
      AddSubgroup.sum_mem _ (fun t ht =>
        AddSubgroup.zsmul_mem _ (hmemT t ht) (c t))
    rw [hc] at hcombo
    have hbez : (g : ℤ) = N * Nat.gcdA N d
        + d * Nat.gcdB N d := Nat.gcd_eq_gcd_ab N d
    have h1eq : (1 : ZMod N)
        = Nat.gcdB N d • ((d : ℕ) : ZMod N) := by
      have h1 : (1 : ZMod N) = ((g : ℤ) : ZMod N) := by
        rw [← Int.cast_natCast, hg1]
        simp
      rw [h1, hbez]
      push_cast
      rw [ZMod.natCast_self, zero_mul, zero_add, zsmul_eq_mul]
      ring
    have h1mem : (1 : ZMod N) ∈ AddSubgroup.closure
        {d | ∃ x ∈ T, ∃ y ∈ T, x - y = d} := by
      rw [h1eq]
      exact AddSubgroup.zsmul_mem _ hcombo (Nat.gcdB N d)
    rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
    intro x
    have hx : x = (x.val : ℤ) • (1 : ZMod N) := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        mul_one]
    rw [hx]
    exact AddSubgroup.zsmul_mem _ h1mem _
  · left
    have hg1' : 1 < g := by omega
    obtain ⟨q, hqprime, hqg⟩ := Nat.exists_prime_and_dvd
      (show g ≠ 1 by omega)
    refine ⟨q, hqprime, dvd_trans hqg (Nat.gcd_dvd_left N d),
      fun t ht => dvd_trans hqg (dvd_trans
        (Nat.gcd_dvd_right N d) (Finset.gcd_dvd ht))⟩

end PrimCrit62

/-! ## §6 非 primitive 伙伴（Lemma 10.2 lift） -/

section Partner62

/-- 强归纳本体：固定岸 primitive、伙伴任意 ⇒ 伙伴周期。
伙伴非 primitive 时素数 `q ∣ N` 整除一切伙伴 `val`，
降到 `N' = N / q`（伙伴除以 `q`、固定岸 `castHom` 投影
仍 primitive、谱对由字符恒等式保持），回提周期。 -/
theorem bell_10_11_partner62_aux :
    ∀ (N a b m : ℕ) [NeZero m], 2 ^ a * 3 ^ b * m = N →
      Nat.Coprime m 6 → ¬ 25 ∣ m →
      ∀ D S : Finset (ZMod (2 ^ a * 3 ^ b * m)),
        D.card = 6 → S.card = 6 → 0 ∈ D → 0 ∈ S →
        SquareBatch55C.IsPrimitive55 D →
        SquareBatch56A.IsCyclicSpectralPair D S →
        (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ S ↔ x + t ∈ S)
          ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
            ∀ x, x ∈ S ↔ x + t ∈ S) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b m inst hN hmcop hm25 D S hD hS h0D h0S hDprim hspec
    haveI := inst
    classical
    have hmpos : 0 < m := NeZero.pos m
    haveI : NeZero (2 ^ a * 3 ^ b * m) := ⟨by positivity⟩
    rcases prime_dvd_all_or_primitive62 h0S with
      ⟨q, hqprime, hqN, hqS⟩ | hSprim
    · -- 约化步
      have hqpos : 0 < q := hqprime.pos
      have hnot2m : ¬ 2 ∣ m := by
        intro h
        have hdvd : 2 ∣ Nat.gcd m 6 :=
          Nat.dvd_gcd h (by norm_num)
        rw [hmcop] at hdvd
        norm_num at hdvd
      have hnot3m : ¬ 3 ∣ m := by
        intro h
        have hdvd : 3 ∣ Nat.gcd m 6 :=
          Nat.dvd_gcd h (by norm_num)
        rw [hmcop] at hdvd
        norm_num at hdvd
      obtain ⟨a', b', m', hm'pos, hcop', h25', hqN'⟩ :
          ∃ a' b' m', 0 < m' ∧ Nat.Coprime m' 6
            ∧ ¬ 25 ∣ m'
            ∧ q * (2 ^ a' * 3 ^ b' * m') = 2 ^ a * 3 ^ b * m := by
        by_cases hq2 : q = 2
        · subst hq2
          have ha : 1 ≤ a := by
            by_contra hcon
            push Not at hcon
            interval_cases a
            simp only [pow_zero, one_mul] at hqN
            rcases (Nat.Prime.dvd_mul (by norm_num)).mp hqN
              with h1 | h1
            · have := Nat.Prime.dvd_of_dvd_pow
                (by norm_num) h1
              norm_num at this
            · exact hnot2m h1
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 :=
            ⟨a - 1, by omega⟩
          refine ⟨a', b, m, hmpos, hmcop, hm25, ?_⟩
          rw [pow_succ]
          ring
        · by_cases hq3 : q = 3
          · subst hq3
            have hb : 1 ≤ b := by
              by_contra hcon
              push Not at hcon
              interval_cases b
              simp only [pow_zero, mul_one] at hqN
              rcases (Nat.Prime.dvd_mul (by norm_num)).mp hqN
                with h1 | h1
              · have := Nat.Prime.dvd_of_dvd_pow
                  (by norm_num) h1
                norm_num at this
              · exact hnot3m h1
            obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 :=
              ⟨b - 1, by omega⟩
            refine ⟨a, b', m, hmpos, hmcop, hm25, ?_⟩
            rw [pow_succ]
            ring
          · have hqm : q ∣ m := by
              rcases (Nat.Prime.dvd_mul hqprime).mp hqN
                with h1 | h1
              · rcases (Nat.Prime.dvd_mul hqprime).mp h1
                  with h2 | h2
                · exact absurd
                    ((Nat.prime_dvd_prime_iff_eq hqprime
                      (by norm_num)).mp
                      (hqprime.dvd_of_dvd_pow h2)) hq2
                · exact absurd
                    ((Nat.prime_dvd_prime_iff_eq hqprime
                      (by norm_num)).mp
                      (hqprime.dvd_of_dvd_pow h2)) hq3
              · exact h1
            refine ⟨a, b, m / q, Nat.div_pos
                (Nat.le_of_dvd hmpos hqm) hqpos,
              hmcop.coprime_dvd_left (Nat.div_dvd_of_dvd hqm),
              ?_, ?_⟩
            · intro h25
              apply hm25
              have hmeq : m = q * (m / q) :=
                (Nat.mul_div_cancel' hqm).symm
              rw [hmeq]
              exact dvd_mul_of_dvd_right h25 q
            · calc q * (2 ^ a * 3 ^ b * (m / q))
                  = 2 ^ a * 3 ^ b * (q * (m / q)) := by ring
                _ = 2 ^ a * 3 ^ b * m := by
                    rw [Nat.mul_div_cancel' hqm]
      haveI : NeZero m' := ⟨hm'pos.ne'⟩
      set N' := 2 ^ a' * 3 ^ b' * m' with hN'def
      have hN'pos : 0 < N' := by positivity
      haveI : NeZero N' := ⟨hN'pos.ne'⟩
      have hN'dvd : N' ∣ 2 ^ a * 3 ^ b * m :=
        ⟨q, by rw [← hqN']; ring⟩
      set σ : ZMod (2 ^ a * 3 ^ b * m) → ZMod N' :=
        fun s => ((s.val / q : ℕ) : ZMod N') with hσdef
      set ρ := ZMod.castHom hN'dvd (ZMod N') with hρdef
      set S1 := S.image σ with hS1def
      set D0 := D.image ρ with hD0def
      -- 字符恒等式
      have hchar : ∀ y : ZMod (2 ^ a * 3 ^ b * m), ∀ s ∈ S,
          SquareBatch56A.cycChar (ρ y) (σ s)
            = SquareBatch56A.cycChar y s := by
        intro y s hs
        have hsval : s.val = q * (s.val / q) :=
          (Nat.mul_div_cancel' (hqS s hs)).symm
        have e1 : ρ y * σ s
            = (((y.val * (s.val / q) : ℕ) : ℤ) : ZMod N') := by
          rw [hρdef, hσdef]
          dsimp only
          rw [castHom_apply_val61, ← Nat.cast_mul,
            Int.cast_natCast]
        have e2 : y * s
            = (((y.val * s.val : ℕ) : ℤ) : ZMod
              (2 ^ a * 3 ^ b * m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val y,
            ← ZMod.natCast_zmod_val s]
          push_cast
          ring
        unfold SquareBatch56A.cycChar
        rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
        congr 1
        have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
        have hN'C : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'pos.ne'
        have hM : ((2 ^ a * 3 ^ b * m : ℕ) : ℂ)
            = q * N' := by
          rw [← hqN']
          push_cast
          ring
        rw [hM]
        have hnum : y.val * s.val = q * (y.val * (s.val / q)) := by
          conv_lhs => rw [hsval]
          ring
        rw [hnum]
        push_cast
        field_simp
      -- σ 在 S 上单射
      have hσinj : Set.InjOn σ (↑S : Set _) := by
        intro s hs s' hs' h
        simp only [Finset.coe_sort_coe, Finset.mem_coe] at hs hs'
        obtain ⟨k, hk⟩ := hqS s hs
        obtain ⟨k', hk'⟩ := hqS s' hs'
        have hkq : s.val / q = k := by
          rw [hk, Nat.mul_div_cancel_left k hqpos]
        have hk'q : s'.val / q = k' := by
          rw [hk', Nat.mul_div_cancel_left k' hqpos]
        have hklt : k < N' := by
          have hlt := ZMod.val_lt s
          rw [hk, ← hqN'] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hk'lt : k' < N' := by
          have hlt := ZMod.val_lt s'
          rw [hk', ← hqN'] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hkk : k = k' := by
          have hv := congrArg ZMod.val h
          rw [hσdef] at hv
          dsimp only at hv
          rw [hkq, hk'q, ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hk'lt] at hv
          exact hv
        apply ZMod.val_injective
        rw [hk, hk', hkk]
      -- ρ 在 D 上单射（正交性）
      have hρinj : Set.InjOn ρ (↑D : Set _) := by
        intro y hy y' hy' hρ
        simp only [Finset.coe_sort_coe, Finset.mem_coe] at hy hy'
        by_contra hne
        have hspecT := spectral_transpose62 hspec
        have horth := hspecT.orthogonal y hy y' hy' hne
        unfold Selector.gram at horth
        have hterm : ∀ s ∈ S,
            star (SquareBatch56A.cycChar s y)
              * SquareBatch56A.cycChar s y' = 1 := by
          intro s hs
          have e1 : SquareBatch56A.cycChar s y
              = SquareBatch56A.cycChar (ρ y) (σ s) := by
            rw [hchar y s hs]
            unfold SquareBatch56A.cycChar
            congr 1
            exact mul_comm s y
          have e2 : SquareBatch56A.cycChar s y'
              = SquareBatch56A.cycChar (ρ y') (σ s) := by
            rw [hchar y' s hs]
            unfold SquareBatch56A.cycChar
            congr 1
            exact mul_comm s y'
          rw [e1, e2, ← hρ]
          unfold SquareBatch56A.cycChar
          rw [Complex.star_def,
            ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq]
          simp [ZMod.stdAddChar_apply, Circle.norm_coe]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS]
          at horth
        simp at horth
      have hcardS1 : S1.card = 6 := by
        rw [hS1def, Finset.card_image_of_injOn hσinj, hS]
      have hcardD0 : D0.card = 6 := by
        rw [hD0def, Finset.card_image_of_injOn hρinj, hD]
      have h0S1 : 0 ∈ S1 :=
        Finset.mem_image.mpr ⟨0, h0S, by
          rw [hσdef]; simp⟩
      have h0D0 : 0 ∈ D0 :=
        Finset.mem_image.mpr ⟨0, h0D, map_zero ρ⟩
      have hD0prim : SquareBatch55C.IsPrimitive55 D0 := by
        rcases prime_dvd_all_or_primitive62 h0D0 with
          ⟨r, hrprime, hrN', hrall⟩ | hprim
        · exfalso
          have hrM : r ∣ 2 ^ a * 3 ^ b * m :=
            dvd_trans hrN' hN'dvd
          obtain ⟨y, hy, hyr⟩ :=
            exists_mem_not_dvd_of_primitive61 hrprime.one_lt
              hrM hDprim
          apply hyr
          have hρy : ρ y ∈ D0 :=
            Finset.mem_image.mpr ⟨y, hy, rfl⟩
          have hrρ : r ∣ (ρ y).val := hrall (ρ y) hρy
          rw [hρdef, castHom_apply_val61, ZMod.val_natCast]
            at hrρ
          have hdecomp : y.val
              = N' * (y.val / N') + y.val % N' :=
            (Nat.div_add_mod y.val N').symm
          rw [hdecomp]
          exact dvd_add (dvd_mul_of_dvd_left hrN' _) hrρ
        · exact hprim
      have hspec0 : SquareBatch56A.IsCyclicSpectralPair D0 S1 :=
        hspec.image ρ σ hρinj hσinj
          (fun y hy s hs => hchar y s hs)
      have hN'lt : N' < N := by
        have h1 : N' < q * N' :=
          lt_mul_of_one_lt_left hN'pos hqprime.one_lt
        rw [hqN', hN] at h1
        exact h1
      obtain hper := ih N' hN'lt a' b' m' rfl hcop' h25'
        D0 S1 hcardD0 hcardS1 h0D0 h0S1 hD0prim hspec0
      -- 伙伴元刻画与周期回提
      have hσval : ∀ s ∈ S, (σ s).val = s.val / q := by
        intro s hs
        obtain ⟨k, hk⟩ := hqS s hs
        have hkq : s.val / q = k := by
          rw [hk, Nat.mul_div_cancel_left k hqpos]
        have hklt : k < N' := by
          have hlt := ZMod.val_lt s
          rw [hk, ← hqN'] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        rw [hσdef]
        dsimp only
        rw [hkq, ZMod.val_natCast, Nat.mod_eq_of_lt hklt]
      have hmemS : ∀ y : ZMod (2 ^ a * 3 ^ b * m),
          y ∈ S ↔ ∃ s1 ∈ S1,
            y = ((q * s1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)) := by
        intro y
        constructor
        · intro hy
          refine ⟨σ y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
          rw [hσval y hy, Nat.mul_div_cancel' (hqS y hy),
            ZMod.natCast_zmod_val]
        · rintro ⟨s1, hs1, rfl⟩
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs1
          rw [hσval s hs, Nat.mul_div_cancel' (hqS s hs),
            ZMod.natCast_zmod_val]
          exact hs
      have hlift : ∀ u : ZMod N',
          (∀ x1, x1 ∈ S1 ↔ x1 + u ∈ S1) →
          ∀ x ∈ S,
            x + ((q * u.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
              ∈ S := by
        intro u hu x hx
        obtain ⟨x1, hx1, rfl⟩ := (hmemS x).mp hx
        rw [hmemS]
        refine ⟨x1 + u, (hu x1).mp hx1, ?_⟩
        have hval_add : (x1 + u).val = (x1.val + u.val) % N' := by
          have e : x1 + u
              = ((x1.val + u.val : ℕ) : ZMod N') := by
            push_cast [ZMod.natCast_zmod_val]
            ring
          rw [e, ZMod.val_natCast]
        have heq : q * (x1.val + u.val)
            = q * (x1 + u).val
              + ((x1.val + u.val) / N') * (2 ^ a * 3 ^ b * m) := by
          have hdm := Nat.mod_add_div (x1.val + u.val) N'
          conv_lhs => rw [← hdm]
          rw [mul_add, ← mul_assoc q N' ((x1.val + u.val) / N'),
            hqN', ← hval_add,
            mul_comm (2 ^ a * 3 ^ b * m)
              ((x1.val + u.val) / N')]
        have ecast : ((q * x1.val : ℕ)
              : ZMod (2 ^ a * 3 ^ b * m))
            + ((q * u.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
            = ((q * (x1 + u).val : ℕ)
              : ZMod (2 ^ a * 3 ^ b * m)) := by
          have e1 : ((q * x1.val : ℕ)
                : ZMod (2 ^ a * 3 ^ b * m))
              + ((q * u.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
              = ((q * (x1.val + u.val) : ℕ)
                : ZMod (2 ^ a * 3 ^ b * m)) := by
            push_cast
            ring
          rw [e1, heq, Nat.cast_add,
            Nat.cast_mul ((x1.val + u.val) / N')
              (2 ^ a * 3 ^ b * m),
            ZMod.natCast_self, mul_zero, add_zero]
        exact ecast
      rcases hper with ⟨t1, ht1, ht10, hper1⟩
        | ⟨t1, ht1, ht10, hper1⟩
      · left
        refine ⟨((q * t1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)),
          ?_, ?_, ?_⟩
        · have hdvd : N' ∣ 2 * t1.val := by
            apply (ZMod.natCast_eq_zero_iff (2 * t1.val) N').mp
            have e : ((2 * t1.val : ℕ) : ZMod N') = t1 + t1 := by
              push_cast [ZMod.natCast_zmod_val]
              ring
            rw [e, ht1]
          have e : ((q * t1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
              + ((q * t1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
              = ((q * (2 * t1.val) : ℕ)
                : ZMod (2 ^ a * 3 ^ b * m)) := by
            push_cast
            ring
          rw [e, ZMod.natCast_eq_zero_iff]
          obtain ⟨k, hk⟩ := hdvd
          exact ⟨k, by rw [hk, ← hqN']; ring⟩
        · intro hzero
          apply ht10
          have hdvd : 2 ^ a * 3 ^ b * m ∣ q * t1.val :=
            (ZMod.natCast_eq_zero_iff _ _).mp hzero
          rw [← hqN'] at hdvd
          have hdvd' : N' ∣ t1.val :=
            Nat.dvd_of_mul_dvd_mul_left hqpos hdvd
          have hval0 : t1.val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt t1)
          rw [← ZMod.natCast_zmod_val t1, hval0]
          simp
        · intro x
          constructor
          · intro hx
            exact hlift t1 hper1 x hx
          · intro hx
            have hneg : ∀ x1, x1 ∈ S1 ↔ x1 + (-t1) ∈ S1 := by
              intro x1
              constructor
              · intro hx1
                have h := (hper1 (x1 - t1)).mpr (by
                  rwa [sub_add_cancel])
                rwa [sub_eq_add_neg] at h
              · intro hx1
                have h := (hper1 (x1 - t1)).mp (by
                  rwa [sub_eq_add_neg])
                rwa [sub_add_cancel] at h
            have h := hlift (-t1) hneg _ hx
            have hnegval : ((q * (-t1).val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m))
                = -((q * t1.val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m)) := by
              have e1 : (-t1).val = (N' - t1.val) % N' := by
                have e : -t1 = ((N' - t1.val : ℕ) : ZMod N') := by
                  have hlt := ZMod.val_lt t1
                  have e2 : ((N' - t1.val : ℕ) : ZMod N')
                      + t1 = 0 := by
                    nth_rewrite 2 [← ZMod.natCast_zmod_val t1]
                    rw [← Nat.cast_add,
                      show N' - t1.val + t1.val = N' by omega,
                      ZMod.natCast_self]
                  exact (eq_neg_of_add_eq_zero_left e2).symm
                rw [e, ZMod.val_natCast]
              rw [e1]
              have hlt := ZMod.val_lt t1
              have hval0 : t1.val ≠ 0 := by
                intro hv
                apply ht10
                rw [← ZMod.natCast_zmod_val t1, hv]
                simp
              rw [Nat.mod_eq_of_lt (by omega)]
              have heq : q * (N' - t1.val)
                  + q * t1.val = 2 ^ a * 3 ^ b * m := by
                rw [← hqN']
                have : q * (N' - t1.val) + q * t1.val
                    = q * N' := by
                  rw [← mul_add, Nat.sub_add_cancel (by omega)]
                exact this
              have e2 : ((q * (N' - t1.val) : ℕ)
                    : ZMod (2 ^ a * 3 ^ b * m))
                  + ((q * t1.val : ℕ)
                    : ZMod (2 ^ a * 3 ^ b * m)) = 0 := by
                rw [← Nat.cast_add, heq, ZMod.natCast_self]
              exact eq_neg_of_add_eq_zero_left e2
            rw [hnegval] at h
            have h2 : x + ((q * t1.val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m))
                + -((q * t1.val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m)) = x := by abel
            rwa [h2] at h
      · right
        refine ⟨((q * t1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m)),
          ?_, ?_, ?_⟩
        · have hdvd : N' ∣ 3 * t1.val := by
            apply (ZMod.natCast_eq_zero_iff (3 * t1.val) N').mp
            have e : ((3 * t1.val : ℕ) : ZMod N')
                = t1 + t1 + t1 := by
              push_cast [ZMod.natCast_zmod_val]
              ring
            rw [e, ht1]
          have e : ((q * t1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
              + ((q * t1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
              + ((q * t1.val : ℕ) : ZMod (2 ^ a * 3 ^ b * m))
              = ((q * (3 * t1.val) : ℕ)
                : ZMod (2 ^ a * 3 ^ b * m)) := by
            push_cast
            ring
          rw [e, ZMod.natCast_eq_zero_iff]
          obtain ⟨k, hk⟩ := hdvd
          exact ⟨k, by rw [hk, ← hqN']; ring⟩
        · intro hzero
          apply ht10
          have hdvd : 2 ^ a * 3 ^ b * m ∣ q * t1.val :=
            (ZMod.natCast_eq_zero_iff _ _).mp hzero
          rw [← hqN'] at hdvd
          have hdvd' : N' ∣ t1.val :=
            Nat.dvd_of_mul_dvd_mul_left hqpos hdvd
          have hval0 : t1.val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt t1)
          rw [← ZMod.natCast_zmod_val t1, hval0]
          simp
        · intro x
          constructor
          · intro hx
            exact hlift t1 hper1 x hx
          · intro hx
            have hneg : ∀ x1, x1 ∈ S1 ↔ x1 + (-t1) ∈ S1 := by
              intro x1
              constructor
              · intro hx1
                have h := (hper1 (x1 - t1)).mpr (by
                  rwa [sub_add_cancel])
                rwa [sub_eq_add_neg] at h
              · intro hx1
                have h := (hper1 (x1 - t1)).mp (by
                  rwa [sub_eq_add_neg])
                rwa [sub_add_cancel] at h
            have h := hlift (-t1) hneg _ hx
            have hnegval : ((q * (-t1).val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m))
                = -((q * t1.val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m)) := by
              have e1 : (-t1).val = (N' - t1.val) % N' := by
                have e : -t1 = ((N' - t1.val : ℕ) : ZMod N') := by
                  have hlt := ZMod.val_lt t1
                  have e2 : ((N' - t1.val : ℕ) : ZMod N')
                      + t1 = 0 := by
                    nth_rewrite 2 [← ZMod.natCast_zmod_val t1]
                    rw [← Nat.cast_add,
                      show N' - t1.val + t1.val = N' by omega,
                      ZMod.natCast_self]
                  exact (eq_neg_of_add_eq_zero_left e2).symm
                rw [e, ZMod.val_natCast]
              rw [e1]
              have hlt := ZMod.val_lt t1
              have hval0 : t1.val ≠ 0 := by
                intro hv
                apply ht10
                rw [← ZMod.natCast_zmod_val t1, hv]
                simp
              rw [Nat.mod_eq_of_lt (by omega)]
              have heq : q * (N' - t1.val)
                  + q * t1.val = 2 ^ a * 3 ^ b * m := by
                rw [← hqN']
                have : q * (N' - t1.val) + q * t1.val
                    = q * N' := by
                  rw [← mul_add, Nat.sub_add_cancel (by omega)]
                exact this
              have e2 : ((q * (N' - t1.val) : ℕ)
                    : ZMod (2 ^ a * 3 ^ b * m))
                  + ((q * t1.val : ℕ)
                    : ZMod (2 ^ a * 3 ^ b * m)) = 0 := by
                rw [← Nat.cast_add, heq, ZMod.natCast_self]
              exact eq_neg_of_add_eq_zero_left e2
            rw [hnegval] at h
            have h2 : x + ((q * t1.val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m))
                + -((q * t1.val : ℕ)
                  : ZMod (2 ^ a * 3 ^ b * m)) = x := by abel
            rwa [h2] at h
    · exact bell_period62 hmcop hm25 hS hD h0S h0D hSprim
        hDprim (spectral_transpose62 hspec)

/-- **Bell 10.11 伙伴形（Lemma 10.2）**：固定岸 `D`
primitive、伙伴 `S` 任意（`Coprime m 6`、`¬ 25 ∣ m`）
⇒ `S` 二阶或三阶周期。 -/
theorem bell_10_11_partner62 {a b m : ℕ} [NeZero m]
    {D S : Finset (ZMod (2 ^ a * 3 ^ b * m))}
    (hmcop : Nat.Coprime m 6) (hm25 : ¬ 25 ∣ m)
    (hD : D.card = 6) (hS : S.card = 6)
    (h0D : 0 ∈ D) (h0S : 0 ∈ S)
    (hDprim : SquareBatch55C.IsPrimitive55 D)
    (hspec : SquareBatch56A.IsCyclicSpectralPair D S) :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ S ↔ x + t ∈ S)
      ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
        ∀ x, x ∈ S ↔ x + t ∈ S) :=
  bell_10_11_partner62_aux (2 ^ a * 3 ^ b * m) a b m rfl
    hmcop hm25 D S hD hS h0D h0S hDprim hspec

end Partner62


/-! ## §7 Red 2 3 p 接口（含 p = 5） -/

section Red62

variable {p : ℕ} [NeZero p]

/-- **Bell 10.11 Red 形**：`p` 素、`p ≠ 2, 3`（含 `p = 5`，
61A1 的 `p ≠ 5` 限制由此解除），两岸 primitive
⇒ 两岸周期 `(2, 0, 0)` 或 `(0, 3, 0)`。CRT 搬运骨架
消费 61A1，循环岸消费 `bell_10_11_general62`（`m = p^1`，
`¬ 25 ∣ p`）。 -/
theorem bell_10_11_red23_62 (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)}
    (hS : S.card = 6) (hY : Y.card = 6)
    (h0S : 0 ∈ S) (h0Y : 0 ∈ Y)
    (hSprim : SquareBatch55C.IsPrimitive55 S)
    (hYprim : SquareBatch55C.IsPrimitive55 Y)
    (hspec : IsSpectralPair S Y) :
    ((∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S)
      ∨ (∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S))
    ∧ ((∀ x, x ∈ Y ↔ x + (2, 0, 0) ∈ Y)
      ∨ (∀ x, x ∈ Y ↔ x + (0, 3, 0) ∈ Y)) := by
  classical
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (NeZero.ne p)⟩
  have hcop_p2 : Nat.Coprime p 2 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp
      Nat.prime_two).mp h)
  have hcop_p3 : Nat.Coprime p 3 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp
      (by norm_num)).mp h)
  have hpq : (2 ^ 2).Coprime (3 ^ 2) := by decide
  have hpr : (2 ^ 2).Coprime (p ^ 1) :=
    Nat.Coprime.pow _ _ hcop_p2.symm
  have hqr : (3 ^ 2).Coprime (p ^ 1) :=
    Nat.Coprime.pow _ _ hcop_p3.symm
  set e := redCrtEquiv61 (p := p) with hedef
  set Φ := CRTBridge.crtPhi₃ (p := 2) (q := 3) (r := p)
    (a := 2) (b := 2) (c := 1) hpq hpr hqr with hΦdef
  set Ψ := CRTBridge.crtPsi₃ (p := 2) (q := 3) (r := p)
    (a := 2) (b := 2) (c := 1) hpq hpr hqr with hΨdef
  set S' := S.image e with hS'def
  set Y' := Y.image e with hY'def
  set X := S'.image Φ.symm with hXdef
  set Y0 := Y'.image Ψ.symm with hY0def
  have hspec' : IsSpectralPair S' Y' :=
    hspec.image e e
      (fun x _ y _ h => e.injective h)
      (fun x _ y _ h => e.injective h)
      (fun x _ y _ => productChar_redCrtEquiv61 x y)
  have hXimage : X.image Φ = S' := by
    rw [hXdef, Finset.image_image]
    have hcomp : (⇑Φ ∘ ⇑Φ.symm) = id := by
      funext x
      simp
    rw [hcomp, Finset.image_id]
  have hY0image : Y0.image Ψ = Y' := by
    rw [hY0def, Finset.image_image]
    have hcomp : (⇑Ψ ∘ ⇑Ψ.symm) = id := by
      funext x
      simp
    rw [hcomp, Finset.image_id]
  have hspecX : SquareBatch56A.IsCyclicSpectralPair X Y0 := by
    have h := (CRTBridge.isCyclicSpectralPair_crt₃_iff
      hpq hpr hqr).mpr (by
      rw [hXimage, hY0image]
      exact hspec')
    exact h
  have hcardS' : S'.card = 6 := by
    rw [hS'def, Finset.card_image_of_injective _ e.injective, hS]
  have hcardY' : Y'.card = 6 := by
    rw [hY'def, Finset.card_image_of_injective _ e.injective, hY]
  have hcardX : X.card = 6 := by
    rw [hXdef, Finset.card_image_of_injective _
      Φ.symm.injective, hcardS']
  have hcardY0 : Y0.card = 6 := by
    rw [hY0def, Finset.card_image_of_injective _
      Ψ.symm.injective, hcardY']
  have h0S' : 0 ∈ S' :=
    Finset.mem_image.mpr ⟨0, h0S, map_zero e⟩
  have h0Y' : 0 ∈ Y' :=
    Finset.mem_image.mpr ⟨0, h0Y, map_zero e⟩
  have h0X : 0 ∈ X :=
    Finset.mem_image.mpr ⟨0, h0S', map_zero Φ.symm⟩
  have h0Y0 : 0 ∈ Y0 :=
    Finset.mem_image.mpr ⟨0, h0Y', map_zero Ψ.symm⟩
  have hXprim : SquareBatch55C.IsPrimitive55 X :=
    primitive_image_addEquiv61 Φ.symm
      (primitive_image_addEquiv61 e hSprim)
  have hY0prim : SquareBatch55C.IsPrimitive55 Y0 :=
    primitive_image_addEquiv61 Ψ.symm
      (primitive_image_addEquiv61 e hYprim)
  have hcop : Nat.Coprime (p ^ 1) 6 := by
    rw [pow_one]
    have h : Nat.Coprime p (2 * 3) :=
      Nat.coprime_mul_iff_right.mpr ⟨hcop_p2, hcop_p3⟩
    norm_num at h ⊢
    exact h
  have hm25 : ¬ 25 ∣ p ^ 1 := by
    rw [pow_one]
    intro h25
    have h5p : 5 ∣ p := dvd_trans (by norm_num) h25
    have hp5 : p = 5 :=
      ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h5p).symm
    rw [hp5] at h25
    norm_num at h25
  -- 周期回提：循环岸周期 ⇒ Red 岸 (2,0,0)/(0,3,0) 周期
  have transport : ∀ {Z : Finset (Red 2 3 p)}
      {W : Finset (ZMod (2 ^ 2 * 3 ^ 2 * p ^ 1))}
      (Θ : ZMod (2 ^ 2 * 3 ^ 2 * p ^ 1) ≃+
        CRTBox.Crt 2 3 p 2 2 1),
      W.image Θ = Z.image e →
      ((∃ t, t + t = 0 ∧ t ≠ 0 ∧ ∀ x, x ∈ W ↔ x + t ∈ W)
        ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
          ∀ x, x ∈ W ↔ x + t ∈ W)) →
      (∀ x, x ∈ Z ↔ x + (2, 0, 0) ∈ Z)
        ∨ (∀ x, x ∈ Z ↔ x + (0, 3, 0) ∈ Z) := by
    intro Z W Θ himage hper
    have hZimage : (Z.image e).image e.symm = Z := by
      rw [Finset.image_image]
      have hcomp : (⇑e.symm ∘ ⇑e) = id := by
        funext x
        simp
      rw [hcomp, Finset.image_id]
    rcases hper with ⟨t, ht2, ht0, hperW⟩
      | ⟨t, ht3, ht0, hperW⟩
    · left
      have hper1 := period_image_addEquiv61 Θ hperW
      rw [himage] at hper1
      have hper2 := period_image_addEquiv61 e.symm hper1
      rw [hZimage] at hper2
      set u := e.symm (Θ t) with hudef
      have hu2 : u + u = 0 := by
        rw [hudef, ← map_add, ← map_add, ht2, map_zero, map_zero]
      have hu0 : u ≠ 0 := by
        intro hu
        apply ht0
        apply Θ.injective
        rw [map_zero]
        have h1 : Θ t = e u := by
          rw [hudef, AddEquiv.apply_symm_apply]
        rw [h1, hu, map_zero]
      have hu : u = (2, 0, 0) :=
        eq_two_zero_zero_of_add_self61 hp hp2 hu2 hu0
      rw [← hu]
      exact hper2
    · have hper1 := period_image_addEquiv61 Θ hperW
      rw [himage] at hper1
      have hper2 := period_image_addEquiv61 e.symm hper1
      rw [hZimage] at hper2
      set u := e.symm (Θ t) with hudef
      have hu3 : u + u + u = 0 := by
        rw [hudef, ← map_add, ← map_add, ← map_add, ← map_add, ht3,
          map_zero, map_zero]
      have hu0 : u ≠ 0 := by
        intro hu
        apply ht0
        apply Θ.injective
        rw [map_zero]
        have h1 : Θ t = e u := by
          rw [hudef, AddEquiv.apply_symm_apply]
        rw [h1, hu, map_zero]
      rcases eq_zero_three_or_six_of_order_three61 hp hp3
        hu3 hu0 with hu | hu
      · right
        rw [← hu]
        exact hper2
      · right
        apply period_zero_three_of_period_zero_six61
        rw [← hu]
        exact hper2
  constructor
  · apply transport Φ hXimage
    exact bell_10_11_general62 (a := 2) (b := 2) (m := p ^ 1)
      (by norm_num) (by norm_num) (by
        rw [pow_one]; exact hp.one_lt) hcop hm25 hcardX hcardY0
      h0X h0Y0 hXprim hY0prim hspecX
  · apply transport Ψ hY0image
    exact bell_10_11_general62_dual (a := 2) (b := 2)
      (m := p ^ 1) (by norm_num) (by norm_num) (by
        rw [pow_one]; exact hp.one_lt) hcop hm25
      hcardX hcardY0 h0X h0Y0 hXprim hY0prim hspecX

end Red62


/-! ## §8 真例 `N = 30 = 2 * 3 * 5`（`a = b = 1`、`5 ∣ m`，真调用主定理）

`D30 = {0, 10, 20} ∪ {1, 11, 21}`（三阶周期 10、primitive），
`S30 = {0, 15, 1, 16, 2, 17}`（二阶周期 15、primitive），
谱对：`D̂(l) = (1 + χ^l)(1 + χ^{10l} + χ^{20l})`，
`S30` 非零差或为 15（第一因子零）或模 3 非零
（第二因子为本原三次单位根和）。 -/

/-- 真例固定岸。 -/
def D30 : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)) :=
  {0, 10, 20, 1, 11, 21}

/-- 真例伙伴岸。 -/
def S30 : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)) :=
  {0, 15, 1, 16, 2, 17}

theorem card_D30 : D30.card = 6 := by decide

theorem card_S30 : S30.card = 6 := by decide

theorem zero_mem_D30 : 0 ∈ D30 := by decide

theorem zero_mem_S30 : 0 ∈ S30 := by decide

theorem primitive_D30 :
    SquareBatch55C.IsPrimitive55 D30 := by
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro h
  have h1 : (1 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ∈
      AddSubgroup.closure
        {d | ∃ x ∈ D30, ∃ y ∈ D30, x - y = d} :=
    AddSubgroup.subset_closure
      ⟨1, by decide, 0, by decide, by decide⟩
  have hh : h = (h.val : ℤ) • (1 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) := by
    simp only [zsmul_eq_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, mul_one]
  rw [hh]
  exact AddSubgroup.zsmul_mem _ h1 _

theorem primitive_S30 :
    SquareBatch55C.IsPrimitive55 S30 := by
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro h
  have h1 : (1 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ∈
      AddSubgroup.closure
        {d | ∃ x ∈ S30, ∃ y ∈ S30, x - y = d} :=
    AddSubgroup.subset_closure
      ⟨1, by decide, 0, by decide, by decide⟩
  have hh : h = (h.val : ℤ) • (1 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_one]
  rw [hh]
  exact AddSubgroup.zsmul_mem _ h1 _

private lemma chi_mul_nat62 (l : ZMod (2 ^ 1 * 3 ^ 1 * 5))
    (n : ℕ) :
    ZMod.stdAddChar (l * (n : ZMod (2 ^ 1 * 3 ^ 1 * 5)))
      = (ZMod.stdAddChar l) ^ n := by
  have h : l * (n : ZMod (2 ^ 1 * 3 ^ 1 * 5)) = n • l := by
    rw [nsmul_eq_mul]
    exact mul_comm l _
  rw [h, AddChar.map_nsmul_eq_pow]

private lemma sum_D30_factor (l : ZMod (2 ^ 1 * 3 ^ 1 * 5)) :
    ∑ d ∈ D30, ZMod.stdAddChar (l * d) =
      (1 + ZMod.stdAddChar l) *
        (1 + (ZMod.stdAddChar l) ^ 10
          + (ZMod.stdAddChar l) ^ 20) := by
  simp only [D30,
    Finset.sum_insert (by decide :
      (0 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ∉
        ({10, 20, 1, 11, 21} :
          Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)))),
    Finset.sum_insert (by decide :
      (10 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ∉
        ({20, 1, 11, 21} :
          Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)))),
    Finset.sum_insert (by decide :
      (20 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ∉
        ({1, 11, 21} : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)))),
    Finset.sum_insert (by decide :
      (1 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ∉
        ({11, 21} : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)))),
    Finset.sum_insert (by decide :
      (11 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ∉
        ({21} : Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5)))),
    Finset.sum_singleton]
  rw [show ZMod.stdAddChar (l * 0) = 1 by simp,
    show ZMod.stdAddChar (l * 10) = (ZMod.stdAddChar l) ^ 10 by
      simpa using chi_mul_nat62 l 10,
    show ZMod.stdAddChar (l * 20) = (ZMod.stdAddChar l) ^ 20 by
      simpa using chi_mul_nat62 l 20,
    show ZMod.stdAddChar (l * 1) = ZMod.stdAddChar l by simp,
    show ZMod.stdAddChar (l * 11) = (ZMod.stdAddChar l) ^ 11 by
      simpa using chi_mul_nat62 l 11,
    show ZMod.stdAddChar (l * 21) = (ZMod.stdAddChar l) ^ 21 by
      simpa using chi_mul_nat62 l 21]
  ring

private lemma one_add_chi_eq_zero30
    {l : ZMod (2 ^ 1 * 3 ^ 1 * 5)} (hl : l = 15) :
    1 + ZMod.stdAddChar l = 0 := by
  rw [hl, SquareBatch60A1.stdAddChar_eq_neg_one
    (by decide : (15 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) + 15 = 0)
    (by decide : (15 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) ≠ 0)]
  norm_num

private lemma one_add_chi_pow10_20_30
    {l : ZMod (2 ^ 1 * 3 ^ 1 * 5)}
    (hl : l * 10 = 10 ∨ l * 10 = 20) :
    1 + (ZMod.stdAddChar l) ^ 10
      + (ZMod.stdAddChar l) ^ 20 = 0 := by
  have e10 : (ZMod.stdAddChar l) ^ 10
      = ZMod.stdAddChar (l * 10) := by
    rw [← chi_mul_nat62]
    norm_num
  have e20 : (ZMod.stdAddChar l) ^ 20
      = ZMod.stdAddChar (l * 10 + l * 10) := by
    have h1 : (ZMod.stdAddChar l) ^ 20
        = ZMod.stdAddChar (l * 20) := by
      rw [← chi_mul_nat62]
      norm_num
    rw [h1]
    congr 1
    ring
  rw [e10, e20]
  rcases hl with h | h <;> rw [h]
  · have hθ := SquareBatch60A1.stdAddChar_order_three
      (t := (10 : ZMod (2 ^ 1 * 3 ^ 1 * 5)))
      (by decide) (by decide)
    have h2 : ZMod.stdAddChar
        ((10 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) + 10)
        = (ZMod.stdAddChar (10 : ZMod (2 ^ 1 * 3 ^ 1 * 5))) ^ 2 := by
      rw [AddChar.map_add_eq_mul]; ring
    rw [h2]
    linear_combination hθ.1
  · have hθ := SquareBatch60A1.stdAddChar_order_three
      (t := (20 : ZMod (2 ^ 1 * 3 ^ 1 * 5)))
      (by decide) (by decide)
    have h2 : ZMod.stdAddChar
        ((20 : ZMod (2 ^ 1 * 3 ^ 1 * 5)) + 20)
        = (ZMod.stdAddChar (20 : ZMod (2 ^ 1 * 3 ^ 1 * 5))) ^ 2 := by
      rw [AddChar.map_add_eq_mul]; ring
    rw [h2]
    linear_combination hθ.1

private lemma mem_diff30 {x y : ZMod (2 ^ 1 * 3 ^ 1 * 5)}
    (hx : x ∈ S30) (hy : y ∈ S30) :
    x - y ∈ ({0, 1, 2, 13, 14, 15, 16, 17, 28, 29} :
      Finset (ZMod (2 ^ 1 * 3 ^ 1 * 5))) := by
  simp only [S30, Finset.mem_insert, Finset.mem_singleton]
    at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
theorem char_sum_D30 {x y : ZMod (2 ^ 1 * 3 ^ 1 * 5)}
    (hx : x ∈ S30) (hy : y ∈ S30) (hxy : x ≠ y) :
    ∑ d ∈ D30, ZMod.stdAddChar ((x - y) * d) = 0 := by
  have hdiff := mem_diff30 hx hy
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
  rcases hdiff with h | h | h | h | h | h | h | h | h | h
  · exact (hne h).elim
  all_goals
    rw [h, sum_D30_factor, mul_eq_zero]
    first
      | (left; apply one_add_chi_eq_zero30; decide)
      | (right; apply one_add_chi_pow10_20_30; decide)

theorem spectral_D30_S30 :
    SquareBatch56A.IsCyclicSpectralPair D30 S30 := by
  refine ⟨by rw [card_D30, card_S30],
    fun x hx y hy hxy => ?_⟩
  unfold Selector.gram
  have h := char_sum_D30 hy hx (Ne.symm hxy)
  rw [← h]
  apply Finset.sum_congr rfl
  intro d _
  unfold SquareBatch56A.cycChar
  rw [SquareBatch56A.star_cycChar_mul]
  congr 1
  ring

/-- **真例真调用主定理**（`a = b = 1`、`m = 5`，即 61A1 残余形）：
`D30` 有二阶或三阶周期。 -/
theorem example30_period :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D30 ↔ x + t ∈ D30)
    ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ D30 ↔ x + t ∈ D30) :=
  bell_10_11_general62 (a := 1) (b := 1) (m := 5)
    (le_refl 1) (le_refl 1) (by norm_num) (by decide)
    (by decide)
    card_D30 card_S30 zero_mem_D30 zero_mem_S30
    primitive_D30 primitive_S30 spectral_D30_S30

/-- **真例真调用对偶**：`S30` 有二阶或三阶周期。 -/
theorem example30_period_dual :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ S30 ↔ x + t ∈ S30)
    ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ S30 ↔ x + t ∈ S30) :=
  bell_10_11_general62_dual (a := 1) (b := 1) (m := 5)
    (le_refl 1) (le_refl 1) (by norm_num) (by decide)
    (by decide)
    card_D30 card_S30 zero_mem_D30 zero_mem_S30
    primitive_D30 primitive_S30 spectral_D30_S30


/-! ## §9 真例二：非 primitive 伙伴真调用 `partner62`

`N = 36 = 2^2 * 3^2`，`D36 = {0,1,2,3,4,5}`（primitive）、
`S36 = {0,6,12,18,24,30}`（六阶子群，非 primitive）谱对：
伙伴非零差 `l = 6k`，`∑_{d<6} χ^{ld}` 为六次单位根几何和。 -/

/-- 真例二固定岸。 -/
def D36 : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1)) :=
  {0, 1, 2, 3, 4, 5}

/-- 真例二伙伴岸（非 primitive）。 -/
def S36 : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1)) :=
  {0, 6, 12, 18, 24, 30}

theorem card_D36 : D36.card = 6 := by decide

theorem card_S36 : S36.card = 6 := by decide

theorem zero_mem_D36 : 0 ∈ D36 := by decide

theorem zero_mem_S36 : 0 ∈ S36 := by decide

theorem primitive_D36 :
    SquareBatch55C.IsPrimitive55 D36 := by
  rw [SquareBatch55C.IsPrimitive55, AddSubgroup.eq_top_iff']
  intro h
  have h1 : (1 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) ∈
      AddSubgroup.closure
        {d | ∃ x ∈ D36, ∃ y ∈ D36, x - y = d} :=
    AddSubgroup.subset_closure
      (show (1 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) ∈
          {d | ∃ x ∈ D36, ∃ y ∈ D36, x - y = d} from
        ⟨1, by decide, 0, by decide, by decide⟩)
  have hh : h = (h.val : ℤ) • (1 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) := by
    simp only [zsmul_eq_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, mul_one]
  rw [hh]
  exact AddSubgroup.zsmul_mem _ h1 _

private lemma chi_mul_nat62_gen {N : ℕ} [NeZero N]
    (l : ZMod N) (n : ℕ) :
    ZMod.stdAddChar (l * (n : ZMod N))
      = (ZMod.stdAddChar l) ^ n := by
  have h : l * (n : ZMod N) = n • l := by
    rw [nsmul_eq_mul]
    exact mul_comm l _
  rw [h, AddChar.map_nsmul_eq_pow]

private lemma mem_diff36 {x y : ZMod (2 ^ 2 * 3 ^ 2 * 1)}
    (hx : x ∈ S36) (hy : y ∈ S36) :
    x - y ∈ ({0, 6, 12, 18, 24, 30} :
      Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1))) := by
  simp only [S36, Finset.mem_insert, Finset.mem_singleton]
    at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
theorem char_sum_D36 {x y : ZMod (2 ^ 2 * 3 ^ 2 * 1)}
    (hx : x ∈ S36) (hy : y ∈ S36) (hxy : x ≠ y) :
    ∑ d ∈ D36, ZMod.stdAddChar ((x - y) * d) = 0 := by
  set l := x - y with hl
  have hdiff := mem_diff36 hx hy
  have hne : l ≠ 0 := sub_ne_zero.mpr hxy
  have hl6 : l * 6 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
      at hdiff
    rcases hdiff with h | h | h | h | h | h <;> rw [hl, h] <;> decide
  have hsum : ∑ d ∈ D36, ZMod.stdAddChar (l * d)
      = 1 + ZMod.stdAddChar l + (ZMod.stdAddChar l) ^ 2
        + (ZMod.stdAddChar l) ^ 3 + (ZMod.stdAddChar l) ^ 4
        + (ZMod.stdAddChar l) ^ 5 := by
    simp only [D36,
      Finset.sum_insert (by decide :
        (0 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) ∉
          ({1, 2, 3, 4, 5} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1)))),
      Finset.sum_insert (by decide :
        (1 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) ∉
          ({2, 3, 4, 5} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1)))),
      Finset.sum_insert (by decide :
        (2 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) ∉
          ({3, 4, 5} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1)))),
      Finset.sum_insert (by decide :
        (3 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) ∉
          ({4, 5} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1)))),
      Finset.sum_insert (by decide :
        (4 : ZMod (2 ^ 2 * 3 ^ 2 * 1)) ∉
          ({5} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 1)))),
      Finset.sum_singleton]
    rw [show ZMod.stdAddChar (l * 0) = 1 by simp,
      show ZMod.stdAddChar (l * 1) = ZMod.stdAddChar l by simp,
      show ZMod.stdAddChar (l * 2)
          = (ZMod.stdAddChar l) ^ 2 by
        simpa using chi_mul_nat62_gen l 2,
      show ZMod.stdAddChar (l * 3)
          = (ZMod.stdAddChar l) ^ 3 by
        simpa using chi_mul_nat62_gen l 3,
      show ZMod.stdAddChar (l * 4)
          = (ZMod.stdAddChar l) ^ 4 by
        simpa using chi_mul_nat62_gen l 4,
      show ZMod.stdAddChar (l * 5)
          = (ZMod.stdAddChar l) ^ 5 by
        simpa using chi_mul_nat62_gen l 5]
    ring
  rw [hsum]
  set ω := ZMod.stdAddChar l with hω
  have hω6 : ω ^ 6 = 1 := by
    rw [hω, ← chi_mul_nat62_gen l 6]
    simp [hl6]
  have hω1 : ω ≠ 1 := by
    intro h
    apply hne
    apply ZMod.injective_stdAddChar
    rw [← hω, h]
    simp
  have hgeom : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5)
      = 0 := by
    have h : (ω - 1)
        * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5)
        = ω ^ 6 - 1 := by ring
    rw [h, hω6, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_left
    (sub_ne_zero.mpr hω1)

theorem spectral_D36_S36 :
    SquareBatch56A.IsCyclicSpectralPair D36 S36 := by
  refine ⟨by rw [card_D36, card_S36],
    fun x hx y hy hxy => ?_⟩
  unfold Selector.gram
  have h := char_sum_D36 hy hx (Ne.symm hxy)
  rw [← h]
  apply Finset.sum_congr rfl
  intro d _
  unfold SquareBatch56A.cycChar
  rw [SquareBatch56A.star_cycChar_mul]
  congr 1
  ring

/-- **真例二真调用伙伴定理**（伙伴非 primitive）：
`S36` 有二阶或三阶周期。 -/
theorem example36_partner :
    (∃ t, t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ S36 ↔ x + t ∈ S36)
    ∨ (∃ t, t + t + t = 0 ∧ t ≠ 0 ∧
      ∀ x, x ∈ S36 ↔ x + t ∈ S36) :=
  bell_10_11_partner62 (a := 2) (b := 2) (m := 1)
    (by decide) (by decide)
    card_D36 card_S36 zero_mem_D36 zero_mem_S36
    primitive_D36 spectral_D36_S36


end PaqBRC.SquareBatch62A1

#check @PaqBRC.SquareBatch62A1.bell_period62
#check @PaqBRC.SquareBatch62A1.bell_10_11_general62
#check @PaqBRC.SquareBatch62A1.bell_10_11_general62_dual
#check @PaqBRC.SquareBatch62A1.bell_10_11_partner62
#check @PaqBRC.SquareBatch62A1.bell_10_11_red23_62
#check @PaqBRC.SquareBatch62A1.example30_period
#check @PaqBRC.SquareBatch62A1.example30_period_dual
#check @PaqBRC.SquareBatch62A1.example36_partner
#print axioms PaqBRC.SquareBatch62A1.bell_period62
#print axioms PaqBRC.SquareBatch62A1.bell_10_11_general62
#print axioms PaqBRC.SquareBatch62A1.bell_10_11_general62_dual
#print axioms PaqBRC.SquareBatch62A1.bell_10_11_partner62
#print axioms PaqBRC.SquareBatch62A1.bell_10_11_red23_62
#print axioms PaqBRC.SquareBatch62A1.example30_period
#print axioms PaqBRC.SquareBatch62A1.example36_partner
