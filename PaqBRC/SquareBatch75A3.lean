module

public import PaqBRC.SquareBatch73A2

@[expose] public section

/-!
# 三平方 batch75 项 A3：actual common-CM-layer hcond（P=2 receiver）

派单 batch75 A2 节 / A3 线。纸稿
`coordination/papers/square-even-quota-common-OR-from-smallpack-layers.md`
+ `common-CM-layers-general-semigroup.md` step1。

73A2 `binary_exhausted_slices73` 以显式假设 `hcond`
（both-unmarked 零点 ⇒ additive table 数据）呈现
conditioning 本体。本文件在 actual square 语境
（`X : Fin 2 → Finset (CRTBox.Crt q r 2 2 2 0)`，两层
同 `sel65` lists、每层 `card = q*r`、每层 `CM65`，
`q r` 奇不同素数）真证该 `hcond` 本体：

* §1 加权 contrast：`muFourier73 X ξ = 0`（分量阶
  `q^(i'+1)`, `r^(j'+1)`）⇒ 两层聚合 through-prefix
  计数表 `W = count70 (X 0) + count70 (X 1)` 同
  lower-prefix rectangle contrast 为零（70A1
  `contrast_of_mixedZero70` 的两层加权形；种子分组 +
  67A2 Galois 提升 + 66A2 relative 分离）。
* §2 单层 context（纸稿 step1 square 形）：固定 earlier
  selected digits（`< i'+1` / `< j'+1`，取 0）的
  `slice65` context `E`，`|E| = Tq*Tr`
  （`Tq = q^(1-i')`, `Tr = r^(1-j')`）；rook
  orientation（through-prefix 一轴全固定，
  `self_cover65` + `rook_line65`）；suffix invariance
  计数整除（complete selected word fiber 基数
  `0` 或 `Tr`/`Tq` ⇒ 每 child 计数被 `Tr`/`Tq` 整除）。
* §3 组装 `hcond75`：`Aq = Ar = 1`（square 下 earlier
  context parent 唯一），`M` 为聚合表在 lower-prefix
  零的 child 上的限制，`U/V` 按两层 orientation 分配，
  逐字满足 73A2 `hcond` 结论（additive、
  `M = Tq*U + Tr*V`、行 `Tq` 整除、列 `Tr` 整除、
  总质量 `2*Tq*Tr`）。
* §4 无条件消费：`binary_exhausted_slices75`
  （73A2 定理 + `hcond75`，无 `hcond` 假设）+
  `muFourier_ne_zero75`（P=2 receiver 本体）。

无新 supply Prop；显式假设只有 actual CM layer 数据
（同 lists、基数、`CM65`）。顶层三平方正向组装不在
本线，不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch75A3

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch65A2
open PaqBRC.SquareBatch66A2
open PaqBRC.SquareBatch67A2
open PaqBRC.SquareBatch70A1
open PaqBRC.SquareBatch73A2
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64A1
open PaqBRC.SquareBatch68A1

/-! ## §1 加权 contrast（两层聚合表） -/

/-- **加权 contrast**：两层聚合 Fourier 和
`muFourier73 X ξ = 0`（分量阶 `q^(i'+1)`、`r^(j'+1)`）
⇒ 聚合 through-prefix 计数表
`W A B = count70 (X 0) i' j' A B + count70 (X 1) i' j' A B`
同 lower-prefix 的 rectangle contrast 为零。
70A1 `contrast_of_mixedZero70` 的两层加权形。 -/
theorem contrast_mu75 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X : Fin 2 → Finset (CRTBox.Crt q r 2 2 2 0)}
    {i' j' : ℕ} (hi : i' + 1 ≤ 2) (hj : j' + 1 ≤ 2)
    {ξ : CRTBox.Crt q r 2 2 2 0}
    (hξ1 : addOrderOf ξ.1 = q ^ (i' + 1))
    (hξ2 : addOrderOf ξ.2.1 = r ^ (j' + 1))
    (hzero : muFourier73 X ξ = 0) :
    ∀ A A' : Fin (q ^ (i' + 1)), ∀ B B' : Fin (r ^ (j' + 1)),
      A.val % q ^ i' = A'.val % q ^ i' →
      B.val % r ^ j' = B'.val % r ^ j' →
      (count70 (X 0) i' j' A B + count70 (X 1) i' j' A B)
        + (count70 (X 0) i' j' A' B' + count70 (X 1) i' j' A' B')
      = (count70 (X 0) i' j' A B' + count70 (X 1) i' j' A B')
        + (count70 (X 0) i' j' A' B + count70 (X 1) i' j' A' B) := by
  classical
  obtain ⟨u0, hu0, hξ1eq⟩ :=
    exists_unit_of_addOrderOf70 hq (Nat.le_add_left 1 i') hi hξ1
  obtain ⟨v0, hv0, hξ2eq⟩ :=
    exists_unit_of_addOrderOf70 hr (Nat.le_add_left 1 j') hj hξ2
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ 2))
    ^ q ^ (2 - (i' + 1)) with hζdef
  set η : ℂ := ZMod.stdAddChar (1 : ZMod (r ^ 2))
    ^ r ^ (2 - (j' + 1)) with hηdef
  have hζ : IsPrimitiveRoot ζ (q ^ (i' + 1)) :=
    isPrimitiveRoot_stdAddChar_pow70 hq hi
  have hη : IsPrimitiveRoot η (r ^ (j' + 1)) :=
    isPrimitiveRoot_stdAddChar_pow70 hr hj
  -- 种子频率消失：聚合 Fourier 和按 through-prefix 分组
  have hseed : ∑ A, ∑ B,
        ((count70 (X 0) i' j' A B
          + count70 (X 1) i' j' A B : ℕ) : ℂ)
        * ζ ^ (u0 * A.val) * η ^ (v0 * B.val) = 0 := by
    have hterm : ∀ x : CRTBox.Crt q r 2 2 2 0,
        productChar x ξ
          = ζ ^ (u0 * (pref70 (i' + 1) x.1).val)
            * η ^ (v0 * (pref70 (j' + 1) x.2.1).val) := by
      intro x
      unfold productChar
      have hthird : ZMod.stdAddChar (x.2.2 * ξ.2.2) = 1 := by
        haveI : NeZero (2 ^ 0) := ⟨by simp⟩
        have h0 : x.2.2 * ξ.2.2 = 0 := by
          apply ZMod.val_injective
          have hlt := ZMod.val_lt (x.2.2 * ξ.2.2)
          have hlt0 := ZMod.val_lt (0 : ZMod (2 ^ 0))
          simp only [pow_zero] at hlt hlt0
          omega
        rw [h0, AddChar.map_zero_eq_one]
      rw [hthird, mul_one, hξ1eq, hξ2eq,
        stdAddChar_mul_cast70 hq hi x.1 u0,
        stdAddChar_mul_cast70 hr hj x.2.1 v0]
      rfl
    have hlayer : ∀ t : Fin 2,
        ∑ A, ∑ B, (count70 (X t) i' j' A B : ℂ)
            * ζ ^ (u0 * A.val) * η ^ (v0 * B.val)
          = fourier (X t) ξ := by
      intro t
      calc ∑ A, ∑ B, (count70 (X t) i' j' A B : ℂ)
              * ζ ^ (u0 * A.val) * η ^ (v0 * B.val)
          = ∑ x ∈ X t, ζ ^ (u0 * (pref70 (i' + 1) x.1).val)
              * η ^ (v0 * (pref70 (j' + 1) x.2.1).val) := by
            rw [sum_group70 (X t) (fun x => pref70 (i' + 1) x.1)
              (fun x => pref70 (j' + 1) x.2.1)
              (fun A B => ζ ^ (u0 * A.val) * η ^ (v0 * B.val))]
            apply Finset.sum_congr rfl
            intro A _
            apply Finset.sum_congr rfl
            intro B _
            unfold count70
            ring
        _ = fourier (X t) ξ := by
            unfold PaqBRC.ReverseDirection.fourier
            exact Finset.sum_congr rfl
              (fun x _ => (hterm x).symm)
    have hsum : (∑ A, ∑ B, (count70 (X 0) i' j' A B : ℂ)
          * ζ ^ (u0 * A.val) * η ^ (v0 * B.val))
        + (∑ A, ∑ B, (count70 (X 1) i' j' A B : ℂ)
          * ζ ^ (u0 * A.val) * η ^ (v0 * B.val)) = 0 := by
      rw [hlayer 0, hlayer 1]
      have h2 : muFourier73 X ξ
          = fourier (X 0) ξ + fourier (X 1) ξ := by
        unfold muFourier73
        rw [Fin.sum_univ_two]
      rw [← h2, hzero]
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    push_cast
    ring
  -- Galois/CRT 种子提升到一切 primitive 频率
  have hw := prim_vanish_of_seed67 hq hr hqr
    ({⟨i', Nat.lt_succ_self i'⟩} : Finset (Fin (i' + 1)))
    ({⟨j', Nat.lt_succ_self j'⟩} : Finset (Fin (j' + 1)))
    (fun A B => count70 (X 0) i' j' A B
      + count70 (X 1) i' j' A B) hζ hη (by
      intro k hk l hl
      rw [Finset.mem_singleton] at hk hl
      subst hk; subst hl
      refine ⟨⟨u0 % q ^ (i' + 1),
          Nat.mod_lt _ (pow_pos hq.pos _)⟩,
        ⟨v0 % r ^ (j' + 1), Nat.mod_lt _ (pow_pos hr.pos _)⟩,
        ?_, ?_, ?_⟩
      · intro hdvd
        apply hu0
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨d, hd⟩ : q ∣ q ^ (i' + 1) * (u0 / q ^ (i' + 1)) :=
          Dvd.dvd.mul_right (dvd_pow_self q (Nat.succ_ne_zero i')) _
        have hc' : u0 % q ^ (i' + 1) = q * c := hc
        have h2 := Nat.mod_add_div u0 (q ^ (i' + 1))
        generalize hM : q ^ (i' + 1) * (u0 / q ^ (i' + 1)) = M
          at hd h2
        have hpc : q * (c + d) = q * c + q * d := by ring
        generalize q * c = C at hc' hpc
        exact ⟨c + d, by omega⟩
      · intro hdvd
        apply hv0
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨d, hd⟩ : r ∣ r ^ (j' + 1) * (v0 / r ^ (j' + 1)) :=
          Dvd.dvd.mul_right (dvd_pow_self r (Nat.succ_ne_zero j')) _
        have hc' : v0 % r ^ (j' + 1) = r * c := hc
        have h2 := Nat.mod_add_div v0 (r ^ (j' + 1))
        generalize hM : r ^ (j' + 1) * (v0 / r ^ (j' + 1)) = M
          at hd h2
        have hpc : r * (c + d) = r * c + r * d := by ring
        generalize r * c = C at hc' hpc
        exact ⟨c + d, by omega⟩
      · have he1 : i' + 1 - i' - 1 = 0 := by omega
        have he2 : j' + 1 - j' - 1 = 0 := by omega
        rw [he1, he2]
        simp only [pow_zero, mul_one]
        rw [← hseed]
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro B _
        congr 1
        · congr 1
          apply pow_modEq67 hζ.pow_eq_one
          exact (Nat.mod_modEq u0 _).mul_right A.val
        · apply pow_modEq67 hη.pow_eq_one
          exact (Nat.mod_modEq v0 _).mul_right B.val)
  have hw' : ∀ u : Fin (q ^ (i' + 1)), ∀ v : Fin (r ^ (j' + 1)),
      ¬ q ∣ u.val → ¬ r ∣ v.val →
      ∑ A, ∑ B, ((count70 (X 0) i' j' A B
          + count70 (X 1) i' j' A B : ℕ) : ℂ)
        * ζ ^ (u.val * A.val) * η ^ (v.val * B.val) = 0 := by
    intro u v hu hv
    have h1 := hw ⟨i', Nat.lt_succ_self i'⟩
      (Finset.mem_singleton_self _) ⟨j', Nat.lt_succ_self j'⟩
      (Finset.mem_singleton_self _) u v hu hv
    have he1 : i' + 1 - i' - 1 = 0 := by omega
    have he2 : j' + 1 - j' - 1 = 0 := by omega
    rw [he1, he2] at h1
    simpa only [pow_zero, mul_one] using h1
  intro A A' B B' ha hb
  have hcontrast := contrast_of_prim_vanish66 hq hr hζ hη
    (fun A B => ((count70 (X 0) i' j' A B
      + count70 (X 1) i' j' A B : ℕ) : ℂ)) hw' ha hb
  have hC : ((count70 (X 0) i' j' A B
        + count70 (X 1) i' j' A B : ℕ) : ℂ)
        + ((count70 (X 0) i' j' A' B'
        + count70 (X 1) i' j' A' B' : ℕ) : ℂ)
      = ((count70 (X 0) i' j' A B'
        + count70 (X 1) i' j' A B' : ℕ) : ℂ)
        + ((count70 (X 0) i' j' A' B
        + count70 (X 1) i' j' A' B : ℕ) : ℂ) := by
    linear_combination hcontrast
  exact_mod_cast hC

/-! ## §2 单层 context：rook orientation + suffix 整除 -/

/-- **fiber 整除核**（70A1 `dvd_succ_of_fixed70` 的
child 计数半边）：`PB` 在每个 `word` fiber 上常值、
每 fiber 基数 `0` 或 `d` ⇒ 每 child 计数被 `d` 整除。 -/
theorem fiber_dvd75 {ι σ β : Type*} [DecidableEq ι]
    [DecidableEq σ] [Fintype σ] [DecidableEq β]
    (E : Finset ι) (PB : ι → β) (word : ι → σ) {d : ℕ}
    (hword : ∀ x ∈ E, ∀ y ∈ E, word x = word y → PB x = PB y)
    (hfiber : ∀ s : σ, (E.filter (fun x => word x = s)).card = 0
      ∨ (E.filter (fun x => word x = s)).card = d)
    (B : β) : d ∣ (E.filter (fun x => PB x = B)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := word) (t := Finset.univ)
    (fun x _ => Finset.mem_univ (word x))]
  apply Finset.dvd_sum
  intro s _
  by_cases hne : ((E.filter (fun x => PB x = B)).filter
      (fun x => word x = s)).Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    simp only [Finset.mem_filter] at hx0
    have heq : (E.filter (fun x => PB x = B)).filter
          (fun x => word x = s)
        = E.filter (fun x => word x = s) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hyE, -⟩, hyw⟩
        exact ⟨hyE, hyw⟩
      · rintro ⟨hyE, hyw⟩
        refine ⟨⟨hyE, ?_⟩, hyw⟩
        have := hword y hyE x0 hx0.1.1 (hyw.trans hx0.2.symm)
        rw [this, hx0.1.2]
    rw [heq]
    rcases hfiber s with h0 | hd
    · have hmem : x0 ∈ E.filter (fun x => word x = s) :=
        Finset.mem_filter.mpr ⟨hx0.1.1, hx0.2⟩
      have hpos := Finset.card_pos.mpr ⟨x0, hmem⟩
      omega
    · rw [hd]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- **单层 context**（纸稿 step1 square 形）：actual CM
层 `Y`（`sel65 Y 0 = {2-i'}`、`sel65 Y 1 = {2-j'}`，
`i',j' ≤ 1`，即 unmarked 层级 `i'+1`, `j'+1`）固定
earlier selected digits 为 0 的 context `E` 满足：
`|E| = q^(1-i') * r^(1-j')`；lower-prefix 零的
through-prefix cell 计数恰为 `E` 内计数；`E` 内
through-prefix lower 部分为零；rook orientation
（一轴 through-prefix 全固定）；suffix invariance
整除（每 `r` child 计数被 `r^(1-j')` 整除、每 `q`
child 计数被 `q^(1-i')` 整除）。 -/
theorem layer_context75 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime)
    {Y : Finset (CRTBox.Crt q r 2 2 2 0)} (hCM : CM65 Y)
    {Eq Er : Finset ℕ} (hsel0 : sel65 Y 0 = Eq)
    (hsel1 : sel65 Y 1 = Er)
    {i' j' : ℕ} (hi' : i' ≤ 1) (hj' : j' ≤ 1)
    (hEq : Eq = {2 - i'}) (hEr : Er = {2 - j'}) :
    ∃ E : Finset (CRTBox.Crt q r 2 2 2 0),
      E.card = q ^ (1 - i') * r ^ (1 - j')
      ∧ (∀ A : Fin (q ^ (i' + 1)), ∀ B : Fin (r ^ (j' + 1)),
          A.val % q ^ i' = 0 → B.val % r ^ j' = 0 →
          count70 Y i' j' A B
            = (E.filter (fun x => pref70 (i' + 1) x.1 = A
                ∧ pref70 (j' + 1) x.2.1 = B)).card)
      ∧ (∀ x ∈ E, (pref70 (i' + 1) x.1).val % q ^ i' = 0
          ∧ (pref70 (j' + 1) x.2.1).val % r ^ j' = 0)
      ∧ ((∃ A0, ∀ x ∈ E, pref70 (i' + 1) x.1 = A0)
          ∨ (∃ B0, ∀ x ∈ E, pref70 (j' + 1) x.2.1 = B0))
      ∧ (∀ B : Fin (r ^ (j' + 1)),
          r ^ (1 - j') ∣ (E.filter
            (fun x => pref70 (j' + 1) x.2.1 = B)).card)
      ∧ (∀ A : Fin (q ^ (i' + 1)),
          q ^ (1 - i') ∣ (E.filter
            (fun x => pref70 (i' + 1) x.1 = A)).card) := by
  classical
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  set L0 := Eq.filter (fun α => α ≤ i') with hL0def
  set L1 := Er.filter (fun β => β ≤ j') with hL1def
  set α0 : L0 → Fin q := fun _ => ⟨0, hq.pos⟩ with hα0def
  set β0 : L1 → Fin r := fun _ => ⟨0, hr.pos⟩ with hβ0def
  set t2 : (∅ : Finset ℕ) → Fin 2 :=
    fun γ => (Finset.notMem_empty γ.val γ.property).elim
    with ht2def
  set E := slice65 Y L0 L1 ∅ α0 β0 t2 with hEdef
  have hsel2 : sel65 Y 2 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro γ hγ
    have hb := sel65_bounds Y 2 γ hγ
    simp [CRTBox.axes] at hb
    omega
  have hL0card : L0.card = i' := by
    interval_cases i' <;> rw [hL0def, hEq] <;> decide
  have hL1card : L1.card = j' := by
    interval_cases j' <;> rw [hL1def, hEr] <;> decide
  have hEcard : E.card = q ^ (1 - i') * r ^ (1 - j') := by
    have h := slice65_card hq hr (by norm_num) hCM
      (show L0 ⊆ sel65 Y 0 from by
        rw [hsel0]; exact Finset.filter_subset _ _)
      (show L1 ⊆ sel65 Y 1 from by
        rw [hsel1]; exact Finset.filter_subset _ _)
      (Finset.empty_subset _) α0 β0 t2
    rw [hsel0, hsel1, hsel2, hEq, hEr, hL0card, hL1card] at h
    simpa using h
  have hEmem : ∀ x : CRTBox.Crt q r 2 2 2 0, x ∈ E ↔ x ∈ Y
      ∧ (∀ α : L0, digitAt65 α.val x.1 = 0)
      ∧ (∀ β : L1, digitAt65 β.val x.2.1 = 0) := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ slice65 Y L0 L1 ∅ α0 β0 t2 := hx
      rw [slice65, Finset.mem_filter] at hx'
      exact ⟨hx'.1, fun α => hx'.2.1 α, fun β => hx'.2.2.1 β⟩
    · rintro ⟨hxY, hα, hβ⟩
      show x ∈ slice65 Y L0 L1 ∅ α0 β0 t2
      rw [slice65, Finset.mem_filter]
      exact ⟨hxY, hα, hβ,
        fun γ => (Finset.notMem_empty γ.val γ.property).elim⟩
  have hS0bounds : ∀ α ∈ sel65 Y 0, 1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have h := sel65_bounds Y 0 α hα
    simpa [CRTBox.axes] using h
  have hS1bounds : ∀ β ∈ sel65 Y 1, 1 ≤ β ∧ β ≤ 2 := by
    intro β hβ
    have h := sel65_bounds Y 1 β hβ
    simpa [CRTBox.axes] using h
  have hiS : i' + 1 ∉ sel65 Y 0 := by
    rw [hsel0, hEq]
    simp only [Finset.mem_singleton]
    omega
  have hjS : j' + 1 ∉ sel65 Y 1 := by
    rw [hsel1, hEr]
    simp only [Finset.mem_singleton]
    omega
  -- rook pairwise：E 两点 through-prefix 至少一轴相同
  have hpair : ∀ x ∈ E, ∀ y ∈ E,
      pref70 (i' + 1) x.1 = pref70 (i' + 1) y.1
        ∨ pref70 (j' + 1) x.2.1 = pref70 (j' + 1) y.2.1 := by
    intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl (by rw [hxy])
    · obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hx
      obtain ⟨hyY, hyα, hyβ⟩ := (hEmem y).mp hy
      rcases self_cover65 hq hr (by norm_num) hCM hxY hyY hxy with
        ⟨α, hαS, hord⟩ | ⟨β, hβS, hord⟩ | ⟨γ, hγS, -⟩
      · left
        have hαgt : i' + 1 < α := by
          by_contra hle
          push Not at hle
          have hαne : α ≠ i' + 1 := fun h =>
            hiS (by show i' + 1 ∈ sel65 Y 0; rw [← h]; exact hαS)
          have hαL : α ∈ L0 := by
            rw [hL0def]
            exact Finset.mem_filter.mpr
              ⟨by rw [← hsel0]; exact hαS, by omega⟩
          have hdig :=
            digitAt65_ne_of_order hq (hS0bounds α hαS) hord
          apply hdig
          rw [hxα ⟨α, hαL⟩, hyα ⟨α, hαL⟩]
        exact pref_eq_of_addOrderOf70 hq (hS0bounds α hαS).2
          hαgt hord
      · right
        have hβgt : j' + 1 < β := by
          by_contra hle
          push Not at hle
          have hβne : β ≠ j' + 1 := fun h =>
            hjS (by show j' + 1 ∈ sel65 Y 1; rw [← h]; exact hβS)
          have hβL : β ∈ L1 := by
            rw [hL1def]
            exact Finset.mem_filter.mpr
              ⟨by rw [← hsel1]; exact hβS, by omega⟩
          have hdig :=
            digitAt65_ne_of_order hr (hS1bounds β hβS) hord
          apply hdig
          rw [hxβ ⟨β, hβL⟩, hyβ ⟨β, hβL⟩]
        exact pref_eq_of_addOrderOf70 hr (hS1bounds β hβS).2
          hβgt hord
      · rw [hsel2] at hγS
        exact absurd hγS (Finset.notMem_empty γ)
  obtain ⟨x0, hx0E⟩ : E.Nonempty :=
    Finset.card_pos.mp (by
      rw [hEcard]
      exact Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _))
  have horient : (∃ A0, ∀ x ∈ E, pref70 (i' + 1) x.1 = A0)
      ∨ (∃ B0, ∀ x ∈ E, pref70 (j' + 1) x.2.1 = B0) := by
    have hrook := rook_line65
      (a := fun x : E => pref70 (i' + 1) x.val.1)
      (b := fun x : E => pref70 (j' + 1) x.val.2.1)
      (fun x y => hpair x.val x.property y.val y.property)
    rcases hrook with hfixQ | hfixR
    · exact Or.inl ⟨pref70 (i' + 1) x0.1,
        fun x hx => hfixQ ⟨x, hx⟩ ⟨x0, hx0E⟩⟩
    · exact Or.inr ⟨pref70 (j' + 1) x0.2.1,
        fun x hx => hfixR ⟨x, hx⟩ ⟨x0, hx0E⟩⟩
  -- lower-prefix 为零
  have hlower : ∀ x ∈ E,
      (pref70 (i' + 1) x.1).val % q ^ i' = 0
        ∧ (pref70 (j' + 1) x.2.1).val % r ^ j' = 0 := by
    intro x hx
    obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hx
    constructor
    · have h1 : (pref70 (i' + 1) x.1).val % q ^ i'
          = x.1.val % q ^ i' := by
        rw [pref70_val,
          Nat.mod_mod_of_dvd _ (pow_dvd_pow q (Nat.le_succ i'))]
      rw [h1]
      interval_cases i'
      · simp only [pow_zero, Nat.mod_one]
      · have h1L : (1 : ℕ) ∈ L0 := by
          rw [hL0def, hEq]
          decide
        have hd := hxα ⟨1, h1L⟩
        unfold digitAt65 at hd
        simpa using hd
    · have h1 : (pref70 (j' + 1) x.2.1).val % r ^ j'
          = x.2.1.val % r ^ j' := by
        rw [pref70_val,
          Nat.mod_mod_of_dvd _ (pow_dvd_pow r (Nat.le_succ j'))]
      rw [h1]
      interval_cases j'
      · simp only [pow_zero, Nat.mod_one]
      · have h1L : (1 : ℕ) ∈ L1 := by
          rw [hL1def, hEr]
          decide
        have hd := hxβ ⟨1, h1L⟩
        unfold digitAt65 at hd
        simpa using hd
  -- cell 计数 = E 内计数（lower-prefix 零时）
  have hcell : ∀ A : Fin (q ^ (i' + 1)),
      ∀ B : Fin (r ^ (j' + 1)),
      A.val % q ^ i' = 0 → B.val % r ^ j' = 0 →
      count70 Y i' j' A B
        = (E.filter (fun x => pref70 (i' + 1) x.1 = A
            ∧ pref70 (j' + 1) x.2.1 = B)).card := by
    intro A B hA hB
    unfold count70
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxY, hxA, hxB⟩
      refine ⟨?_, hxA, hxB⟩
      apply (hEmem x).mpr
      refine ⟨hxY, fun α => ?_, fun β => ?_⟩
      · have hmod : x.1.val % q ^ i'
            = (0 : ZMod (q ^ 2)).val % q ^ i' := by
          have h1 : x.1.val % q ^ (i' + 1) = A.val :=
            congrArg Fin.val hxA
          have h2 : x.1.val % q ^ i' = 0 := by
            rw [← Nat.mod_mod_of_dvd x.1.val
              (pow_dvd_pow q (Nat.le_succ i')), h1, hA]
          rw [h2]
          simp
        have hαb := hS0bounds α.val (by
          rw [hsel0]
          exact Finset.mem_of_mem_filter α.val α.property)
        have hαle : α.val ≤ i' :=
          (Finset.mem_filter.mp α.property).2
        rw [digitAt65_eq_of_mod70 hq.pos hαb.1 hαle hmod]
        simp [digitAt65]
      · have hmod : x.2.1.val % r ^ j'
            = (0 : ZMod (r ^ 2)).val % r ^ j' := by
          have h1 : x.2.1.val % r ^ (j' + 1) = B.val :=
            congrArg Fin.val hxB
          have h2 : x.2.1.val % r ^ j' = 0 := by
            rw [← Nat.mod_mod_of_dvd x.2.1.val
              (pow_dvd_pow r (Nat.le_succ j')), h1, hB]
          rw [h2]
          simp
        have hβb := hS1bounds β.val (by
          rw [hsel1]
          exact Finset.mem_of_mem_filter β.val β.property)
        have hβle : β.val ≤ j' :=
          (Finset.mem_filter.mp β.property).2
        rw [digitAt65_eq_of_mod70 hr.pos hβb.1 hβle hmod]
        simp [digitAt65]
    · rintro ⟨hxE, hxA, hxB⟩
      exact ⟨((hEmem x).mp hxE).1, hxA, hxB⟩
  -- suffix invariance：complete q word ⇒ r through-prefix 常值
  have hwordR : ∀ x ∈ E, ∀ y ∈ E,
      (selTuple65 Y x).1 = (selTuple65 Y y).1 →
      pref70 (j' + 1) x.2.1 = pref70 (j' + 1) y.2.1 := by
    intro x hx y hy hword
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hx
      obtain ⟨hyY, hyα, hyβ⟩ := (hEmem y).mp hy
      rcases self_cover65 hq hr (by norm_num) hCM hxY hyY hxy with
        ⟨α, hαS, hord⟩ | ⟨β, hβS, hord⟩ | ⟨γ, hγS, -⟩
      · exfalso
        have hdig :=
          digitAt65_ne_of_order hq (hS0bounds α hαS) hord
        apply hdig
        exact congrArg Fin.val (congrFun hword ⟨α, hαS⟩)
      · have hβgt : j' + 1 < β := by
          by_contra hle
          push Not at hle
          have hβne : β ≠ j' + 1 := fun h =>
            hjS (by show j' + 1 ∈ sel65 Y 1; rw [← h]; exact hβS)
          have hβL : β ∈ L1 := by
            rw [hL1def]
            exact Finset.mem_filter.mpr
              ⟨by rw [← hsel1]; exact hβS, by omega⟩
          have hdig :=
            digitAt65_ne_of_order hr (hS1bounds β hβS) hord
          apply hdig
          rw [hxβ ⟨β, hβL⟩, hyβ ⟨β, hβL⟩]
        exact pref_eq_of_addOrderOf70 hr (hS1bounds β hβS).2
          hβgt hord
      · rw [hsel2] at hγS
        exact absurd hγS (Finset.notMem_empty γ)
  have hfiberR : ∀ σ : sel65 Y 0 → Fin q,
      (E.filter (fun x => (selTuple65 Y x).1 = σ)).card = 0
        ∨ (E.filter (fun x => (selTuple65 Y x).1 = σ)).card
          = r ^ (1 - j') := by
    intro σ
    by_cases hext : ∀ α : L0,
        σ ⟨α.val, by
          rw [hsel0]
          exact Finset.mem_of_mem_filter α.val α.property⟩
          = ⟨0, hq.pos⟩
    · right
      have hfilter : E.filter (fun x => (selTuple65 Y x).1 = σ)
          = slice65 Y (sel65 Y 0) L1 ∅ σ β0 t2 := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_filter] at hx
          obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hx.1
          show x ∈ slice65 Y (sel65 Y 0) L1 ∅ σ β0 t2
          rw [slice65, Finset.mem_filter]
          refine ⟨hxY, fun α => ?_, fun β => hxβ β,
            fun γ =>
              (Finset.notMem_empty γ.val γ.property).elim⟩
          exact congrArg Fin.val (congrFun hx.2 α)
        · intro hx
          have hx' : x ∈ slice65 Y (sel65 Y 0) L1 ∅ σ β0 t2 := hx
          rw [slice65, Finset.mem_filter] at hx'
          rw [Finset.mem_filter]
          constructor
          · apply (hEmem x).mpr
            refine ⟨hx'.1, fun α => ?_, fun β => hx'.2.2.1 β⟩
            have h1 := hx'.2.1
              ⟨α.val, by
                rw [hsel0]
                exact Finset.mem_of_mem_filter α.val α.property⟩
            rw [hext α] at h1
            exact h1
          · funext α
            apply Fin.ext
            show digitAt65 α.val x.1 = (σ α).val
            exact hx'.2.1 α
      rw [hfilter]
      have h := slice65_card hq hr (by norm_num) hCM
        (Finset.Subset.refl _)
        (show L1 ⊆ sel65 Y 1 from by
          rw [hsel1]; exact Finset.filter_subset _ _)
        (Finset.empty_subset _) σ β0 t2
      rw [hsel1, hsel2, hEr, hL1card] at h
      simpa using h
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxE hword
      apply hext
      intro α
      obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hxE
      have h1 := congrFun hword
        ⟨α.val, by
          rw [hsel0]
          exact Finset.mem_of_mem_filter α.val α.property⟩
      apply Fin.ext
      show (σ ⟨α.val, by
        rw [hsel0]
        exact Finset.mem_of_mem_filter α.val α.property⟩).val = 0
      rw [← congrArg Fin.val h1]
      exact hxα α
  -- suffix invariance：complete r word ⇒ q through-prefix 常值
  have hwordQ : ∀ x ∈ E, ∀ y ∈ E,
      (selTuple65 Y x).2.1 = (selTuple65 Y y).2.1 →
      pref70 (i' + 1) x.1 = pref70 (i' + 1) y.1 := by
    intro x hx y hy hword
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hx
      obtain ⟨hyY, hyα, hyβ⟩ := (hEmem y).mp hy
      rcases self_cover65 hq hr (by norm_num) hCM hxY hyY hxy with
        ⟨α, hαS, hord⟩ | ⟨β, hβS, hord⟩ | ⟨γ, hγS, -⟩
      · have hαgt : i' + 1 < α := by
          by_contra hle
          push Not at hle
          have hαne : α ≠ i' + 1 := fun h =>
            hiS (by show i' + 1 ∈ sel65 Y 0; rw [← h]; exact hαS)
          have hαL : α ∈ L0 := by
            rw [hL0def]
            exact Finset.mem_filter.mpr
              ⟨by rw [← hsel0]; exact hαS, by omega⟩
          have hdig :=
            digitAt65_ne_of_order hq (hS0bounds α hαS) hord
          apply hdig
          rw [hxα ⟨α, hαL⟩, hyα ⟨α, hαL⟩]
        exact pref_eq_of_addOrderOf70 hq (hS0bounds α hαS).2
          hαgt hord
      · exfalso
        have hdig :=
          digitAt65_ne_of_order hr (hS1bounds β hβS) hord
        apply hdig
        exact congrArg Fin.val (congrFun hword ⟨β, hβS⟩)
      · rw [hsel2] at hγS
        exact absurd hγS (Finset.notMem_empty γ)
  have hfiberQ : ∀ τ : sel65 Y 1 → Fin r,
      (E.filter (fun x => (selTuple65 Y x).2.1 = τ)).card = 0
        ∨ (E.filter (fun x => (selTuple65 Y x).2.1 = τ)).card
          = q ^ (1 - i') := by
    intro τ
    by_cases hext : ∀ β : L1,
        τ ⟨β.val, by
          rw [hsel1]
          exact Finset.mem_of_mem_filter β.val β.property⟩
          = ⟨0, hr.pos⟩
    · right
      have hfilter : E.filter (fun x => (selTuple65 Y x).2.1 = τ)
          = slice65 Y L0 (sel65 Y 1) ∅ α0 τ t2 := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_filter] at hx
          obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hx.1
          show x ∈ slice65 Y L0 (sel65 Y 1) ∅ α0 τ t2
          rw [slice65, Finset.mem_filter]
          refine ⟨hxY, fun α => hxα α, fun β => ?_,
            fun γ =>
              (Finset.notMem_empty γ.val γ.property).elim⟩
          exact congrArg Fin.val (congrFun hx.2 β)
        · intro hx
          have hx' : x ∈ slice65 Y L0 (sel65 Y 1) ∅ α0 τ t2 := hx
          rw [slice65, Finset.mem_filter] at hx'
          rw [Finset.mem_filter]
          constructor
          · apply (hEmem x).mpr
            refine ⟨hx'.1, fun α => hx'.2.1 α, fun β => ?_⟩
            have h1 := hx'.2.2.1
              ⟨β.val, by
                rw [hsel1]
                exact Finset.mem_of_mem_filter β.val β.property⟩
            rw [hext β] at h1
            exact h1
          · funext β
            apply Fin.ext
            show digitAt65 β.val x.2.1 = (τ β).val
            exact hx'.2.2.1 β
      rw [hfilter]
      have h := slice65_card hq hr (by norm_num) hCM
        (show L0 ⊆ sel65 Y 0 from by
          rw [hsel0]; exact Finset.filter_subset _ _)
        (Finset.Subset.refl _)
        (Finset.empty_subset _) α0 τ t2
      rw [hsel0, hsel2, hEq, hL0card] at h
      simpa using h
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxE hword
      apply hext
      intro β
      obtain ⟨hxY, hxα, hxβ⟩ := (hEmem x).mp hxE
      have h1 := congrFun hword
        ⟨β.val, by
          rw [hsel1]
          exact Finset.mem_of_mem_filter β.val β.property⟩
      apply Fin.ext
      show (τ ⟨β.val, by
        rw [hsel1]
        exact Finset.mem_of_mem_filter β.val β.property⟩).val = 0
      rw [← congrArg Fin.val h1]
      exact hxβ β
  exact ⟨E, hEcard, hcell, hlower, horient,
    fun B => fiber_dvd75 E (fun x => pref70 (j' + 1) x.2.1)
      (fun x => (selTuple65 Y x).1) hwordR hfiberR B,
    fun A => fiber_dvd75 E (fun x => pref70 (i' + 1) x.1)
      (fun x => (selTuple65 Y x).2.1) hwordQ hfiberQ A⟩

/-! ## §3 组装 actual hcond -/

/-- **actual hcond 本体**（73A2 `hcond` 逐字结论）：
两层 actual CM（同 `sel65` lists、每层 selected
计数各 1）+ both-unmarked mixed Fourier 零点 ⇒
additive table 数据 `Aq = Ar = 1`、`Tq = q^(1-i')`、
`Tr = r^(1-j')`（`h = i'+1`, `k = j'+1`），
`M = Tq*U + Tr*V`、行 `Tq` 整除、列 `Tr` 整除、
总质量 `2*Tq*Tr`。无 supply 打包；假设只有 actual
CM layer 数据。 -/
theorem hcond75 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X : Fin 2 → Finset (CRTBox.Crt q r 2 2 2 0)}
    {Eq Er : Finset ℕ}
    (hsel0 : ∀ t, sel65 (X t) 0 = Eq)
    (hsel1 : ∀ t, sel65 (X t) 1 = Er)
    (hEqcard : Eq.card = 1) (hErcard : Er.card = 1)
    (hCM : ∀ t, CM65 (X t)) :
    ∀ (h k : ℕ) (ξ : CRTBox.Crt q r 2 2 2 0),
      1 ≤ h → 1 ≤ k → h ∉ Eq → k ∉ Er →
      addOrderOf ξ.1 = q ^ h → addOrderOf ξ.2.1 = r ^ k →
      muFourier73 X ξ = 0 →
      ∃ (Aq Ar Tq Tr : ℕ)
        (M : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℤ)
        (U V : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℕ),
        0 < Tq ∧ 0 < Tr ∧ Nat.Coprime r Tq
          ∧ Nat.Coprime q Tr ∧ Nat.Coprime Tq Tr
          ∧ (∀ (α : Fin Aq) (β : Fin Ar) (u u' : Fin q)
              (v v' : Fin r),
              M (α, u) (β, v) + M (α, u') (β, v')
                = M (α, u) (β, v') + M (α, u') (β, v))
          ∧ (∀ i j, M i j = (Tq : ℤ) * (U i j : ℤ)
              + (Tr : ℤ) * (V i j : ℤ))
          ∧ (∀ i, (Tq : ℤ) ∣ rowTot73 M i)
          ∧ (∀ j, (Tr : ℤ) ∣ colTot73 M j)
          ∧ (∑ i, ∑ j, M i j = (2 : ℤ) * Tq * Tr) := by
  classical
  intro h k ξ hh hk hhE hkE hξ1 hξ2 hzero
  have hh2 : h ≤ 2 := by
    have h1 := addOrderOf_dvd_card (x := ξ.1)
    rw [ZMod.card (q ^ 2), hξ1] at h1
    exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp h1
  have hk2 : k ≤ 2 := by
    have h1 := addOrderOf_dvd_card (x := ξ.2.1)
    rw [ZMod.card (r ^ 2), hξ2] at h1
    exact (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp h1
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (by omega : h ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (by omega : k ≠ 0)
  have hi' : i' ≤ 1 := by omega
  have hj' : j' ≤ 1 := by omega
  have hEq : Eq = {2 - i'} := by
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hEqcard
    have heE : e ∈ Eq := by rw [he]; exact Finset.mem_singleton_self e
    have hb : 1 ≤ e ∧ e ≤ 2 := by
      have h := sel65_bounds (X 0) 0 e (by rw [hsel0]; exact heE)
      simpa [CRTBox.axes] using h
    have hne : e ≠ i' + 1 := by
      intro h
      apply hhE
      rw [show i'.succ = e by omega]
      exact heE
    have heq : e = 2 - i' := by omega
    rw [he, heq]
  have hEr : Er = {2 - j'} := by
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hErcard
    have heE : e ∈ Er := by rw [he]; exact Finset.mem_singleton_self e
    have hb : 1 ≤ e ∧ e ≤ 2 := by
      have h := sel65_bounds (X 0) 1 e (by rw [hsel1]; exact heE)
      simpa [CRTBox.axes] using h
    have hne : e ≠ j' + 1 := by
      intro h
      apply hkE
      rw [show j'.succ = e by omega]
      exact heE
    have heq : e = 2 - j' := by omega
    rw [he, heq]
  -- 每层 context
  have hlayer : ∀ t : Fin 2, ∃ E : Finset (CRTBox.Crt q r 2 2 2 0),
      E.card = q ^ (1 - i') * r ^ (1 - j')
      ∧ (∀ A : Fin (q ^ (i' + 1)), ∀ B : Fin (r ^ (j' + 1)),
          A.val % q ^ i' = 0 → B.val % r ^ j' = 0 →
          count70 (X t) i' j' A B
            = (E.filter (fun x => pref70 (i' + 1) x.1 = A
                ∧ pref70 (j' + 1) x.2.1 = B)).card)
      ∧ (∀ x ∈ E, (pref70 (i' + 1) x.1).val % q ^ i' = 0
          ∧ (pref70 (j' + 1) x.2.1).val % r ^ j' = 0)
      ∧ ((∃ A0, ∀ x ∈ E, pref70 (i' + 1) x.1 = A0)
          ∨ (∃ B0, ∀ x ∈ E, pref70 (j' + 1) x.2.1 = B0))
      ∧ (∀ B : Fin (r ^ (j' + 1)),
          r ^ (1 - j') ∣ (E.filter
            (fun x => pref70 (j' + 1) x.2.1 = B)).card)
      ∧ (∀ A : Fin (q ^ (i' + 1)),
          q ^ (1 - i') ∣ (E.filter
            (fun x => pref70 (i' + 1) x.1 = A)).card) :=
    fun t => layer_context75 hq hr (hCM t) (hsel0 t) (hsel1 t)
      hi' hj' hEq hEr
  choose E hEcard hcell hlower horient hdvdR hdvdQ using hlayer
  -- child 索引：lower-prefix 零的 through-prefix
  set A_of : Fin q → Fin (q ^ (i' + 1)) := fun u =>
    ⟨u.val * q ^ i', by
      calc u.val * q ^ i' < q * q ^ i' :=
            (Nat.mul_lt_mul_right (pow_pos hq.pos i')).mpr u.isLt
        _ = q ^ (i' + 1) := by rw [pow_succ']⟩ with hA_ofdef
  set B_of : Fin r → Fin (r ^ (j' + 1)) := fun v =>
    ⟨v.val * r ^ j', by
      calc v.val * r ^ j' < r * r ^ j' :=
            (Nat.mul_lt_mul_right (pow_pos hr.pos j')).mpr v.isLt
        _ = r ^ (j' + 1) := by rw [pow_succ']⟩ with hB_ofdef
  have hA_lower : ∀ u : Fin q, (A_of u).val % q ^ i' = 0 :=
    fun u => Nat.mod_eq_zero_of_dvd ⟨u.val, by ring⟩
  have hB_lower : ∀ v : Fin r, (B_of v).val % r ^ j' = 0 :=
    fun v => Nat.mod_eq_zero_of_dvd ⟨v.val, by ring⟩
  set cell : Fin 2 → Fin q → Fin r → ℕ := fun t u v =>
    count70 (X t) i' j' (A_of u) (B_of v) with hcelldef
  have hcellE : ∀ t u v, cell t u v
      = ((E t).filter (fun x => pref70 (i' + 1) x.1 = A_of u
          ∧ pref70 (j' + 1) x.2.1 = B_of v)).card :=
    fun t u v => hcell t (A_of u) (B_of v)
      (hA_lower u) (hB_lower v)
  -- lower 零 prefix 的 child 刻画
  have hA_eq_iff : ∀ (A : Fin (q ^ (i' + 1))) (u : Fin q),
      A.val % q ^ i' = 0 →
      (A = A_of u ↔ A.val / q ^ i' = u.val) := by
    intro A u hA
    constructor
    · intro h
      rw [h]
      show (u.val * q ^ i') / q ^ i' = u.val
      exact Nat.mul_div_cancel u.val (pow_pos hq.pos i')
    · intro h
      apply Fin.ext
      show A.val = u.val * q ^ i'
      have h1 : A.val = A.val % q ^ i'
          + q ^ i' * (A.val / q ^ i') :=
        (Nat.mod_add_div A.val (q ^ i')).symm
      rw [hA, h] at h1
      rw [h1]
      ring
  have hB_eq_iff : ∀ (B : Fin (r ^ (j' + 1))) (v : Fin r),
      B.val % r ^ j' = 0 →
      (B = B_of v ↔ B.val / r ^ j' = v.val) := by
    intro B v hB
    constructor
    · intro h
      rw [h]
      show (v.val * r ^ j') / r ^ j' = v.val
      exact Nat.mul_div_cancel v.val (pow_pos hr.pos j')
    · intro h
      apply Fin.ext
      show B.val = v.val * r ^ j'
      have h1 : B.val = B.val % r ^ j'
          + r ^ j' * (B.val / r ^ j') :=
        (Nat.mod_add_div B.val (r ^ j')).symm
      rw [hB, h] at h1
      rw [h1]
      ring
  -- 行/列/总和的 partition
  have hrowsum : ∀ t u, ∑ v, cell t u v
      = ((E t).filter
          (fun x => pref70 (i' + 1) x.1 = A_of u)).card := by
    intro t u
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => (⟨(pref70 (j' + 1) x.2.1).val / r ^ j', by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hr.pos j')]
        calc (pref70 (j' + 1) x.2.1).val < r ^ (j' + 1) :=
              (pref70 (j' + 1) x.2.1).isLt
          _ = r * r ^ j' := by rw [pow_succ']⟩ : Fin r))
      (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro v _
    rw [hcellE t u v]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxE, hxA, hxB⟩
      refine ⟨⟨hxE, hxA⟩, ?_⟩
      apply Fin.ext
      show (pref70 (j' + 1) x.2.1).val / r ^ j' = v.val
      exact (hB_eq_iff _ v (hlower t x hxE).2).mp hxB
    · rintro ⟨⟨hxE, hxA⟩, hxB⟩
      refine ⟨hxE, hxA, ?_⟩
      apply (hB_eq_iff _ v (hlower t x hxE).2).mpr
      exact congrArg Fin.val hxB
  have hcolsum : ∀ t v, ∑ u, cell t u v
      = ((E t).filter
          (fun x => pref70 (j' + 1) x.2.1 = B_of v)).card := by
    intro t v
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => (⟨(pref70 (i' + 1) x.1).val / q ^ i', by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hq.pos i')]
        calc (pref70 (i' + 1) x.1).val < q ^ (i' + 1) :=
              (pref70 (i' + 1) x.1).isLt
          _ = q * q ^ i' := by rw [pow_succ']⟩ : Fin q))
      (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [hcellE t u v]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxE, hxA, hxB⟩
      refine ⟨⟨hxE, hxB⟩, ?_⟩
      apply Fin.ext
      show (pref70 (i' + 1) x.1).val / q ^ i' = u.val
      exact (hA_eq_iff _ u (hlower t x hxE).1).mp hxA
    · rintro ⟨⟨hxE, hxB⟩, hxA⟩
      refine ⟨hxE, ?_, hxB⟩
      apply (hA_eq_iff _ u (hlower t x hxE).1).mpr
      exact congrArg Fin.val hxA
  have htotalsum : ∀ t, ∑ u, ∑ v, cell t u v = (E t).card := by
    intro t
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => (⟨(pref70 (i' + 1) x.1).val / q ^ i', by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hq.pos i')]
        calc (pref70 (i' + 1) x.1).val < q ^ (i' + 1) :=
              (pref70 (i' + 1) x.1).isLt
          _ = q * q ^ i' := by rw [pow_succ']⟩ : Fin q))
      (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [hrowsum t u]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxE, hxA⟩
      refine ⟨hxE, ?_⟩
      apply Fin.ext
      show (pref70 (i' + 1) x.1).val / q ^ i' = u.val
      exact (hA_eq_iff _ u (hlower t x hxE).1).mp hxA
    · rintro ⟨hxE, hxA⟩
      refine ⟨hxE, ?_⟩
      apply (hA_eq_iff _ u (hlower t x hxE).1).mpr
      exact congrArg Fin.val hxA
  -- 每层 orientation 分配 U/V
  have halloc : ∀ t : Fin 2,
      ∃ Ut Vt : Fin q → Fin r → ℕ,
        (∀ u v, cell t u v
          = q ^ (1 - i') * Ut u v + r ^ (1 - j') * Vt u v)
        ∧ (∀ u, q ^ (1 - i') ∣ ∑ v, cell t u v)
        ∧ (∀ v, r ^ (1 - j') ∣ ∑ u, cell t u v) := by
    intro t
    rcases horient t with ⟨A0, hA0⟩ | ⟨B0, hB0⟩
    · -- q through-prefix 固定：cell 被 Tr 整除，行和为 0 或 Tq*Tr
      have hcell_dvd : ∀ u v, r ^ (1 - j') ∣ cell t u v := by
        intro u v
        by_cases h : A_of u = A0
        · rw [hcellE t u v]
          have hfilter : (E t).filter
                (fun x => pref70 (i' + 1) x.1 = A_of u
                  ∧ pref70 (j' + 1) x.2.1 = B_of v)
              = (E t).filter
                  (fun x => pref70 (j' + 1) x.2.1 = B_of v) := by
            ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxE, _hxA, hxB⟩
              exact ⟨hxE, hxB⟩
            · rintro ⟨hxE, hxB⟩
              exact ⟨hxE, by rw [hA0 x hxE, ← h], hxB⟩
          rw [hfilter]
          exact hdvdR t (B_of v)
        · have hcell0 : cell t u v = 0 := by
            rw [hcellE t u v, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro x hxE ⟨hxA, _hxB⟩
            apply h
            rw [← hxA, hA0 x hxE]
          rw [hcell0]
          exact dvd_zero _
      refine ⟨fun _ _ => 0,
        (fun u v => if A_of u = A0 then cell t u v / r ^ (1 - j')
          else 0), ?_, ?_, ?_⟩
      · intro u v
        by_cases h : A_of u = A0
        · simp only [h, if_true, Nat.mul_zero, zero_add]
          exact (Nat.mul_div_cancel' (hcell_dvd u v)).symm
        · have hcell0 : cell t u v = 0 := by
            rw [hcellE t u v, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro x hxE ⟨hxA, _hxB⟩
            apply h
            rw [← hxA, hA0 x hxE]
          simp [h, hcell0]
      · intro u
        rw [hrowsum t u]
        by_cases h : A_of u = A0
        · have hfilter : (E t).filter
                (fun x => pref70 (i' + 1) x.1 = A_of u) = E t := by
            ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxE, -⟩; exact hxE
            · intro hxE
              exact ⟨hxE, by rw [hA0 x hxE, ← h]⟩
          rw [hfilter, hEcard t]
          exact ⟨r ^ (1 - j'), rfl⟩
        · have hfilter : (E t).filter
                (fun x => pref70 (i' + 1) x.1 = A_of u) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hxE hxA
            apply h
            rw [← hxA, hA0 x hxE]
          rw [hfilter]
          simp
      · intro v
        exact Finset.dvd_sum fun u _ => hcell_dvd u v
    · -- r through-prefix 固定：cell 被 Tq 整除，列和为 0 或 Tq*Tr
      have hcell_dvd : ∀ u v, q ^ (1 - i') ∣ cell t u v := by
        intro u v
        by_cases h : B_of v = B0
        · rw [hcellE t u v]
          have hfilter : (E t).filter
                (fun x => pref70 (i' + 1) x.1 = A_of u
                  ∧ pref70 (j' + 1) x.2.1 = B_of v)
              = (E t).filter
                  (fun x => pref70 (i' + 1) x.1 = A_of u) := by
            ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxE, hxA, _hxB⟩
              exact ⟨hxE, hxA⟩
            · rintro ⟨hxE, hxA⟩
              exact ⟨hxE, hxA, by rw [hB0 x hxE, ← h]⟩
          rw [hfilter]
          exact hdvdQ t (A_of u)
        · have hcell0 : cell t u v = 0 := by
            rw [hcellE t u v, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro x hxE ⟨_hxA, hxB⟩
            apply h
            rw [← hxB, hB0 x hxE]
          rw [hcell0]
          exact dvd_zero _
      refine ⟨(fun u v => if B_of v = B0
          then cell t u v / q ^ (1 - i') else 0),
        fun _ _ => 0, ?_, ?_, ?_⟩
      · intro u v
        by_cases h : B_of v = B0
        · simp only [h, if_true, Nat.mul_zero, add_zero]
          exact (Nat.mul_div_cancel' (hcell_dvd u v)).symm
        · have hcell0 : cell t u v = 0 := by
            rw [hcellE t u v, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro x hxE ⟨_hxA, hxB⟩
            apply h
            rw [← hxB, hB0 x hxE]
          simp [h, hcell0]
      · intro u
        exact Finset.dvd_sum fun v _ => hcell_dvd u v
      · intro v
        rw [hcolsum t v]
        by_cases h : B_of v = B0
        · have hfilter : (E t).filter
                (fun x => pref70 (j' + 1) x.2.1 = B_of v) = E t := by
            ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxE, -⟩; exact hxE
            · intro hxE
              exact ⟨hxE, by rw [hB0 x hxE, ← h]⟩
          rw [hfilter, hEcard t]
          exact ⟨q ^ (1 - i'), by ring⟩
        · have hfilter : (E t).filter
                (fun x => pref70 (j' + 1) x.2.1 = B_of v) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hxE hxB
            apply h
            rw [← hxB, hB0 x hxE]
          rw [hfilter]
          simp
  choose Ut Vt hcell_eq hrow_dvd hcol_dvd using halloc
  refine ⟨1, 1, q ^ (1 - i'), r ^ (1 - j'),
    fun i j => ((cell 0 i.2 j.2 + cell 1 i.2 j.2 : ℕ) : ℤ),
    fun i j => Ut 0 i.2 j.2 + Ut 1 i.2 j.2,
    fun i j => Vt 0 i.2 j.2 + Vt 1 i.2 j.2,
    pow_pos hq.pos _, pow_pos hr.pos _,
    ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right _,
    ((Nat.coprime_primes hq hr).mpr hqr).pow_right _,
    ((Nat.coprime_primes hq hr).mpr hqr).pow _ _, ?_, ?_, ?_, ?_, ?_⟩
  · -- additive：加权 contrast
    intro α β u u' v v'
    dsimp only
    have hcon := contrast_mu75 hq hr hqr (by omega : i' + 1 ≤ 2)
      (by omega : j' + 1 ≤ 2) hξ1 hξ2 hzero
      (A_of u) (A_of u') (B_of v) (B_of v')
      (by rw [hA_lower u, hA_lower u'])
      (by rw [hB_lower v, hB_lower v'])
    exact_mod_cast hcon
  · -- 分解 M = Tq*U + Tr*V
    intro i j
    dsimp only
    have hnat : cell 0 i.2 j.2 + cell 1 i.2 j.2
        = q ^ (1 - i') * (Ut 0 i.2 j.2 + Ut 1 i.2 j.2)
          + r ^ (1 - j') * (Vt 0 i.2 j.2 + Vt 1 i.2 j.2) := by
      rw [hcell_eq 0 i.2 j.2, hcell_eq 1 i.2 j.2]
      ring
    exact_mod_cast hnat
  · -- 行总 Tq 整除
    intro i
    have hsum : rowTot73
          (fun i j => ((cell 0 i.2 j.2 + cell 1 i.2 j.2 : ℕ) : ℤ) :
            (Fin 1 × Fin q) → (Fin 1 × Fin r) → ℤ) i
        = (((∑ v, cell 0 i.2 v) + (∑ v, cell 1 i.2 v) : ℕ) : ℤ) := by
      rw [rowTot73, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      push_cast
      rw [Finset.sum_add_distrib]
    rw [hsum]
    exact_mod_cast Nat.dvd_add (hrow_dvd 0 i.2) (hrow_dvd 1 i.2)
  · -- 列总 Tr 整除
    intro j
    have hsum : colTot73
          (fun i j => ((cell 0 i.2 j.2 + cell 1 i.2 j.2 : ℕ) : ℤ) :
            (Fin 1 × Fin q) → (Fin 1 × Fin r) → ℤ) j
        = (((∑ u, cell 0 u j.2) + (∑ u, cell 1 u j.2) : ℕ) : ℤ) := by
      rw [colTot73, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      push_cast
      rw [Finset.sum_add_distrib]
    rw [hsum]
    exact_mod_cast Nat.dvd_add (hcol_dvd 0 j.2) (hcol_dvd 1 j.2)
  · -- 总质量 2*Tq*Tr
    have hsum : (∑ i : Fin 1 × Fin q, ∑ j : Fin 1 × Fin r,
          ((cell 0 i.2 j.2 + cell 1 i.2 j.2 : ℕ) : ℤ))
        = (((∑ u, ∑ v, cell 0 u v)
            + (∑ u, ∑ v, cell 1 u v) : ℕ) : ℤ) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one,
        Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum]
    rw [hsum, htotalsum 0, htotalsum 1, hEcard 0, hEcard 1]
    push_cast
    ring

/-! ## §4 无条件消费：binary exhausted + P=2 receiver -/

/-- **binary exhausted 无条件形**：73A2
`binary_exhausted_slices73` 的 `hcond` 由 `hcond75`
真证供给——actual common CM layers（同 lists、每层
`q*r`、每层 `CM65`）+ orthogonal slices + 总基数
`2*q*r` ⇒ 每片恰 `q*r` + common `dBox65`
OR/TilesWith/CM。无 `hcond` 假设。 -/
theorem binary_exhausted_slices75 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {X : Fin 2 → Finset (CRTBox.Crt q r 2 2 2 0)}
    {Eq Er : Finset ℕ}
    (hsel0 : ∀ t, sel65 (X t) 0 = Eq)
    (hsel1 : ∀ t, sel65 (X t) 1 = Er)
    (hEqcard : Eq.card = 1) (hErcard : Er.card = 1)
    (hcard : ∀ t, (X t).card = q * r)
    (hCM : ∀ t, CM65 (X t))
    {B : ZMod 2 → Finset (CRTBox.Crt q r 2 2 2 0)}
    (horth : ∀ j, ∀ x ∈ B j, ∀ x' ∈ B j, x ≠ x' →
      muFourier73 X (x' - x) = 0)
    (htotal : (B 0).card + (B 1).card = 2 * (q * r)) :
    ∀ j : ZMod 2, (B j).card = q * r
      ∧ OR68 (B j) (dBox65 (X ⟨0, by norm_num⟩))
      ∧ TilesWith (B j) ↑(dBox65 (X ⟨0, by norm_num⟩))
      ∧ CM65 (B j) :=
  binary_exhausted_slices73 hq hr hq2 hr2 hqr hsel0 hsel1
    hEqcard hErcard hcard
    (hcond75 hq hr hqr hsel0 hsel1 hEqcard hErcard hCM)
    horth htotal

/-- **P=2 receiver 本体**：actual common CM layers 的
聚合 Fourier 和在 both-unmarked mixed conductor 处
不消失（`2 ∉ qℕ + rℕ`，`q r` 奇素数）。 -/
theorem muFourier_ne_zero75 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {X : Fin 2 → Finset (CRTBox.Crt q r 2 2 2 0)}
    {Eq Er : Finset ℕ}
    (hsel0 : ∀ t, sel65 (X t) 0 = Eq)
    (hsel1 : ∀ t, sel65 (X t) 1 = Er)
    (hEqcard : Eq.card = 1) (hErcard : Er.card = 1)
    (hCM : ∀ t, CM65 (X t))
    {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hhE : h ∉ Eq) (hkE : k ∉ Er)
    {ξ : CRTBox.Crt q r 2 2 2 0}
    (hξ1 : addOrderOf ξ.1 = q ^ h)
    (hξ2 : addOrderOf ξ.2.1 = r ^ k) :
    muFourier73 X ξ ≠ 0 := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  exact muFourier_ne_zero_both_unmarked73
    (two_not_inSemigroup73 hq3 hr3)
    (hcond75 hq hr hqr hsel0 hsel1 hEqcard hErcard hCM)
    hh hk hhE hkE hξ1 hξ2

/-! ## §5 回归例真调用 -/

/-- 回归：`q = 3, r = 5` digitbox 层
`Y = axisBox65 3 2 {2} ×ˢ axisBox65 5 2 {2} ×ˢ axisBox65 2 0 ∅`
（低位自由）与高位 digitbox 互补铺砌 ⇒ `CM65 Y`、
`|Y| = 15`、selected 计数各 1（T1）；两层皆 `Y` 真调用
`muFourier_ne_zero75`（both-unmarked 阶 `3^h 5^k` 处
聚合和不消失）与 `binary_exhausted_slices75`
（orthogonal slices 取两层自身时每片基数/OR/CM）。 -/
theorem example75 :
    ∃ Y : Finset (CRTBox.Crt 3 5 2 2 2 0),
      CM65 Y ∧ Y.card = 15
      ∧ (sel65 Y 0).card = 1 ∧ (sel65 Y 1).card = 1
      ∧ (∀ (h k : ℕ) (ξ : CRTBox.Crt 3 5 2 2 2 0),
          1 ≤ h → 1 ≤ k → h ∉ sel65 Y 0 → k ∉ sel65 Y 1 →
          addOrderOf ξ.1 = 3 ^ h → addOrderOf ξ.2.1 = 5 ^ k →
          muFourier73 (fun _ : Fin 2 => Y) ξ ≠ 0)
      ∧ (∀ B : ZMod 2 → Finset (CRTBox.Crt 3 5 2 2 2 0),
          (∀ j, ∀ x ∈ B j, ∀ x' ∈ B j, x ≠ x' →
            muFourier73 (fun _ : Fin 2 => Y) (x' - x) = 0) →
          (B 0).card + (B 1).card = 2 * (3 * 5) →
          ∀ j : ZMod 2, (B j).card = 3 * 5
            ∧ OR68 (B j) (dBox65 Y)
            ∧ TilesWith (B j) ↑(dBox65 Y) ∧ CM65 (B j)) := by
  classical
  set Y : Finset (CRTBox.Crt 3 5 2 2 2 0) :=
    axisBox65 3 2 {2} ×ˢ (axisBox65 5 2 {2} ×ˢ axisBox65 2 0 ∅)
    with hYdef
  set D : Finset (CRTBox.Crt 3 5 2 2 2 0) :=
    axisBox65 3 2 {1} ×ˢ (axisBox65 5 2 {1} ×ˢ axisBox65 2 0 ∅)
    with hDdef
  have hYcard : Y.card = 15 := by
    rw [hYdef, Finset.card_product, Finset.card_product,
      axisBox65_card (by norm_num) (by simp),
      axisBox65_card (by norm_num) (by simp),
      axisBox65_card (by norm_num) (by simp)]
    norm_num
  have hDcard : D.card = 15 := by
    rw [hDdef, Finset.card_product, Finset.card_product,
      axisBox65_card (by norm_num) (by simp),
      axisBox65_card (by norm_num) (by simp),
      axisBox65_card (by norm_num) (by simp)]
    norm_num
  have htiles : TilesWith Y ↑D := by
    apply tilesWith_of_diffSep64
    · rw [hYcard, hDcard]
      simp [CRTBox.Crt, Fintype.card_prod, ZMod.card]
    · intro x hx x' hx' d hd d' hd' hsum
      rw [hYdef] at hx hx'
      rw [hDdef] at hd hd'
      simp only [Finset.mem_product] at hx hx' hd hd'
      have h1 : x.1 + d.1 = x'.1 + d'.1 :=
        congrArg Prod.fst hsum
      have h2 : x.2.1 + d.2.1 = x'.2.1 + d'.2.1 :=
        congrArg (fun z => z.2.1) hsum
      have hsep1 := axisBox65_sep (s := 3) (e := 2) (L := {2})
        (by norm_num) (by simp) hx.1 hx'.1
        (by
          have : Finset.Icc 1 2 \ ({2} : Finset ℕ) = {1} := by
            decide
          rw [this]
          exact hd.1)
        (by
          have : Finset.Icc 1 2 \ ({2} : Finset ℕ) = {1} := by
            decide
          rw [this]
          exact hd'.1)
        h1
      have hsep2 := axisBox65_sep (s := 5) (e := 2) (L := {2})
        (by norm_num) (by simp) hx.2.1 hx'.2.1
        (by
          have : Finset.Icc 1 2 \ ({2} : Finset ℕ) = {1} := by
            decide
          rw [this]
          exact hd.2.1)
        (by
          have : Finset.Icc 1 2 \ ({2} : Finset ℕ) = {1} := by
            decide
          rw [this]
          exact hd'.2.1)
        h2
      have h3 : x.2.2 = x'.2.2 ∧ d.2.2 = d'.2.2 := by
        haveI : Subsingleton (ZMod (2 ^ 0)) := by
          rw [pow_zero]
          infer_instance
        exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      exact ⟨Prod.ext hsep1.1 (Prod.ext hsep2.1 h3.1),
        Prod.ext hsep1.2 (Prod.ext hsep2.2 h3.2)⟩
  have hCM : CM65 Y :=
    cm65_of_tiles (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨↑D, htiles⟩
  have hsel2 : sel65 Y 2 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro γ hγ
    have hb := sel65_bounds Y 2 γ hγ
    simp [CRTBox.axes] at hb
    omega
  have hT1 := card_eq_of_finiteT1_65 hCM.1
  rw [hYcard, hsel2] at hT1
  simp only [Finset.card_empty, pow_zero, mul_one] at hT1
  have ha : (sel65 Y 0).card ≤ 2 := by
    have h := sel65_card_le Y 0
    simpa [CRTBox.axes] using h
  have hb : (sel65 Y 1).card ≤ 2 := by
    have h := sel65_card_le Y 1
    simpa [CRTBox.axes] using h
  have hselcards : (sel65 Y 0).card = 1 ∧ (sel65 Y 1).card = 1 := by
    interval_cases h0 : (sel65 Y 0).card <;>
      interval_cases h1 : (sel65 Y 1).card <;>
      simp_all
  refine ⟨Y, hCM, hYcard, hselcards.1, hselcards.2, ?_, ?_⟩
  · intro h k ξ hh hk hhE hkE hξ1 hξ2
    exact muFourier_ne_zero75 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ => rfl) (fun _ => rfl) hselcards.1 hselcards.2
      (fun _ => hCM) hh hk hhE hkE hξ1 hξ2
  · intro B horth htotal
    have h := binary_exhausted_slices75 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (X := fun _ => Y) (Eq := sel65 Y 0) (Er := sel65 Y 1)
      (fun _ => rfl) (fun _ => rfl) hselcards.1 hselcards.2
      (fun _ => hYcard) (fun _ => hCM) horth htotal
    exact h

/-! ## 文末残余登记（精确）

* 本文件闭合 73A2 `hcond` 在 square actual common CM
  layers 语境（两层、`q r` 奇不同素数、每层 selected
  计数各 1）的本体；一般 `P` 层 / 任意指数 common-CM
  semigroup step1 未形式化（纸稿一般形仍残余），
  representable `P` 情形仍 open。
* `binary_exhausted_slices75` 消费已供给的 orthogonal
  slices 与总基数；从 actual mate fibre 分解导出这些
  输入、以及 `compD68 ε` 形 common OR 识别，归其他线。
* 顶层三平方正向组装不在本线，不标双向全过；reverse
  自 batch62 无条件，未重做。
-/

#check @contrast_mu75
#check @fiber_dvd75
#check @layer_context75
#check @hcond75
#check @binary_exhausted_slices75
#check @muFourier_ne_zero75
#check @example75

#print axioms contrast_mu75
#print axioms fiber_dvd75
#print axioms layer_context75
#print axioms hcond75
#print axioms binary_exhausted_slices75
#print axioms muFourier_ne_zero75
#print axioms example75

end PaqBRC.SquareBatch75A3

