module

public import PaqBRC.SquareBatch72A1

@[expose] public section

/-!
# 三平方 batch73 项 A2：common CM layer semigroup

派单 batch73 A2。纸稿 `coordination/papers/
common-CM-layers-general-semigroup.md`：任意两素数 ordinary
CM layers（同 pure lists `E_q,E_r`、总 `P` 层），relative
mixed both-unmarked 零点迫 `P ∈ qℕ + rℕ`，经 GLOBAL
min-row/min-col aggregated potentials（局部势能可负，只用
全局聚合非负）。`P` 在 semigroup 外且与 `q,r` 互素时
projected sum exact pure lists / no both-unmarked，任意
`K`-point orthogonal row set common CM；binary exponent1
exhausted CM mate 推 all slices cardinal `qr` + common OR。

## 本文件真证 / 分界

* §1 semigroup 算术（真证）：定义、`P=2,4` 对奇 `q,r`
  不在 semigroup、互素、sole-generator 边界（`P=q` 迫
  系数形）。
* §2 **aggregated-potential additive table 引理**（真证，
  纸稿 step2–4 逐式）：relative mixed both-unmarked 的
  additive table `M = T_q U + T_r V`（`U,V ≥ 0`）、行总
  `T_q` 整除、列总 `T_r` 整除、总质量 `P·T_q·T_r`
  ⇒ `∃ A' B' : ℕ, P = r·A' + q·B'`，且强形
  `A,B ≥ 0`、`T_qT_r ∣ A,B`、`rA + qB = P·T_q·T_r`。
  min-row/min-col 全局基线，局部势能不假设非负。
* §3 common CM layers 的 projected sum（真证部分）：
  pure marks 包含（Φ 整除求和）、coprime 时 exact pure
  list（无 gain，cyclotomic 互素 + eval1 估值）。
* §4 no both-unmarked + `K`-point orthogonal row common
  CM（条件真证）：actual layer conditioning（both-unmarked
  零点 ⇒ §2 的 additive table 数据）以显式假设呈现——
  这是纸稿 step1（selected-code context / rook orientation
  / suffix invariance）的形式化残余，不打包 supply Prop、
  不称已证。在此显式输入 + `P` 在 semigroup 外下真证
  no both-unmarked；orthogonal row 经 MateCover ⇒
  common `dBox65` OR/TilesWith + CM65。
* §5 binary exponent1 exhausted（条件真证，同 §4 输入）：
  两片 orthogonal slices 各 `≤ qr`、总 `2qr` ⇒ 每片恰
  `qr`（hquota 形等号）+ common OR（horEven 形），只在
  actual CM source / common CM layers 已供给时消费，
  不把条件假设称已证、不宣称 horEven/hquota 本体闭合。
* §6 回归例真调用。

顶层三平方正向仍 conditional，reverse 自 batch62 无条件；
本文件不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch73A2

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch72A1

/-! ## §1 semigroup 算术 -/

/-- 数值 semigroup `qℕ + rℕ`（纸稿原义）。 -/
def InSemigroup73 (q r P : ℕ) : Prop :=
  ∃ A' B' : ℕ, P = r * A' + q * B'

theorem inSemigroup73_of_dvd_left {q r P : ℕ} (h : q ∣ P) :
    InSemigroup73 q r P := by
  obtain ⟨B', rfl⟩ := h
  exact ⟨0, B', by ring⟩

theorem inSemigroup73_of_dvd_right {q r P : ℕ} (h : r ∣ P) :
    InSemigroup73 q r P := by
  obtain ⟨A', rfl⟩ := h
  exact ⟨A', 0, by ring⟩

/-- 奇 `q,r ≥ 3` 时 `2 ∉ qℕ+rℕ`（binary exhausted 情形）。 -/
theorem two_not_inSemigroup73 {q r : ℕ} (hq : 3 ≤ q)
    (hr : 3 ≤ r) : ¬ InSemigroup73 q r 2 := by
  rintro ⟨A', B', h⟩
  rcases Nat.eq_zero_or_pos A' with hA | hA
  · rcases Nat.eq_zero_or_pos B' with hB | hB
    · simp [hA, hB] at h
    · have : q * B' ≥ 3 := by nlinarith
      omega
  · have : r * A' ≥ 3 := by nlinarith
    omega

/-- 奇 `q,r ≥ 5`（或一为 3 另一 ≥5 且不同）时
`4 ∉ qℕ+rℕ` 的够用形：`q,r ≥ 5`。 -/
theorem four_not_inSemigroup73 {q r : ℕ} (hq : 5 ≤ q)
    (hr : 5 ≤ r) : ¬ InSemigroup73 q r 4 := by
  rintro ⟨A', B', h⟩
  rcases Nat.eq_zero_or_pos A' with hA | hA
  · rcases Nat.eq_zero_or_pos B' with hB | hB
    · simp [hA, hB] at h
    · have : q * B' ≥ 5 := by nlinarith
      omega
  · have : r * A' ≥ 5 := by nlinarith
    omega

/-- `P < min q r`、`P > 0` ⇒ 不在 semigroup（旧小层定理形）。 -/
theorem not_inSemigroup73_of_lt {q r P : ℕ} (hP : 0 < P)
    (hq : P < q) (hr : P < r) : ¬ InSemigroup73 q r P := by
  rintro ⟨A', B', h⟩
  rcases Nat.eq_zero_or_pos A' with hA | hA
  · rcases Nat.eq_zero_or_pos B' with hB | hB
    · simp [hA, hB] at h; omega
    · have : q ≤ q * B' := Nat.le_mul_of_pos_right q hB
      omega
  · have : r ≤ r * A' := Nat.le_mul_of_pos_right r hA
    omega

/-- sole-generator 边界：`P = q < r` 的 semigroup 表示迫
`A' = 0, B' = 1`（纸稿 boundary：`A = 0` 的算术核）。 -/
theorem eq_of_inSemigroup73_eq_left {q r A' B' : ℕ}
    (hq : 0 < q) (hqr : q < r) (h : q = r * A' + q * B') :
    A' = 0 ∧ B' = 1 := by
  rcases Nat.eq_zero_or_pos A' with hA | hA
  · refine ⟨hA, ?_⟩
    rw [hA] at h
    simp at h
    have h2 : q * B' = q * 1 := by rw [← h]; ring
    exact Nat.mul_left_cancel hq h2
  · have : r ≤ r * A' := Nat.le_mul_of_pos_right r hA
    omega

/-! ## §2 aggregated-potential additive table 引理

行指标 `(α,u) : Fin Aq × Fin q`（`α` = literal q-parent，
`u` = child），列指标 `(β,v) : Fin Ar × Fin r`。`M` 是
actual aggregate count table（整数），`M = Tq·U + Tr·V`
是 q-oriented / r-oriented 分解（`U,V` 非负整数计数），
additive 是每个 parent block 内的相对加性。 -/

section Table73

variable {Aq Ar q r Tq Tr P : ℕ}
variable {M : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℤ}
variable {U V : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℕ}

/-- 行总 `R_i`。 -/
def rowTot73 (M : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℤ)
    (i : Fin Aq × Fin q) : ℤ := ∑ j, M i j

/-- 列总 `C_j`。 -/
def colTot73 (M : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℤ)
    (j : Fin Ar × Fin r) : ℤ := ∑ i, M i j

/-- **aggregated potentials 强形**（纸稿 step2–4）：
additive table + orientation 分解 + 行/列整除 + 总质量
⇒ `∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧ Tq*Tr ∣ A ∧ Tq*Tr ∣ B ∧
r*A + q*B = P*Tq*Tr`。局部势能可负，只用 global
min-row/min-col 聚合非负。 -/
theorem aggregated_potentials73
    (hq : 0 < q) (hr : 0 < r) (hTq : 0 < Tq) (hTr : 0 < Tr)
    (hcop_r : Nat.Coprime r Tq) (hcop_q : Nat.Coprime q Tr)
    (hcop_T : Nat.Coprime Tq Tr)
    (hadd : ∀ (α : Fin Aq) (β : Fin Ar) (u u' : Fin q)
      (v v' : Fin r),
      M (α, u) (β, v) + M (α, u') (β, v')
        = M (α, u) (β, v') + M (α, u') (β, v))
    (hdec : ∀ i j, M i j
      = (Tq : ℤ) * (U i j : ℤ) + (Tr : ℤ) * (V i j : ℤ))
    (hR : ∀ i, (Tq : ℤ) ∣ rowTot73 M i)
    (hC : ∀ j, (Tr : ℤ) ∣ colTot73 M j)
    (htot : ∑ i, ∑ j, M i j = (P : ℤ) * Tq * Tr) :
    ∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧ (Tq : ℤ) * Tr ∣ A
      ∧ (Tq : ℤ) * Tr ∣ B
      ∧ (r : ℤ) * A + (q : ℤ) * B = (P : ℤ) * Tq * Tr := by
  classical
  -- global min-row / min-col 基线
  have hqne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩
  have hrne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  choose u0 hu0 using fun α : Fin Aq =>
    Finset.exists_min_image Finset.univ
      (fun u : Fin q => rowTot73 M (α, u)) hqne
  choose v0 hv0 using fun β : Fin Ar =>
    Finset.exists_min_image Finset.univ
      (fun v : Fin r => colTot73 M (β, v)) hrne
  -- 基线交点与局部势能（可负）
  set c : Fin Aq → Fin Ar → ℤ :=
    fun α β => M (α, u0 α) (β, v0 β) with hc
  set a : (Fin Aq × Fin q) → Fin Ar → ℤ := fun i β =>
    (Tq : ℤ) * (U (i.1, u0 i.1) (β, v0 β) : ℤ)
      + M i (β, v0 β) - c i.1 β with ha
  set b : Fin Aq → (Fin Ar × Fin r) → ℤ := fun α j =>
    (Tr : ℤ) * (V (α, u0 α) (j.1, v0 j.1) : ℤ)
      + M (α, u0 α) j - c α j.1 with hb
  have hMab : ∀ (α : Fin Aq) (u : Fin q) (β : Fin Ar)
      (v : Fin r), M (α, u) (β, v) = a (α, u) β + b α (β, v) := by
    intro α u β v
    have h1 := hadd α β u (u0 α) v (v0 β)
    have h2 := hdec (α, u0 α) (β, v0 β)
    simp only [ha, hb, hc]
    linarith
  -- 聚合势能
  set Aagg : (Fin Aq × Fin q) → ℤ := fun i => ∑ β, a i β with hAagg
  set Bagg : (Fin Ar × Fin r) → ℤ := fun j => ∑ α, b α j with hBagg
  -- 行差公式：R(α,u) − R(α,u0α) = r · Σ_β (M(α,u)(β,v0β) − c)
  have hrowdiff : ∀ (α : Fin Aq) (u : Fin q),
      rowTot73 M (α, u) - rowTot73 M (α, u0 α)
        = (r : ℤ) * ∑ β, (M (α, u) (β, v0 β) - c α β) := by
    intro α u
    have hterm : ∀ (β : Fin Ar) (v : Fin r),
        M (α, u) (β, v) - M (α, u0 α) (β, v)
          = M (α, u) (β, v0 β) - c α β := by
      intro β v
      have h1 := hadd α β u (u0 α) v (v0 β)
      simp only [hc]
      linarith
    unfold rowTot73
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_congr rfl (fun v _ => hterm β v)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
  have hcoldiff : ∀ (β : Fin Ar) (v : Fin r),
      colTot73 M (β, v) - colTot73 M (β, v0 β)
        = (q : ℤ) * ∑ α, (M (α, u0 α) (β, v) - c α β) := by
    intro β v
    have hterm : ∀ (α : Fin Aq) (u : Fin q),
        M (α, u) (β, v) - M (α, u) (β, v0 β)
          = M (α, u0 α) (β, v) - c α β := by
      intro α u
      have h1 := hadd α β u (u0 α) v (v0 β)
      simp only [hc]
      linarith
    unfold colTot73
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_congr rfl (fun u _ => hterm α u)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
  -- Aagg 非负 + Tq 整除
  have hAagg_nonneg : ∀ i, 0 ≤ Aagg i := by
    intro ⟨α, u⟩
    have hmin : rowTot73 M (α, u0 α) ≤ rowTot73 M (α, u) :=
      (hu0 α).2 u (Finset.mem_univ u)
    have hsum : Aagg (α, u)
        = (Tq : ℤ) * ∑ β, (U (α, u0 α) (β, v0 β) : ℤ)
          + ∑ β, (M (α, u) (β, v0 β) - c α β) := by
      simp only [hAagg, ha]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro β _
      ring
    have hrA : (r : ℤ) * Aagg (α, u)
        = (r : ℤ) * ((Tq : ℤ)
            * ∑ β, (U (α, u0 α) (β, v0 β) : ℤ))
          + (rowTot73 M (α, u) - rowTot73 M (α, u0 α)) := by
      rw [hsum, hrowdiff α u]; ring
    have hnonneg : 0 ≤ (r : ℤ) * Aagg (α, u) := by
      rw [hrA]
      have h1 : (0 : ℤ) ≤ (r : ℤ) * ((Tq : ℤ)
          * ∑ β, (U (α, u0 α) (β, v0 β) : ℤ)) := by
        apply mul_nonneg (by exact_mod_cast hr.le)
        apply mul_nonneg (by exact_mod_cast hTq.le)
        exact Finset.sum_nonneg fun β _ => by positivity
      linarith
    exact nonneg_of_mul_nonneg_right hnonneg (by exact_mod_cast hr)
  have hAagg_dvd : ∀ i, (Tq : ℤ) ∣ Aagg i := by
    intro ⟨α, u⟩
    have hsum : Aagg (α, u)
        = (Tq : ℤ) * ∑ β, (U (α, u0 α) (β, v0 β) : ℤ)
          + ∑ β, (M (α, u) (β, v0 β) - c α β) := by
      simp only [hAagg, ha]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro β _
      ring
    rw [hsum]
    apply dvd_add (Dvd.intro _ rfl)
    -- Tq ∣ r · Σ(...) = 行差，coprime 消去
    have hdvd : (Tq : ℤ) ∣ (r : ℤ)
        * ∑ β, (M (α, u) (β, v0 β) - c α β) := by
      rw [← hrowdiff α u]
      exact dvd_sub (hR (α, u)) (hR (α, u0 α))
    have hcop : IsCoprime (r : ℤ) (Tq : ℤ) := by
      exact_mod_cast hcop_r.isCoprime
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have hBagg_nonneg : ∀ j, 0 ≤ Bagg j := by
    intro ⟨β, v⟩
    have hmin : colTot73 M (β, v0 β) ≤ colTot73 M (β, v) :=
      (hv0 β).2 v (Finset.mem_univ v)
    have hsum : Bagg (β, v)
        = (Tr : ℤ) * ∑ α, (V (α, u0 α) (β, v0 β) : ℤ)
          + ∑ α, (M (α, u0 α) (β, v) - c α β) := by
      simp only [hBagg, hb]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro α _
      ring
    have hqB : (q : ℤ) * Bagg (β, v)
        = (q : ℤ) * ((Tr : ℤ)
            * ∑ α, (V (α, u0 α) (β, v0 β) : ℤ))
          + (colTot73 M (β, v) - colTot73 M (β, v0 β)) := by
      rw [hsum, hcoldiff β v]; ring
    have hnonneg : 0 ≤ (q : ℤ) * Bagg (β, v) := by
      rw [hqB]
      have h1 : (0 : ℤ) ≤ (q : ℤ) * ((Tr : ℤ)
          * ∑ α, (V (α, u0 α) (β, v0 β) : ℤ)) := by
        apply mul_nonneg (by exact_mod_cast hq.le)
        apply mul_nonneg (by exact_mod_cast hTr.le)
        exact Finset.sum_nonneg fun α _ => by positivity
      linarith
    exact nonneg_of_mul_nonneg_right hnonneg (by exact_mod_cast hq)
  have hBagg_dvd : ∀ j, (Tr : ℤ) ∣ Bagg j := by
    intro ⟨β, v⟩
    have hsum : Bagg (β, v)
        = (Tr : ℤ) * ∑ α, (V (α, u0 α) (β, v0 β) : ℤ)
          + ∑ α, (M (α, u0 α) (β, v) - c α β) := by
      simp only [hBagg, hb]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro α _
      ring
    rw [hsum]
    apply dvd_add (Dvd.intro _ rfl)
    have hdvd : (Tr : ℤ) ∣ (q : ℤ)
        * ∑ α, (M (α, u0 α) (β, v) - c α β) := by
      rw [← hcoldiff β v]
      exact dvd_sub (hC (β, v)) (hC (β, v0 β))
    have hcop : IsCoprime (q : ℤ) (Tr : ℤ) := by
      exact_mod_cast hcop_q.isCoprime
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  -- 总聚合
  set A : ℤ := ∑ i, Aagg i with hA
  set B : ℤ := ∑ j, Bagg j with hB
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg fun i _ => hAagg_nonneg i
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg fun j _ => hBagg_nonneg j
  have hA_dvd_Tq : (Tq : ℤ) ∣ A :=
    Finset.dvd_sum fun i _ => hAagg_dvd i
  have hB_dvd_Tr : (Tr : ℤ) ∣ B :=
    Finset.dvd_sum fun j _ => hBagg_dvd j
  -- 列总公式：C(β,v) = (Σ_i a i β) + q·Bagg(β,v)
  have hcol : ∀ (β : Fin Ar) (v : Fin r),
      colTot73 M (β, v)
        = (∑ i, a i β) + (q : ℤ) * Bagg (β, v) := by
    intro β v
    have step1 : colTot73 M (β, v)
        = ∑ α, ∑ u, (a (α, u) β + b α (β, v)) := by
      unfold colTot73
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun u _ => hMab α u β v
    rw [step1, Fintype.sum_prod_type (fun i => a i β)]
    simp only [hBagg, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_const, Finset.card_univ]
  -- 行总公式：R(α,u) = r·Aagg(α,u) + Σ_j b α j
  have hrow : ∀ (α : Fin Aq) (u : Fin q),
      rowTot73 M (α, u)
        = (r : ℤ) * Aagg (α, u) + ∑ j, b α j := by
    intro α u
    have step1 : rowTot73 M (α, u)
        = ∑ β, ∑ v, (a (α, u) β + b α (β, v)) := by
      unfold rowTot73
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun v _ => hMab α u β v
    rw [step1, Fintype.sum_prod_type (fun j => b α j)]
    simp only [hAagg, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_const, Finset.card_univ]
  -- 交叉整除：Tr ∣ A
  have hA_dvd_Tr : (Tr : ℤ) ∣ A := by
    have hAβ : ∀ β : Fin Ar, (Tr : ℤ) ∣ ∑ i, a i β := by
      intro β
      obtain ⟨v⟩ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      have hd : (Tr : ℤ) ∣ colTot73 M (β, v)
          - (q : ℤ) * Bagg (β, v) :=
        dvd_sub (hC (β, v))
          (Dvd.dvd.mul_left (hBagg_dvd (β, v)) _)
      rwa [hcol β v, add_sub_cancel_right] at hd
    have hAeq : A = ∑ β, ∑ i, a i β := by
      simp only [hA, hAagg]
      exact Finset.sum_comm
    rw [hAeq]
    exact Finset.dvd_sum fun β _ => hAβ β
  -- 交叉整除：Tq ∣ B
  have hB_dvd_Tq : (Tq : ℤ) ∣ B := by
    have hBα : ∀ α : Fin Aq, (Tq : ℤ) ∣ ∑ j, b α j := by
      intro α
      obtain ⟨u⟩ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      have hd : (Tq : ℤ) ∣ rowTot73 M (α, u)
          - (r : ℤ) * Aagg (α, u) :=
        dvd_sub (hR (α, u))
          (Dvd.dvd.mul_left (hAagg_dvd (α, u)) _)
      rwa [hrow α u, add_sub_cancel_left] at hd
    have hBeq : B = ∑ α, ∑ j, b α j := by
      simp only [hB, hBagg]
      exact Finset.sum_comm
    rw [hBeq]
    exact Finset.dvd_sum fun α _ => hBα α
  -- 总质量：Σ M = rA + qB
  have htotal : ∑ i, ∑ j, M i j = (r : ℤ) * A + (q : ℤ) * B := by
    have step : ∑ i, ∑ j, M i j
        = ∑ α, ∑ u, ((r : ℤ) * Aagg (α, u) + ∑ j, b α j) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro u _
      exact hrow α u
    rw [step]
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [hA, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.mul_sum]
    · have hBeq : B = ∑ α, ∑ j, b α j := by
        simp only [hB, hBagg]
        exact Finset.sum_comm
      rw [hBeq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      simp [Finset.sum_const, Finset.card_univ]
  refine ⟨A, B, hA_nonneg, hB_nonneg, ?_, ?_, ?_⟩
  · exact IsCoprime.mul_dvd
      (by exact_mod_cast hcop_T.isCoprime) hA_dvd_Tq hA_dvd_Tr
  · exact IsCoprime.mul_dvd
      (by exact_mod_cast hcop_T.isCoprime) hB_dvd_Tq hB_dvd_Tr
  · rw [← htotal, htot]

/-- **semigroup 结论**（纸稿主定理的表层）：additive table
数据 ⇒ `P ∈ qℕ + rℕ`。 -/
theorem inSemigroup73_of_table
    (hq : 0 < q) (hr : 0 < r) (hTq : 0 < Tq) (hTr : 0 < Tr)
    (hcop_r : Nat.Coprime r Tq) (hcop_q : Nat.Coprime q Tr)
    (hcop_T : Nat.Coprime Tq Tr)
    (hadd : ∀ (α : Fin Aq) (β : Fin Ar) (u u' : Fin q)
      (v v' : Fin r),
      M (α, u) (β, v) + M (α, u') (β, v')
        = M (α, u) (β, v') + M (α, u') (β, v))
    (hdec : ∀ i j, M i j
      = (Tq : ℤ) * (U i j : ℤ) + (Tr : ℤ) * (V i j : ℤ))
    (hR : ∀ i, (Tq : ℤ) ∣ rowTot73 M i)
    (hC : ∀ j, (Tr : ℤ) ∣ colTot73 M j)
    (htot : ∑ i, ∑ j, M i j = (P : ℤ) * Tq * Tr) :
    InSemigroup73 q r P := by
  obtain ⟨A, B, hA0, hB0, hAdvd, hBdvd, heq⟩ :=
    aggregated_potentials73 hq hr hTq hTr hcop_r hcop_q
      hcop_T hadd hdec hR hC htot
  obtain ⟨Aint, hAint⟩ := hAdvd
  obtain ⟨Bint, hBint⟩ := hBdvd
  have hTT : (0 : ℤ) < (Tq : ℤ) * Tr := by positivity
  have hAint0 : 0 ≤ Aint := by
    by_contra h
    push Not at h
    have : A < 0 := by
      rw [hAint]
      exact mul_neg_of_pos_of_neg hTT h
    linarith
  have hBint0 : 0 ≤ Bint := by
    by_contra h
    push Not at h
    have : B < 0 := by
      rw [hBint]
      exact mul_neg_of_pos_of_neg hTT h
    linarith
  refine ⟨Aint.toNat, Bint.toNat, ?_⟩
  have heq' : ((r * Aint.toNat + q * Bint.toNat : ℕ) : ℤ)
      = (P : ℤ) := by
    have h1 : (r : ℤ) * ((Tq : ℤ) * Tr * Aint)
        + (q : ℤ) * ((Tq : ℤ) * Tr * Bint)
        = (P : ℤ) * ((Tq : ℤ) * Tr) := by
      rw [hAint, hBint] at heq
      linarith [heq]
    have h2 : ((Tq : ℤ) * Tr)
        * ((r : ℤ) * Aint + (q : ℤ) * Bint)
        = ((Tq : ℤ) * Tr) * (P : ℤ) := by linarith [h1]
    have h3 : (r : ℤ) * Aint + (q : ℤ) * Bint = (P : ℤ) :=
      mul_left_cancel₀ hTT.ne' h2
    push_cast
    rw [Int.toNat_of_nonneg hAint0, Int.toNat_of_nonneg hBint0]
    exact h3
  exact_mod_cast heq'.symm

end Table73

/-! ## §3 common CM layers 的 projected sum：exact pure lists -/

section Layers73

variable {q r s b c P K : ℕ} [NeZero q] [NeZero r] [NeZero s]
variable [NeZero (q ^ b)] [NeZero (r ^ c)]
variable {X : Fin P → Finset (CRTBox.Crt q r s b c 0)}

/-- projected sum 的轴 mask：`μ` 在轴 `i` 的投影 mask 和。 -/
noncomputable def muMask73 (X : Fin P → Finset (CRTBox.Crt q r s b c 0))
    (i : Fin 3) : Polynomial ℤ :=
  ∑ t, axisMask (X t) i

/-- projected sum 的 Fourier 和 `μ̂(ξ) = Σ_t Â_t(ξ)`。 -/
noncomputable def muFourier73
    (X : Fin P → Finset (CRTBox.Crt q r s b c 0))
    (ξ : CRTBox.Crt q r s b c 0) : ℂ :=
  ∑ t, fourier (X t) ξ

/-- **exact pure list（单轴）**：`P` 层 common selected list
`E`（轴 `i`、素数 `w`）、每层基数 `K = w^|E|·m`、
`w ∤ P`、`w ∤ m`（互素形）⇒ projected sum 的纯 mark
恰为 `E`：`Φ_{w^h} ∣ μMask ⟺ h ∈ E`（`h ≥ 1`）。
gain 排除经 distinct cyclotomic 相对互素乘积整除 +
eval1 估值（纸稿 step5 纯侧）。 -/
theorem muMask_pure_exact73 {i : Fin 3} {E : Finset ℕ}
    {w m : ℕ} (hw : w.Prime)
    (haxis : CRTBox.axes q r s i = w) (hP : 0 < P)
    (hsel : ∀ t, sel65 (X t) i = E)
    (hcard : ∀ t, (X t).card = K) (hK : K = w ^ E.card * m)
    (hcopP : Nat.Coprime w P) (hcopm : Nat.Coprime w m)
    {h : ℕ} (hh : 1 ≤ h) :
    Polynomial.cyclotomic (w ^ h) ℤ ∣ muMask73 X i ↔ h ∈ E := by
  classical
  have hE1 : ∀ e ∈ E, 1 ≤ e := by
    intro e he
    have ht : e ∈ sel65 (X ⟨0, hP⟩) i := by rw [hsel]; exact he
    exact (mem_sel65.mp ht).1
  have hdvd_of_mem : ∀ e ∈ E,
      Polynomial.cyclotomic (w ^ e) ℤ ∣ muMask73 X i := by
    intro e he
    unfold muMask73
    apply Finset.dvd_sum
    intro t _
    have hte : e ∈ sel65 (X t) i := by rw [hsel]; exact he
    have hPure := (mem_sel65.mp hte).2.2
    have hd := (cyclotomic_dvd_axisMask_iff_pureZero
      (X := X t) (i := i) (k := e) (hE1 e he)).mpr hPure
    rwa [haxis] at hd
  constructor
  · intro hdvd
    by_contra hnot
    -- ∏_{e ∈ insert h E} Φ_{w^e} ∣ μMask
    have hprod : (∏ e ∈ insert h E,
        Polynomial.cyclotomic (w ^ e) ℤ) ∣ muMask73 X i := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro a ha b' hb' hab
        have ha1 : 1 ≤ a := by
          rcases Finset.mem_insert.mp ha with rfl | haE
          · exact hh
          · exact hE1 a haE
        have hb1 : 1 ≤ b' := by
          rcases Finset.mem_insert.mp hb' with rfl | hbE
          · exact hh
          · exact hE1 b' hbE
        apply SupportTiling.cyclotomic_isRelPrime_int
          (pow_pos hw.pos a) (pow_pos hw.pos b')
        intro heq
        exact hab (Nat.pow_right_injective hw.two_le heq)
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heE
        · exact hdvd
        · exact hdvd_of_mem e heE
    obtain ⟨F, hF⟩ := hprod
    have heval := congrArg (fun f : Polynomial ℤ => f.eval 1) hF
    have hleft : (∏ e ∈ insert h E,
        Polynomial.cyclotomic (w ^ e) ℤ).eval 1
        = (w : ℤ) ^ (E.card + 1) := by
      rw [Polynomial.eval_prod]
      have hterm : ∀ e ∈ insert h E,
          (Polynomial.cyclotomic (w ^ e) ℤ).eval 1 = (w : ℤ) := by
        intro e he
        have he1 : 1 ≤ e := by
          rcases Finset.mem_insert.mp he with rfl | heE
          · exact hh
          · exact hE1 e heE
        exact_mod_cast eval_one_cyclotomic_prime_pow' hw he1
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_insert_of_notMem hnot]
    have hright : (muMask73 X i).eval 1 = (P : ℤ) * K := by
      simp [muMask73, Polynomial.eval_finsetSum, axisMask_eval_one,
        hcard, Finset.sum_const, Finset.card_univ]
    rw [hright, Polynomial.eval_mul, hleft] at heval
    -- w^(|E|+1) ∣ P·K in ℤ ⇒ w ∣ P·m in ℕ，矛盾
    have hdvd_nat : w ^ (E.card + 1) ∣ P * K := by
      have h1 : ((w ^ (E.card + 1) : ℕ) : ℤ) ∣ ((P * K : ℕ) : ℤ) := by
        push_cast
        exact ⟨F.eval 1, heval⟩
      exact_mod_cast h1
    rw [hK] at hdvd_nat
    have hdvd_w : w ∣ P * m := by
      apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hw.pos E.card)
      have he1 : w ^ E.card * w = w ^ (E.card + 1) := by
        rw [pow_succ]
      have he2 : w ^ E.card * (P * m) = P * (w ^ E.card * m) := by
        ring
      rw [he1, he2]
      exact hdvd_nat
    rcases (hw.dvd_mul.mp hdvd_w) with h1 | h1
    · exact hw.ne_one (hcopP.eq_one_of_dvd h1)
    · exact hw.ne_one (hcopm.eq_one_of_dvd h1)
  · intro he
    exact hdvd_of_mem h he

/-! ## §4 no both-unmarked + orthogonal row common CM

actual layer conditioning（纸稿 step1：selected-code context
中 rook orientation + suffix invariance 给 additive table
数据）以显式假设 `hcond` 呈现，不打包 supply Prop。
在此输入下 §2 表引理真证 no both-unmarked；orthogonal
row 经 cover ⇒ common `dBox65` OR/TilesWith + CM。 -/

/-- **no both-unmarked**（条件真证）：`P` 在 semigroup 外
+ actual layer conditioning（both-unmarked 零点 ⇒ §2
additive table 数据，显式假设）⇒ `μ̂` 在 both-unmarked
mixed conductor 处不消失。 -/
theorem muFourier_ne_zero_both_unmarked73
    {Eq Er : Finset ℕ}
    (hPoutside : ¬ InSemigroup73 q r P)
    (hcond : ∀ (h k : ℕ) (ξ : CRTBox.Crt q r s b c 0),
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
          ∧ (∑ i, ∑ j, M i j = (P : ℤ) * Tq * Tr))
    {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hhE : h ∉ Eq) (hkE : k ∉ Er)
    {ξ : CRTBox.Crt q r s b c 0}
    (hξ1 : addOrderOf ξ.1 = q ^ h)
    (hξ2 : addOrderOf ξ.2.1 = r ^ k) :
    muFourier73 X ξ ≠ 0 := by
  intro hzero
  obtain ⟨Aq, Ar, Tq, Tr, M, U, V, hTq, hTr, hcop_r, hcop_q,
    hcop_T, hadd, hdec, hR, hC, htot⟩ :=
    hcond h k ξ hh hk hhE hkE hξ1 hξ2 hzero
  have hq0 : 0 < q := NeZero.pos q
  have hr0 : 0 < r := NeZero.pos r
  exact hPoutside (inSemigroup73_of_table hq0 hr0 hTq hTr
    hcop_r hcop_q hcop_T hadd hdec hR hC htot)

/-- 纯轴 Fourier 非消失桥（轴 0）：`ξ` 纯第一轴、阶
`q^h`（`h ≥ 1`）、`Φ_{q^h} ∤ μMask` ⇒ `μ̂(ξ) ≠ 0`。 -/
theorem muFourier_pure_fst_ne_zero73 (hq : q.Prime)
    {h : ℕ} (hh : 1 ≤ h)
    {ξ : CRTBox.Crt q r s b c 0}
    (hξ2 : ξ.2.1 = 0) (hξ3 : ξ.2.2 = 0)
    (hord : addOrderOf ξ.1 = q ^ h)
    (hnot : ¬ Polynomial.cyclotomic (q ^ h) ℤ
      ∣ muMask73 X 0) :
    muFourier73 X ξ ≠ 0 := by
  intro hzero
  apply hnot
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar ξ.1) (q ^ h) := by
    have h1 := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder ξ.1
    rwa [hord] at h1
  have hhn : 0 < q ^ h := pow_pos hq.pos h
  rw [Polynomial.cyclotomic_eq_minpoly hζ hhn,
    ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hhn)]
  -- aeval ζ μMask = μ̂(ξ) = 0
  have heval : Polynomial.aeval (ZMod.stdAddChar ξ.1)
      (muMask73 X 0) = muFourier73 X ξ := by
    unfold muMask73 muFourier73
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold axisMask ReverseDirection.fourier
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Polynomial.aeval_X, map_pow]
    unfold productChar
    rw [hξ2, hξ3]
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    have hx : ((CRTBox.equiv q r s b c 0 x 0).val : ℕ)
        = x.1.val := rfl
    rw [hx]
    rw [nsmul_eq_mul]
    congr 1
    simp
  rw [heval, hzero]

/-- 纯轴 Fourier 非消失桥（轴 1）：镜像。 -/
theorem muFourier_pure_snd_ne_zero73 (hr : r.Prime)
    {k : ℕ} (hk : 1 ≤ k)
    {ξ : CRTBox.Crt q r s b c 0}
    (hξ1 : ξ.1 = 0) (hξ3 : ξ.2.2 = 0)
    (hord : addOrderOf ξ.2.1 = r ^ k)
    (hnot : ¬ Polynomial.cyclotomic (r ^ k) ℤ
      ∣ muMask73 X 1) :
    muFourier73 X ξ ≠ 0 := by
  intro hzero
  apply hnot
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar ξ.2.1) (r ^ k) := by
    have h1 := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder ξ.2.1
    rwa [hord] at h1
  have hhn : 0 < r ^ k := pow_pos hr.pos k
  rw [Polynomial.cyclotomic_eq_minpoly hζ hhn,
    ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hhn)]
  have heval : Polynomial.aeval (ZMod.stdAddChar ξ.2.1)
      (muMask73 X 1) = muFourier73 X ξ := by
    unfold muMask73 muFourier73
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold axisMask ReverseDirection.fourier
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Polynomial.aeval_X, map_pow]
    unfold productChar
    rw [hξ1, hξ3]
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul,
      mul_one]
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    have hx : ((CRTBox.equiv q r s b c 0 x 1).val : ℕ)
        = x.2.1.val := rfl
    rw [hx]
    rw [nsmul_eq_mul]
    congr 1
    simp
  rw [heval, hzero]


/-- **cover ⇒ OR**：mate-cover 的 `B` 与 canonical
`dBox65 Y` difference-avoiding（无基数假设；界的来源）。 -/
theorem or68_dBox65_of_mateCover73 (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime)
    {Y B : Finset (CRTBox.Crt q r s b c 0)}
    (hcover : MateCover65 Y B) : OR68 B (dBox65 Y) := by
  classical
  have haxis : ∀ (w e : ℕ) (hw : w.Prime) (L : Finset ℕ),
      (∀ α ∈ L, 1 ≤ α ∧ α ≤ e) →
      ∀ {u u' v v' : ZMod (w ^ e)},
        v ∈ axisBox65 w e (Finset.Icc 1 e \ L) →
        v' ∈ axisBox65 w e (Finset.Icc 1 e \ L) →
        ∀ {α : ℕ}, α ∈ L → addOrderOf (u' - u) = w ^ α →
          u - u' = v' - v → False := by
    intro w e hw L hL u u' v v' hv hv' α hα hord hdiff
    obtain ⟨γ, hγ, hordγ⟩ := axisBox65_sub_addOrderOf hw
      (fun δ hδ => Finset.mem_Icc.mp
        (Finset.mem_sdiff.mp hδ).1) hv' hv
    have hord' : addOrderOf (u' - u) = w ^ γ := by
      have h1 : u' - u = -(v' - v) := by
        rw [← hdiff]; abel
      rw [h1, addOrderOf_neg, hordγ]
    have hαγ : α = γ :=
      Nat.pow_right_injective hw.two_le (hord.symm.trans hord')
    rcases hγ with hγ0 | hγmem
    · have hα1 := (hL α hα).1
      omega
    · exact (Finset.mem_sdiff.mp hγmem).2 (hαγ ▸ hα)
  rw [or68_iff_diff]
  intro x hx x' hx' y hy y' hy' hdiff
  by_contra hne
  simp only [dBox65, Finset.mem_product] at hy hy'
  have hunsel0 : unsel65 Y 0 = Finset.Icc 1 b \ sel65 Y 0 := rfl
  have hunsel1 : unsel65 Y 1 = Finset.Icc 1 c \ sel65 Y 1 := rfl
  have hunsel2 : unsel65 Y 2 = Finset.Icc 1 0 \ sel65 Y 2 := rfl
  rcases hcover x hx x' hx' hne with
    ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, hord⟩
  · exact haxis q b hq (sel65 Y 0)
      (fun δ hδ => by
        have h1 := sel65_bounds Y 0 δ hδ
        simpa [CRTBox.axes] using h1)
      (hunsel0 ▸ hy.1) (hunsel0 ▸ hy'.1) hα hord
      (congrArg Prod.fst hdiff)
  · exact haxis r c hr (sel65 Y 1)
      (fun δ hδ => by
        have h1 := sel65_bounds Y 1 δ hδ
        simpa [CRTBox.axes] using h1)
      (hunsel1 ▸ hy.2.1) (hunsel1 ▸ hy'.2.1) hβ hord
      (congrArg (fun z => z.2.1) hdiff)
  · exact haxis s 0 hs (sel65 Y 2)
      (fun δ hδ => by
        have h1 := sel65_bounds Y 2 δ hδ
        simpa [CRTBox.axes] using h1)
      (hunsel2 ▸ hy.2.2) (hunsel2 ▸ hy'.2.2) hγ hord
      (congrArg (fun z => z.2.2) hdiff)

/-- **orthogonal row 界**（条件真证）：common CM layers
+ `P` 在 semigroup 外且与 `q,r` 互素 + actual layer
conditioning（显式 `hcond`）⇒ 任意 orthogonal row set
`B` 满足 cover、common `dBox65` OR、`|B| ≤ K`。
无 unit origin 假设。 -/
theorem orthogonal_row_bound73
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r)
    {Eq Er : Finset ℕ} (hP : 0 < P)
    (hsel0 : ∀ t, sel65 (X t) 0 = Eq)
    (hsel1 : ∀ t, sel65 (X t) 1 = Er)
    (hcard : ∀ t, (X t).card = K)
    (hK : K = q ^ Eq.card * r ^ Er.card)
    (hcopPq : Nat.Coprime q P) (hcopPr : Nat.Coprime r P)
    (hPoutside : ¬ InSemigroup73 q r P)
    (hcond : ∀ (h k : ℕ) (ξ : CRTBox.Crt q r s b c 0),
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
          ∧ (∑ i, ∑ j, M i j = (P : ℤ) * Tq * Tr))
    {B : Finset (CRTBox.Crt q r s b c 0)}
    (horth : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      muFourier73 X (x' - x) = 0) :
    MateCover65 (X ⟨0, hP⟩) B
      ∧ OR68 B (dBox65 (X ⟨0, hP⟩)) ∧ B.card ≤ K := by
  classical
  have hcover : MateCover65 (X ⟨0, hP⟩) B := by
    intro x hx x' hx' hne
    set ξ := x' - x with hξdef
    have hdvd0 : addOrderOf ξ.1 ∣ q ^ b := by
      have h1 := addOrderOf_dvd_card (x := ξ.1)
      rwa [ZMod.card (q ^ b)] at h1
    have hdvd1 : addOrderOf ξ.2.1 ∣ r ^ c := by
      have h1 := addOrderOf_dvd_card (x := ξ.2.1)
      rwa [ZMod.card (r ^ c)] at h1
    obtain ⟨h, -, hhord⟩ := (Nat.dvd_prime_pow hq).mp hdvd0
    obtain ⟨k, -, hkord⟩ := (Nat.dvd_prime_pow hr).mp hdvd1
    by_cases hhE : h ∈ Eq
    · exact Or.inl ⟨h, by rw [hsel0]; exact hhE, hhord⟩
    by_cases hkE : k ∈ Er
    · exact Or.inr (Or.inl ⟨k, by rw [hsel1]; exact hkE, hkord⟩)
    exfalso
    have hzero : muFourier73 X ξ = 0 := horth x hx x' hx' hne
    haveI : Subsingleton (ZMod (s ^ 0)) := by
      rw [pow_zero]; infer_instance
    have hξ3 : ξ.2.2 = 0 := Subsingleton.elim _ _
    rcases Nat.eq_zero_or_pos h with hh0 | hhpos
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · -- ξ = 0，矛盾
        have hξ1 : ξ.1 = 0 := by
          apply AddMonoid.addOrderOf_eq_one_iff.mp
          rw [hhord, hh0]; simp
        have hξ2 : ξ.2.1 = 0 := by
          apply AddMonoid.addOrderOf_eq_one_iff.mp
          rw [hkord, hk0]; simp
        have hξ0 : ξ = 0 := Prod.ext hξ1 (Prod.ext hξ2 hξ3)
        exact hne (sub_eq_zero.mp hξ0).symm
      · -- 纯 r 轴：exact pure list 排除
        have hξ1 : ξ.1 = 0 := by
          apply AddMonoid.addOrderOf_eq_one_iff.mp
          rw [hhord, hh0]; simp
        have hnot : ¬ Polynomial.cyclotomic (r ^ k) ℤ
            ∣ muMask73 X 1 := by
          intro hd
          apply hkE
          apply (muMask_pure_exact73 hr
            (i := 1) (E := Er) (w := r)
            (m := q ^ Eq.card) (by simp [CRTBox.axes]) hP
            hsel1 hcard (by rw [hK]; ring) hcopPr
            (((Nat.coprime_primes hr hq).mpr
              (Ne.symm hqr)).pow_right _) hkpos).mp hd
        exact muFourier_pure_snd_ne_zero73 hr hkpos hξ1 hξ3
          hkord hnot hzero
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · -- 纯 q 轴
        have hξ2 : ξ.2.1 = 0 := by
          apply AddMonoid.addOrderOf_eq_one_iff.mp
          rw [hkord, hk0]; simp
        have hnot : ¬ Polynomial.cyclotomic (q ^ h) ℤ
            ∣ muMask73 X 0 := by
          intro hd
          apply hhE
          apply (muMask_pure_exact73 hq
            (i := 0) (E := Eq) (w := q)
            (m := r ^ Er.card) (by simp [CRTBox.axes]) hP
            hsel0 hcard hK hcopPq
            (((Nat.coprime_primes hq hr).mpr hqr).pow_right _)
            hhpos).mp hd
        exact muFourier_pure_fst_ne_zero73 hq hhpos hξ2 hξ3
          hhord hnot hzero
      · -- both-unmarked：semigroup 排除
        exact muFourier_ne_zero_both_unmarked73 hPoutside
          hcond hhpos hkpos hhE hkE hhord hkord hzero
  have hOR : OR68 B (dBox65 (X ⟨0, hP⟩)) :=
    or68_dBox65_of_mateCover73 hq hr hs hcover
  refine ⟨hcover, hOR, ?_⟩
  have hle := or68_card_mul_le hOR
  rw [dBox65_card hq hr hs] at hle
  have hsel0' : sel65 (X ⟨0, hP⟩) 0 = Eq := hsel0 _
  have hsel1' : sel65 (X ⟨0, hP⟩) 1 = Er := hsel1 _
  rw [hsel0', hsel1'] at hle
  have hEqb : Eq.card ≤ b := by
    have h1 := sel65_card_le (X ⟨0, hP⟩) 0
    rw [hsel0'] at h1
    simpa [CRTBox.axes] using h1
  have hErc : Er.card ≤ c := by
    have h1 := sel65_card_le (X ⟨0, hP⟩) 1
    rw [hsel1'] at h1
    simpa [CRTBox.axes] using h1
  have hgroup : Fintype.card (CRTBox.Crt q r s b c 0)
      = q ^ b * r ^ c := by
    simp [CRTBox.Crt, Fintype.card_prod, ZMod.card]
  rw [hgroup] at hle
  -- 消去正因子 q^(b-|Eq|)·r^(c-|Er|)
  have hfactor : 0 < q ^ (b - Eq.card) * r ^ (c - Er.card) :=
    Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)
  apply Nat.le_of_mul_le_mul_right _ hfactor
  have heq1 : K * (q ^ (b - Eq.card) * r ^ (c - Er.card))
      = q ^ b * r ^ c := by
    have e1 : q ^ Eq.card * q ^ (b - Eq.card) = q ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' hEqb]
    have e2 : r ^ Er.card * r ^ (c - Er.card) = r ^ c := by
      rw [← pow_add, Nat.add_sub_cancel' hErc]
    calc K * (q ^ (b - Eq.card) * r ^ (c - Er.card))
        = (q ^ Eq.card * q ^ (b - Eq.card))
          * (r ^ Er.card * r ^ (c - Er.card)) := by
          rw [hK]; ring
      _ = q ^ b * r ^ c := by rw [e1, e2]
  have heq2 : B.card * (q ^ (b - Eq.card) * r ^ (c - Er.card))
      = B.card * (q ^ (b - Eq.card) * r ^ (c - Er.card)
        * s ^ (0 - (sel65 (X ⟨0, hP⟩) 2).card)) := by
    simp
  rw [heq2, heq1]
  exact hle

/-- **`K`-point orthogonal row common CM**（条件真证）：
界定理 + `|B| = K` ⇒ common `dBox65` OR/TilesWith、
`B` 自身 CM。 -/
theorem orthogonal_row_common_cm73
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {Eq Er : Finset ℕ} (hP : 0 < P)
    (hsel0 : ∀ t, sel65 (X t) 0 = Eq)
    (hsel1 : ∀ t, sel65 (X t) 1 = Er)
    (hcard : ∀ t, (X t).card = K)
    (hK : K = q ^ Eq.card * r ^ Er.card)
    (hcopPq : Nat.Coprime q P) (hcopPr : Nat.Coprime r P)
    (hPoutside : ¬ InSemigroup73 q r P)
    (hcond : ∀ (h k : ℕ) (ξ : CRTBox.Crt q r s b c 0),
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
          ∧ (∑ i, ∑ j, M i j = (P : ℤ) * Tq * Tr))
    {B : Finset (CRTBox.Crt q r s b c 0)}
    (hBcard : B.card = K)
    (horth : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      muFourier73 X (x' - x) = 0) :
    MateCover65 (X ⟨0, hP⟩) B
      ∧ OR68 B (dBox65 (X ⟨0, hP⟩))
      ∧ TilesWith B ↑(dBox65 (X ⟨0, hP⟩)) ∧ CM65 B := by
  obtain ⟨hcover, hOR, -⟩ := orthogonal_row_bound73 hq hr hs
    hqr hP hsel0 hsel1 hcard hK hcopPq hcopPr hPoutside
    hcond horth
  have htiles : TilesWith B ↑(dBox65 (X ⟨0, hP⟩)) := by
    apply tilesWith_dBox65_of_mateCover hq hr hs _ hcover
    rw [hBcard, hK, hsel0, hsel1]
    have hsel2 : (sel65 (X ⟨0, hP⟩) 2).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro γ hγ
      have h1 := sel65_bounds (X ⟨0, hP⟩) 2 γ hγ
      have h2 : γ ≤ 0 := by simpa [CRTBox.axes] using h1.2
      omega
    rw [hsel2]
    simp
  exact ⟨hcover, hOR, htiles,
    cm65_of_tiles hq hr hs hqr hqs hrs ⟨_, htiles⟩⟩

end Layers73

/-! ## §5 binary exponent1 exhausted：all slices cardinal
`qr` + common OR

`P = 2`、横向 `q,r` 奇素数、square 指数。actual common
CM layers 已供给（`X` 两层同 list、每层 `qr`）+
conditioning 显式输入下，orthogonal slices 各 `≤ qr`、
总 `2qr` ⇒ 每片恰 `qr`（hquota 形等号）+ common
`dBox65` OR/TilesWith/CM（horEven 形，`D` 为 canonical
digitbox；`compD68 ε` 形需 slice 为 layer 之 mate 的
额外识别，见文末登记）。不宣称 horEven/hquota 本体闭合。 -/

section Binary73

variable {q r : ℕ} [NeZero q] [NeZero r]
variable {X : Fin 2 → Finset (CRTBox.Crt q r 2 2 2 0)}

theorem binary_exhausted_slices73
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {Eq Er : Finset ℕ}
    (hsel0 : ∀ t, sel65 (X t) 0 = Eq)
    (hsel1 : ∀ t, sel65 (X t) 1 = Er)
    (hEqcard : Eq.card = 1) (hErcard : Er.card = 1)
    (hcard : ∀ t, (X t).card = q * r)
    (hcond : ∀ (h k : ℕ) (ξ : CRTBox.Crt q r 2 2 2 0),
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
          ∧ (∑ i, ∑ j, M i j = (2 : ℤ) * Tq * Tr))
    {B : ZMod 2 → Finset (CRTBox.Crt q r 2 2 2 0)}
    (horth : ∀ j, ∀ x ∈ B j, ∀ x' ∈ B j, x ≠ x' →
      muFourier73 X (x' - x) = 0)
    (htotal : (B 0).card + (B 1).card = 2 * (q * r)) :
    ∀ j : ZMod 2, (B j).card = q * r
      ∧ OR68 (B j) (dBox65 (X ⟨0, by norm_num⟩))
      ∧ TilesWith (B j) ↑(dBox65 (X ⟨0, by norm_num⟩))
      ∧ CM65 (B j) := by
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  have houtside : ¬ InSemigroup73 q r 2 :=
    two_not_inSemigroup73 hq3 hr3
  have hK : q * r = q ^ Eq.card * r ^ Er.card := by
    rw [hEqcard, hErcard]; simp
  have hbound : ∀ j : ZMod 2, (B j).card ≤ q * r := by
    intro j
    exact (orthogonal_row_bound73 hq hr (by norm_num) hqr
      (P := 2) (K := q * r) (by norm_num) hsel0 hsel1
      hcard hK
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
      ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
      houtside hcond (horth j)).2.2
  have hcardj : ∀ j : ZMod 2, (B j).card = q * r := by
    intro j
    have hj : j = 0 ∨ j = 1 := by
      have hdec : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
      exact hdec j
    have hb0 := hbound 0
    have hb1 := hbound 1
    rcases hj with rfl | rfl <;> omega
  intro j
  obtain ⟨-, hOR, htiles, hCM⟩ :=
    orthogonal_row_common_cm73 hq hr (by norm_num) hqr hq2
      hr2 (P := 2) (K := q * r) (by norm_num) hsel0 hsel1
      hcard hK
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
      ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
      houtside hcond (hcardj j) (horth j)
  exact ⟨hcardj j, hOR, htiles, hCM⟩

end Binary73

/-! ## §6 回归例真调用 -/

/-- 回归：表引理数值例 `q=2,r=3,Tq=2,Tr=3,P=5`，
`M` 行偏移 `(0,2)` + 列 `(2,5,5)`（additive、行总偶、列总 3 倍数、
总质量 `30 = 5·2·3`）⇒ `5 ∈ 2ℕ+3ℕ` 真调用。 -/
example : InSemigroup73 2 3 5 := by
  apply inSemigroup73_of_table (Aq := 1) (Ar := 1)
    (q := 2) (r := 3) (Tq := 2) (Tr := 3) (P := 5)
    (M := fun i j => (if i.2.val = 1 then 2 else 0)
      + (if j.2.val = 0 then 2 else 5))
    (U := fun i _ => if i.2.val = 1 then 2 else 1)
    (V := fun _ j => if j.2.val = 0 then 0 else 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide
  · decide
  · decide

/-- 回归：`2 ∉ 3ℕ+5ℕ`、`4 ∉ 5ℕ+7ℕ`、`5 = 3+2` 表示。 -/
example : ¬ InSemigroup73 3 5 2 ∧ ¬ InSemigroup73 5 7 4
    ∧ InSemigroup73 2 3 5 :=
  ⟨two_not_inSemigroup73 (by norm_num) (by norm_num),
    four_not_inSemigroup73 (by norm_num) (by norm_num),
    ⟨1, 1, rfl⟩⟩

/-! ## 文末残余登记（精确）

* **actual layer conditioning（纸稿 step1）未形式化**：
  both-unmarked 零点 ⇒ selected-code context 内每层
  rook orientation、suffix invariance、additive table
  `M = Tq·U + Tr·V` 与行/列整除——本文件以显式假设
  `hcond` 呈现（`muFourier_ne_zero_both_unmarked73` /
  `orthogonal_row_bound73` / `binary_exhausted_slices73`
  签名内），不称已证、不打包 supply Prop。§2 表引理
  本体（step2–4 aggregated potentials）已真证。
* **exhausted axis ⇒ layers/orthogonality 未形式化**：
  binary 定理消费已供给的 common CM layers、orthogonal
  slices 与总基数；从 exhausted CM mate 的 fibre 分解
  （character conditional）导出这些输入不在本文件。
* **horEven/hquota 本体未闭合**：§5 给 hquota 形等号
  （每片恰 `qr`）与 horEven 形 common OR（`D` 为
  canonical `dBox65`）；`compD68 εq εr` 形需 slice 为
  layer 之真谱 mate 的额外识别（72A1
  `horEven_of_cm_source72` 路径），本文件未证该识别。
* representable `P`（含两系数皆正）一般情形仍 open
  （纸稿 boundary）；sole-generator 边界只证算术核。
-/

#check @aggregated_potentials73
#check @inSemigroup73_of_table
#check @muMask_pure_exact73
#check @muFourier_ne_zero_both_unmarked73
#check @orthogonal_row_bound73
#check @orthogonal_row_common_cm73
#check @binary_exhausted_slices73

#print axioms aggregated_potentials73
#print axioms inSemigroup73_of_table
#print axioms muMask_pure_exact73
#print axioms muFourier_ne_zero_both_unmarked73
#print axioms orthogonal_row_bound73
#print axioms orthogonal_row_common_cm73
#print axioms binary_exhausted_slices73

end PaqBRC.SquareBatch73A2
