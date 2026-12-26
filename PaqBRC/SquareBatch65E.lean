module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic

@[expose] public section

/-!
# batch65 项 65E：selected-digit full mixed-order mass semigroup

独立通用工具，不依赖三平方任何模块（只 import Mathlib）。

纸面定理：`H = C_{q^b} × C_{r^c}`（`q r` 不同素数），`μ ≥ 0` 整数权重，
任意非空选位深度集 `I ⊆ [1,b]`, `J ⊆ [1,c]`（本文件以 digit 下标
`i ∈ Fin b` 表示深度 `i+1`），假设每个 `(i,j) ∈ I×J` 的 primitive
mixed `q^(i+1) r^(j+1)` Fourier 和为零（不假设 pure marks / CM / tiling）。
同步投影到所选坐标 digit 得直方图 `M_{αβ}`，则 `M = a_α + b_β`
（`a b` 非负整数，归一 `min a = 0`），总质量
`∈ r^|J|·ℕ + q^|I|·ℕ`；总质量 `< q^|I| + r^|J|` 时至少一个
orientation 贡献为零；selected `q` 边际均匀 ⇒ `a ≡ 0`，对偶
`r` 边际均匀 ⇒ `b` 常数。

证明路线（本文件真证，不留 scoped bridge）：
1. Ramanujan 平均：对全部 primitive 频率 `(u,v)` 以相位权重平均，
   内层核 `Σ_{u unit} ζ^(u·d)` 只在 lower prefix 相等时非零，
   双差分抽出每个 lower-prefix pair 的 TOP child×child double
   contrast 为零（相对分圆正交的初等实现）。
2. 对 unselected earlier digits 求和，得 selected 树的各级 Haar
   child contrast 为零；选位树引理（首坐标归纳 + 一侧常数引理）
   给出 `M` 在 `ℚ` 上 additive，再归一化为非负整数势。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch65E

open Finset

/-! ## 1. 选位树 additive 引理（纯组合，`ℚ` 值）

`ι κ` 为线性序有限指标集（应用时是选位集 `I J` 的子类型，序为
digit 深度序，间隔任意）。`Agg65 M k αref s l βref t` 是固定
`k l` 之前的 selected prefix、且 `α k = s`, `β l = t` 的聚合和
（对后续选位求和）。条件是每个 `(k,l)` 处聚合表 double contrast
为零。结论 `M α β = a α + b β`。 -/

/-- 在最小坐标 `k0` 处固定值 `s`、其余坐标由 `α'` 给出的延拓。 -/
def extend65 {ι : Type*} [DecidableEq ι] {q : ℕ} (k0 : ι) (s : Fin q)
    (α' : {i // i ≠ k0} → Fin q) : ι → Fin q :=
  fun i => if h : i = k0 then s else α' ⟨i, h⟩

theorem extend65_self {ι : Type*} [DecidableEq ι] {q : ℕ} (k0 : ι)
    (s : Fin q) (α' : {i // i ≠ k0} → Fin q) :
    extend65 k0 s α' k0 = s := dif_pos rfl

theorem extend65_of_ne {ι : Type*} [DecidableEq ι] {q : ℕ} {k0 i : ι}
    (hi : i ≠ k0) (s : Fin q) (α' : {i // i ≠ k0} → Fin q) :
    extend65 k0 s α' i = α' ⟨i, hi⟩ := dif_neg hi

theorem extend65_restrict {ι : Type*} [DecidableEq ι] {q : ℕ} (k0 : ι)
    (α : ι → Fin q) :
    extend65 k0 (α k0) (fun i => α i.1) = α := by
  funext i
  by_cases hi : i = k0
  · subst hi; rw [extend65_self]
  · rw [extend65_of_ne hi]

/-- 按坐标 `k0` 的值拆分全和。 -/
theorem sum_extend65 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (k0 : ι) (F : (ι → Fin q) → ℚ) :
    ∑ α, F α = ∑ s : Fin q, ∑ α' : {i // i ≠ k0} → Fin q,
      F (extend65 k0 s α') := by
  let e : (ι → Fin q) ≃ Fin q × ({i // i ≠ k0} → Fin q) :=
    { toFun := fun α => (α k0, fun i => α i.1)
      invFun := fun p => extend65 k0 p.1 p.2
      left_inv := fun α => extend65_restrict k0 α
      right_inv := fun p => by
        apply Prod.ext
        · exact extend65_self k0 p.1 p.2
        · funext i
          exact extend65_of_ne i.2 p.1 p.2 }
  calc ∑ α, F α = ∑ p, F (e.symm p) := (e.symm.sum_comp F).symm
    _ = ∑ s : Fin q, ∑ α' : {i // i ≠ k0} → Fin q,
          F (extend65 k0 s α') := Fintype.sum_prod_type _

/-- 只保留坐标 `k0` 处取固定值 `s` 的项。 -/
theorem sum_extend65_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (k0 : ι) (s : Fin q) (F : (ι → Fin q) → ℚ)
    (hF : ∀ α, α k0 ≠ s → F α = 0) :
    ∑ α, F α = ∑ α' : {i // i ≠ k0} → Fin q, F (extend65 k0 s α') := by
  rw [sum_extend65 k0 F]
  apply Finset.sum_eq_single s
  · intro s' _ hs'
    apply Finset.sum_eq_zero
    intro α' _
    apply hF
    rw [extend65_self]
    exact hs'
  · simp

/-- 聚合表：固定 `k l` 前 selected prefix 与 `α k = s`, `β l = t`，
对后续选位求和。 -/
def Agg65 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [LinearOrder ι] [LinearOrder κ] {q r : ℕ}
    (M : (ι → Fin q) → (κ → Fin r) → ℚ)
    (k : ι) (αref : ι → Fin q) (s : Fin q)
    (l : κ) (βref : κ → Fin r) (t : Fin r) : ℚ :=
  ∑ α, ∑ β, if (∀ i < k, α i = αref i) ∧ α k = s ∧
      (∀ j < l, β j = βref j) ∧ β l = t then M α β else 0

/-- 选位树 Haar contrast 条件。 -/
def TreeCond65 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [LinearOrder ι] [LinearOrder κ] {q r : ℕ}
    (M : (ι → Fin q) → (κ → Fin r) → ℚ) : Prop :=
  ∀ (k : ι) (l : κ) (αref : ι → Fin q) (βref : κ → Fin r)
    (s s' : Fin q) (t t' : Fin r),
    Agg65 M k αref s l βref t - Agg65 M k αref s l βref t'
      - Agg65 M k αref s' l βref t + Agg65 M k αref s' l βref t' = 0

/-- 一侧聚合和。 -/
def Agg1_65 {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ] {r : ℕ}
    (D : (κ → Fin r) → ℚ) (l : κ) (βref : κ → Fin r) (t : Fin r) : ℚ :=
  ∑ β, if (∀ j < l, β j = βref j) ∧ β l = t then D β else 0

/-- 一侧条件：每个 prefix 处聚合和与 child 值无关。 -/
def OneCond65 {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ] {r : ℕ}
    (D : (κ → Fin r) → ℚ) : Prop :=
  ∀ (l : κ) (βref : κ → Fin r) (t t' : Fin r),
    Agg1_65 D l βref t = Agg1_65 D l βref t'

/-- 聚合计数与 child 值无关（交换 `l` 处两值）。 -/
theorem agg1_count_swap65 {κ : Type*} [Fintype κ] [DecidableEq κ]
    [LinearOrder κ] {r : ℕ} (l : κ) (βref : κ → Fin r) (t t' : Fin r) :
    (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t then (1 : ℚ) else 0)
      = ∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t' then (1 : ℚ) else 0 := by
  let e : (κ → Fin r) ≃ (κ → Fin r) :=
    Equiv.piCongrRight (fun j => if j = l then Equiv.swap t t' else Equiv.refl _)
  have he : ∀ β j, e β j = if j = l then Equiv.swap t t' (β j) else β j := by
    intro β j
    by_cases hj : j = l
    · subst hj; simp [e, Equiv.piCongrRight]
    · simp [e, Equiv.piCongrRight, hj]
  have hcond : ∀ β, ((∀ j < l, e β j = βref j) ∧ e β l = t)
      ↔ ((∀ j < l, β j = βref j) ∧ β l = t') := by
    intro β
    constructor
    · rintro ⟨hpre, hl⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · have hne : j ≠ l := ne_of_lt hj
        have h := hpre j hj
        rw [he β j, if_neg hne] at h
        exact h
      · rw [he β l, if_pos rfl] at hl
        by_cases h1 : β l = t'
        · exact h1
        · by_cases h2 : β l = t
          · rw [h2, Equiv.swap_apply_left] at hl
            exact absurd (h2.trans hl.symm) h1
          · rw [Equiv.swap_apply_of_ne_of_ne h2 h1] at hl
            exact absurd hl h2
    · rintro ⟨hpre, hl⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · have hne : j ≠ l := ne_of_lt hj
        rw [he β j, if_neg hne]
        exact hpre j hj
      · rw [he β l, if_pos rfl, hl, Equiv.swap_apply_right]
  calc (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t then (1 : ℚ) else 0)
      = ∑ β : κ → Fin r, if (∀ j < l, e β j = βref j) ∧ e β l = t then (1 : ℚ) else 0 :=
        (e.sum_comp (fun β : κ → Fin r =>
          if (∀ j < l, β j = βref j) ∧ β l = t then (1 : ℚ) else 0)).symm
    _ = ∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t' then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro β _
        simp only [hcond β]

/-- **一侧常数引理**：聚合和与 child 值无关 ⇒ `D` 常数。
首坐标归纳：每个 child 子函数常数，再由首坐标聚合相等
迫使各 child 常数值相同。 -/
theorem const_of_oneCond65 : ∀ (n : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] [LinearOrder κ] {r : ℕ} [NeZero r],
    Fintype.card κ = n → ∀ D : (κ → Fin r) → ℚ, OneCond65 D →
    ∀ β β', D β = D β' := by
  intro n
  induction n with
  | zero =>
      intro κ _ _ _ r _ hcard D _ β β'
      congr 1
      funext j
      exfalso
      have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨j⟩
      omega
  | succ n ih =>
      intro κ _ _ _ r _ hcard D hD β β'
      have hne : (Finset.univ : Finset κ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ, hcard]
        exact Nat.succ_pos n
      obtain ⟨l0, _, hl0min⟩ :=
        Finset.exists_min_image Finset.univ id hne
      have hl0le : ∀ j : κ, l0 ≤ j := fun j => hl0min j (Finset.mem_univ j)
      have hcard' : Fintype.card {j // j ≠ l0} = n := by
        have h1 := Fintype.card_subtype_compl (α := κ) (p := fun j => j = l0)
        simp only [Fintype.card_subtype_eq] at h1
        have h1' : Fintype.card {j // j ≠ l0} = Fintype.card κ - 1 := h1
        omega
      -- 每个 child 子函数满足一侧条件
      have hchild : ∀ t : Fin r,
          OneCond65 (fun β' : {j // j ≠ l0} → Fin r => D (extend65 l0 t β')) := by
        intro t l' βref' t1 t2
        have hl : l'.1 ≠ l0 := l'.2
        have hl0lt : l0 < l'.1 :=
          lt_of_le_of_ne (hl0le l'.1) (fun h => hl h.symm)
        have hclaim : ∀ tt : Fin r,
            Agg1_65 (fun β' : {j // j ≠ l0} → Fin r => D (extend65 l0 t β'))
                l' βref' tt
              = Agg1_65 D l'.1 (extend65 l0 t βref') tt := by
          intro tt
          have hsplit := sum_extend65_fixed l0 t
            (fun β : κ → Fin r =>
              if (∀ j < l'.1, β j = extend65 l0 t βref' j)
                ∧ β l'.1 = tt then D β else 0)
            (by
              intro β hβ
              rw [if_neg]
              rintro ⟨hpre, -⟩
              apply hβ
              have h := hpre l0 hl0lt
              rwa [extend65_self] at h)
          unfold Agg1_65
          rw [hsplit]
          apply Finset.sum_congr rfl
          intro β' _
          have hiff : ((∀ j < l'.1, extend65 l0 t β' j
                = extend65 l0 t βref' j) ∧ extend65 l0 t β' l'.1 = tt)
              ↔ ((∀ j' < l', β' j' = βref' j') ∧ β' l' = tt) := by
            constructor
            · rintro ⟨hpre, hl'⟩
              refine ⟨fun j' hj' => ?_, ?_⟩
              · have h := hpre j'.1 hj'
                rw [extend65_of_ne j'.2, extend65_of_ne j'.2] at h
                exact h
              · rwa [extend65_of_ne hl] at hl'
            · rintro ⟨hpre, hl'⟩
              refine ⟨fun j hj => ?_, ?_⟩
              · by_cases hj0 : j = l0
                · subst hj0
                  rw [extend65_self, extend65_self]
                · rw [extend65_of_ne hj0, extend65_of_ne hj0]
                  exact hpre ⟨j, hj0⟩ hj
              · rw [extend65_of_ne hl]
                exact hl'
          simp only [hiff]
        rw [hclaim t1, hclaim t2]
        exact hD l'.1 (extend65 l0 t βref') t1 t2
      have hconst : ∀ t : Fin r, ∀ β' β'' : {j // j ≠ l0} → Fin r,
          D (extend65 l0 t β') = D (extend65 l0 t β'') :=
        fun t => ih hcard' _ (hchild t)
      -- 首坐标聚合迫使各 child 常数值相同
      have hagg : ∀ t : Fin r, ∀ βref : κ → Fin r,
          Agg1_65 D l0 βref t
            = (Fintype.card ({j // j ≠ l0} → Fin r) : ℚ)
              * D (extend65 l0 t (fun _ => 0)) := by
        intro t βref
        have hsplit := sum_extend65_fixed l0 t
          (fun β : κ → Fin r => if (∀ j < l0, β j = βref j) ∧ β l0 = t
            then D β else 0)
          (by
            intro β hβ
            rw [if_neg]
            rintro ⟨-, hl⟩
            exact hβ hl)
        unfold Agg1_65
        rw [hsplit, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro β' _
        rw [if_pos]
        · exact hconst t β' (fun _ => 0)
        · refine ⟨fun j hj => absurd hj (not_lt.mpr (hl0le j)), ?_⟩
          exact extend65_self l0 t β'
      have hcardpos : (Fintype.card ({j // j ≠ l0} → Fin r) : ℚ) ≠ 0 := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact_mod_cast pow_ne_zero _ (NeZero.ne r)
      have hceq : ∀ t t' : Fin r,
          D (extend65 l0 t (fun _ => 0))
            = D (extend65 l0 t' (fun _ => 0)) := by
        intro t t'
        have h := hD l0 (fun _ => 0) t t'
        rw [hagg t, hagg t'] at h
        exact mul_left_cancel₀ hcardpos h
      calc D β = D (extend65 l0 (β l0) (fun i => β i.1)) := by
            rw [extend65_restrict]
        _ = D (extend65 l0 (β l0) (fun _ => 0)) := hconst _ _ _
        _ = D (extend65 l0 (β' l0) (fun _ => 0)) := hceq _ _
        _ = D (extend65 l0 (β' l0) (fun i => β' i.1)) := (hconst _ _ _).symm
        _ = D β' := by rw [extend65_restrict]

/-- **选位树 additive 引理**：各级 Haar child contrast 为零
⇒ `M α β = a α + b β`。首坐标归纳：固定首 child `s` 的子表
由归纳假设 additive；`b_s - b_{s'}` 由一侧常数引理为常数
（用首坐标聚合 contrast 抽取），故可吸收进 `a`。 -/
theorem additive_of_treeCond65 : ∀ (n : ℕ) {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [LinearOrder κ] {q r : ℕ} [NeZero q] [NeZero r],
    Fintype.card ι = n → ∀ M : (ι → Fin q) → (κ → Fin r) → ℚ,
    TreeCond65 M → ∃ a : (ι → Fin q) → ℚ, ∃ b : (κ → Fin r) → ℚ,
    ∀ α β, M α β = a α + b β := by
  intro n
  induction n with
  | zero =>
      intro ι κ _ _ _ _ _ _ q r _ _ hcard M _
      refine ⟨fun _ => 0, fun β => M (fun _ => 0) β, fun α β => ?_⟩
      have hα : α = fun _ => (0 : Fin q) := by
        funext i
        exfalso
        have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      rw [hα, zero_add]
  | succ n ih =>
      intro ι κ _ _ _ _ _ _ q r _ _ hcard M hM
      have hne : (Finset.univ : Finset ι).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ, hcard]
        exact Nat.succ_pos n
      obtain ⟨k0, _, hk0min⟩ :=
        Finset.exists_min_image Finset.univ id hne
      have hk0le : ∀ i : ι, k0 ≤ i := fun i => hk0min i (Finset.mem_univ i)
      have hcard' : Fintype.card {i // i ≠ k0} = n := by
        have h1 := Fintype.card_subtype_compl (α := ι) (p := fun i => i = k0)
        simp only [Fintype.card_subtype_eq] at h1
        have h1' : Fintype.card {i // i ≠ k0} = Fintype.card ι - 1 := h1
        omega
      -- 固定首 child 的子表满足树条件
      have hsub : ∀ s : Fin q,
          TreeCond65 (fun (α' : {i // i ≠ k0} → Fin q) β =>
            M (extend65 k0 s α') β) := by
        intro s k' l αref' βref s1 s2 t1 t2
        have hk : k'.1 ≠ k0 := k'.2
        have hk0lt : k0 < k'.1 :=
          lt_of_le_of_ne (hk0le k'.1) (fun h => hk h.symm)
        have hclaim : ∀ (ss : Fin q) (tt : Fin r),
            Agg65 (fun (α' : {i // i ≠ k0} → Fin q) β =>
                M (extend65 k0 s α') β) k' αref' ss l βref tt
              = Agg65 M k'.1 (extend65 k0 s αref') ss l βref tt := by
          intro ss tt
          have hsplit := sum_extend65_fixed k0 s
            (fun α : ι → Fin q => ∑ β : κ → Fin r,
              if (∀ i < k'.1, α i = extend65 k0 s αref' i)
              ∧ α k'.1 = ss ∧ (∀ j < l, β j = βref j) ∧ β l = tt
              then M α β else 0)
            (by
              intro α hα
              apply Finset.sum_eq_zero
              intro β _
              rw [if_neg]
              rintro ⟨hpre, -⟩
              apply hα
              have h := hpre k0 hk0lt
              rwa [extend65_self] at h)
          unfold Agg65
          rw [hsplit]
          apply Finset.sum_congr rfl
          intro α' _
          apply Finset.sum_congr rfl
          intro β _
          have hiff : ((∀ i < k'.1, extend65 k0 s α' i
                = extend65 k0 s αref' i) ∧ extend65 k0 s α' k'.1 = ss
                ∧ (∀ j < l, β j = βref j) ∧ β l = tt)
              ↔ ((∀ i' < k', α' i' = αref' i') ∧ α' k' = ss
                ∧ (∀ j < l, β j = βref j) ∧ β l = tt) := by
            constructor
            · rintro ⟨hpre, hk', hβpre, hβl⟩
              refine ⟨fun i' hi' => ?_, ?_, hβpre, hβl⟩
              · have h := hpre i'.1 hi'
                rw [extend65_of_ne i'.2, extend65_of_ne i'.2] at h
                exact h
              · rwa [extend65_of_ne hk] at hk'
            · rintro ⟨hpre, hk', hβpre, hβl⟩
              refine ⟨fun i hi => ?_, ?_, hβpre, hβl⟩
              · by_cases hi0 : i = k0
                · subst hi0
                  rw [extend65_self, extend65_self]
                · rw [extend65_of_ne hi0, extend65_of_ne hi0]
                  exact hpre ⟨i, hi0⟩ hi
              · rw [extend65_of_ne hk]
                exact hk'
          simp only [hiff]
        rw [hclaim s1 t1, hclaim s1 t2, hclaim s2 t1, hclaim s2 t2]
        exact hM k'.1 l (extend65 k0 s αref') βref s1 s2 t1 t2
      have hchoose : ∀ s : Fin q, ∃ a : ({i // i ≠ k0} → Fin q) → ℚ,
          ∃ b : (κ → Fin r) → ℚ, ∀ α' β,
          M (extend65 k0 s α') β = a α' + b β :=
        fun s => ih hcard' _ (hsub s)
      choose a b hab using hchoose
      -- b_s - b_{s'} 常数：一侧条件由首坐标聚合 contrast 抽取
      have hD : ∀ s s' : Fin q,
          OneCond65 (fun β => b s β - b s' β) := by
        intro s s' l βref t t'
        -- 首坐标聚合展开
        have hexpand : ∀ (ss : Fin q) (tt : Fin r),
            Agg65 M k0 (fun _ => 0) ss l βref tt
              = (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = tt
                  then (1 : ℚ) else 0) * (∑ α', a ss α')
                + (Fintype.card ({i // i ≠ k0} → Fin q) : ℚ)
                  * (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = tt
                      then b ss β else 0) := by
          intro ss tt
          have hsplit := sum_extend65_fixed k0 ss
            (fun α : ι → Fin q => ∑ β : κ → Fin r,
              if (∀ i < k0, α i = (fun _ => (0 : Fin q)) i)
              ∧ α k0 = ss ∧ (∀ j < l, β j = βref j) ∧ β l = tt
              then M α β else 0)
            (by
              intro α hα
              apply Finset.sum_eq_zero
              intro β _
              rw [if_neg]
              rintro ⟨-, hk, -⟩
              exact hα hk)
          unfold Agg65
          rw [hsplit]
          have hterm : ∀ α' : {i // i ≠ k0} → Fin q,
              (∑ β : κ → Fin r, if (∀ i < k0, extend65 k0 ss α' i
                    = (fun _ => (0 : Fin q)) i)
                  ∧ extend65 k0 ss α' k0 = ss
                  ∧ (∀ j < l, β j = βref j) ∧ β l = tt
                  then M (extend65 k0 ss α') β else 0)
                = (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = tt
                    then (1 : ℚ) else 0) * a ss α'
                  + ∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = tt
                    then b ss β else 0 := by
              intro α'
              rw [Finset.sum_mul]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro β _
              by_cases hβ : (∀ j < l, β j = βref j) ∧ β l = tt
              · rw [if_pos ⟨fun i hi => absurd hi (not_lt.mpr (hk0le i)),
                    extend65_self k0 ss α', hβ.1, hβ.2⟩,
                  if_pos hβ, if_pos hβ, hab ss α' β]
                ring
              · rw [if_neg (fun h => hβ ⟨h.2.2.1, h.2.2.2⟩),
                  if_neg hβ, if_neg hβ]
                ring
          rw [Finset.sum_congr rfl (fun α' _ => hterm α'),
            Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcontrast := hM k0 l (fun _ => 0) βref s s' t t'
        rw [hexpand s t, hexpand s t', hexpand s' t, hexpand s' t',
          agg1_count_swap65 l βref t t'] at hcontrast
        have hcardpos : (Fintype.card ({i // i ≠ k0} → Fin q) : ℚ) ≠ 0 := by
          rw [Fintype.card_fun, Fintype.card_fin]
          exact_mod_cast pow_ne_zero _ (NeZero.ne q)
        have hB : (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t
              then b s β else 0)
            - (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t'
              then b s β else 0)
            - ((∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t
              then b s' β else 0)
            - (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t'
              then b s' β else 0)) = 0 := by
          have hprod : (Fintype.card ({i // i ≠ k0} → Fin q) : ℚ)
              * ((∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t
                    then b s β else 0)
                  - (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t'
                    then b s β else 0)
                  - ((∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t
                    then b s' β else 0)
                  - (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = t'
                    then b s' β else 0))) = 0 := by
            linear_combination hcontrast
          have h := mul_eq_zero.mp hprod
          rcases h with h | h
          · exact absurd h hcardpos
          · exact h
        have hagg1 : ∀ tt : Fin r,
            Agg1_65 (fun β => b s β - b s' β) l βref tt
              = (∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = tt
                  then b s β else 0)
                - ∑ β : κ → Fin r, if (∀ j < l, β j = βref j) ∧ β l = tt
                  then b s' β else 0 := by
          intro tt
          unfold Agg1_65
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro β _
          by_cases hβ : (∀ j < l, β j = βref j) ∧ β l = tt
          · rw [if_pos hβ, if_pos hβ, if_pos hβ]
          · rw [if_neg hβ, if_neg hβ, if_neg hβ, sub_zero]
        rw [hagg1 t, hagg1 t']
        linarith [hB]
      -- 组装
      refine ⟨fun α => a (α k0) (fun i => α i.1)
          + b (α k0) (fun _ => 0) - b 0 (fun _ => 0),
        fun β => b 0 β, fun α β => ?_⟩
      have hMα : M α β = a (α k0) (fun i => α i.1) + b (α k0) β := by
        conv_lhs => rw [← extend65_restrict k0 α]
        exact hab (α k0) (fun i => α i.1) β
      have hDconst := const_of_oneCond65 (Fintype.card κ) rfl
        (fun β => b (α k0) β - b 0 β) (hD (α k0) 0) β (fun _ => 0)
      rw [hMα]
      linarith [hDconst]

/-! ## 2. 非负整数归一化与质量半群 -/

/-- **整数势版本**：`ℕ` 值表满足选位树 contrast 条件 ⇒
`M = a + b`，`a b` 非负整数、`min a = 0`，总质量
`= r^|κ|·Σa + q^|ι|·Σb`；总质量 `< q^|ι| + r^|κ|` 时
至少一个 orientation 贡献为零；`q` 边际均匀 ⇒ `a ≡ 0`；
`r` 边际均匀 ⇒ `b` 常数。 -/
theorem additive_nat65 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [LinearOrder ι] [LinearOrder κ]
    {q r : ℕ} [NeZero q] [NeZero r]
    (M : (ι → Fin q) → (κ → Fin r) → ℕ)
    (hcond : TreeCond65 (fun α β => (M α β : ℚ))) :
    ∃ a : (ι → Fin q) → ℕ, ∃ b : (κ → Fin r) → ℕ,
      (∃ α0, a α0 = 0)
      ∧ (∀ α β, M α β = a α + b β)
      ∧ (∑ α, ∑ β, M α β)
          = r ^ (Fintype.card κ) * (∑ α, a α)
            + q ^ (Fintype.card ι) * (∑ β, b β)
      ∧ ((∑ α, ∑ β, M α β) < q ^ (Fintype.card ι) + r ^ (Fintype.card κ)
          → (∀ α, a α = 0) ∨ (∀ β, b β = 0))
      ∧ ((∀ α α', (∑ β, M α β) = ∑ β, M α' β) → ∀ α, a α = 0)
      ∧ ((∀ β β', (∑ α, M α β) = ∑ α, M α β')
          → ∀ β β', b β = b β') := by
  obtain ⟨aQ, bQ, hab⟩ :=
    additive_of_treeCond65 (Fintype.card ι) rfl _ hcond
  obtain ⟨αmin, -, hmin⟩ := Finset.exists_min_image Finset.univ aQ
    (Finset.univ_nonempty_iff.mpr ⟨fun _ => 0⟩)
  set β0 : κ → Fin r := fun _ => 0 with hβ0
  have hdecomp : ∀ α β, M α β
      = (M α β0 - M αmin β0) + M αmin β := by
    intro α β
    have hle : M αmin β0 ≤ M α β0 := by
      have h1 := hab α β0
      have h2 := hab αmin β0
      have h3 := hmin α (Finset.mem_univ α)
      have h4 : (M αmin β0 : ℚ) ≤ (M α β0 : ℚ) := by linarith
      exact_mod_cast h4
    have hcast : ((M α β : ℕ) : ℚ)
        = ((M α β0 - M αmin β0 + M αmin β : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_sub hle]
      have h1 := hab α β
      have h2 := hab α β0
      have h3 := hab αmin β
      have h4 := hab αmin β0
      push_cast
      linarith
    exact_mod_cast hcast
  have htotal : (∑ α, ∑ β, M α β)
      = r ^ (Fintype.card κ) * (∑ α, (M α β0 - M αmin β0))
        + q ^ (Fintype.card ι) * (∑ β, M αmin β) := by
    calc (∑ α, ∑ β, M α β)
        = ∑ α, ∑ β, ((M α β0 - M αmin β0) + M αmin β) :=
          Finset.sum_congr rfl (fun α _ =>
            Finset.sum_congr rfl (fun β _ => hdecomp α β))
      _ = (∑ α, (Fintype.card (κ → Fin r)) * (M α β0 - M αmin β0))
            + (Fintype.card (ι → Fin q)) * (∑ β, M αmin β) := by
          have hinner : ∀ α, (∑ β, ((M α β0 - M αmin β0) + M αmin β))
              = Fintype.card (κ → Fin r) * (M α β0 - M αmin β0)
                + ∑ β, M αmin β := by
            intro α
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              smul_eq_mul]
          have step1 : (∑ α, ∑ β, ((M α β0 - M αmin β0) + M αmin β))
              = ∑ α, (Fintype.card (κ → Fin r) * (M α β0 - M αmin β0)
                  + ∑ β, M αmin β) :=
            Finset.sum_congr rfl (fun α _ => hinner α)
          rw [step1, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = r ^ (Fintype.card κ) * (∑ α, (M α β0 - M αmin β0))
            + q ^ (Fintype.card ι) * (∑ β, M αmin β) := by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, ← Finset.mul_sum]
  refine ⟨fun α => M α β0 - M αmin β0, fun β => M αmin β,
    ⟨αmin, Nat.sub_self _⟩, hdecomp, htotal, ?_, ?_, ?_⟩
  · -- 小总质量
    intro hlt
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨α1, hα1⟩, ⟨β1, hβ1⟩⟩ := hcon
    have h1 : 1 ≤ ∑ α, (M α β0 - M αmin β0) :=
      le_trans (Nat.pos_of_ne_zero hα1)
        (Finset.single_le_sum (f := fun α => M α β0 - M αmin β0)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ α1))
    have h2 : 1 ≤ ∑ β, M αmin β :=
      le_trans (Nat.pos_of_ne_zero hβ1)
        (Finset.single_le_sum (f := fun β => M αmin β)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ β1))
    have hge : r ^ (Fintype.card κ) + q ^ (Fintype.card ι)
        ≤ ∑ α, ∑ β, M α β := by
      rw [htotal]
      have ha := Nat.mul_le_mul_left (r ^ (Fintype.card κ)) h1
      have hb := Nat.mul_le_mul_left (q ^ (Fintype.card ι)) h2
      simp only [mul_one] at ha hb
      omega
    omega
  · -- q 边际均匀 ⇒ a ≡ 0
    intro hmarg α
    have hmargform : ∀ α, (∑ β, M α β)
        = (Fintype.card (κ → Fin r)) * (M α β0 - M αmin β0)
          + ∑ β, M αmin β := by
      intro α
      rw [Finset.sum_congr rfl (fun β _ => hdecomp α β),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    have h := hmarg α αmin
    rw [hmargform α, hmargform αmin, Nat.sub_self, mul_zero, zero_add] at h
    have hcard : 0 < Fintype.card (κ → Fin r) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne r)) _
    have hzero : (Fintype.card (κ → Fin r)) * (M α β0 - M αmin β0) = 0 := by
      omega
    exact (Nat.mul_eq_zero.mp hzero).resolve_left
      (Nat.pos_iff_ne_zero.mp hcard)
  · -- r 边际均匀 ⇒ b 常数
    intro hmarg β β'
    have hmargform : ∀ β, (∑ α, M α β)
        = (∑ α, (M α β0 - M αmin β0))
          + (Fintype.card (ι → Fin q)) * M αmin β := by
      intro β
      rw [Finset.sum_congr rfl (fun α _ => hdecomp α β),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    have h := hmarg β β'
    rw [hmargform β, hmargform β'] at h
    have hcard : 0 < Fintype.card (ι → Fin q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _
    have heq : (Fintype.card (ι → Fin q)) * M αmin β
        = (Fintype.card (ι → Fin q)) * M αmin β' := by omega
    exact Nat.eq_of_mul_eq_mul_left hcard heq

end PaqBRC.SquareBatch65E

#print axioms PaqBRC.SquareBatch65E.additive_nat65
#print axioms PaqBRC.SquareBatch65E.additive_of_treeCond65
#print axioms PaqBRC.SquareBatch65E.const_of_oneCond65
