module

public import PaqBRC.SquareBatch78A4
public import PaqBRC.SquareBatch77B5

@[expose] public section

/-!
# 三平方 batch78 线 A5：hnoninj 收尾（R1/R2/R3 + A3 组装）

承接 78A4 残余登记。归一化 `(p,q,r)=(F,D,E)`、`r<p<q`。
核心观察：立方 moment
`M(a,b,c;α,β,γ)=∑_{x∈cube} ζ_p^{α·topP}ζ_q^{β·topQ}ζ_r^{γ·topR}`
在行/列/triple 三型下恒非零（`β≠0` 时 `topQ` 单射 +
`q` 系数分离，系数在 `ℚ(ζ_{pr})`；`β=0` 时行/列因子化
短根和、triple matching moment）。自由低位打包
`φ(α,β,γ)=(α,β,γ)` 的差 moment 按 `Δ` 零型分情形：
单轴短根和；`αβ` 自由 `c` 由 active product 图
`topP` 层值与 `c` 无关；`βγ` 自由 `a` 由 `topR` 层值与
`a` 无关；`αγ` 自由 `b` 由 upper table 跨切片恒定；
三轴单立方。`k<r`（行/triple）/ `k<p`（列）打包与
`k≥2` 基数矛盾（R1）；极大 `k=r`（行/triple）/
`k=p`（列）显式低位补集 shear 给 `TilesG Y`、X 侧
75B4 单射网格（R2）；全 inactive 经 77A2
`tiles_of_hinj`（R3）。组装原核心
`GridTiles220NonInjectiveSmallCore11` 本体无条件，
并经 77B5 给 BinaryComparator/TilesOfSqDvd/
TilesOfBigCube 无条件版。无新 supply Prop、无
sorry/新公理、不改原签名。边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78A5

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 立方 moment 与相位 -/

/-- 立方三轴 moment。 -/
noncomputable def cubeMoment (X : Finset (Sq p q r))
    (a b c α β γ : ℕ) : ℂ :=
  ∑ x ∈ cube X a b c,
    (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x

/-- 自由低位打包平移 `φ(α,β,γ)=(α,β,γ)`。 -/
def φLow3 (t : Fin p × Fin q × Fin r) : Sq p q r :=
  (((t.1.val : ℕ) : ZMod (p ^ 2)),
    ((t.2.1.val : ℕ) : ZMod (q ^ 2)),
    ((t.2.2.val : ℕ) : ZMod (r ^ 2)))

/-- 极大补集平移（行/triple `k=r`）：自由 `lowP,lowQ`。 -/
def φLowPQ (t : Fin p × Fin q) : Sq p q r :=
  (((t.1.val : ℕ) : ZMod (p ^ 2)),
    ((t.2.val : ℕ) : ZMod (q ^ 2)), 0)

/-- 极大补集平移（列 `k=p`）：自由 `lowQ,lowR`。 -/
def φLowQR (t : Fin q × Fin r) : Sq p q r :=
  (0, ((t.1.val : ℕ) : ZMod (q ^ 2)),
    ((t.2.val : ℕ) : ZMod (r ^ 2)))

theorem φLowPQ_eq_φLow3 (t : Fin p × Fin q) :
    φLowPQ t = φLow3 (t.1, t.2, ⟨0, NeZero.pos r⟩) := by
  simp [φLowPQ, φLow3]

theorem φLowQR_eq_φLow3 (t : Fin q × Fin r) :
    φLowQR t = φLow3 (⟨0, NeZero.pos p⟩, t.1, t.2) := by
  simp [φLowQR, φLow3]

/-- 单坐标相位：低位零或差坐标零 ⇒
`χ(u·v) = (ζ_ℓ^{low v})^{top u}`。 -/
theorem stdAddChar_phase {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)}
    (h : u.val % ℓ = 0 ∨ v = 0) :
    ZMod.stdAddChar (u * v) =
      (ZMod.stdAddChar (1 : ZMod ℓ) ^ (v.val % ℓ)) ^
        (u.val / ℓ) := by
  rcases h with hu | hv
  · rw [SquareBatch76A2.stdAddChar_low_zero_mul hu,
      ← pow_mul, mul_comm (u.val / ℓ) (v.val % ℓ), pow_mul]
  · rw [hv, mul_zero]
    simp [AddChar.map_zero_eq_one]

/-- 差相位全形：逐轴低位零或差坐标零 ⇒
`productChar x d` 为三顶位相位积。 -/
theorem productChar_phase {x d : Sq p q r}
    (hP : lowP x = 0 ∨ d.1 = 0)
    (hQ : lowQ x = 0 ∨ d.2.1 = 0)
    (hR : lowR x = 0 ∨ d.2.2 = 0) :
    productChar x d =
      (ZMod.stdAddChar (1 : ZMod p) ^ (d.1.val % p)) ^
          topP x *
        (ZMod.stdAddChar (1 : ZMod q) ^ (d.2.1.val % q)) ^
          topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ (d.2.2.val % r)) ^
          topR x := by
  unfold productChar topP topQ topR
  rw [stdAddChar_phase hP, stdAddChar_phase hQ,
    stdAddChar_phase hR]

/-- Gram 切片 = 相位和。 -/
theorem gram_eq_phase_sum {S : Finset (Sq p q r)}
    {d : Sq p q r} {α β γ : ℕ}
    (hα : α = d.1.val % p) (hβ : β = d.2.1.val % q)
    (hγ : γ = d.2.2.val % r)
    (hphase : ∀ x ∈ S, lowP x = 0 ∨ d.1 = 0)
    (hphaseQ : ∀ x ∈ S, lowQ x = 0 ∨ d.2.1 = 0)
    (hphaseR : ∀ x ∈ S, lowR x = 0 ∨ d.2.2 = 0) :
    Selector.gram productChar S 0 d =
      ∑ x ∈ S,
        (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
          (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
            (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x := by
  unfold Selector.gram
  apply sum_congr rfl
  intro x hx
  rw [SquareBatch76A2.productChar_zero_right, star_one,
    one_mul, productChar_phase (hphase x hx)
      (hphaseQ x hx) (hphaseR x hx), ← hα, ← hβ, ← hγ]

/-! ## 2. 立方 moment 非零（三型统一） -/

/-- **`β≠0` 立方 moment 非零**：`topQ` 立方内单射、
`0<k<q` ⇒ 任意 `α,γ` moment 非零。`q` 系数分离：
占层系数为单位积、空层系数零，系数在 `ℚ(ζ_{pr})`。 -/
theorem cubeMoment_ne_zero_of_beta_ne
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r)
    {X : Finset (Sq p q r)} {a b c k β : ℕ}
    (hcard : (cube X a b c).card = k) (hk0 : 0 < k)
    (hkq : k < q) (hβ : β < q) (hβ0 : β ≠ 0)
    (hinjQ : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topQ x ≠ topQ x')
    (α γ : ℕ) :
    cubeMoment X a b c α β γ ≠ 0 := by
  classical
  intro hz
  set C : ℕ → ℂ := fun j =>
    ∑ x ∈ (cube X a b c).filter (fun x => topQ x = j),
      (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x with hCdef
  have hgroup : cubeMoment X a b c α β γ =
      ∑ j ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ j * C j := by
    unfold cubeMoment
    rw [← sum_fiberwise_of_maps_to (s := cube X a b c)
      (t := range q) (g := topQ)
      (fun x _ => mem_range.mpr (topQ_lt hq.pos x))
      (fun x => (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x)]
    apply sum_congr rfl
    intro j _
    rw [hCdef]
    simp only []
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
    ring
  rw [hgroup] at hz
  have hCmem : ∀ j < q, C j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (p * r))} : Set ℂ) := by
    intro j _
    rw [hCdef]
    simp only []
    apply sum_mem
    intro x _
    exact mul_mem
      (pow_mem (zeta_pow_mem_adjoin (dvd_mul_right p r) α) _)
      (pow_mem (zeta_pow_mem_adjoin (dvd_mul_left r p) γ) _)
  -- 空层
  have himagecard : ((cube X a b c).image topQ).card = k := by
    rw [card_image_of_injOn
      (fun x hx x' hx' h => by
        by_contra hne
        exact hinjQ x hx x' hx' hne h), hcard]
  obtain ⟨j₀, hj₀lt, hj₀⟩ : ∃ j₀ < q,
      j₀ ∉ (cube X a b c).image topQ := by
    by_contra hcon
    push Not at hcon
    have hsub : range q ⊆ (cube X a b c).image topQ :=
      fun j hj => hcon j (mem_range.mp hj)
    have := card_le_card hsub
    rw [card_range, himagecard] at this
    omega
  have hC0 : C j₀ = 0 := by
    rw [hCdef]
    simp only []
    rw [filter_false_of_mem, sum_empty]
    intro x hx hxj
    exact hj₀ (mem_image.mpr ⟨x, hx, hxj⟩)
  -- 占层
  obtain ⟨x₁, hx₁⟩ : (cube X a b c).Nonempty := by
    rw [← card_pos, hcard]; exact hk0
  have hj₁lt : topQ x₁ < q := topQ_lt hq.pos x₁
  have hC1 : C (topQ x₁) ≠ 0 := by
    rw [hCdef]
    simp only []
    have hfilter : (cube X a b c).filter
        (fun x => topQ x = topQ x₁) = {x₁} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_filter.mpr ⟨hx₁, rfl⟩, fun x hx => ?_⟩
      obtain ⟨hxC, hxQ⟩ := mem_filter.mp hx
      by_contra hne
      exact hinjQ x hxC x₁ hx₁ hne hxQ
    rw [hfilter, sum_singleton]
    exact mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (stdAddChar_ne_zero _)))
      (pow_ne_zero _ (pow_ne_zero _ (stdAddChar_ne_zero _)))
  have heq := coeff_eq_of_prime_sum hq
    (Nat.Coprime.mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
      ((Nat.coprime_primes hq hr).mpr hqr))
    C hCmem β
    (fun hdvd => hβ0 (by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hβ0) hdvd
      omega))
    hz hj₁lt hj₀lt
  rw [hC0] at heq
  exact hC1 heq

/-- 行型 `β=0` moment 非零：`topP` 恒定、`r∤k`。 -/
theorem cubeMoment_ne_zero_row_beta_zero
    (hr : r.Prime)
    {X : Finset (Sq p q r)} {a b c k u₀ : ℕ}
    (hcard : (cube X a b c).card = k) (hkr : ¬ r ∣ k)
    (hconstP : ∀ x ∈ cube X a b c, topP x = u₀)
    (α γ : ℕ) :
    cubeMoment X a b c α 0 γ ≠ 0 := by
  classical
  have hfact : cubeMoment X a b c α 0 γ =
      (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ u₀ *
        ∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (γ * topR x) := by
    unfold cubeMoment
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [hconstP x hx]
    simp [pow_mul]
  rw [hfact]
  exact mul_ne_zero
    (pow_ne_zero _ (pow_ne_zero _ (stdAddChar_ne_zero _)))
    (SquareBatch76A2.sum_zeta_pow_ne_zero_finset hr _
      (fun x => γ * topR x) (by rw [hcard]; exact hkr))

/-- 列型 `β=0` moment 非零：`topR` 恒定、`p∤k`。 -/
theorem cubeMoment_ne_zero_col_beta_zero
    (hp : p.Prime)
    {X : Finset (Sq p q r)} {a b c k v₁ : ℕ}
    (hcard : (cube X a b c).card = k) (hkp : ¬ p ∣ k)
    (hconstR : ∀ x ∈ cube X a b c, topR x = v₁)
    (α γ : ℕ) :
    cubeMoment X a b c α 0 γ ≠ 0 := by
  classical
  have hfact : cubeMoment X a b c α 0 γ =
      (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ v₁ *
        ∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p)) ^ (α * topP x) := by
    unfold cubeMoment
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [hconstR x hx]
    simp [pow_mul]
    ring
  rw [hfact]
  exact mul_ne_zero
    (pow_ne_zero _ (pow_ne_zero _ (stdAddChar_ne_zero _)))
    (SquareBatch76A2.sum_zeta_pow_ne_zero_finset hp _
      (fun x => α * topP x) (by rw [hcard]; exact hkp))

/-- triple 型 `β=0` moment 非零：`α≠0` matching
moment（`k<p`），`α=0` 短根和（`r∤k`）。 -/
theorem cubeMoment_ne_zero_triple_beta_zero
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {X : Finset (Sq p q r)} {a b c k : ℕ}
    (hcard : (cube X a b c).card = k) (hk0 : 0 < k)
    (hkp : k < p) {α : ℕ} (hα : α < p)
    (hkr : α = 0 → ¬ r ∣ k)
    (hinjP : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
      x ≠ x' → topP x ≠ topP x')
    (γ : ℕ) :
    cubeMoment X a b c α 0 γ ≠ 0 := by
  classical
  by_cases hα0 : α = 0
  · subst hα0
    have hfact : cubeMoment X a b c 0 0 γ =
        ∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (γ * topR x) := by
      unfold cubeMoment
      apply sum_congr rfl
      intro x _
      simp [pow_mul]
    rw [hfact]
    exact SquareBatch76A2.sum_zeta_pow_ne_zero_finset hr _
      (fun x => γ * topR x) (by rw [hcard]; exact hkr rfl)
  · set T := (cube X a b c).image
      (fun x => (topP x, topR x)) with hTdef
    have hinjPair : Set.InjOn (fun x => (topP x, topR x))
        ((cube X a b c : Finset (Sq p q r)) :
          Set (Sq p q r)) := by
      intro x hx x' hx' h
      by_contra hne
      exact hinjP x hx x' hx' hne (congrArg Prod.fst h)
    have hTcard : T.card = k := by
      rw [hTdef, card_image_of_injOn hinjPair, hcard]
    have hfact : cubeMoment X a b c α 0 γ =
        ∑ y ∈ T, (ZMod.stdAddChar (1 : ZMod p)) ^ (α * y.1) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (γ * y.2) := by
      unfold cubeMoment
      rw [hTdef, sum_image
        (fun x hx x' hx' h => hinjPair hx hx' h)]
      apply sum_congr rfl
      intro x _
      simp [pow_mul]
    rw [hfact]
    exact SquareBatch76A2.matchMoment_ne_zero hp hr hpr
      hTcard hk0 hkp
      (fun y hy => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy
        exact ⟨topP_lt hp.pos x, topR_lt hr.pos x⟩)
      (by
        intro y hy y' hy' h
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨x', hx', rfl⟩ := mem_image.mp hy'
        simp only [] at h
        have hxx : x = x' := by
          by_contra hne
          exact hinjP x hx x' hx' hne h
        rw [hxx])
      (fun hdvd => hα0 (by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hα0) hdvd
        omega))

/-! ## 3. 切片分解与单轴根和 -/

/-- 相位和沿自由 `lowR` 分解为立方 moment 和。 -/
theorem phase_sum_filterPQ {X : Finset (Sq p q r)}
    {α β γ : ℕ} :
    (∑ x ∈ (X.filter fun x => lowP x = 0).filter
        (fun x => lowQ x = 0),
      (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) =
      ∑ c ∈ range r, cubeMoment X 0 0 c α β γ := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (s := (X.filter fun x => lowP x = 0).filter
      (fun x => lowQ x = 0))
    (t := range r) (g := lowR)
    (fun x _ => mem_range.mpr (lowR_lt (NeZero.pos r) x))
    (fun x => (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x)]
  apply sum_congr rfl
  intro c _
  have hfib : ((X.filter fun x => lowP x = 0).filter
        (fun x => lowQ x = 0)).filter
        (fun x => lowR x = c) = cube X 0 0 c := by
    ext x
    simp only [cube, mem_filter]
    tauto
  rw [hfib]
  rfl

/-- 相位和沿自由 `lowP` 分解。 -/
theorem phase_sum_filterQR {X : Finset (Sq p q r)}
    {α β γ : ℕ} :
    (∑ x ∈ (X.filter fun x => lowQ x = 0).filter
        (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) =
      ∑ a ∈ range p, cubeMoment X a 0 0 α β γ := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (s := (X.filter fun x => lowQ x = 0).filter
      (fun x => lowR x = 0))
    (t := range p) (g := lowP)
    (fun x _ => mem_range.mpr (lowP_lt (NeZero.pos p) x))
    (fun x => (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x)]
  apply sum_congr rfl
  intro a _
  have hfib : ((X.filter fun x => lowQ x = 0).filter
        (fun x => lowR x = 0)).filter
        (fun x => lowP x = a) = cube X a 0 0 := by
    ext x
    simp only [cube, mem_filter]
    tauto
  rw [hfib]
  rfl

/-- 相位和沿自由 `lowQ` 分解。 -/
theorem phase_sum_filterPR {X : Finset (Sq p q r)}
    {α β γ : ℕ} :
    (∑ x ∈ (X.filter fun x => lowP x = 0).filter
        (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) =
      ∑ b ∈ range q, cubeMoment X 0 b 0 α β γ := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (s := (X.filter fun x => lowP x = 0).filter
      (fun x => lowR x = 0))
    (t := range q) (g := lowQ)
    (fun x _ => mem_range.mpr (lowQ_lt (NeZero.pos q) x))
    (fun x => (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x)]
  apply sum_congr rfl
  intro b _
  have hfib : ((X.filter fun x => lowP x = 0).filter
        (fun x => lowR x = 0)).filter
        (fun x => lowQ x = b) = cube X 0 b 0 := by
    ext x
    simp only [cube, mem_filter]
    tauto
  rw [hfib]
  rfl

/-- 相位和沿自由 `lowQ,lowP` 双分解（列型单 `γ`）。 -/
theorem phase_sum_filterR {X : Finset (Sq p q r)}
    {α β γ : ℕ} :
    (∑ x ∈ X.filter (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
          (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) =
      ∑ b ∈ range q, ∑ a ∈ range p,
        cubeMoment X a b 0 α β γ := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (s := X.filter (fun x => lowR x = 0))
    (t := range q) (g := lowQ)
    (fun x _ => mem_range.mpr (lowQ_lt (NeZero.pos q) x))
    (fun x => (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x)]
  apply sum_congr rfl
  intro b _
  rw [← sum_fiberwise_of_maps_to
    (s := (X.filter (fun x => lowR x = 0)).filter
      (fun x => lowQ x = b))
    (t := range p) (g := lowP)
    (fun x _ => mem_range.mpr (lowP_lt (NeZero.pos p) x))
    (fun x => (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x *
      (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x)]
  apply sum_congr rfl
  intro a _
  have hfib : ((X.filter (fun x => lowR x = 0)).filter
        (fun x => lowQ x = b)).filter
        (fun x => lowP x = a) = cube X a b 0 := by
    ext x
    simp only [cube, mem_filter]
    tauto
  rw [hfib]
  rfl

/-- 素数不整除另两素数与更小正数之积。 -/
theorem not_dvd_mul_mul_of_prime_lt {ℓ a b k : ℕ}
    (hℓ : ℓ.Prime) (ha : a.Prime) (hb : b.Prime)
    (hℓa : ℓ ≠ a) (hℓb : ℓ ≠ b) (hk0 : 0 < k)
    (hk : k < ℓ) : ¬ ℓ ∣ a * b * k := by
  intro hdvd
  rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact hℓa ((Nat.prime_dvd_prime_iff_eq hℓ ha).mp h)
    · exact hℓb ((Nat.prime_dvd_prime_iff_eq hℓ hb).mp h)
  · have := Nat.le_of_dvd hk0 h
    omega

/-- 单轴 `α` 切片根和非零（`k<p`）。 -/
theorem singleP_ne_zero (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hk0 : 0 < k) (hkp : k < p) {α : ℕ} :
    (∑ x ∈ X.filter (fun x => lowP x = 0),
      (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x) ≠ 0 := by
  have hconv : (∑ x ∈ X.filter (fun x => lowP x = 0),
        (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x) =
      ∑ x ∈ X.filter (fun x => lowP x = 0),
        (ZMod.stdAddChar (1 : ZMod p)) ^ (α * topP x) := by
    apply sum_congr rfl
    intro x _
    rw [pow_mul]
  rw [hconv]
  exact SquareBatch76A2.sum_zeta_pow_ne_zero_finset hp _
    (fun x => α * topP x)
    (by
      rw [SquareBatch76A2.card_filter_lowP_of_grid hp hq hr
        hgrid hp.pos]
      exact not_dvd_mul_mul_of_prime_lt hp hq hr hpq hpr hk0 hkp)

/-- 单轴 `β` 切片根和非零（`k<q`）。 -/
theorem singleQ_ne_zero (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hk0 : 0 < k) (hkq : k < q) {β : ℕ} :
    (∑ x ∈ X.filter (fun x => lowQ x = 0),
      (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) ≠ 0 := by
  have hconv : (∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) =
      ∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q)) ^ (β * topQ x) := by
    apply sum_congr rfl
    intro x _
    rw [pow_mul]
  rw [hconv]
  exact SquareBatch76A2.sum_zeta_pow_ne_zero_finset hq _
    (fun x => β * topQ x)
    (by
      rw [SquareBatch76A2.card_filter_lowQ_of_grid hp hq hr
        hgrid hq.pos]
      exact not_dvd_mul_mul_of_prime_lt hq hp hr
        (Ne.symm hpq) hqr hk0 hkq)

/-- 单轴 `γ` 切片根和非零（`k<r`，行/triple）。 -/
theorem singleR_ne_zero (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hk0 : 0 < k) (hkr : k < r) {γ : ℕ} :
    (∑ x ∈ X.filter (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) ≠ 0 := by
  have hconv : (∑ x ∈ X.filter (fun x => lowR x = 0),
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) =
      ∑ x ∈ X.filter (fun x => lowR x = 0),
        (ZMod.stdAddChar (1 : ZMod r)) ^ (γ * topR x) := by
    apply sum_congr rfl
    intro x _
    rw [pow_mul]
  rw [hconv]
  exact SquareBatch76A2.sum_zeta_pow_ne_zero_finset hr _
    (fun x => γ * topR x)
    (by
      rw [SquareBatch76A2.card_filter_lowR_of_grid hp hq hr
        hgrid hr.pos]
      exact not_dvd_mul_mul_of_prime_lt hr hp hq
        (Ne.symm hpr) (Ne.symm hqr) hk0 hkr)

/-! ## 4. 差 moment 三 pattern + 全非零 -/

theorem φLow3_sub_fst_ne_zero {t t' : Fin p × Fin q × Fin r}
    (h : t.1 ≠ t'.1) :
    (φLow3 t' - φLow3 t).1.val % p ≠ 0 := by
  have hd : (φLow3 t' - φLow3 t).1 =
      ((t'.1.val : ℕ) : ZMod (p ^ 2)) -
        ((t.1.val : ℕ) : ZMod (p ^ 2)) := by
    simp [φLow3]
  rw [hd]
  exact SquareBatch76A2.cast_sub_val_mod_ne_zero t.1.isLt
    t'.1.isLt (fun hh => h (Fin.ext hh))

theorem φLow3_sub_snd_fst_ne_zero
    {t t' : Fin p × Fin q × Fin r} (h : t.2.1 ≠ t'.2.1) :
    (φLow3 t' - φLow3 t).2.1.val % q ≠ 0 := by
  have hd : (φLow3 t' - φLow3 t).2.1 =
      ((t'.2.1.val : ℕ) : ZMod (q ^ 2)) -
        ((t.2.1.val : ℕ) : ZMod (q ^ 2)) := by
    simp [φLow3]
  rw [hd]
  exact SquareBatch76A2.cast_sub_val_mod_ne_zero t.2.1.isLt
    t'.2.1.isLt (fun hh => h (Fin.ext hh))

theorem φLow3_sub_snd_snd_ne_zero
    {t t' : Fin p × Fin q × Fin r} (h : t.2.2 ≠ t'.2.2) :
    (φLow3 t' - φLow3 t).2.2.val % r ≠ 0 := by
  have hd : (φLow3 t' - φLow3 t).2.2 =
      ((t'.2.2.val : ℕ) : ZMod (r ^ 2)) -
        ((t.2.2.val : ℕ) : ZMod (r ^ 2)) := by
    simp [φLow3]
  rw [hd]
  exact SquareBatch76A2.cast_sub_val_mod_ne_zero t.2.2.isLt
    t'.2.2.isLt (fun hh => h (Fin.ext hh))

theorem φLow3_sub_fst_eq_zero {t t' : Fin p × Fin q × Fin r}
    (h : t.1 = t'.1) : (φLow3 t' - φLow3 t).1 = 0 := by
  simp [φLow3, h]

theorem φLow3_sub_snd_fst_eq_zero
    {t t' : Fin p × Fin q × Fin r} (h : t.2.1 = t'.2.1) :
    (φLow3 t' - φLow3 t).2.1 = 0 := by
  simp [φLow3, h]

theorem φLow3_sub_snd_snd_eq_zero
    {t t' : Fin p × Fin q × Fin r} (h : t.2.2 = t'.2.2) :
    (φLow3 t' - φLow3 t).2.2 = 0 := by
  simp [φLow3, h]

/-- **pattern `αβ`**（`Δγ=0`）：单轴短根和 /
`αβ` 自由 `c` product 图恒定。 -/
theorem gram_ne_zero_of_gamma_eq
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (Sq p q r)}
    (hM : ∀ α < p, ∀ β < q, α ≠ 0 ∨ β ≠ 0 →
      cubeMoment X 0 0 0 α β 0 ≠ 0)
    (hconst_c : ∀ c < r, ∀ α β : ℕ,
      cubeMoment X 0 0 c α β 0 = cubeMoment X 0 0 0 α β 0)
    (hsingleP : ∀ α : ℕ,
      (∑ x ∈ X.filter (fun x => lowP x = 0),
        (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x) ≠ 0)
    (hsingleQ : ∀ β : ℕ,
      (∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) ≠ 0)
    {t t' : Fin p × Fin q × Fin r}
    (hγ : t.2.2 = t'.2.2) (hne : t ≠ t') :
    Selector.gram productChar X 0 (φLow3 t' - φLow3 t) ≠ 0 := by
  classical
  intro hz
  set d := φLow3 t' - φLow3 t with hddef
  set α := d.1.val % p with hαdef
  set β := d.2.1.val % q with hβdef
  have hdR : d.2.2 = 0 := φLow3_sub_snd_snd_eq_zero hγ
  have hαlt : α < p := Nat.mod_lt _ hp.pos
  have hβlt : β < q := Nat.mod_lt _ hq.pos
  by_cases hα : t.1 = t'.1
  · by_cases hβ : t.2.1 = t'.2.1
    · exact hne (Prod.ext hα (Prod.ext hβ hγ))
    · have hβ0 : β ≠ 0 := φLow3_sub_snd_fst_ne_zero hβ
      have hdP : d.1 = 0 := φLow3_sub_fst_eq_zero hα
      have hα0 : α = 0 := by simp [hαdef, hdP]
      have hslice := gram_filter_lowQ hp hq hr hpq hqr hz
        (by intro h; apply hβ0; simpa [lowQ] using h.symm)
        (b := 0) hq.pos
      rw [gram_eq_phase_sum (α := α) (β := β) (γ := 0) rfl rfl (by simp [hdR])
        (fun x _ => Or.inr hdP)
        (fun x hx => Or.inl (mem_filter.mp hx).2)
        (fun x _ => Or.inr hdR)] at hslice
      apply hsingleQ β
      rw [← hslice]
      apply sum_congr rfl
      intro x _
      simp [hα0]
  · by_cases hβ : t.2.1 = t'.2.1
    · have hα0 : α ≠ 0 := φLow3_sub_fst_ne_zero hα
      have hdQ : d.2.1 = 0 := φLow3_sub_snd_fst_eq_zero hβ
      have hβ0 : β = 0 := by simp [hβdef, hdQ]
      have hslice := gram_filter_lowP hp hq hr hpq hpr hz
        (by intro h; apply hα0; simpa [lowP] using h.symm)
        (a := 0) hp.pos
      rw [gram_eq_phase_sum (α := α) (β := β) (γ := 0) rfl rfl (by simp [hdR])
        (fun x hx => Or.inl (mem_filter.mp hx).2)
        (fun x _ => Or.inr hdQ)
        (fun x _ => Or.inr hdR)] at hslice
      apply hsingleP α
      rw [← hslice]
      apply sum_congr rfl
      intro x _
      simp [hβ0]
    · have hα0 : α ≠ 0 := φLow3_sub_fst_ne_zero hα
      have hβ0 : β ≠ 0 := φLow3_sub_snd_fst_ne_zero hβ
      have hslice := gram_filter_lowQ hp hq hr hpq hqr
        (gram_filter_lowP hp hq hr hpq hpr hz
          (by intro h; apply hα0; simpa [lowP] using h.symm)
          (a := 0) hp.pos)
        (by intro h; apply hβ0; simpa [lowQ] using h.symm)
        (b := 0) hq.pos
      rw [gram_eq_phase_sum (α := α) (β := β) (γ := 0) rfl rfl (by simp [hdR])
        (fun x hx => Or.inl (mem_filter.mp (mem_filter.mp hx).1).2)
        (fun x hx => Or.inl (mem_filter.mp hx).2)
        (fun x _ => Or.inr hdR), phase_sum_filterPQ] at hslice
      have hsum : (∑ c ∈ range r, cubeMoment X 0 0 c α β 0) =
          r * cubeMoment X 0 0 0 α β 0 := by
        rw [sum_congr rfl (g := fun _ : ℕ =>
          cubeMoment X 0 0 0 α β 0)
          (fun c hc => hconst_c c (mem_range.mp hc) α β),
          sum_const, card_range, nsmul_eq_mul]
      rw [hsum] at hslice
      exact mul_ne_zero (by exact_mod_cast hr.pos.ne')
        (hM α hαlt β hβlt (Or.inl hα0)) hslice

/-- **pattern `βγ`**（`Δα=0`）：单轴短根和 /
`βγ` 自由 `a` product 图恒定。 -/
theorem gram_ne_zero_of_alpha_eq
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (Sq p q r)}
    (hM : ∀ β < q, ∀ γ < r, β ≠ 0 ∨ γ ≠ 0 →
      cubeMoment X 0 0 0 0 β γ ≠ 0)
    (hconst_a : ∀ a < p, ∀ β γ : ℕ,
      cubeMoment X a 0 0 0 β γ = cubeMoment X 0 0 0 0 β γ)
    (hsingleQ : ∀ β : ℕ,
      (∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) ≠ 0)
    (hsingleR : ∀ γ : ℕ,
      (∑ x ∈ X.filter (fun x => lowR x = 0),
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) ≠ 0)
    {t t' : Fin p × Fin q × Fin r}
    (hα : t.1 = t'.1) (hne : t ≠ t') :
    Selector.gram productChar X 0 (φLow3 t' - φLow3 t) ≠ 0 := by
  classical
  intro hz
  set d := φLow3 t' - φLow3 t with hddef
  set β := d.2.1.val % q with hβdef
  set γ := d.2.2.val % r with hγdef
  have hdP : d.1 = 0 := φLow3_sub_fst_eq_zero hα
  have hβlt : β < q := Nat.mod_lt _ hq.pos
  have hγlt : γ < r := Nat.mod_lt _ hr.pos
  by_cases hβ : t.2.1 = t'.2.1
  · by_cases hγ : t.2.2 = t'.2.2
    · exact hne (Prod.ext hα (Prod.ext hβ hγ))
    · have hγ0 : γ ≠ 0 := φLow3_sub_snd_snd_ne_zero hγ
      have hdQ : d.2.1 = 0 := φLow3_sub_snd_fst_eq_zero hβ
      have hβ0 : β = 0 := by simp [hβdef, hdQ]
      have hslice := gram_filter_lowR hp hq hr hpr hqr hz
        (by intro h; apply hγ0; simpa [lowR] using h.symm)
        (c := 0) hr.pos
      rw [gram_eq_phase_sum (α := 0) (β := β) (γ := γ) (by simp [hdP]) rfl rfl
        (fun x _ => Or.inr hdP)
        (fun x _ => Or.inr hdQ)
        (fun x hx => Or.inl (mem_filter.mp hx).2)] at hslice
      apply hsingleR γ
      rw [← hslice]
      apply sum_congr rfl
      intro x _
      simp [hβ0]
  · by_cases hγ : t.2.2 = t'.2.2
    · have hβ0 : β ≠ 0 := φLow3_sub_snd_fst_ne_zero hβ
      have hdR : d.2.2 = 0 := φLow3_sub_snd_snd_eq_zero hγ
      have hγ0 : γ = 0 := by simp [hγdef, hdR]
      have hslice := gram_filter_lowQ hp hq hr hpq hqr hz
        (by intro h; apply hβ0; simpa [lowQ] using h.symm)
        (b := 0) hq.pos
      rw [gram_eq_phase_sum (α := 0) (β := β) (γ := γ) (by simp [hdP]) rfl rfl
        (fun x _ => Or.inr hdP)
        (fun x hx => Or.inl (mem_filter.mp hx).2)
        (fun x _ => Or.inr hdR)] at hslice
      apply hsingleQ β
      rw [← hslice]
      apply sum_congr rfl
      intro x _
      simp [hγ0]
    · have hβ0 : β ≠ 0 := φLow3_sub_snd_fst_ne_zero hβ
      have hγ0 : γ ≠ 0 := φLow3_sub_snd_snd_ne_zero hγ
      have hslice := gram_filter_lowR hp hq hr hpr hqr
        (gram_filter_lowQ hp hq hr hpq hqr hz
          (by intro h; apply hβ0; simpa [lowQ] using h.symm)
          (b := 0) hq.pos)
        (by intro h; apply hγ0; simpa [lowR] using h.symm)
        (c := 0) hr.pos
      rw [gram_eq_phase_sum (α := 0) (β := β) (γ := γ) (by simp [hdP]) rfl rfl
        (fun x _ => Or.inr hdP)
        (fun x hx => Or.inl (mem_filter.mp (mem_filter.mp hx).1).2)
        (fun x hx => Or.inl (mem_filter.mp hx).2),
        phase_sum_filterQR] at hslice
      have hsum : (∑ a ∈ range p, cubeMoment X a 0 0 0 β γ) =
          p * cubeMoment X 0 0 0 0 β γ := by
        rw [sum_congr rfl (g := fun _ : ℕ =>
          cubeMoment X 0 0 0 0 β γ)
          (fun a ha => hconst_a a (mem_range.mp ha) β γ),
          sum_const, card_range, nsmul_eq_mul]
      rw [hsum] at hslice
      exact mul_ne_zero (by exact_mod_cast hp.pos.ne')
        (hM β hβlt γ hγlt (Or.inl hβ0)) hslice

/-- **pattern `αγ`**（`Δβ=0`）：单轴短根和 /
`αγ` 自由 `b` table 恒定。 -/
theorem gram_ne_zero_of_beta_eq
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (Sq p q r)}
    (hM : ∀ α < p, ∀ γ < r, α ≠ 0 ∨ γ ≠ 0 →
      cubeMoment X 0 0 0 α 0 γ ≠ 0)
    (hconst_b : ∀ b < q, ∀ α γ : ℕ,
      cubeMoment X 0 b 0 α 0 γ = cubeMoment X 0 0 0 α 0 γ)
    (hsingleP : ∀ α : ℕ,
      (∑ x ∈ X.filter (fun x => lowP x = 0),
        (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x) ≠ 0)
    (hsingleR : ∀ γ : ℕ,
      (∑ x ∈ X.filter (fun x => lowR x = 0),
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) ≠ 0)
    {t t' : Fin p × Fin q × Fin r}
    (hβ : t.2.1 = t'.2.1) (hne : t ≠ t') :
    Selector.gram productChar X 0 (φLow3 t' - φLow3 t) ≠ 0 := by
  classical
  intro hz
  set d := φLow3 t' - φLow3 t with hddef
  set α := d.1.val % p with hαdef
  set γ := d.2.2.val % r with hγdef
  have hdQ : d.2.1 = 0 := φLow3_sub_snd_fst_eq_zero hβ
  have hαlt : α < p := Nat.mod_lt _ hp.pos
  have hγlt : γ < r := Nat.mod_lt _ hr.pos
  by_cases hα : t.1 = t'.1
  · by_cases hγ : t.2.2 = t'.2.2
    · exact hne (Prod.ext hα (Prod.ext hβ hγ))
    · have hγ0 : γ ≠ 0 := φLow3_sub_snd_snd_ne_zero hγ
      have hdP : d.1 = 0 := φLow3_sub_fst_eq_zero hα
      have hα0 : α = 0 := by simp [hαdef, hdP]
      have hslice := gram_filter_lowR hp hq hr hpr hqr hz
        (by intro h; apply hγ0; simpa [lowR] using h.symm)
        (c := 0) hr.pos
      rw [gram_eq_phase_sum (α := α) (β := 0) (γ := γ) rfl (by simp [hdQ]) rfl
        (fun x _ => Or.inr hdP)
        (fun x _ => Or.inr hdQ)
        (fun x hx => Or.inl (mem_filter.mp hx).2)] at hslice
      apply hsingleR γ
      rw [← hslice]
      apply sum_congr rfl
      intro x _
      simp [hα0]
  · by_cases hγ : t.2.2 = t'.2.2
    · have hα0 : α ≠ 0 := φLow3_sub_fst_ne_zero hα
      have hdR : d.2.2 = 0 := φLow3_sub_snd_snd_eq_zero hγ
      have hγ0 : γ = 0 := by simp [hγdef, hdR]
      have hslice := gram_filter_lowP hp hq hr hpq hpr hz
        (by intro h; apply hα0; simpa [lowP] using h.symm)
        (a := 0) hp.pos
      rw [gram_eq_phase_sum (α := α) (β := 0) (γ := γ) rfl (by simp [hdQ]) rfl
        (fun x hx => Or.inl (mem_filter.mp hx).2)
        (fun x _ => Or.inr hdQ)
        (fun x _ => Or.inr hdR)] at hslice
      apply hsingleP α
      rw [← hslice]
      apply sum_congr rfl
      intro x _
      simp [hγ0]
    · have hα0 : α ≠ 0 := φLow3_sub_fst_ne_zero hα
      have hγ0 : γ ≠ 0 := φLow3_sub_snd_snd_ne_zero hγ
      have hslice := gram_filter_lowR hp hq hr hpr hqr
        (gram_filter_lowP hp hq hr hpq hpr hz
          (by intro h; apply hα0; simpa [lowP] using h.symm)
          (a := 0) hp.pos)
        (by intro h; apply hγ0; simpa [lowR] using h.symm)
        (c := 0) hr.pos
      rw [gram_eq_phase_sum (α := α) (β := 0) (γ := γ) rfl (by simp [hdQ]) rfl
        (fun x hx => Or.inl (mem_filter.mp (mem_filter.mp hx).1).2)
        (fun x _ => Or.inr hdQ)
        (fun x hx => Or.inl (mem_filter.mp hx).2),
        phase_sum_filterPR] at hslice
      have hsum : (∑ b ∈ range q, cubeMoment X 0 b 0 α 0 γ) =
          q * cubeMoment X 0 0 0 α 0 γ := by
        rw [sum_congr rfl (g := fun _ : ℕ =>
          cubeMoment X 0 0 0 α 0 γ)
          (fun b hb => hconst_b b (mem_range.mp hb) α γ),
          sum_const, card_range, nsmul_eq_mul]
      rw [hsum] at hslice
      exact mul_ne_zero (by exact_mod_cast hq.pos.ne')
        (hM α hαlt γ hγlt (Or.inl hα0)) hslice

/-- **三轴全非零**：单立方 moment。 -/
theorem gram_ne_zero_all_ne
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (Sq p q r)}
    (hM : ∀ α < p, ∀ β < q, ∀ γ < r,
      cubeMoment X 0 0 0 α β γ ≠ 0)
    {t t' : Fin p × Fin q × Fin r}
    (hα : t.1 ≠ t'.1) (hβ : t.2.1 ≠ t'.2.1)
    (hγ : t.2.2 ≠ t'.2.2) :
    Selector.gram productChar X 0 (φLow3 t' - φLow3 t) ≠ 0 := by
  classical
  intro hz
  set d := φLow3 t' - φLow3 t with hddef
  set α := d.1.val % p with hαdef
  set β := d.2.1.val % q with hβdef
  set γ := d.2.2.val % r with hγdef
  have hα0 : α ≠ 0 := φLow3_sub_fst_ne_zero hα
  have hβ0 : β ≠ 0 := φLow3_sub_snd_fst_ne_zero hβ
  have hγ0 : γ ≠ 0 := φLow3_sub_snd_snd_ne_zero hγ
  have hslice := gram_filter_lowR hp hq hr hpr hqr
    (gram_filter_lowQ hp hq hr hpq hqr
      (gram_filter_lowP hp hq hr hpq hpr hz
        (by intro h; apply hα0; simpa [lowP] using h.symm)
        (a := 0) hp.pos)
      (by intro h; apply hβ0; simpa [lowQ] using h.symm)
      (b := 0) hq.pos)
    (by intro h; apply hγ0; simpa [lowR] using h.symm)
    (c := 0) hr.pos
  have hseteq : ((X.filter (fun x => lowP x = 0)).filter
        (fun x => lowQ x = 0)).filter
        (fun x => lowR x = 0) = cube X 0 0 0 := by
    ext x
    simp only [cube, mem_filter]
    tauto
  rw [hseteq, gram_eq_phase_sum (α := α) (β := β) (γ := γ) rfl rfl rfl
    (fun x hx => Or.inl (mem_filter.mp hx).2.1)
    (fun x hx => Or.inl (mem_filter.mp hx).2.2.1)
    (fun x hx => Or.inl (mem_filter.mp hx).2.2.2)] at hslice
  exact hM α (Nat.mod_lt _ hp.pos) β (Nat.mod_lt _ hq.pos)
    γ (Nat.mod_lt _ hr.pos) hslice

/-! ## 5. 打包矛盾与极大 shear 接收器 -/

theorem φLow3_injective :
    Function.Injective (φLow3 (p := p) (q := q) (r := r)) := by
  intro t t' h
  have h1 : t.1.val = t'.1.val := by
    have hc := congrArg Prod.fst h
    simp only [φLow3] at hc
    have hlt : t.1.val < p ^ 2 := by
      have := t.1.isLt
      nlinarith [NeZero.pos p]
    have hlt' : t'.1.val < p ^ 2 := by
      have := t'.1.isLt
      nlinarith [NeZero.pos p]
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt hlt,
      ZMod.val_natCast_of_lt hlt'] at hv
  have h2 : t.2.1.val = t'.2.1.val := by
    have hc := congrArg (fun z : Sq p q r => z.2.1) h
    simp only [φLow3] at hc
    have hlt : t.2.1.val < q ^ 2 := by
      have := t.2.1.isLt
      nlinarith [NeZero.pos q]
    have hlt' : t'.2.1.val < q ^ 2 := by
      have := t'.2.1.isLt
      nlinarith [NeZero.pos q]
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt hlt,
      ZMod.val_natCast_of_lt hlt'] at hv
  have h3 : t.2.2.val = t'.2.2.val := by
    have hc := congrArg (fun z : Sq p q r => z.2.2) h
    simp only [φLow3] at hc
    have hlt : t.2.2.val < r ^ 2 := by
      have := t.2.2.isLt
      nlinarith [NeZero.pos r]
    have hlt' : t'.2.2.val < r ^ 2 := by
      have := t'.2.2.isLt
      nlinarith [NeZero.pos r]
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt hlt,
      ZMod.val_natCast_of_lt hlt'] at hv
  exact Prod.ext (Fin.ext h1)
    (Prod.ext (Fin.ext h2) (Fin.ext h3))

theorem φLowPQ_injective :
    Function.Injective (φLowPQ (p := p) (q := q) (r := r)) := by
  intro t t' h
  rw [φLowPQ_eq_φLow3, φLowPQ_eq_φLow3] at h
  have h' := φLow3_injective h
  exact Prod.ext (by simpa using congrArg Prod.fst h')
    (by simpa using
      congrArg (fun z : Fin p × Fin q × Fin r => z.2.1) h')

theorem φLowQR_injective :
    Function.Injective (φLowQR (p := p) (q := q) (r := r)) := by
  intro t t' h
  rw [φLowQR_eq_φLow3, φLowQR_eq_φLow3] at h
  have h' := φLow3_injective h
  exact Prod.ext
    (by simpa using
      congrArg (fun z : Fin p × Fin q × Fin r => z.2.1) h')
    (by simpa using
      congrArg (fun z : Fin p × Fin q × Fin r => z.2.2) h')

/-- **打包矛盾**（R1 接收器）：自由低位差 moment
全非零 + `k≥2` ⇒ `Y × φLow3` 注入与基数矛盾。 -/
theorem false_of_packing
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {k : ℕ} (hk2 : 2 ≤ k) (hYcard : Y.card = k * (p * q * r))
    (hmom : ∀ t t' : Fin p × Fin q × Fin r, t ≠ t' →
      Selector.gram productChar X 0 (φLow3 t' - φLow3 t) ≠ 0) :
    False := by
  classical
  have hinj : Function.Injective
      (fun a : Y × (Fin p × Fin q × Fin r) =>
        (a.1 : Sq p q r) + φLow3 a.2) := by
    intro ⟨y, t⟩ ⟨y', t'⟩ h
    simp only [] at h
    by_cases hyy : y = y'
    · subst hyy
      have hφ : φLow3 t = φLow3 t' := add_left_cancel h
      exact Prod.ext rfl (φLow3_injective hφ)
    · exfalso
      have hdiff : (y : Sq p q r) - y' = φLow3 t' - φLow3 t := by
        rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
      by_cases htt : t = t'
      · subst htt
        simp at hdiff
        exact hyy (Subtype.ext (sub_eq_zero.mp hdiff))
      · have hzero : Selector.gram productChar X 0
            (φLow3 t' - φLow3 t) = 0 := by
          rw [← hdiff, SquareBatch76A2.gram_zero_sub]
          exact hs.orthogonal y' y'.2 y y.2
            (fun hh => hyy (Subtype.ext hh.symm))
        exact hmom t t' htt hzero
  have hcardle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_coe, hYcard,
    SquareBatch75B4.card_Sq] at hcardle
  simp only [Fintype.card_prod, Fintype.card_fin] at hcardle
  have hpos : 0 < p * q * r :=
    Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  nlinarith [hcardle, hpos, hk2, Nat.mul_pos hpos hpos]

/-- **极大 `k=r` Y shear**（R2 行/triple 接收器）。 -/
theorem tilesG_Y_of_φLowPQ
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {k : ℕ} (hk : k = r) (hYcard : Y.card = k * (p * q * r))
    (hmom : ∀ t t' : Fin p × Fin q, t ≠ t' →
      Selector.gram productChar X 0 (φLowPQ t' - φLowPQ t) ≠ 0) :
    SquareMissing.TilesG Y := by
  apply SquareBatch76A2.tilesG_of_shear_moment_ne_zero hs
    φLowPQ_injective _ hmom
  rw [hYcard, hk, SquareBatch75B4.card_Sq]
  simp [Fintype.card_prod]
  ring

/-- **极大 `k=p` Y shear**（R2 列接收器）。 -/
theorem tilesG_Y_of_φLowQR
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {k : ℕ} (hk : k = p) (hYcard : Y.card = k * (p * q * r))
    (hmom : ∀ t t' : Fin q × Fin r, t ≠ t' →
      Selector.gram productChar X 0 (φLowQR t' - φLowQR t) ≠ 0) :
    SquareMissing.TilesG Y := by
  apply SquareBatch76A2.tilesG_of_shear_moment_ne_zero hs
    φLowQR_injective _ hmom
  rw [hYcard, hk, SquareBatch75B4.card_Sq]
  simp [Fintype.card_prod]
  ring


/-! ## 6. 行/列结构与 active layer 点 -/

/-- 行支撑 ⇒ 立方 `topP` 恒定。 -/
theorem topP_const_of_row_support {X : Finset (Sq p q r)}
    {a b c : ℕ} (ha : a < p) (hc : c < r)
    (hne : (cube X a b c).Nonempty)
    (hrow : ∃ u₀ : Fin p, ∀ u, u ≠ u₀ → ∀ v,
      SquareBatch78A2.upperTable X a b c u v = 0) :
    ∃ u₀ : ℕ, ∀ x ∈ cube X a b c, topP x = u₀ := by
  classical
  obtain ⟨u₀, hu₀⟩ := hrow
  refine ⟨u₀.val, fun x hx => ?_⟩
  by_contra hne'
  have h0 := hu₀ ⟨topP x, topP_lt (NeZero.pos p) x⟩
    (fun h => hne' (congrArg Fin.val h))
    ⟨topR x, topR_lt (NeZero.pos r) x⟩
  unfold SquareBatch78A2.upperTable
    SquareBatch78A2.upperTableNat at h0
  have hmem : x ∈ (cube X a b c).filter
      (fun y => topP y = topP x ∧ topR y = topR x) :=
    mem_filter.mpr ⟨hx, rfl, rfl⟩
  have hpos : 0 < ((cube X a b c).filter
      (fun y => topP y = topP x ∧ topR y = topR x)).card :=
    card_pos.mpr ⟨x, hmem⟩
  have h0' : (((cube X a b c).filter
      (fun y => topP y = topP x ∧ topR y = topR x)).card : ℤ)
      = 0 := h0
  omega

/-- 列支撑 ⇒ 立方 `topR` 恒定。 -/
theorem topR_const_of_col_support {X : Finset (Sq p q r)}
    {a b c : ℕ} (ha : a < p) (hc : c < r)
    (hne : (cube X a b c).Nonempty)
    (hcol : ∃ v₁ : Fin r, ∀ u, ∀ v, v ≠ v₁ →
      SquareBatch78A2.upperTable X a b c u v = 0) :
    ∃ v₁ : ℕ, ∀ x ∈ cube X a b c, topR x = v₁ := by
  classical
  obtain ⟨v₁, hv₁⟩ := hcol
  refine ⟨v₁.val, fun x hx => ?_⟩
  by_contra hne'
  have h0 := hv₁ ⟨topP x, topP_lt (NeZero.pos p) x⟩
    ⟨topR x, topR_lt (NeZero.pos r) x⟩
    (fun h => hne' (congrArg Fin.val h))
  unfold SquareBatch78A2.upperTable
    SquareBatch78A2.upperTableNat at h0
  have hmem : x ∈ (cube X a b c).filter
      (fun y => topP y = topP x ∧ topR y = topR x) :=
    mem_filter.mpr ⟨hx, rfl, rfl⟩
  have hpos : 0 < ((cube X a b c).filter
      (fun y => topP y = topP x ∧ topR y = topR x)).card :=
    card_pos.mpr ⟨x, hmem⟩
  have h0' : (((cube X a b c).filter
      (fun y => topP y = topP x ∧ topR y = topR x)).card : ℤ)
      = 0 := h0
  omega

/-- `topP` 恒定立方：`topQ/topR` 单射（纯顶-free）。 -/
theorem inj_of_topP_const {X : Finset (Sq p q r)}
    (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {a b c u₀ : ℕ}
    (hconstP : ∀ x ∈ cube X a b c, topP x = u₀) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topQ x ≠ topQ x') ∧
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topR x ≠ topR x') := by
  constructor <;> intro x hx x' hx' hne
  · intro hQeq
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hRne : topR x ≠ topR x' := by
      intro hReq
      exact hne (eq_of_low_top (by rw [hx1, hx'1])
        (by rw [hconstP x hx, hconstP x' hx'])
        (by rw [hx2, hx'2]) hQeq (by rw [hx3, hx'3]) hReq)
    exact hnoR ⟨x, hxX, x', hx'X,
      by rw [coordP_eq_cast, coordP_eq_cast, hx1, hx'1,
        hconstP x hx, hconstP x' hx'],
      by rw [coordQ_eq_cast, coordQ_eq_cast, hx2, hx'2, hQeq],
      by rw [hx3, hx'3], hRne⟩
  · intro hReq
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hQne : topQ x ≠ topQ x' := by
      intro hQeq
      exact hne (eq_of_low_top (by rw [hx1, hx'1])
        (by rw [hconstP x hx, hconstP x' hx'])
        (by rw [hx2, hx'2]) hQeq (by rw [hx3, hx'3]) hReq)
    exact hnoQ ⟨x, hxX, x', hx'X,
      by rw [coordP_eq_cast, coordP_eq_cast, hx1, hx'1,
        hconstP x hx, hconstP x' hx'],
      by rw [coordR_eq_cast, coordR_eq_cast, hx3, hx'3, hReq],
      by rw [hx2, hx'2], hQne⟩

/-- `topR` 恒定立方：`topQ/topP` 单射（纯顶-free）。 -/
theorem inj_of_topR_const {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    {a b c v₁ : ℕ}
    (hconstR : ∀ x ∈ cube X a b c, topR x = v₁) :
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topQ x ≠ topQ x') ∧
    (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      topP x ≠ topP x') := by
  constructor <;> intro x hx x' hx' hne
  · intro hQeq
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hPne : topP x ≠ topP x' := by
      intro hPeq
      exact hne (eq_of_low_top (by rw [hx1, hx'1]) hPeq
        (by rw [hx2, hx'2]) hQeq (by rw [hx3, hx'3])
        (by rw [hconstR x hx, hconstR x' hx']))
    exact hnoP ⟨x, hxX, x', hx'X,
      by
        apply Prod.ext
        · rw [coordQ_eq_cast, coordQ_eq_cast, hx2, hx'2, hQeq]
        · rw [coordR_eq_cast, coordR_eq_cast, hx3, hx'3,
            hconstR x hx, hconstR x' hx'],
      by rw [hx1, hx'1], hPne⟩
  · intro hPeq
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    have hQne : topQ x ≠ topQ x' := by
      intro hQeq
      exact hne (eq_of_low_top (by rw [hx1, hx'1]) hPeq
        (by rw [hx2, hx'2]) hQeq (by rw [hx3, hx'3])
        (by rw [hconstR x hx, hconstR x' hx']))
    exact hnoQ ⟨x, hxX, x', hx'X,
      by rw [coordP_eq_cast, coordP_eq_cast, hx1, hx'1, hPeq],
      by rw [coordR_eq_cast, coordR_eq_cast, hx3, hx'3,
        hconstR x hx, hconstR x' hx'],
      by rw [hx2, hx'2], hQne⟩

/-- **active layer 点**：used 层每立方恰一点，
立方和 = used 层点和。 -/
theorem exists_layer_points {X : Finset (Sq p q r)} {b : ℕ}
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j 0 0)
    (hactive : ∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1) :
    ∃ pt : ℕ → ℕ → ℕ → Sq p q r,
      (∀ j ∈ (range q).filter
          (fun j => SquareBatch5C.tableW X b j 0 0 = 1),
        ∀ a < p, ∀ c < r,
          pt j a c ∈ cube X a b c ∧ topQ (pt j a c) = j) ∧
      ∀ a < p, ∀ c < r, ∀ f : Sq p q r → ℂ,
        (∑ x ∈ cube X a b c, f x) =
          ∑ j ∈ (range q).filter
            (fun j => SquareBatch5C.tableW X b j 0 0 = 1),
            f (pt j a c) := by
  classical
  have hex : ∀ j a c : ℕ, ∃ x : Sq p q r,
      j ∈ (range q).filter
          (fun j => SquareBatch5C.tableW X b j 0 0 = 1) →
        a < p → c < r → x ∈ cube X a b c ∧ topQ x = j := by
    intro j a c
    by_cases hj : j ∈ (range q).filter
        (fun j => SquareBatch5C.tableW X b j 0 0 = 1) ∧
        a < p ∧ c < r
    · obtain ⟨hjJ, ha, hc⟩ := hj
      obtain ⟨hjq, hjW⟩ := mem_filter.mp hjJ
      have hcard : ((cube X a b c).filter
          (fun x => topQ x = j)).card = 1 := by
        have h := hconst j (mem_range.mp hjq) a ha c hc
        rw [hjW] at h
        unfold SquareBatch5C.tableW at h
        exact_mod_cast h
      obtain ⟨x, hx⟩ := card_eq_one.mp hcard
      have hxmem : x ∈ (cube X a b c).filter
          (fun x => topQ x = j) := by
        rw [hx]; exact mem_singleton_self x
      exact ⟨x, fun _ _ _ =>
        ⟨(mem_filter.mp hxmem).1, (mem_filter.mp hxmem).2⟩⟩
    · exact ⟨0, fun hjJ ha hc => absurd ⟨hjJ, ha, hc⟩ hj⟩
  choose pt hpt using hex
  refine ⟨pt, fun j hj a ha c hc => hpt j a c hj ha hc,
    fun a ha c hc f => ?_⟩
  have hfiber : ∀ j ∈ range q,
      (∑ x ∈ (cube X a b c).filter (fun x => topQ x = j),
        f x) =
        if j ∈ (range q).filter
            (fun j => SquareBatch5C.tableW X b j 0 0 = 1)
          then f (pt j a c) else 0 := by
    intro j hjq
    by_cases hjJ : j ∈ (range q).filter
        (fun j => SquareBatch5C.tableW X b j 0 0 = 1)
    · rw [if_pos hjJ]
      obtain ⟨hjq', hjW⟩ := mem_filter.mp hjJ
      have hcard : ((cube X a b c).filter
          (fun x => topQ x = j)).card = 1 := by
        have h := hconst j (mem_range.mp hjq') a ha c hc
        rw [hjW] at h
        unfold SquareBatch5C.tableW at h
        exact_mod_cast h
      obtain ⟨y, hy⟩ := card_eq_one.mp hcard
      have hptmem : pt j a c ∈ (cube X a b c).filter
          (fun x => topQ x = j) :=
        mem_filter.mpr (hpt j a c hjJ ha hc)
      rw [hy] at hptmem
      have hpty : pt j a c = y := mem_singleton.mp hptmem
      rw [hy, hpty, sum_singleton]
    · rw [if_neg hjJ]
      have hjlt : j < q := mem_range.mp hjq
      have hW0 : SquareBatch5C.tableW X b j 0 0 = 0 := by
        have hle := hactive j hjlt
        have hnonneg := SquareBatch76A3.tableW_nonneg X b j 0 0
        have hne1 : SquareBatch5C.tableW X b j 0 0 ≠ 1 :=
          fun h => hjJ (mem_filter.mpr ⟨hjq, h⟩)
        omega
      have hcard : ((cube X a b c).filter
          (fun x => topQ x = j)).card = 0 := by
        have h := hconst j hjlt a ha c hc
        rw [hW0] at h
        unfold SquareBatch5C.tableW at h
        exact_mod_cast h
      rw [card_eq_zero.mp hcard, sum_empty]
  calc (∑ x ∈ cube X a b c, f x)
      = ∑ j ∈ range q,
          ∑ x ∈ (cube X a b c).filter (fun x => topQ x = j),
            f x :=
        (sum_fiberwise_of_maps_to
          (fun x _ => mem_range.mpr (topQ_lt (NeZero.pos q) x))
          f).symm
    _ = ∑ j ∈ range q,
          if j ∈ (range q).filter
              (fun j => SquareBatch5C.tableW X b j 0 0 = 1)
            then f (pt j a c) else 0 :=
        sum_congr rfl hfiber
    _ = ∑ j ∈ (range q).filter
            (fun j => SquareBatch5C.tableW X b j 0 0 = 1),
          f (pt j a c) := by
        rw [sum_ite_mem, Finset.inter_eq_right.mpr
          (filter_subset _ _)]

/-- active 切片 `b=0`：`αβ` moment 与 `c` 无关
（product 图 `topP` 层值）。 -/
theorem cubeMoment_const_c_of_active
    (hp : p.Prime) (hr : r.Prime)
    {X : Finset (Sq p q r)}
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X 0 j a c =
        SquareBatch5C.tableW X 0 j 0 0)
    (hactive : ∀ j < q, SquareBatch5C.tableW X 0 j 0 0 ≤ 1)
    (hgraphP : ∀ j < q, SquareBatch5C.tableW X 0 j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∀ c' < r,
        ∀ x ∈ cube X a 0 c, topQ x = j →
        ∀ x' ∈ cube X a 0 c', topQ x' = j → topP x = topP x')
    {c : ℕ} (hc : c < r) (α β : ℕ) :
    cubeMoment X 0 0 c α β 0 = cubeMoment X 0 0 0 α β 0 := by
  classical
  obtain ⟨pt, hpt, hsum⟩ := exists_layer_points hconst hactive
  unfold cubeMoment
  rw [hsum 0 hp.pos c hc, hsum 0 hp.pos 0 hr.pos]
  apply sum_congr rfl
  intro j hjJ
  obtain ⟨hjq, hjW⟩ := mem_filter.mp hjJ
  obtain ⟨hmem, htopQ⟩ := hpt j hjJ 0 hp.pos c hc
  obtain ⟨hmem0, htopQ0⟩ := hpt j hjJ 0 hp.pos 0 hr.pos
  rw [hgraphP j (mem_range.mp hjq) hjW 0 hp.pos c hc 0 hr.pos
      _ hmem htopQ _ hmem0 htopQ0, htopQ, htopQ0]
  simp

/-- active 切片 `b=0`：`βγ` moment 与 `a` 无关
（product 图 `topR` 层值）。 -/
theorem cubeMoment_const_a_of_active
    (hp : p.Prime) (hr : r.Prime)
    {X : Finset (Sq p q r)}
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X 0 j a c =
        SquareBatch5C.tableW X 0 j 0 0)
    (hactive : ∀ j < q, SquareBatch5C.tableW X 0 j 0 0 ≤ 1)
    (hgraphR : ∀ j < q, SquareBatch5C.tableW X 0 j 0 0 = 1 →
      ∀ c < r, ∀ a < p, ∀ a' < p,
        ∀ x ∈ cube X a 0 c, topQ x = j →
        ∀ x' ∈ cube X a' 0 c, topQ x' = j → topR x = topR x')
    {a : ℕ} (ha : a < p) (β γ : ℕ) :
    cubeMoment X a 0 0 0 β γ = cubeMoment X 0 0 0 0 β γ := by
  classical
  obtain ⟨pt, hpt, hsum⟩ := exists_layer_points hconst hactive
  unfold cubeMoment
  rw [hsum a ha 0 hr.pos, hsum 0 hp.pos 0 hr.pos]
  apply sum_congr rfl
  intro j hjJ
  obtain ⟨hjq, hjW⟩ := mem_filter.mp hjJ
  obtain ⟨hmem, htopQ⟩ := hpt j hjJ a ha 0 hr.pos
  obtain ⟨hmem0, htopQ0⟩ := hpt j hjJ 0 hp.pos 0 hr.pos
  rw [hgraphR j (mem_range.mp hjq) hjW 0 hr.pos a ha 0 hp.pos
      _ hmem htopQ _ hmem0 htopQ0, htopQ, htopQ0]
  simp

/-- upper table 跨 `b` 恒定 ⇒ `αγ` moment 与 `b` 无关。 -/
theorem cubeMoment_const_b_of_table
    (hp : p.Prime) (hr : r.Prime)
    {X : Finset (Sq p q r)} {b : ℕ}
    (htable : SquareBatch78A2.upperTable X 0 b 0 =
      SquareBatch78A2.upperTable X 0 0 0)
    (α γ : ℕ) :
    cubeMoment X 0 b 0 α 0 γ = cubeMoment X 0 0 0 α 0 γ := by
  classical
  have hfourier : ∀ b' : ℕ, cubeMoment X 0 b' 0 α 0 γ =
      ∑ u ∈ range p, ∑ v ∈ range r,
        (SquareBatch78A2.upperTableNat X 0 b' 0 u v : ℂ) *
          (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ u *
            (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ v := by
    intro b'
    unfold cubeMoment
    rw [← SquareBatch78A2.cube_moment_eq_table_fourier
      hp hr X 0 b' 0 α γ]
    apply sum_congr rfl
    intro x _
    simp
  rw [hfourier b, hfourier 0]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have hnat : SquareBatch78A2.upperTableNat X 0 b 0 u v =
      SquareBatch78A2.upperTableNat X 0 0 0 u v := by
    have h := congrFun (congrFun htable
      ⟨u, mem_range.mp hu⟩) ⟨v, mem_range.mp hv⟩
    unfold SquareBatch78A2.upperTable at h
    exact h
  rw [hnat]


/-! ## 7. 归一化 active 切片与列型单 `γ` -/

/-- 归一化假设下切片 `b=0` 必 active（inactive 与
立方内 `topQ` 异点矛盾），并给 product 图。 -/
theorem active_zero_of_topQ_ne
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (htopQne : ∃ x ∈ cube X 0 0 0, ∃ x' ∈ cube X 0 0 0,
      topQ x ≠ topQ x') :
    (∀ j < q, SquareBatch5C.tableW X 0 j 0 0 ≤ 1) ∧
    ((range q).filter
      fun j => SquareBatch5C.tableW X 0 j 0 0 = 1).card = k ∧
    (∀ j < q, SquareBatch5C.tableW X 0 j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∀ c' < r,
        ∀ x ∈ cube X a 0 c, topQ x = j →
        ∀ x' ∈ cube X a 0 c', topQ x' = j → topP x = topP x') ∧
    (∀ j < q, SquareBatch5C.tableW X 0 j 0 0 = 1 →
      ∀ c < r, ∀ a < p, ∀ a' < p,
        ∀ x ∈ cube X a 0 c, topQ x = j →
        ∀ x' ∈ cube X a' 0 c, topQ x' = j → topR x = topR x') := by
  classical
  rcases SquareBatch78A4.slice_active_or_inactive hp hq hr hpq
      hpr hqr hrp hpq' hp3 hs hX hY hnoP hnoQ hnoR hres hk2
      hgrid hN hconst hq.pos with ⟨hactive, hused⟩ |
      ⟨j, _, hjtop⟩
  · have hsum : (∑ j ∈ range q,
        SquareBatch5C.tableW X 0 j 0 0) = k := by
      have h := SquareBatch5C.cube_card_eq_sum_tableW
        hq.pos X 0 0 0
      rw [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h
      exact h.symm
    have hconst0 : ∀ j < q, ∀ a < p, ∀ c < r,
        SquareBatch5C.tableW X 0 j a c =
          SquareBatch5C.tableW X 0 j 0 0 :=
      fun j hj a ha c hc =>
        hconst 0 hq.pos j hj a ha c hc 0 hp.pos 0 hr.pos
    obtain ⟨-, -, hgraphP, hgraphR⟩ :=
      SquareBatch77A2.active_product_graph hp hq hr hpq hpr hqr
        hs hY (by omega) hkq hq.pos hconst0 hactive hsum
    exact ⟨hactive, hused, hgraphP, hgraphR⟩
  · obtain ⟨x, hx, x', hx', hne⟩ := htopQne
    exact absurd (by
      rw [hjtop 0 hp.pos 0 hr.pos x hx,
        hjtop 0 hp.pos 0 hr.pos x' hx']) hne

/-- **列型单 `γ` 切片根和非零**：每切片 `b` 的
`topR` 在 `a` 上恒定（active product 图 / inactive
与列支撑矛盾排除），切片和 `= pk·∑_{b<q} ζ_r^{γV_b}`，
`r∤q`。 -/
theorem singleR_ne_zero_col
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x ≠ topR x'))
    (hcol : ∀ b' < q, ∀ a < p, ∀ c < r, ∃ v₁ : Fin r,
      ∀ u, ∀ v, v ≠ v₁ →
        SquareBatch78A2.upperTable X a b' c u v = 0)
    {γ : ℕ} :
    (∑ x ∈ X.filter (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) ≠ 0 := by
  classical
  -- 每切片 topR 在 a 上恒定
  have hV : ∀ b : ℕ, ∃ V : ℕ,
      ∀ a < p, ∀ x ∈ cube X a b 0, topR x = V := by
    intro b
    by_cases hb : b < q
    · rcases SquareBatch78A4.slice_active_or_inactive hp hq hr
          hpq hpr hqr hrp hpq' hp3 hs hX hY hnoP hnoQ hnoR hres
          hk2 hgrid hN hconst hb with ⟨hactive, hused⟩ |
          ⟨j, _, hjtop⟩
      · have hsum : (∑ j ∈ range q,
            SquareBatch5C.tableW X b j 0 0) = k := by
          have h := SquareBatch5C.cube_card_eq_sum_tableW
            hq.pos X 0 b 0
          rw [hgrid 0 hp.pos b hb 0 hr.pos] at h
          exact h.symm
        have hconstb : ∀ j < q, ∀ a < p, ∀ c < r,
            SquareBatch5C.tableW X b j a c =
              SquareBatch5C.tableW X b j 0 0 :=
          fun j hj a ha c hc =>
            hconst b hb j hj a ha c hc 0 hp.pos 0 hr.pos
        obtain ⟨-, -, -, hgraphR⟩ :=
          SquareBatch77A2.active_product_graph hp hq hr hpq hpr
            hqr hs hY (by omega) hkq hb hconstb hactive hsum
        obtain ⟨pt, hpt, -⟩ :=
          exists_layer_points hconstb hactive
        obtain ⟨j₀, hj₀J, -⟩ : ∃ j₀ ∈ (range q).filter
            (fun j => SquareBatch5C.tableW X b j 0 0 = 1),
            True := by
          have hne : ((range q).filter
              (fun j => SquareBatch5C.tableW X b j 0 0 = 1)).Nonempty := by
            rw [← card_pos, hused]; omega
          obtain ⟨j₀, hj₀⟩ := hne
          exact ⟨j₀, hj₀, trivial⟩
        obtain ⟨hj₀q, hj₀W⟩ := mem_filter.mp hj₀J
        refine ⟨topR (pt j₀ 0 0), fun a ha x hx => ?_⟩
        obtain ⟨hmem, htopQ⟩ := hpt j₀ hj₀J a ha 0 hr.pos
        obtain ⟨hmem0, htopQ0⟩ := hpt j₀ hj₀J 0 hp.pos 0 hr.pos
        have hnecube : (cube X a b 0).Nonempty := ⟨x, hx⟩
        obtain ⟨v₁, hv₁⟩ := topR_const_of_col_support ha hr.pos
          hnecube (hcol b hb a ha 0 hr.pos)
        rw [hv₁ x hx, ← hv₁ _ hmem]
        exact hgraphR j₀ (mem_range.mp hj₀q) hj₀W 0 hr.pos
          a ha 0 hp.pos _ hmem htopQ _ hmem0 htopQ0
      · -- inactive 与列支撑矛盾
        exfalso
        obtain ⟨-, hinjR⟩ :=
          SquareBatch78A4.inactive_cube_inj_of_pair_only hp hq hr
            hpq hpr hqr hs hY hnoP hnoQ hnoR hnotriple hjtop
            hp.pos hr.pos
        have hcard : (cube X 0 b 0).card = k :=
          hgrid 0 hp.pos b hb 0 hr.pos
        obtain ⟨x, hx, x', hx', hne⟩ :=
          one_lt_card.mp (by rw [hcard]; omega)
        obtain ⟨v₁, hv₁⟩ := topR_const_of_col_support hp.pos
          hr.pos ⟨x, hx⟩ (hcol b hb 0 hp.pos 0 hr.pos)
        exact hinjR x hx x' hx' hne
          (by rw [hv₁ x hx, hv₁ x' hx'])
    · refine ⟨0, fun a ha x hx => ?_⟩
      obtain ⟨-, -, hx2, -⟩ := mem_filter.mp hx
      have := lowQ_lt hq.pos x
      omega
  choose V hV using hV
  -- 切片和因子化
  have hM : ∀ b < q, ∀ a < p,
      cubeMoment X a b 0 0 0 γ =
        (k : ℂ) * (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ V b := by
    intro b hb a ha
    unfold cubeMoment
    rw [sum_congr rfl (g := fun _ : Sq p q r =>
      (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ V b)
      (fun x hx => by rw [hV b a ha x hx]; simp),
      sum_const, hgrid a ha b hb 0 hr.pos, nsmul_eq_mul]
  have htotal : (∑ x ∈ X.filter (fun x => lowR x = 0),
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) =
      ((p * k : ℕ) : ℂ) *
        ∑ b ∈ range q, (ZMod.stdAddChar (1 : ZMod r)) ^ (γ * V b) := by
    calc (∑ x ∈ X.filter (fun x => lowR x = 0),
          (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x)
        = ∑ x ∈ X.filter (fun x => lowR x = 0),
            (ZMod.stdAddChar (1 : ZMod p) ^ 0) ^ topP x *
              (ZMod.stdAddChar (1 : ZMod q) ^ 0) ^ topQ x *
                (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x := by
          apply sum_congr rfl
          intro x _
          simp
      _ = ∑ b ∈ range q, ∑ a ∈ range p,
            cubeMoment X a b 0 0 0 γ := phase_sum_filterR
      _ = ∑ b ∈ range q, ∑ a ∈ range p,
            (k : ℂ) * (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ V b := by
          apply sum_congr rfl
          intro b hb
          apply sum_congr rfl
          intro a ha
          exact hM b (mem_range.mp hb) a (mem_range.mp ha)
      _ = ((p * k : ℕ) : ℂ) *
            ∑ b ∈ range q,
              (ZMod.stdAddChar (1 : ZMod r)) ^ (γ * V b) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro b _
          rw [sum_const, card_range, nsmul_eq_mul, pow_mul]
          push_cast
          ring
  rw [htotal]
  exact mul_ne_zero
    (by exact_mod_cast Nat.mul_ne_zero hp.pos.ne' (by omega : k ≠ 0))
    (SquareBatch76A2.sum_zeta_pow_ne_zero_finset hr (range q)
      (fun b => γ * V b)
      (by
        rw [card_range]
        intro hdvd
        exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdvd).symm))


/-! ## 8. 三型主引理（R1 打包 / R2 极大） -/

/-- 打包差 moment 分发（三 pattern + 全非零）。 -/
theorem hmom_of_patterns
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (Sq p q r)}
    (hM : ∀ α < p, ∀ β < q, ∀ γ < r,
      cubeMoment X 0 0 0 α β γ ≠ 0)
    (hconst_a : ∀ a < p, ∀ β γ : ℕ,
      cubeMoment X a 0 0 0 β γ = cubeMoment X 0 0 0 0 β γ)
    (hconst_b : ∀ b < q, ∀ α γ : ℕ,
      cubeMoment X 0 b 0 α 0 γ = cubeMoment X 0 0 0 α 0 γ)
    (hconst_c : ∀ c < r, ∀ α β : ℕ,
      cubeMoment X 0 0 c α β 0 = cubeMoment X 0 0 0 α β 0)
    (hsingleP : ∀ α : ℕ,
      (∑ x ∈ X.filter (fun x => lowP x = 0),
        (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x) ≠ 0)
    (hsingleQ : ∀ β : ℕ,
      (∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) ≠ 0)
    (hsingleR : ∀ γ : ℕ,
      (∑ x ∈ X.filter (fun x => lowR x = 0),
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) ≠ 0)
    {t t' : Fin p × Fin q × Fin r} (hne : t ≠ t') :
    Selector.gram productChar X 0 (φLow3 t' - φLow3 t) ≠ 0 := by
  by_cases hγ : t.2.2 = t'.2.2
  · exact gram_ne_zero_of_gamma_eq hp hq hr hpq hpr hqr
      (fun α hα β hβ _ => hM α hα β hβ 0 hr.pos)
      hconst_c hsingleP hsingleQ hγ hne
  · by_cases hα : t.1 = t'.1
    · exact gram_ne_zero_of_alpha_eq hp hq hr hpq hpr hqr
        (fun β hβ γ hγ' _ => hM 0 hp.pos β hβ γ hγ')
        hconst_a hsingleQ hsingleR hα hne
    · by_cases hβ : t.2.1 = t'.2.1
      · exact gram_ne_zero_of_beta_eq hp hq hr hpq hpr hqr
          (fun α hα γ hγ' _ => hM α hα 0 hq.pos γ hγ')
          hconst_b hsingleP hsingleR hβ hne
      · exact gram_ne_zero_all_ne hp hq hr hpq hpr hqr hM
          hα hβ hγ

set_option maxHeartbeats 800000 in
/-- **行型**：`k<r` 打包矛盾（R1），`k=r` 极大
补集双岸铺砌（R2）。 -/
theorem tiles_of_row
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (hrow : ∀ b' < q, ∀ a < p, ∀ c < r, ∃ u₀ : Fin p,
      ∀ u, u ≠ u₀ → ∀ v,
        SquareBatch78A2.upperTable X a b' c u v = 0)
    (htable : k < r → ∀ a < p, ∀ c < r, ∀ b < q, ∀ b' < q,
      SquareBatch78A2.upperTable X a b c =
        SquareBatch78A2.upperTable X a b' c) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  classical
  have hk0 : 0 < k := by omega
  have hcard000 : (cube X 0 0 0).card = k :=
    hgrid 0 hp.pos 0 hq.pos 0 hr.pos
  have hne000 : (cube X 0 0 0).Nonempty := by
    rw [← card_pos, hcard000]; omega
  obtain ⟨u₀, hconstP⟩ := topP_const_of_row_support hp.pos
    hr.pos hne000 (hrow 0 hq.pos 0 hp.pos 0 hr.pos)
  obtain ⟨hinjQ, hinjR⟩ := inj_of_topP_const hnoQ hnoR hconstP
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ :=
    one_lt_card.mp (by rw [hcard000]; omega)
  obtain ⟨hactive, -, hgraphP, hgraphR⟩ :=
    active_zero_of_topQ_ne hp hq hr hpq hpr hqr hrp hpq' hp3
      hs hX hY hnoP hnoQ hnoR hres hk2 hkq hgrid hN hconst
      ⟨x₁, hx₁, x₂, hx₂, hinjQ x₁ hx₁ x₂ hx₂ hxne⟩
  have hconst0 : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X 0 j a c =
        SquareBatch5C.tableW X 0 j 0 0 :=
    fun j hj a ha c hc =>
      hconst 0 hq.pos j hj a ha c hc 0 hp.pos 0 hr.pos
  have hkler : k ≤ r := by
    obtain ⟨u₁, hu₁⟩ := hrow 0 hq.pos 0 hp.pos 0 hr.pos
    have h := SquareBatch78A4.total_le_of_row_support
      (A := SquareBatch78A2.upperTable X 0 0 0)
      (fun u v => SquareBatch78A2.upperTableNat_zero_or_one
        hnoQ 0 0 0 u.val v.val) hu₁
    rw [SquareBatch78A2.upperTable_sum hp.pos hr.pos,
      hcard000] at h
    exact_mod_cast h
  have hYcard : Y.card = k * (p * q * r) := by
    rw [← hs.card_eq, hN]
  have hconst_c : ∀ c < r, ∀ α β : ℕ,
      cubeMoment X 0 0 c α β 0 = cubeMoment X 0 0 0 α β 0 :=
    fun c hc α β => cubeMoment_const_c_of_active hp hr
      hconst0 hactive hgraphP hc α β
  have hconst_a : ∀ a < p, ∀ β γ : ℕ,
      cubeMoment X a 0 0 0 β γ = cubeMoment X 0 0 0 0 β γ :=
    fun a ha β γ => cubeMoment_const_a_of_active hp hr
      hconst0 hactive hgraphR ha β γ
  have hsingleP : ∀ α : ℕ,
      (∑ x ∈ X.filter (fun x => lowP x = 0),
        (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x) ≠ 0 :=
    fun α => singleP_ne_zero hp hq hr hpq hpr hgrid hk0
      (by omega)
  have hsingleQ : ∀ β : ℕ,
      (∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) ≠ 0 :=
    fun β => singleQ_ne_zero hp hq hr hpq hqr hgrid hk0 hkq
  rcases lt_or_eq_of_le hkler with hkr | hkr
  · -- R1 打包
    exfalso
    have hM : ∀ α < p, ∀ β < q, ∀ γ < r,
        cubeMoment X 0 0 0 α β γ ≠ 0 := by
      intro α hα β hβ γ hγ
      by_cases hβ0 : β = 0
      · subst hβ0
        exact cubeMoment_ne_zero_row_beta_zero hr hcard000
          (fun hdvd => by
            have := Nat.le_of_dvd hk0 hdvd; omega)
          hconstP α γ
      · exact cubeMoment_ne_zero_of_beta_ne hp hq hr hpq hqr
          hcard000 hk0 hkq hβ hβ0 hinjQ α γ
    have hconst_b : ∀ b < q, ∀ α γ : ℕ,
        cubeMoment X 0 b 0 α 0 γ = cubeMoment X 0 0 0 α 0 γ :=
      fun b hb α γ => cubeMoment_const_b_of_table hp hr
        (htable hkr 0 hp.pos 0 hr.pos b hb 0 hq.pos) α γ
    exact false_of_packing hp hq hr hs hk2 hYcard
      (fun t t' hne => hmom_of_patterns hp hq hr hpq hpr hqr
        hM hconst_a hconst_b hconst_c hsingleP hsingleQ
        (fun γ => singleR_ne_zero hp hq hr hpr hqr hgrid hk0
          hkr) hne)
  · -- R2 极大 k = r
    have hk_eq : k = r := hkr
    constructor
    · apply SquareBatch75B4.tilesG_of_grid_inj_k_eq_r
        (fun a ha b hb c hc => by
          rw [hgrid a ha b hb c hc, hk_eq])
      intro a b c x hx x' hx' hne
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      have ha : a < p := by
        rw [← hx1]; exact lowP_lt hp.pos x
      have hb : b < q := by
        rw [← hx2]; exact lowQ_lt hq.pos x
      have hc : c < r := by
        rw [← hx3]; exact lowR_lt hr.pos x
      obtain ⟨u₁, hconstP'⟩ := topP_const_of_row_support ha hc
        ⟨x, hx⟩ (hrow b hb a ha c hc)
      exact (inj_of_topP_const hnoQ hnoR hconstP').2
        x hx x' hx' hne
    · refine tilesG_Y_of_φLowPQ hp hq hr hs hk_eq hYcard ?_
      intro t t' hne
      rw [φLowPQ_eq_φLow3, φLowPQ_eq_φLow3]
      have hne3 : ((t.1, t.2, ⟨0, NeZero.pos r⟩) :
            Fin p × Fin q × Fin r) ≠
          (t'.1, t'.2, ⟨0, NeZero.pos r⟩) := by
        intro h
        apply hne
        exact Prod.ext (by simpa using congrArg Prod.fst h)
          (by simpa using
            congrArg (fun z : Fin p × Fin q × Fin r => z.2.1) h)
      refine gram_ne_zero_of_gamma_eq hp hq hr hpq hpr hqr
        ?_ hconst_c hsingleP hsingleQ rfl hne3
      intro α hα β hβ hαβ
      by_cases hβ0 : β = 0
      · subst hβ0
        have hfact : cubeMoment X 0 0 0 α 0 0 =
              (k : ℂ) *
                (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ u₀ := by
            unfold cubeMoment
            rw [sum_congr rfl (g := fun _ : Sq p q r =>
              (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ u₀)
              (fun x hx => by rw [hconstP x hx]; simp),
              sum_const, hcard000, nsmul_eq_mul]
        rw [hfact]
        exact mul_ne_zero (by exact_mod_cast hk0.ne')
            (pow_ne_zero _ (pow_ne_zero _ (stdAddChar_ne_zero _)))
      · exact cubeMoment_ne_zero_of_beta_ne hp hq hr hpq hqr
            hcard000 hk0 hkq hβ hβ0 hinjQ α 0

set_option maxHeartbeats 800000 in
/-- **列型**：`k<p` 打包矛盾（R1），`k=p` 极大
补集双岸铺砌（R2）。 -/
theorem tiles_of_col
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (hnotriple : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      lowP x = lowP x' → lowQ x = lowQ x' →
      lowR x = lowR x' →
      ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x ≠ topR x'))
    (hcol : ∀ b' < q, ∀ a < p, ∀ c < r, ∃ v₁ : Fin r,
      ∀ u, ∀ v, v ≠ v₁ →
        SquareBatch78A2.upperTable X a b' c u v = 0)
    (htable : k < p → ∀ a < p, ∀ c < r, ∀ b < q, ∀ b' < q,
      SquareBatch78A2.upperTable X a b c =
        SquareBatch78A2.upperTable X a b' c) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  classical
  have hk0 : 0 < k := by omega
  have hcard000 : (cube X 0 0 0).card = k :=
    hgrid 0 hp.pos 0 hq.pos 0 hr.pos
  have hne000 : (cube X 0 0 0).Nonempty := by
    rw [← card_pos, hcard000]; omega
  obtain ⟨v₁, hconstR⟩ := topR_const_of_col_support hp.pos
    hr.pos hne000 (hcol 0 hq.pos 0 hp.pos 0 hr.pos)
  obtain ⟨hinjQ, hinjP⟩ := inj_of_topR_const hnoP hnoQ hconstR
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ :=
    one_lt_card.mp (by rw [hcard000]; omega)
  obtain ⟨hactive, -, hgraphP, hgraphR⟩ :=
    active_zero_of_topQ_ne hp hq hr hpq hpr hqr hrp hpq' hp3
      hs hX hY hnoP hnoQ hnoR hres hk2 hkq hgrid hN hconst
      ⟨x₁, hx₁, x₂, hx₂, hinjQ x₁ hx₁ x₂ hx₂ hxne⟩
  have hconst0 : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X 0 j a c =
        SquareBatch5C.tableW X 0 j 0 0 :=
    fun j hj a ha c hc =>
      hconst 0 hq.pos j hj a ha c hc 0 hp.pos 0 hr.pos
  have hklep : k ≤ p := by
    obtain ⟨v₂, hv₂⟩ := hcol 0 hq.pos 0 hp.pos 0 hr.pos
    have h := SquareBatch78A4.total_le_of_col_support
      (A := SquareBatch78A2.upperTable X 0 0 0)
      (fun u v => SquareBatch78A2.upperTableNat_zero_or_one
        hnoQ 0 0 0 u.val v.val) hv₂
    rw [SquareBatch78A2.upperTable_sum hp.pos hr.pos,
      hcard000] at h
    exact_mod_cast h
  have hYcard : Y.card = k * (p * q * r) := by
    rw [← hs.card_eq, hN]
  have hconst_c : ∀ c < r, ∀ α β : ℕ,
      cubeMoment X 0 0 c α β 0 = cubeMoment X 0 0 0 α β 0 :=
    fun c hc α β => cubeMoment_const_c_of_active hp hr
      hconst0 hactive hgraphP hc α β
  have hconst_a : ∀ a < p, ∀ β γ : ℕ,
      cubeMoment X a 0 0 0 β γ = cubeMoment X 0 0 0 0 β γ :=
    fun a ha β γ => cubeMoment_const_a_of_active hp hr
      hconst0 hactive hgraphR ha β γ
  have hsingleQ : ∀ β : ℕ,
      (∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) ≠ 0 :=
    fun β => singleQ_ne_zero hp hq hr hpq hqr hgrid hk0 hkq
  have hsingleR : ∀ γ : ℕ,
      (∑ x ∈ X.filter (fun x => lowR x = 0),
        (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ topR x) ≠ 0 :=
    fun γ => singleR_ne_zero_col hp hq hr hpq hpr hqr hrp hpq'
      hp3 hs hX hY hnoP hnoQ hnoR hres hk2 hkq hgrid hN hconst
      hnotriple hcol
  rcases lt_or_eq_of_le hklep with hkp | hkp
  · exfalso
    have hM : ∀ α < p, ∀ β < q, ∀ γ < r,
        cubeMoment X 0 0 0 α β γ ≠ 0 := by
      intro α hα β hβ γ hγ
      by_cases hβ0 : β = 0
      · subst hβ0
        exact cubeMoment_ne_zero_col_beta_zero hp hcard000
          (fun hdvd => by
            have := Nat.le_of_dvd hk0 hdvd; omega)
          hconstR α γ
      · exact cubeMoment_ne_zero_of_beta_ne hp hq hr hpq hqr
          hcard000 hk0 hkq hβ hβ0 hinjQ α γ
    have hconst_b : ∀ b < q, ∀ α γ : ℕ,
        cubeMoment X 0 b 0 α 0 γ = cubeMoment X 0 0 0 α 0 γ :=
      fun b hb α γ => cubeMoment_const_b_of_table hp hr
        (htable hkp 0 hp.pos 0 hr.pos b hb 0 hq.pos) α γ
    exact false_of_packing hp hq hr hs hk2 hYcard
      (fun t t' hne => hmom_of_patterns hp hq hr hpq hpr hqr
        hM hconst_a hconst_b hconst_c
        (fun α => singleP_ne_zero hp hq hr hpq hpr hgrid hk0 hkp)
        hsingleQ hsingleR hne)
  · have hk_eq : k = p := hkp
    constructor
    · apply SquareBatch75B4.tilesG_of_grid_inj_k_eq_p
        (fun a ha b hb c hc => by
          rw [hgrid a ha b hb c hc, hk_eq])
      intro a b c x hx x' hx' hne
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      have ha : a < p := by
        rw [← hx1]; exact lowP_lt hp.pos x
      have hb : b < q := by
        rw [← hx2]; exact lowQ_lt hq.pos x
      have hc : c < r := by
        rw [← hx3]; exact lowR_lt hr.pos x
      obtain ⟨v₂, hconstR'⟩ := topR_const_of_col_support ha hc
        ⟨x, hx⟩ (hcol b hb a ha c hc)
      exact (inj_of_topR_const hnoP hnoQ hconstR').2
        x hx x' hx' hne
    · refine tilesG_Y_of_φLowQR hp hq hr hs hk_eq hYcard ?_
      intro t t' hne
      rw [φLowQR_eq_φLow3, φLowQR_eq_φLow3]
      have hne3 : ((⟨0, NeZero.pos p⟩, t.1, t.2) :
            Fin p × Fin q × Fin r) ≠
          (⟨0, NeZero.pos p⟩, t'.1, t'.2) := by
        intro h
        apply hne
        exact Prod.ext
          (by simpa using
            congrArg (fun z : Fin p × Fin q × Fin r => z.2.1) h)
          (by simpa using
            congrArg (fun z : Fin p × Fin q × Fin r => z.2.2) h)
      refine gram_ne_zero_of_alpha_eq hp hq hr hpq hpr hqr
        ?_ hconst_a hsingleQ hsingleR rfl hne3
      intro β hβ γ hγ hβγ
      by_cases hβ0 : β = 0
      · subst hβ0
        have hfact : cubeMoment X 0 0 0 0 0 γ =
              (k : ℂ) *
                (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ v₁ := by
            unfold cubeMoment
            rw [sum_congr rfl (g := fun _ : Sq p q r =>
              (ZMod.stdAddChar (1 : ZMod r) ^ γ) ^ v₁)
              (fun x hx => by rw [hconstR x hx]; simp),
              sum_const, hcard000, nsmul_eq_mul]
        rw [hfact]
        exact mul_ne_zero (by exact_mod_cast hk0.ne')
            (pow_ne_zero _ (pow_ne_zero _ (stdAddChar_ne_zero _)))
      · exact cubeMoment_ne_zero_of_beta_ne hp hq hr hpq hqr
            hcard000 hk0 hkq hβ hβ0 hinjQ 0 γ

set_option maxHeartbeats 800000 in
/-- **triple 型**：`k<r` 打包矛盾（R1），`k=r`
极大补集双岸铺砌（R2）。 -/
theorem tiles_of_triple
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k < q)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c')
    (htriple : ∃ x ∈ X, ∃ x' ∈ X,
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧ topP x ≠ topP x' ∧
      topQ x ≠ topQ x' ∧ topR x ≠ topR x')
    (hkler : k ≤ r)
    (hinjPR : ∀ a < p, ∀ b < q, ∀ c < r,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x'))
    (htable : ∀ a < p, ∀ c < r, ∀ b < q, ∀ b' < q,
      SquareBatch78A2.upperTable X a b c =
        SquareBatch78A2.upperTable X a b' c) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  classical
  have hk0 : 0 < k := by omega
  have hcard000 : (cube X 0 0 0).card = k :=
    hgrid 0 hp.pos 0 hq.pos 0 hr.pos
  have hinjP : ∀ x ∈ cube X 0 0 0, ∀ x' ∈ cube X 0 0 0,
      x ≠ x' → topP x ≠ topP x' :=
    (hinjPR 0 hp.pos 0 hq.pos 0 hr.pos).1
  have hinjR : ∀ x ∈ cube X 0 0 0, ∀ x' ∈ cube X 0 0 0,
      x ≠ x' → topR x ≠ topR x' :=
    (hinjPR 0 hp.pos 0 hq.pos 0 hr.pos).2
  have hinjQ : ∀ x ∈ cube X 0 0 0, ∀ x' ∈ cube X 0 0 0,
      x ≠ x' → topQ x ≠ topQ x' := by
    intro x hx x' hx' hne
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    exact (SquareBatch2B.triple_only hp hq hr hpq hpr hqr hs hY
      htriple hxX hx'X hne (by rw [hx1, hx'1])
      (by rw [hx2, hx'2]) (by rw [hx3, hx'3])).2.1
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ :=
    one_lt_card.mp (by rw [hcard000]; omega)
  obtain ⟨hactive, -, hgraphP, hgraphR⟩ :=
    active_zero_of_topQ_ne hp hq hr hpq hpr hqr hrp hpq' hp3
      hs hX hY hnoP hnoQ hnoR hres hk2 hkq hgrid hN hconst
      ⟨x₁, hx₁, x₂, hx₂, hinjQ x₁ hx₁ x₂ hx₂ hxne⟩
  have hconst0 : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X 0 j a c =
        SquareBatch5C.tableW X 0 j 0 0 :=
    fun j hj a ha c hc =>
      hconst 0 hq.pos j hj a ha c hc 0 hp.pos 0 hr.pos
  have hYcard : Y.card = k * (p * q * r) := by
    rw [← hs.card_eq, hN]
  have hconst_c : ∀ c < r, ∀ α β : ℕ,
      cubeMoment X 0 0 c α β 0 = cubeMoment X 0 0 0 α β 0 :=
    fun c hc α β => cubeMoment_const_c_of_active hp hr
      hconst0 hactive hgraphP hc α β
  have hconst_a : ∀ a < p, ∀ β γ : ℕ,
      cubeMoment X a 0 0 0 β γ = cubeMoment X 0 0 0 0 β γ :=
    fun a ha β γ => cubeMoment_const_a_of_active hp hr
      hconst0 hactive hgraphR ha β γ
  have hsingleP : ∀ α : ℕ,
      (∑ x ∈ X.filter (fun x => lowP x = 0),
        (ZMod.stdAddChar (1 : ZMod p) ^ α) ^ topP x) ≠ 0 :=
    fun α => singleP_ne_zero hp hq hr hpq hpr hgrid hk0
      (by omega)
  have hsingleQ : ∀ β : ℕ,
      (∑ x ∈ X.filter (fun x => lowQ x = 0),
        (ZMod.stdAddChar (1 : ZMod q) ^ β) ^ topQ x) ≠ 0 :=
    fun β => singleQ_ne_zero hp hq hr hpq hqr hgrid hk0 hkq
  rcases lt_or_eq_of_le hkler with hkr | hkr
  · exfalso
    have hM : ∀ α < p, ∀ β < q, ∀ γ < r,
        cubeMoment X 0 0 0 α β γ ≠ 0 := by
      intro α hα β hβ γ hγ
      by_cases hβ0 : β = 0
      · subst hβ0
        exact cubeMoment_ne_zero_triple_beta_zero hp hr hpr
          hcard000 hk0 (by omega) hα
          (fun _ hdvd => by
            have := Nat.le_of_dvd hk0 hdvd; omega)
          hinjP γ
      · exact cubeMoment_ne_zero_of_beta_ne hp hq hr hpq hqr
          hcard000 hk0 hkq hβ hβ0 hinjQ α γ
    have hconst_b : ∀ b < q, ∀ α γ : ℕ,
        cubeMoment X 0 b 0 α 0 γ = cubeMoment X 0 0 0 α 0 γ :=
      fun b hb α γ => cubeMoment_const_b_of_table hp hr
        (htable 0 hp.pos 0 hr.pos b hb 0 hq.pos) α γ
    exact false_of_packing hp hq hr hs hk2 hYcard
      (fun t t' hne => hmom_of_patterns hp hq hr hpq hpr hqr
        hM hconst_a hconst_b hconst_c hsingleP hsingleQ
        (fun γ => singleR_ne_zero hp hq hr hpr hqr hgrid hk0
          hkr) hne)
  · have hk_eq : k = r := hkr
    constructor
    · apply SquareBatch75B4.tilesG_of_grid_inj_k_eq_r
        (fun a ha b hb c hc => by
          rw [hgrid a ha b hb c hc, hk_eq])
      intro a b c x hx x' hx' hne
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      have ha : a < p := by
        rw [← hx1]; exact lowP_lt hp.pos x
      have hb : b < q := by
        rw [← hx2]; exact lowQ_lt hq.pos x
      have hc : c < r := by
        rw [← hx3]; exact lowR_lt hr.pos x
      exact (hinjPR a ha b hb c hc).2 x hx x' hx' hne
    · refine tilesG_Y_of_φLowPQ hp hq hr hs hk_eq hYcard ?_
      intro t t' hne
      rw [φLowPQ_eq_φLow3, φLowPQ_eq_φLow3]
      have hne3 : ((t.1, t.2, ⟨0, NeZero.pos r⟩) :
            Fin p × Fin q × Fin r) ≠
          (t'.1, t'.2, ⟨0, NeZero.pos r⟩) := by
        intro h
        apply hne
        exact Prod.ext (by simpa using congrArg Prod.fst h)
          (by simpa using
            congrArg (fun z : Fin p × Fin q × Fin r => z.2.1) h)
      refine gram_ne_zero_of_gamma_eq hp hq hr hpq hpr hqr
        ?_ hconst_c hsingleP hsingleQ rfl hne3
      intro α hα β hβ hαβ
      by_cases hβ0 : β = 0
      · subst hβ0
        have hα0 : α ≠ 0 := hαβ.resolve_right (by simp)
        exact cubeMoment_ne_zero_triple_beta_zero hp hr hpr
            hcard000 hk0 (by omega) hα
            (fun h => absurd h hα0) hinjP 0
      · exact cubeMoment_ne_zero_of_beta_ne hp hq hr hpq hqr
            hcard000 hk0 hkq hβ hβ0 hinjQ α 0


/-! ## 9. A3 组装：归一化残余 → 原核心本体 -/

set_option maxHeartbeats 800000 in
/-- **归一化残余双岸铺砌**（R3 全 inactive 经
77A2 `tiles_of_hinj`；行/列/triple 经 §8；
无比较器经 78A4 `no_comparer_false`）。 -/
theorem tiles_of_normalized
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk2 : 2 ≤ k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hN : X.card = k * (p * q * r))
    (hconst : ∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
      ∀ c' < r, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c') :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  classical
  have hk0 : 0 < k := by omega
  have hkq : k < q := by
    have hq5 : 5 ≤ q := by
      have hq4 : q ≠ 4 := by
        intro h
        rw [h] at hq
        norm_num at hq
      omega
    have h := SquareBatch7C.cube_lt_of_q_largest' hp hq hr hpq
      hpr hqr hs hY hnoP hnoQ hnoR hpq' (by omega) hq5 0 0 0
    rwa [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h
  by_cases hcomp : ∃ yP ∈ Y, ∃ yR ∈ Y,
      lowP yP ≠ 0 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR ≠ 0 ∧
      topQ yP ≠ topQ yR
  · by_cases htriple : ∃ x ∈ X, ∃ x' ∈ X,
        lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
        lowR x = lowR x' ∧ topP x ≠ topP x' ∧
        topQ x ≠ topQ x' ∧ topR x ≠ topR x'
    · obtain ⟨hkler, hinjPR, htable⟩ :=
        SquareBatch78A4.triple_alignment hp hq hr hpq hpr hqr
          hs hY hnoQ hk2 hgrid htriple hcomp
      exact tiles_of_triple hp hq hr hpq hpr hqr hrp hpq' hp3
        hs hX hY hnoP hnoQ hnoR hres hk2 hkq hgrid hN hconst
        htriple hkler hinjPR htable
    · have hnotriple : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
          lowP x = lowP x' → lowQ x = lowQ x' →
          lowR x = lowR x' →
          ¬ (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x ≠ topR x') := by
        intro x hx x' hx' _ h1 h2 h3 htop
        exact htriple ⟨x, hx, x', hx', h1, h2, h3,
          htop.1, htop.2.1, htop.2.2⟩
      rcases SquareBatch78A4.comparer_alignment hp hq hr hpq hpr
          hqr hrp hpq' hp3 hs hX hY hnoP hnoQ hnoR hres hk2 hkq
          hgrid hN hconst hnotriple hcomp with
          hinactive | ⟨hrow, htable⟩ | ⟨hcol, htable⟩
      · -- R3 全 inactive
        have hkler : k ≤ r := by
          have h := SquareBatch2B.card_cube_le_of_topR_inj (p := p) (q := q) (X := X) hr
            (fun x hx x' hx' h1 h2 h3 hne => by
              obtain ⟨j, _, hjtop⟩ :=
                hinactive (lowQ x) (lowQ_lt hq.pos x)
              exact (SquareBatch78A4.inactive_cube_inj_of_pair_only
                hp hq hr hpq hpr hqr hs hY hnoP hnoQ hnoR
                hnotriple hjtop (lowP_lt hp.pos x)
                (lowR_lt hr.pos x)).2
                x (mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩)
                x' (mem_filter.mpr ⟨hx', h1.symm, h2.symm,
                  h3.symm⟩) hne) 0 0 0
          rwa [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h
        have hinj : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
            SquareBatch5C.tableW X b j a c =
              (cube X a b c).card := by
          intro b hb
          obtain ⟨j, hj, hjtop⟩ := hinactive b hb
          refine ⟨j, hj, fun a ha c hc => ?_⟩
          unfold SquareBatch5C.tableW
          have hfilter : (cube X a b c).filter
              (fun x => topQ x = j) = cube X a b c := by
            ext x
            simp only [mem_filter]
            constructor
            · intro h; exact h.1
            · intro hx
              exact ⟨hx, hjtop a ha c hc x hx⟩
          rw [hfilter]
        exact (SquareBatch77A2.tiles_of_hinj hp hq hr hpq hpr
          hqr hs hX hY hnoP hnoQ hnoR hres hk0 hgrid
          (fun h => by
            have := Nat.le_of_dvd hk0 h.2; omega)
          (fun h => by
            have hkr : k = r :=
              le_antisymm hkler (Nat.le_of_dvd hk0 h.2)
            have := Nat.le_of_dvd hr.pos (hkr ▸ h.1)
            omega)
          (fun h => by
            have := Nat.le_of_dvd hk0 h.1; omega)
          hinj hN).2 hk2
      · exact tiles_of_row hp hq hr hpq hpr hqr hrp hpq' hp3
          hs hX hY hnoP hnoQ hnoR hres hk2 hkq hgrid hN hconst
          hrow htable
      · exact tiles_of_col hp hq hr hpq hpr hqr hrp hpq' hp3
          hs hX hY hnoP hnoQ hnoR hres hk2 hkq hgrid hN hconst
          hnotriple hcol htable
  · exact absurd (SquareBatch78A4.no_comparer_false hp hq hr
      hpq hpr hqr hrp hpq' hp3 hs hX hY hnoP hnoQ hnoR hres
      hk2 hkq hgrid hN hcomp) (by simp)

set_option maxHeartbeats 800000 in
/-- **原核心本体无条件**（hnoninj 真闭）：
`GridTiles220NonInjectiveSmallCore11` 签名逐字
（SquareBatch11C 原定义），k=1 经 77A2、k≥2 经
77A2 `core_reduction` 归一化 + 本文件三型/ inactive/
无比较器全支。 -/
theorem gridTiles220NonInjectiveSmallCore11_78A5 :
    SquareBatch11C.GridTiles220NonInjectiveSmallCore11 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres k hk0 hgrid hd1 hd2 hd3 _hinj _hwit hN hkB
    _hdata _hextra
  constructor
  · intro hk1
    exact SquareBatch77A2.tilesG_Y_of_core_hyps_k1 hp hq hr hpq
      hpr hqr hs hX hY hnoP hnoQ hnoR hres
      (fun a ha b hb c hc => by
        rw [hgrid a ha b hb c hc, hk1])
      (by rw [hN, hk1]; ring)
  · intro hk2
    obtain ⟨-, hcore⟩ := SquareBatch77A2.core_reduction hp hq hr
      hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hk0 hgrid hd1
      hd2 hd3 hN hkB
    rcases hcore hk2 with htiles | hresid
    · exact htiles
    · obtain ⟨P, Q, R, iP, iQ, iR, X', Y', hP, hQ, hR, hRP,
        hPQ, hP3, hs', hX', hY', hnoP', hnoQ', hnoR', hres',
        hgrid', hN', htransX, htransY, _b, _hb, hconst',
        _hkne1, _hprof, _hsum, _hdich⟩ := hresid
      haveI := iP
      haveI := iQ
      haveI := iR
      have htiles' := tiles_of_normalized (p := P) (q := Q)
        (r := R) hP hQ hR (ne_of_lt hPQ) (ne_of_gt hRP)
        (ne_of_gt (lt_trans hRP hPQ)) hRP hPQ hP3 hs' hX' hY'
        hnoP' hnoQ' hnoR' hres' hk2 hgrid' hN' hconst'
      exact ⟨htransX htiles'.1, htransY htiles'.2⟩

/-- `BinaryComparator22011` 无条件（77A1 消费原核心）。 -/
theorem binaryComparator22011_78A5 :
    SquareBatch11C.BinaryComparator22011 :=
  SquareBatch77A1.binaryComparator22011_of_noninj77
    gridTiles220NonInjectiveSmallCore11_78A5

/-- `TilesOfSqDvd22011` 无条件（77B5 消费原核心）。 -/
theorem tilesOfSqDvd22011_78A5 :
    SquareBatch11C.TilesOfSqDvd22011 :=
  SquareBatch77B5.tilesOfSqDvd22011_of_noninj77
    gridTiles220NonInjectiveSmallCore11_78A5

/-- `TilesOfBigCube22011` 无条件（77B5 消费原核心）。 -/
theorem tilesOfBigCube22011_78A5 :
    SquareBatch11C.TilesOfBigCube22011 :=
  SquareBatch77B5.tilesOfBigCube22011_of_noninj77
    gridTiles220NonInjectiveSmallCore11_78A5

/-! ## 回归真调用（具体素数 `(p,q,r) = (3,5,2)`） -/

/-- 回归：归一化双岸在 `(3,5,2)`、`k=2` 真调用。 -/
example {X Y : Finset (Sq 3 5 2)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 3 5 2), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 3 5 2), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hgrid : ∀ a < 3, ∀ b < 5, ∀ c < 2,
      (cube X a b c).card = 2)
    (hN : X.card = 2 * (3 * 5 * 2))
    (hconst : ∀ b' < 5, ∀ j < 5, ∀ a < 3, ∀ c < 2, ∀ a' < 3,
      ∀ c' < 2, SquareBatch5C.tableW X b' j a c =
        SquareBatch5C.tableW X b' j a' c') :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  tiles_of_normalized (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hY hnoP hnoQ hnoR hres
    (by norm_num) hgrid hN hconst

/-- 回归：原核心真调用（任意轴序 `(2,3,5)` 形经
`core_reduction` 归一化，结论逐字）。 -/
example : SquareBatch11C.GridTiles220NonInjectiveSmallCore11 :=
  gridTiles220NonInjectiveSmallCore11_78A5

#check @gridTiles220NonInjectiveSmallCore11_78A5
#check @binaryComparator22011_78A5
#check @tilesOfSqDvd22011_78A5
#check @tilesOfBigCube22011_78A5
#check @tiles_of_normalized
#check @tiles_of_row
#check @tiles_of_col
#check @tiles_of_triple
#print axioms gridTiles220NonInjectiveSmallCore11_78A5
#print axioms binaryComparator22011_78A5
#print axioms tilesOfSqDvd22011_78A5
#print axioms tilesOfBigCube22011_78A5
#print axioms tiles_of_normalized
#print axioms tiles_of_row
#print axioms tiles_of_col
#print axioms tiles_of_triple
#print axioms false_of_packing
#print axioms singleR_ne_zero_col

/-! ## 残余登记（batch78 A5，2026-12-26）

已真证（本文件，sorryAx 0、无新 supply Prop）：
- (R1) 打包矛盾：行 `k<r` / 列 `k<p` / triple `k<r`
  表跨切片恒定时自由低位打包 `φ(α,β,γ)` 差 moment
  全非零（立方 moment 三型恒非零 + 三 pattern：
  `αβ` product 图 `topP` 层值、`βγ` product 图
  `topR` 层值、`αγ` table 恒定、单轴短根和、列型
  单 `γ` 每切片 `topR` 在 `a` 恒定），与 `k≥2`
  注入打包基数矛盾（`false_of_packing`）。
- (R2) 极大补集：行/triple `k=r` 自由 `lowP,lowQ`、
  列 `k=p` 自由 `lowQ,lowR` shear 补集 moment 非零
  给 `TilesG Y`，X 侧 75B4 单射网格双岸。
- (R3) 全 inactive 支经 77A2 `tiles_of_hinj` 组装。
- A3 组装：78A1 repeated（经 78A4 切片分类内部
  消费）+ 77A2 k=1 + 无比较器（78A4）+ active/
  triple/inactive ⇒ 原核心
  `GridTiles220NonInjectiveSmallCore11` 本体
  **无条件真闭**（`gridTiles220NonInjectiveSmallCore11_78A5`，
  原签名逐字）；经 77A1/77B5
  `BinaryComparator22011`、`TilesOfSqDvd22011`、
  `TilesOfBigCube22011` 无条件版。
- 字面 iff 仍条件于 77B5 的 `hPQ`/`hB3P` 两残余
  （本线不涉）；hnoninj 一残余已 discharge。
- 根 `PaqBRC.lean` 未改；仓库未改。 -/


end PaqBRC.SquareBatch78A5
