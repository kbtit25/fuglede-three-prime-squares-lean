module

public import PaqBRC.SquareBatch2A
public import PaqBRC.SquareBatch2D

@[expose] public section

/-!
# 三平方支线第三批 A 路：bothFull 本体（note-214/215/216）

纸稿：`~/workspace/fuglede_square/纸稿/note-214.md`（§1 循环分类、§2 纯顶）、
`note-215.md`（§1 剥离/共指标、§§2–6 交叉线楔）、`note-216.md`
（§1 度数/线二分、§2 二元开关、§3 二元周期）、`note-222.md` §2。
输入：`PaqBRC.SquareBatch2A`（第四批 A 路已由根目录移入模块树）、
`PaqBRC.SquareBatch2D`（`ForwardSupplies.bothFull` 签名）。
环境恒为 `Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，
`p q r` 两两不同素数（允许 2）；不添大小门槛、点数假设。

## 本文件真证（无 sorry / admit / 占位 / 改命题 / 加假设绕过）

1. **214 §1 分类本体** `cyclicClassification214_proved :
   CyclicClassification214`：非空、无顶线、一切本原缩放矩零的立方
   残余 ⇒ 循环区间模型且 `k ≤ min p q r`。证明走纸面路线但只用
   `(1,1,1)` 矩：相对分圆系数相等（`coeff_eq_of_prime_sum`）⇒ 各
   r 平面混合对比恒定 ⇒ 平面差加性（整数）⇒ 开关形
   `1_U + 1_V - 1`（U,V 真非空，振荡恰 1）⇒ 不同变体 U 严格嵌套、
   V 反向嵌套 ⇒ 计数标签 `a(i), b(j), γ(t)` 满射且成员 ⟺ 循环区间。
2. **214 §2 / 215 §1 无条件化**：剥离二分、缺两大轴纯顶 ⇒ 周期、
   交叉线并形状（2A 的条件版代入 1）。
3. **215 §1 / 216 §1 共指标出口**：两岸共同纯顶两轴 ⇒ 两岸都铺砌
   （207 §A 的三平方特化初等版：H 纤维界 `A^f` + 纯标记预算
   `pureCount ≤ v_A(N)` + 显式补集，不借 207 本体）。
4. **216 §1 路由组装**：bothFull 按纯顶集 J 分流——共同两轴走 3，
   其余归到三个显式登记的最小卡点（见下），组装定理签名与
   `ForwardSupplies.bothFull` 完全匹配（素数/不同假设在外层，
   与 `square_forward_of_supplies` 的消费方式一致）。

## 最小卡点（显式 Prop 签名，未证，不冒充闭合）

* `CrossedWedge215`（2A 已登记）：215 §§2–6 加权折叠楔本体
  （cap、单位锚、`n = BC`、错误一元排除、图册与公共补集）。
* `SwitchReduction216`：216 §2 二元开关最终排除（开关形/合并矩
  非零已在 2A 闭合；最终排除需 215 加权折叠的单位图与相位矩，
  与楔共用同一套加权基础设施）。
* `PeriodExit216`：216 §1 单点 J 的整周期出口（奇轴 207 canonical
  共用补集 / 二元轴 216 §3 小包审计；周期商真谱对与提回已在
  batch1/2A 闭合，缺公共补集供给本体）。

三卡点任一未证前，**不标 bothFull 无条件闭合**；组装定理
`bothFull_of_blockers` 以三者为显式参数。
-/

namespace PaqBRC.SquareBatch3A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 小工具 -/

/-- 整数在任意 `adjoin ℚ {ζ_H}` 中。 -/
theorem intCast_mem_adjoin {H : ℕ} [NeZero H] (n : ℤ) :
    (n : ℂ) ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have h := IntermediateField.algebraMap_mem
    (IntermediateField.adjoin ℚ ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (n : ℚ)
  simpa using h

/-- 0/1 指示的整数值域。 -/
theorem ind_cases {P : Prop} [Decidable P] :
    (if P then (1 : ℤ) else 0) = 0 ∨ (if P then (1 : ℤ) else 0) = 1 := by
  by_cases h : P <;> simp [h]

/-! ## 1. 平面差开关形（214 §1 的组合核心）

`A B : Fin p → Fin q → ℤ` 为 0/1 平面、无整行/整列全 1，
差 `B - A` 加性且非零 ⇒ 差为开关形 `1_U + 1_V - 1`，
`U V` 真非空。纸面论证：差若只依赖一坐标则对面有整线；
两坐标振荡各 ≥ 1（整数值、非常量）且和 ≤ 2（差值域
`[-1,1]`），故各恰 1。 -/

theorem exists_switch_form_of_additive {p q : ℕ} [NeZero p] [NeZero q]
    {A B : Fin p → Fin q → ℤ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hArow : ∀ i, ∃ j, A i j = 0) (hAcol : ∀ j, ∃ i, A i j = 0)
    (hBrow : ∀ i, ∃ j, B i j = 0) (hBcol : ∀ j, ∃ i, B i j = 0)
    (hadd : ∃ α : Fin p → ℤ, ∃ β : Fin q → ℤ,
      ∀ i j, B i j - A i j = α i + β j)
    (hne : B ≠ A) :
    ∃ U : Finset (Fin p), ∃ V : Finset (Fin q),
      U.Nonempty ∧ U ≠ univ ∧ V.Nonempty ∧ V ≠ univ ∧
      ∀ i j, B i j - A i j =
        (if i ∈ U then 1 else 0) + (if j ∈ V then 1 else 0) - 1 := by
  classical
  obtain ⟨α, β, hαβ⟩ := hadd
  have hD : ∀ i j, B i j - A i j = -1 ∨ B i j - A i j = 0 ∨
      B i j - A i j = 1 := by
    intro i j
    rcases hA i j with h | h <;> rcases hB i j with h' | h' <;>
      simp [h, h']
  obtain ⟨i₁, j₁, hne₁⟩ : ∃ i j, B i j ≠ A i j := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun i => funext fun j => hcon i j)
  have hD₁ : B i₁ j₁ - A i₁ j₁ = -1 ∨ B i₁ j₁ - A i₁ j₁ = 1 := by
    rcases hD i₁ j₁ with h | h | h
    · exact Or.inl h
    · exact absurd (by omega : B i₁ j₁ = A i₁ j₁) hne₁
    · exact Or.inr h
  -- α 非常量：否则差在列 j₁ 上恒定，对面整列全 1。
  have hαnc : ∃ i, α i ≠ α i₁ := by
    by_contra hcon
    push Not at hcon
    rcases hD₁ with h | h
    · obtain ⟨i, hi⟩ := hAcol j₁
      have hDi : B i j₁ - A i j₁ = -1 := by
        rw [hαβ i₁ j₁] at h
        rw [hαβ i j₁]
        rw [hcon i]
        omega
      rw [hi] at hDi
      rcases hB i j₁ with h' | h' <;> omega
    · obtain ⟨i, hi⟩ := hBcol j₁
      have hDi : B i j₁ - A i j₁ = 1 := by
        rw [hαβ i₁ j₁] at h
        rw [hαβ i j₁]
        rw [hcon i]
        omega
      rw [hi] at hDi
      rcases hA i j₁ with h' | h' <;> omega
  have hβnc : ∃ j, β j ≠ β j₁ := by
    by_contra hcon
    push Not at hcon
    rcases hD₁ with h | h
    · obtain ⟨j, hj⟩ := hArow i₁
      have hDj : B i₁ j - A i₁ j = -1 := by
        rw [hαβ i₁ j₁] at h
        rw [hαβ i₁ j]
        rw [hcon j]
        omega
      rw [hj] at hDj
      rcases hB i₁ j with h' | h' <;> omega
    · obtain ⟨j, hj⟩ := hBrow i₁
      have hDj : B i₁ j - A i₁ j = 1 := by
        rw [hαβ i₁ j₁] at h
        rw [hαβ i₁ j]
        rw [hcon j]
        omega
      rw [hj] at hDj
      rcases hA i₁ j with h' | h' <;> omega
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image univ α
    ⟨i₁, mem_univ i₁⟩
  obtain ⟨imin, -, himin⟩ := Finset.exists_min_image univ α
    ⟨i₁, mem_univ i₁⟩
  obtain ⟨jmax, -, hjmax⟩ := Finset.exists_max_image univ β
    ⟨j₁, mem_univ j₁⟩
  obtain ⟨jmin, -, hjmin⟩ := Finset.exists_min_image univ β
    ⟨j₁, mem_univ j₁⟩
  have hαosc : 1 ≤ α imax - α imin := by
    obtain ⟨i, hi⟩ := hαnc
    have h1 := himin i (mem_univ i)
    have h2 := himax i (mem_univ i)
    have h3 := himin i₁ (mem_univ i₁)
    have h4 := himax i₁ (mem_univ i₁)
    omega
  have hβosc : 1 ≤ β jmax - β jmin := by
    obtain ⟨j, hj⟩ := hβnc
    have h1 := hjmin j (mem_univ j)
    have h2 := hjmax j (mem_univ j)
    have h3 := hjmin j₁ (mem_univ j₁)
    have h4 := hjmax j₁ (mem_univ j₁)
    omega
  have hDmax := hD imax jmax
  have hDmin := hD imin jmin
  rw [hαβ imax jmax] at hDmax
  rw [hαβ imin jmin] at hDmin
  have hosc : α imax - α imin = 1 ∧ β jmax - β jmin = 1 ∧
      α imax + β jmax = 1 := by omega
  refine ⟨univ.filter (fun i => α i = α imax),
    univ.filter (fun j => β j = β jmax),
    ⟨imax, mem_filter.mpr ⟨mem_univ imax, rfl⟩⟩, ?_,
    ⟨jmax, mem_filter.mpr ⟨mem_univ jmax, rfl⟩⟩, ?_, ?_⟩
  · intro hU
    have : imin ∈ univ.filter (fun i => α i = α imax) := by
      rw [hU]; exact mem_univ imin
    rw [mem_filter] at this
    omega
  · intro hV
    have : jmin ∈ univ.filter (fun j => β j = β jmax) := by
      rw [hV]; exact mem_univ jmin
    rw [mem_filter] at this
    omega
  · intro i j
    have hi1 := himin i (mem_univ i)
    have hi2 := himax i (mem_univ i)
    have hj1 := hjmin j (mem_univ j)
    have hj2 := hjmax j (mem_univ j)
    rw [hαβ i j]
    by_cases hiU : i ∈ univ.filter (fun i => α i = α imax) <;>
      by_cases hjV : j ∈ univ.filter (fun j => β j = β jmax) <;>
      simp only [mem_filter, mem_univ, true_and] at hiU hjV <;>
      simp [hiU, hjV] <;> omega

/-- **开关变体嵌套**（214 §1）：同一基线 `A` 的两个不同开关变体
`B C`，U 严格嵌套、V 反向严格嵌套。 -/
theorem switch_nested {p q : ℕ} [NeZero p] [NeZero q]
    {A B C : Fin p → Fin q → ℤ}
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1)
    (hBrow : ∀ i, ∃ j, B i j = 0) (hBcol : ∀ j, ∃ i, B i j = 0)
    (hCrow : ∀ i, ∃ j, C i j = 0) (hCcol : ∀ j, ∃ i, C i j = 0)
    {Ub : Finset (Fin p)} {Vb : Finset (Fin q)}
    {Uc : Finset (Fin p)} {Vc : Finset (Fin q)}
    (hBform : ∀ i j, B i j - A i j =
      (if i ∈ Ub then 1 else 0) + (if j ∈ Vb then 1 else 0) - 1)
    (hCform : ∀ i j, C i j - A i j =
      (if i ∈ Uc then 1 else 0) + (if j ∈ Vc then 1 else 0) - 1)
    (hne : C ≠ B) :
    (Ub ⊂ Uc ∧ Vc ⊂ Vb) ∨ (Uc ⊂ Ub ∧ Vb ⊂ Vc) := by
  classical
  -- C - B 加性，套开关形引理得 U' V'。
  have hadd : ∃ α : Fin p → ℤ, ∃ β : Fin q → ℤ,
      ∀ i j, C i j - B i j = α i + β j := by
    refine ⟨fun i => (if i ∈ Uc then 1 else 0) - (if i ∈ Ub then 1 else 0),
      fun j => (if j ∈ Vc then 1 else 0) - (if j ∈ Vb then 1 else 0),
      fun i j => by rw [← sub_sub_sub_cancel_right (C i j) (B i j) (A i j),
        hCform i j, hBform i j]; ring⟩
  obtain ⟨U', V', hU'ne, hU'proper, hV'ne, hV'proper, hform⟩ :=
    exists_switch_form_of_additive hB hC hBrow hBcol hCrow hCcol hadd hne
  obtain ⟨j₀, hj₀⟩ := hV'ne
  obtain ⟨i₀, hi₀⟩ := hU'ne
  -- P i := 1_Uc i - 1_Ub i 的振荡恰 1。
  set P : Fin p → ℤ := fun i =>
    (if i ∈ Uc then 1 else 0) - (if i ∈ Ub then 1 else 0) with hPdef
  set Q : Fin q → ℤ := fun j =>
    (if j ∈ Vc then 1 else 0) - (if j ∈ Vb then 1 else 0) with hQdef
  have hPQ : ∀ i j, C i j - B i j = P i + Q j := by
    intro i j
    rw [← sub_sub_sub_cancel_right (C i j) (B i j) (A i j),
      hCform i j, hBform i j]
    simp only [hPdef, hQdef]
    ring
  have hPle : ∀ i i', P i - P i' ≤ 1 := by
    intro i i'
    have h1 := hPQ i j₀
    have h2 := hPQ i' j₀
    rw [hform i j₀] at h1
    rw [hform i' j₀] at h2
    simp only [hj₀, if_true] at h1 h2
    by_cases hi : i ∈ U' <;> by_cases hi' : i' ∈ U' <;>
      simp [hi, hi'] at h1 h2 <;> omega
  have hQle : ∀ j j', Q j - Q j' ≤ 1 := by
    intro j j'
    have h1 := hPQ i₀ j
    have h2 := hPQ i₀ j'
    rw [hform i₀ j] at h1
    rw [hform i₀ j'] at h2
    simp only [hi₀, if_true] at h1 h2
    by_cases hj : j ∈ V' <;> by_cases hj' : j' ∈ V' <;>
      simp [hj, hj'] at h1 h2 <;> omega
  have hPexists : ∃ i i', P i - P i' = 1 := by
    obtain ⟨i', hi'⟩ : ∃ i, i ∉ U' := by
      by_contra hcon
      push Not at hcon
      exact hU'proper (eq_univ_of_forall hcon)
    refine ⟨i₀, i', ?_⟩
    have h1 := hPQ i₀ j₀
    have h2 := hPQ i' j₀
    rw [hform i₀ j₀] at h1
    rw [hform i' j₀] at h2
    simp only [hj₀, hi₀, hi', if_true, if_false] at h1 h2
    omega
  have hQexists : ∃ j j', Q j - Q j' = 1 := by
    obtain ⟨j', hj'⟩ : ∃ j, j ∉ V' := by
      by_contra hcon
      push Not at hcon
      exact hV'proper (eq_univ_of_forall hcon)
    refine ⟨j₀, j', ?_⟩
    have h1 := hPQ i₀ j₀
    have h2 := hPQ i₀ j'
    rw [hform i₀ j₀] at h1
    rw [hform i₀ j'] at h2
    simp only [hj₀, hi₀, hj', if_true, if_false] at h1 h2
    omega
  -- U 比较：不可比给出 P 振荡 2，相等给出振荡 0。
  have hUcomp : Ub ⊂ Uc ∨ Uc ⊂ Ub := by
    by_cases hsub : Ub ⊆ Uc
    · by_cases heq : Ub = Uc
      · exfalso
        obtain ⟨i, i', hii⟩ := hPexists
        simp only [hPdef, ← heq] at hii
        by_cases hi : i ∈ Ub <;> by_cases hi' : i' ∈ Ub <;>
          simp [hi, hi'] at hii
      · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
    · right
      rw [Finset.not_subset] at hsub
      obtain ⟨i, hiUb, hiUc⟩ := hsub
      constructor
      · intro i' hi'
        by_contra hi'Ub
        have h1 : P i = -1 := by simp [hPdef, hiUb, hiUc]
        have h2 : P i' = 1 := by simp [hPdef, hi', hi'Ub]
        have := hPle i' i
        omega
      · intro hle
        exact hiUc (hle hiUb)
  have hVcomp : Vb ⊂ Vc ∨ Vc ⊂ Vb := by
    by_cases hsub : Vb ⊆ Vc
    · by_cases heq : Vb = Vc
      · exfalso
        obtain ⟨j, j', hjj⟩ := hQexists
        simp only [hQdef, ← heq] at hjj
        by_cases hj : j ∈ Vb <;> by_cases hj' : j' ∈ Vb <;>
          simp [hj, hj'] at hjj
      · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
    · right
      rw [Finset.not_subset] at hsub
      obtain ⟨j, hjVb, hjVc⟩ := hsub
      constructor
      · intro j' hj'
        by_contra hj'Vb
        have h1 : Q j = -1 := by simp [hQdef, hjVb, hjVc]
        have h2 : Q j' = 1 := by simp [hQdef, hj', hj'Vb]
        have := hQle j' j
        omega
      · intro hle
        exact hjVc (hle hjVb)
  -- 反向：同向嵌套使 C - B 同号，与开关形取 ±1 矛盾。
  obtain ⟨i', hi'⟩ : ∃ i, i ∉ U' := by
    by_contra hcon
    push Not at hcon
    exact hU'proper (eq_univ_of_forall hcon)
  obtain ⟨j', hj'⟩ : ∃ j, j ∉ V' := by
    by_contra hcon
    push Not at hcon
    exact hV'proper (eq_univ_of_forall hcon)
  have hDpos : C i₀ j₀ - B i₀ j₀ = 1 := by
    rw [hform i₀ j₀]; simp [hi₀, hj₀]
  have hDneg : C i' j' - B i' j' = -1 := by
    rw [hform i' j']; simp [hi', hj']
  rcases hUcomp with hU | hU <;> rcases hVcomp with hV | hV
  · exfalso
    have h1 := hPQ i' j'
    have hP : 0 ≤ P i' := by
      by_cases h2 : i' ∈ Ub
      · have h1 := (Finset.ssubset_iff_subset_ne.mp hU).1 h2
        simp [hPdef, h1, h2]
      · by_cases h1 : i' ∈ Uc <;> simp [hPdef, h1, h2]
    have hQ : 0 ≤ Q j' := by
      by_cases h2 : j' ∈ Vb
      · have h1 := (Finset.ssubset_iff_subset_ne.mp hV).1 h2
        simp [hQdef, h1, h2]
      · by_cases h1 : j' ∈ Vc <;> simp [hQdef, h1, h2]
    omega
  · exact Or.inl ⟨hU, hV⟩
  · exact Or.inr ⟨hU, hV⟩
  · exfalso
    have h1 := hPQ i₀ j₀
    have hP : P i₀ ≤ 0 := by
      by_cases h1 : i₀ ∈ Uc
      · have h2 := (Finset.ssubset_iff_subset_ne.mp hU).1 h1
        simp [hPdef, h1, h2]
      · by_cases h2 : i₀ ∈ Ub <;> simp [hPdef, h1, h2]
    have hQ : Q j₀ ≤ 0 := by
      by_cases h1 : j₀ ∈ Vc
      · have h2 := (Finset.ssubset_iff_subset_ne.mp hV).1 h1
        simp [hQdef, h1, h2]
      · by_cases h2 : j₀ ∈ Vb <;> simp [hQdef, h1, h2]
    omega

/-! ## 2. 立方残余的指示函数与平面 -/

/-- 立方 `(a,b,c)` 内顶位 `(i,j,t)` 处的 0/1 指示。 -/
def ind (R : Finset (Sq p q r)) (a b c : ℕ)
    (i : Fin p) (j : Fin q) (t : Fin r) : ℤ :=
  if mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R
    then 1 else 0

/-- 固定 r 顶位 `t` 的 p×q 平面。 -/
def plane (R : Finset (Sq p q r)) (a b c : ℕ) (t : Fin r) :
    Fin p → Fin q → ℤ :=
  fun i j => ind R a b c i j t

theorem ind_cases' (R : Finset (Sq p q r)) (a b c : ℕ)
    (i : Fin p) (j : Fin q) (t : Fin r) :
    ind R a b c i j t = 0 ∨ ind R a b c i j t = 1 :=
  ind_cases

theorem ind_eq_one_iff {R : Finset (Sq p q r)} {a b c : ℕ}
    {i : Fin p} {j : Fin q} {t : Fin r} :
    ind R a b c i j t = 1 ↔
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R := by
  unfold ind
  by_cases h : mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R <;>
    simp [h]

theorem shiftTopP_mkTop {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (i : Fin p) (j : Fin q) (t : Fin r) :
    shiftTopP (mkTop (p := p) (q := q) (r := r) a b c 0 j.val t.val) i.val =
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  apply eq_of_low_top
  · rw [lowP_shiftTopP hp0 _ i.isLt, lowP_mkTop ha (by omega : (0:ℕ) < p),
      lowP_mkTop ha i.isLt]
  · rw [topP_shiftTopP hp0 _ i.isLt, topP_mkTop ha i.isLt]
  · rfl
  · rfl
  · rfl
  · rfl

theorem shiftTopQ_mkTop {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (i : Fin p) (j : Fin q) (t : Fin r) :
    shiftTopQ (mkTop (p := p) (q := q) (r := r) a b c i.val 0 t.val) j.val =
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le b) hb
  apply eq_of_low_top
  · rfl
  · rfl
  · rw [lowQ_shiftTopQ hq0 _ j.isLt, lowQ_mkTop hb (by omega : (0:ℕ) < q),
      lowQ_mkTop hb j.isLt]
  · rw [topQ_shiftTopQ hq0 _ j.isLt, topQ_mkTop hb j.isLt]
  · rfl
  · rfl

theorem shiftTopR_mkTop {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (i : Fin p) (j : Fin q) (t : Fin r) :
    shiftTopR (mkTop (p := p) (q := q) (r := r) a b c i.val j.val 0) t.val =
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val := by
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le c) hc
  apply eq_of_low_top
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [lowR_shiftTopR hr0 _ t.isLt, lowR_mkTop hc (by omega : (0:ℕ) < r),
      lowR_mkTop hc t.isLt]
  · rw [topR_shiftTopR hr0 _ t.isLt, topR_mkTop hc t.isLt]

/-- 无顶线 ⇒ 每平面每行有 0。 -/
theorem exists_plane_row_eq_zero {R : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hfree : NoTopLine R)
    (t : Fin r) (i : Fin p) : ∃ j, plane R a b c t i j = 0 := by
  by_contra hcon
  push Not at hcon
  apply hfree (lineQ (mkTop (p := p) (q := q) (r := r) a b c i.val 0 t.val))
    (Or.inr (Or.inl ⟨_, rfl⟩))
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  rw [mem_range] at hj
  rw [shiftTopQ_mkTop ha hb hc i ⟨j, hj⟩ t]
  have h1 : plane R a b c t i ⟨j, hj⟩ = 1 := by
    rcases ind_cases' R a b c i ⟨j, hj⟩ t with h | h
    · exact absurd h (hcon ⟨j, hj⟩)
    · exact h
  exact ind_eq_one_iff.mp h1

/-- 无顶线 ⇒ 每平面每列有 0。 -/
theorem exists_plane_col_eq_zero {R : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hfree : NoTopLine R)
    (t : Fin r) (j : Fin q) : ∃ i, plane R a b c t i j = 0 := by
  by_contra hcon
  push Not at hcon
  apply hfree (lineP (mkTop (p := p) (q := q) (r := r) a b c 0 j.val t.val))
    (Or.inl ⟨_, rfl⟩)
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  rw [mem_range] at hi
  rw [shiftTopP_mkTop ha hb hc ⟨i, hi⟩ j t]
  have h1 : plane R a b c t ⟨i, hi⟩ j = 1 := by
    rcases ind_cases' R a b c ⟨i, hi⟩ j t with h | h
    · exact absurd h (hcon ⟨i, hi⟩)
    · exact h
  exact ind_eq_one_iff.mp h1

/-- 无顶线 ⇒ 每条 r 纤维有 0。 -/
theorem exists_ind_fibre_eq_zero {R : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hfree : NoTopLine R)
    (i : Fin p) (j : Fin q) : ∃ t, ind R a b c i j t = 0 := by
  by_contra hcon
  push Not at hcon
  apply hfree (lineR (mkTop (p := p) (q := q) (r := r) a b c i.val j.val 0))
    (Or.inr (Or.inr ⟨_, rfl⟩))
  intro y hy
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
  rw [mem_range] at ht
  rw [shiftTopR_mkTop ha hb hc i j ⟨t, ht⟩]
  have h1 : ind R a b c i j ⟨t, ht⟩ = 1 := by
    rcases ind_cases' R a b c i j ⟨t, ht⟩ with h | h
    · exact absurd h (hcon ⟨t, ht⟩)
    · exact h
  exact ind_eq_one_iff.mp h1

/-! ## 3. 矩展开与平面对比恒定（214 §1 Fourier 输入） -/

/-- `(1,1,1)` 缩放矩按平面展开。 -/
theorem scaledTopMoment_eq_sum_plane {Y R : Finset (Sq p q r)} {a b c : ℕ}
    (ha : a < p) (hb : b < q) (hc : c < r) (hR : R ⊆ cube Y a b c) :
    scaledTopMoment R 1 1 1 =
      ∑ t : Fin r, (ZMod.stdAddChar (1 : ZMod r)) ^ t.val *
        ∑ i : Fin p, ∑ j : Fin q, (plane R a b c t i j : ℂ) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ i.val *
          (ZMod.stdAddChar (1 : ZMod q)) ^ j.val := by
  classical
  set φ : Fin p × Fin q × Fin r → Sq p q r := fun x =>
    mkTop (p := p) (q := q) (r := r) a b c x.1.val x.2.1.val x.2.2.val with hφ
  have hφinj : Function.Injective φ := by
    intro x x' hxx
    have h1 : x.1.val = x'.1.val := by
      have := congrArg topP hxx
      rwa [topP_mkTop ha x.1.isLt, topP_mkTop ha x'.1.isLt] at this
    have h2 : x.2.1.val = x'.2.1.val := by
      have := congrArg topQ hxx
      rwa [topQ_mkTop hb x.2.1.isLt, topQ_mkTop hb x'.2.1.isLt] at this
    have h3 : x.2.2.val = x'.2.2.val := by
      have := congrArg topR hxx
      rwa [topR_mkTop hc x.2.2.isLt, topR_mkTop hc x'.2.2.isLt] at this
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  set g : Sq p q r → ℂ := fun y => if y ∈ R then
    (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
    (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
    (ZMod.stdAddChar (1 : ZMod r)) ^ topR y else 0 with hg
  have hRsub : R ⊆ univ.image φ := by
    intro y hy
    have hyCube : y ∈ cube Y a b c := hR hy
    refine mem_image.mpr ⟨(⟨topP y, topP_lt (lt_of_le_of_lt (Nat.zero_le a) ha) y⟩,
      ⟨topQ y, topQ_lt (lt_of_le_of_lt (Nat.zero_le b) hb) y⟩,
      ⟨topR y, topR_lt (lt_of_le_of_lt (Nat.zero_le c) hc) y⟩), mem_univ _, ?_⟩
    show φ _ = y
    rw [hφ]
    simp only
    exact (eq_mkTop_of_mem_cube ha hb hc hyCube).symm
  have hLHS : scaledTopMoment R 1 1 1 = ∑ y ∈ univ.image φ, g y := by
    rw [← Finset.sum_subset hRsub (fun y _ hyR => by simp [hg, hyR])]
    unfold scaledTopMoment
    apply sum_congr rfl
    intro y hy
    simp [hg, hy]
  rw [hLHS, sum_image (fun x _ x' _ hxx => hφinj hxx)]
  rw [Fintype.sum_prod_type (fun x : Fin p × Fin q × Fin r => g (φ x))]
  have hinner : ∀ i : Fin p, ∑ x : Fin q × Fin r, g (φ (i, x)) =
      ∑ j : Fin q, ∑ t : Fin r, g (φ (i, j, t)) :=
    fun i => Fintype.sum_prod_type (fun x : Fin q × Fin r => g (φ (i, x)))
  rw [sum_congr rfl (fun i _ => hinner i)]
  -- RHS 化为三重和
  have hRHS : ∀ t : Fin r, (ZMod.stdAddChar (1 : ZMod r)) ^ t.val *
        ∑ i : Fin p, ∑ j : Fin q, (plane R a b c t i j : ℂ) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ i.val *
          (ZMod.stdAddChar (1 : ZMod q)) ^ j.val =
      ∑ i : Fin p, ∑ j : Fin q, (ZMod.stdAddChar (1 : ZMod r)) ^ t.val *
        ((plane R a b c t i j : ℂ) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ i.val *
          (ZMod.stdAddChar (1 : ZMod q)) ^ j.val) := by
    intro t
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  conv_rhs => rw [sum_congr rfl (fun t _ => hRHS t), Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  show g (φ (i, j, t)) = _
  rw [hg]
  simp only [hφ]
  rw [topP_mkTop ha i.isLt, topQ_mkTop hb j.isLt, topR_mkTop hc t.isLt]
  by_cases hmem : mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R
  · have hplane : plane R a b c t i j = 1 := ind_eq_one_iff.mpr hmem
    simp [hmem, hplane]
    ring
  · have hplane : plane R a b c t i j = 0 := by
      rcases ind_cases' R a b c i j t with h | h
      · exact h
      · exact absurd (ind_eq_one_iff.mp h) hmem
    simp [hmem, hplane]

/-- 平面混合对比 `∑ ζ_p^i ζ_q^j · plane`。 -/
noncomputable def planeContrast (R : Finset (Sq p q r)) (a b c : ℕ)
    (t : Fin r) : ℂ :=
  ∑ i : Fin p, ∑ j : Fin q, (plane R a b c t i j : ℂ) *
    (ZMod.stdAddChar (1 : ZMod p)) ^ i.val *
    (ZMod.stdAddChar (1 : ZMod q)) ^ j.val

/-- **平面对比恒定**：`(1,1,1)` 矩零 ⇒ 各 r 平面对比相等
（相对分圆系数相等，系数在 `adjoin ℚ {ζ_{pq}}` 中）。 -/
theorem planeContrast_eq {Y R : Finset (Sq p q r)} {a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a < p) (hb : b < q) (hc : c < r) (hR : R ⊆ cube Y a b c)
    (hmom : scaledTopMoment R 1 1 1 = 0) (t t₀ : Fin r) :
    planeContrast R a b c t = planeContrast R a b c t₀ := by
  classical
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  set C : ℕ → ℂ := fun s => if hs : s < r then
    planeContrast R a b c ⟨s, hs⟩ else 0 with hC
  have hCmem : ∀ s < r, C s ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (p * q))} : Set ℂ) := by
    intro s hs
    rw [hC]
    simp only [dif_pos hs]
    unfold planeContrast
    apply sum_mem
    intro i _
    apply sum_mem
    intro j _
    exact mul_mem (mul_mem (intCast_mem_adjoin _)
      (zeta_pow_mem_adjoin (dvd_mul_right p q) i.val))
      (zeta_pow_mem_adjoin (dvd_mul_left q p) j.val)
  have hsum : ∑ s ∈ range r, (ZMod.stdAddChar (1 : ZMod r) ^ 1) ^ s * C s
      = 0 := by
    calc ∑ s ∈ range r, (ZMod.stdAddChar (1 : ZMod r) ^ 1) ^ s * C s
        = ∑ t : Fin r, (ZMod.stdAddChar (1 : ZMod r)) ^ t.val *
            planeContrast R a b c t := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun s => (ZMod.stdAddChar (1 : ZMod r) ^ 1) ^ s * C s) r]
          apply sum_congr rfl
          intro s _
          rw [hC]
          simp only [dif_pos s.isLt, pow_one]
      _ = scaledTopMoment R 1 1 1 :=
          (scaledTopMoment_eq_sum_plane ha hb hc hR).symm
      _ = 0 := hmom
  have hcop : Nat.Coprime r (p * q) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
      ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr))
  have h := coeff_eq_of_prime_sum hr hcop C hCmem 1 hr.not_dvd_one hsum
    t.isLt t₀.isLt
  rw [hC] at h
  simp only [dif_pos t.isLt, dif_pos t₀.isLt] at h
  exact h

/-- **平面差加性**（214 §1）：任意两平面之差为行函数加列函数
（整数值）。两次相对系数相等：先 p 方向行对比恒定，
再 q 方向差函数恒定。 -/
theorem plane_diff_additive {Y R : Finset (Sq p q r)} {a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a < p) (hb : b < q) (hc : c < r) (hR : R ⊆ cube Y a b c)
    (hmom : scaledTopMoment R 1 1 1 = 0) (t t₀ : Fin r) :
    ∃ α : Fin p → ℤ, ∃ β : Fin q → ℤ, ∀ i j,
      plane R a b c t i j - plane R a b c t₀ i j = α i + β j := by
  classical
  set D : Fin p → Fin q → ℤ := fun i j =>
    plane R a b c t i j - plane R a b c t₀ i j with hD
  set E : Fin p → ℂ := fun i => ∑ j : Fin q,
    (ZMod.stdAddChar (1 : ZMod q)) ^ j.val * (D i j : ℂ) with hE
  have hEsum : ∑ i : Fin p, (ZMod.stdAddChar (1 : ZMod p)) ^ i.val * E i
      = 0 := by
    have hcontrast := planeContrast_eq hp hq hr hpr hqr ha hb hc hR hmom t t₀
    unfold planeContrast at hcontrast
    rw [← sub_eq_zero] at hcontrast
    rw [← hcontrast, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [hE]
    simp only
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have hDcast : (D i j : ℂ) = (plane R a b c t i j : ℂ) -
        (plane R a b c t₀ i j : ℂ) := by
      rw [hD]
      simp only
      push_cast
      ring
    rw [hDcast]
    ring
  -- E 恒定
  have hEconst : ∀ i : Fin p, E i = E ⟨0, hp.pos⟩ := by
    intro i
    set C : ℕ → ℂ := fun s => if hs : s < p then E ⟨s, hs⟩ else 0 with hC
    have hCmem : ∀ s < p, C s ∈ IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) := by
      intro s hs
      rw [hC]
      simp only [dif_pos hs, hE]
      apply sum_mem
      intro j _
      exact mul_mem (zeta_pow_mem_adjoin dvd_rfl j.val)
        (intCast_mem_adjoin _)
    have hsum : ∑ s ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ s * C s
        = 0 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun s => (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ s * C s) p,
        ← hEsum]
      apply sum_congr rfl
      intro s _
      rw [hC]
      simp only [dif_pos s.isLt, pow_one]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have h := coeff_eq_of_prime_sum hp hcop C hCmem 1 hp.not_dvd_one hsum
      i.isLt hp.pos
    rw [hC] at h
    simp only [dif_pos i.isLt, dif_pos hp.pos] at h
    exact h
  -- 差函数 G_j = D i j - D 0 j 恒定
  have hGconst : ∀ (i : Fin p) (j : Fin q),
      D i j - D ⟨0, hp.pos⟩ j = D i ⟨0, hq.pos⟩ - D ⟨0, hp.pos⟩ ⟨0, hq.pos⟩ := by
    intro i j
    set C : ℕ → ℂ := fun s => if hs : s < q then
      ((D i ⟨s, hs⟩ - D ⟨0, hp.pos⟩ ⟨s, hs⟩ : ℤ) : ℂ) else 0 with hC
    have hCmem : ∀ s < q, C s ∈ IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod 1)} : Set ℂ) := by
      intro s hs
      rw [hC]
      simp only [dif_pos hs]
      exact intCast_mem_adjoin _
    have hsum : ∑ s ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ s * C s
        = 0 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun s => (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ s * C s) q]
      have hEi : E i - E ⟨0, hp.pos⟩ = 0 := sub_eq_zero.mpr (hEconst i)
      rw [← hEi, hE]
      simp only
      rw [← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [hC]
      simp only [dif_pos j.isLt, pow_one]
      push_cast
      ring
    have hcop : Nat.Coprime q 1 := Nat.coprime_one_right q
    have h := coeff_eq_of_prime_sum hq hcop C hCmem 1 hq.not_dvd_one hsum
      j.isLt hq.pos
    rw [hC] at h
    simp only [dif_pos j.isLt, dif_pos hq.pos] at h
    exact_mod_cast h
  refine ⟨fun i => D i ⟨0, hq.pos⟩ - D ⟨0, hp.pos⟩ ⟨0, hq.pos⟩,
    fun j => D ⟨0, hp.pos⟩ j, fun i j => ?_⟩
  have h := hGconst i j
  show D i j = (D i ⟨0, hq.pos⟩ - D ⟨0, hp.pos⟩ ⟨0, hq.pos⟩) +
    D ⟨0, hp.pos⟩ j
  omega

/-! ## 4. 214 §1 分类本体 -/

/-- 循环区间 `[a,b)`（`a b ∈ [1,k]`，`k` 识别为 0）的整数刻画。 -/
theorem inCyclicInterval_iff_of_mem {k a b s : ℕ} (hk : 0 < k)
    (ha : 1 ≤ a) (ha2 : a ≤ k) (hb : 1 ≤ b) (hb2 : b ≤ k) (hs : s < k) :
    InCyclicInterval ⟨a % k, Nat.mod_lt a hk⟩ ⟨b % k, Nat.mod_lt b hk⟩
        ⟨s, hs⟩ ↔
      (a ≤ s ∧ s < b) ∨ (b < a ∧ (a ≤ s ∨ s < b)) := by
  have hmod : ∀ x : ℕ, x ≤ k → (x + k - a % k) % k =
      if a ≤ x then x - a else x + k - a := by
    intro x hx
    by_cases hak : a = k
    · rw [hak]
      simp only [Nat.mod_self, Nat.sub_zero]
      by_cases hax : k ≤ x
      · have hxeq : x = k := le_antisymm hx hax
        rw [hxeq]
        simp
      · rw [if_neg hax, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x < k)]
        omega
    · have ha' : a < k := lt_of_le_of_ne ha2 hak
      rw [Nat.mod_eq_of_lt ha']
      by_cases hax : a ≤ x
      · rw [if_pos hax]
        have heq : x + k - a = (x - a) + k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hax, Nat.mod_eq_of_lt (by omega)]
  have hmodb : (b % k + k - a % k) % k =
      if a ≤ b then b - a else b + k - a := by
    by_cases hbk : b = k
    · rw [hbk, Nat.mod_self, if_pos ha2, Nat.zero_add]
      by_cases hak : a = k
      · rw [hak]
        simp
      · have ha' : a < k := lt_of_le_of_ne ha2 hak
        rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt (by omega : k - a < k)]
    · have hb' : b < k := lt_of_le_of_ne hb2 hbk
      rw [Nat.mod_eq_of_lt hb']
      exact hmod b hb2
  unfold InCyclicInterval
  simp only
  rw [hmod s (le_of_lt hs), hmodb]
  by_cases h1 : a ≤ s <;> by_cases h2 : a ≤ b <;> simp [h1, h2] <;> omega

/-- **214 §1 分类本体**：`CyclicClassification214` 无条件成立。
平面差开关形 + 嵌套链 + 计数标签（见文件头）。 -/
theorem cyclicClassification214_proved : CyclicClassification214 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr Y R a b c ha hb hc hR hRne hfree
    hmomAll
  classical
  have hmom : scaledTopMoment R 1 1 1 = 0 :=
    hmomAll 1 1 1 hp.not_dvd_one hq.not_dvd_one hr.not_dvd_one
  obtain ⟨y0, hy0⟩ := hRne
  have hy0cube : y0 ∈ cube Y a b c := hR hy0
  set i0 : Fin p := ⟨topP y0, topP_lt hp.pos y0⟩ with hi0
  set j0 : Fin q := ⟨topQ y0, topQ_lt hq.pos y0⟩ with hj0
  set t0 : Fin r := ⟨topR y0, topR_lt hr.pos y0⟩ with ht0
  have hbase1 : plane R a b c t0 i0 j0 = 1 := by
    apply ind_eq_one_iff.mpr
    show mkTop (p := p) (q := q) (r := r) a b c (topP y0) (topQ y0)
        (topR y0) ∈ R
    rw [← eq_mkTop_of_mem_cube ha hb hc hy0cube]
    exact hy0
  set A0 : Fin p → Fin q → ℤ := plane R a b c t0 with hA0
  set Pset : Finset (Fin p → Fin q → ℤ) := univ.image (plane R a b c)
    with hPset
  set Vset : Finset (Fin p → Fin q → ℤ) := Pset.erase A0 with hVset
  set k : ℕ := Pset.card with hkdef
  have hA0mem : A0 ∈ Pset := mem_image.mpr ⟨t0, mem_univ t0, rfl⟩
  have hplane_mem : ∀ t, plane R a b c t ∈ Pset :=
    fun t => mem_image.mpr ⟨t, mem_univ t, rfl⟩
  have hk2 : 2 ≤ k := by
    obtain ⟨t1, ht1⟩ := exists_ind_fibre_eq_zero ha hb hc hfree i0 j0
    have hne : plane R a b c t1 ≠ A0 := by
      intro heq
      have hval : plane R a b c t1 i0 j0 = A0 i0 j0 :=
        congrFun (congrFun heq i0) j0
      rw [hbase1] at hval
      exact one_ne_zero (hval.symm.trans ht1)
    exact Finset.one_lt_card.mpr
      ⟨A0, hA0mem, plane R a b c t1, hplane_mem t1, Ne.symm hne⟩
  have hVcard : Vset.card = k - 1 := by
    rw [hVset, card_erase_of_mem hA0mem]
  have hplane_val : ∀ t i j, plane R a b c t i j = 0 ∨
      plane R a b c t i j = 1 := fun t i j => ind_cases' R a b c i j t
  have hplane_row : ∀ t i, ∃ j, plane R a b c t i j = 0 :=
    fun t i => exists_plane_row_eq_zero ha hb hc hfree t i
  have hplane_col : ∀ t j, ∃ i, plane R a b c t i j = 0 :=
    fun t j => exists_plane_col_eq_zero ha hb hc hfree t j
  -- 每个变体平面的开关形数据
  have hex : ∀ P, P ∈ Vset → ∃ U : Finset (Fin p), ∃ V : Finset (Fin q),
      U.Nonempty ∧ U ≠ univ ∧ V.Nonempty ∧ V ≠ univ ∧
      ∀ i j, P i j - A0 i j =
        (if i ∈ U then 1 else 0) + (if j ∈ V then 1 else 0) - 1 := by
    intro P hP
    obtain ⟨hPne, hPset'⟩ := mem_erase.mp hP
    obtain ⟨t, -, ht⟩ := mem_image.mp hPset'
    subst ht
    apply exists_switch_form_of_additive (A := A0) (B := plane R a b c t)
    · intro i j; exact hplane_val t0 i j
    · intro i j; exact hplane_val t i j
    · intro i; exact hplane_row t0 i
    · intro j; exact hplane_col t0 j
    · intro i; exact hplane_row t i
    · intro j; exact hplane_col t j
    · exact plane_diff_additive hp hq hr hpq hpr hqr ha hb hc hR hmom t t0
    · exact hPne
  set Uof : (Fin p → Fin q → ℤ) → Finset (Fin p) := fun P =>
    if h : P ∈ Vset then Classical.choose (hex P h) else ∅ with hUof
  set Vof : (Fin p → Fin q → ℤ) → Finset (Fin q) := fun P =>
    if h : P ∈ Vset then
      Classical.choose (Classical.choose_spec (hex P h)) else ∅ with hVof
  have hspec : ∀ P ∈ Vset, (Uof P).Nonempty ∧ Uof P ≠ univ ∧
      (Vof P).Nonempty ∧ Vof P ≠ univ ∧
      ∀ i j, P i j - A0 i j =
        (if i ∈ Uof P then 1 else 0) + (if j ∈ Vof P then 1 else 0) - 1 := by
    intro P hP
    have h2 := Classical.choose_spec (Classical.choose_spec (hex P hP))
    rw [hUof, hVof]
    simp only [dif_pos hP]
    exact h2
  have hnested : ∀ P ∈ Vset, ∀ Q ∈ Vset, P ≠ Q →
      (Uof P ⊂ Uof Q ∧ Vof Q ⊂ Vof P) ∨
      (Uof Q ⊂ Uof P ∧ Vof P ⊂ Vof Q) := by
    intro P hP Q hQ hPQ
    obtain ⟨tP, -, htP⟩ := mem_image.mp (mem_erase.mp hP).2
    obtain ⟨tQ, -, htQ⟩ := mem_image.mp (mem_erase.mp hQ).2
    subst htP
    subst htQ
    apply switch_nested (A := A0) (B := plane R a b c tP)
      (C := plane R a b c tQ)
    · intro i j; exact hplane_val tP i j
    · intro i j; exact hplane_val tQ i j
    · intro i; exact hplane_row tP i
    · intro j; exact hplane_col tP j
    · intro i; exact hplane_row tQ i
    · intro j; exact hplane_col tQ j
    · exact (hspec _ hP).2.2.2.2
    · exact (hspec _ hQ).2.2.2.2
    · exact Ne.symm hPQ
  -- 秩：U 严格包含的变体个数 + 1
  set rank : (Fin p → Fin q → ℤ) → ℕ := fun P =>
    (Vset.filter (fun Q => Uof Q ⊂ Uof P)).card + 1 with hrank
  have hrank_strict : ∀ P ∈ Vset, ∀ Q ∈ Vset, Uof P ⊂ Uof Q →
      rank P < rank Q := by
    intro P hP Q hQ hsub
    have hssub : Vset.filter (fun X => Uof X ⊂ Uof P) ⊂
        Vset.filter (fun X => Uof X ⊂ Uof Q) := by
      constructor
      · intro X hX
        rw [mem_filter] at hX ⊢
        refine ⟨hX.1, Finset.ssubset_iff_subset_ne.mpr
          ⟨subset_trans (Finset.ssubset_iff_subset_ne.mp hX.2).1
            (Finset.ssubset_iff_subset_ne.mp hsub).1, fun heq => ?_⟩⟩
        have h1 := (Finset.ssubset_iff_subset_ne.mp hX.2).1
        have h2 := (Finset.ssubset_iff_subset_ne.mp hsub).1
        rw [heq] at h1
        exact (Finset.ssubset_iff_subset_ne.mp hsub).2
          (subset_antisymm h2 h1)
      · intro hle
        have hPmem : P ∈ Vset.filter (fun X => Uof X ⊂ Uof Q) :=
          mem_filter.mpr ⟨hP, hsub⟩
        have hthis := hle hPmem
        rw [mem_filter] at hthis
        exact (Finset.ssubset_iff_subset_ne.mp hthis.2).2 rfl
    have hcard := card_lt_card hssub
    show rank P < rank Q
    rw [hrank]
    simp only
    omega
  have hrank_bounds : ∀ P ∈ Vset, 1 ≤ rank P ∧ rank P ≤ k - 1 := by
    intro P hP
    constructor
    · show 1 ≤ rank P
      rw [hrank]
      simp only
      omega
    · have hsub : Vset.filter (fun Q => Uof Q ⊂ Uof P) ⊆ Vset.erase P := by
        intro Q hQ
        rw [mem_filter] at hQ
        rw [mem_erase]
        refine ⟨fun heq => ?_, hQ.1⟩
        rw [heq] at hQ
        exact (Finset.ssubset_iff_subset_ne.mp hQ.2).2 rfl
      have hcard := card_le_card hsub
      rw [card_erase_of_mem hP, hVcard] at hcard
      show rank P ≤ k - 1
      rw [hrank]
      simp only
      omega
  have hrank_inj : ∀ P ∈ Vset, ∀ Q ∈ Vset, rank P = rank Q → P = Q := by
    intro P hP Q hQ hEq
    by_contra hPQ
    rcases hnested P hP Q hQ hPQ with ⟨hU, -⟩ | ⟨hU, -⟩
    · have hlt := hrank_strict P hP Q hQ hU
      omega
    · have hlt := hrank_strict Q hQ P hP hU
      omega
  have hrank_surj : ∀ m, 1 ≤ m → m ≤ k - 1 → ∃ P ∈ Vset, rank P = m := by
    intro m hm1 hm2
    have himage : Vset.image rank = Icc 1 (k - 1) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨P, hP, rfl⟩ := mem_image.mp hx
        rw [mem_Icc]
        exact hrank_bounds P hP
      · rw [card_image_of_injOn
          (fun P hP Q hQ h => hrank_inj P hP Q hQ h), hVcard, Nat.card_Icc]
        omega
    have hmem : m ∈ Vset.image rank := by
      rw [himage, mem_Icc]
      exact ⟨hm1, hm2⟩
    obtain ⟨P, hP, hPm⟩ := mem_image.mp hmem
    exact ⟨P, hP, hPm⟩
  have hcount_le : ∀ m, 1 ≤ m → m ≤ k - 1 →
      (Vset.filter (fun P => rank P ≤ m)).card = m := by
    intro m hm1 hm2
    have himage : (Vset.filter (fun P => rank P ≤ m)).image rank =
        Icc 1 m := by
      ext x
      constructor
      · intro hx
        obtain ⟨P, hP, rfl⟩ := mem_image.mp hx
        rw [mem_filter] at hP
        rw [mem_Icc]
        exact ⟨(hrank_bounds P hP.1).1, hP.2⟩
      · intro hx
        rw [mem_Icc] at hx
        obtain ⟨P, hP, hPx⟩ := hrank_surj x hx.1 (le_trans hx.2 hm2)
        exact mem_image.mpr ⟨P, mem_filter.mpr
          ⟨hP, by rw [hPx]; exact hx.2⟩, hPx⟩
    have hcard := card_image_of_injOn (s := Vset.filter (fun P => rank P ≤ m))
      (f := rank) (fun P hP Q hQ h =>
        hrank_inj P (mem_filter.mp hP).1 Q (mem_filter.mp hQ).1 h)
    rw [himage, Nat.card_Icc] at hcard
    omega
  have hcount_lt : ∀ m, 1 ≤ m → m ≤ k →
      (Vset.filter (fun P => rank P < m)).card = m - 1 := by
    intro m hm1 hm2
    by_cases hm : m = 1
    · subst hm
      have hempty : Vset.filter (fun P => rank P < 1) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro P hP
        rw [mem_filter] at hP
        have hge := (hrank_bounds P hP.1).1
        omega
      rw [hempty]
      simp
    · have hfilter : Vset.filter (fun P => rank P < m) =
          Vset.filter (fun P => rank P ≤ m - 1) := by
        ext P
        simp only [mem_filter]
        constructor <;> intro h <;> exact ⟨h.1, by omega⟩
      rw [hfilter]
      exact hcount_le (m - 1) (by omega) (by omega)
  -- 计数标签
  set aLab : Fin p → ℕ := fun i =>
    (Vset.filter (fun P => i ∉ Uof P)).card + 1 with haLab
  set bLab : Fin q → ℕ := fun j =>
    (Vset.filter (fun P => j ∈ Vof P)).card + 1 with hbLab
  have haLab_bounds : ∀ i, 1 ≤ aLab i ∧ aLab i ≤ k := by
    intro i
    have hcard := card_le_card (Finset.filter_subset (fun P => i ∉ Uof P) Vset)
    rw [hVcard] at hcard
    constructor <;> show _ ≤ _ <;> rw [haLab] <;> simp only <;> omega
  have hbLab_bounds : ∀ j, 1 ≤ bLab j ∧ bLab j ≤ k := by
    intro j
    have hcard := card_le_card (Finset.filter_subset (fun P => j ∈ Vof P) Vset)
    rw [hVcard] at hcard
    constructor <;> show _ ≤ _ <;> rw [hbLab] <;> simp only <;> omega
  have haLab_iff : ∀ P ∈ Vset, ∀ i, i ∈ Uof P ↔ aLab i ≤ rank P := by
    intro P hP i
    constructor
    · intro hi
      have hsub : Vset.filter (fun Q => i ∉ Uof Q) ⊆
          Vset.filter (fun Q => rank Q < rank P) := by
        intro Q hQ
        rw [mem_filter] at hQ ⊢
        refine ⟨hQ.1, ?_⟩
        by_cases hQP : Q = P
        · rw [hQP] at hQ
          exact absurd hi hQ.2
        rcases hnested Q hQ.1 P hP hQP with ⟨hU, -⟩ | ⟨hU, -⟩
        · exact hrank_strict Q hQ.1 P hP hU
        · exfalso
          exact hQ.2 ((Finset.ssubset_iff_subset_ne.mp hU).1 hi)
      have hcard := card_le_card hsub
      rw [hcount_lt (rank P) (hrank_bounds P hP).1
        (by have h := (hrank_bounds P hP).2; omega)] at hcard
      have heq : aLab i =
          (Vset.filter (fun Q => i ∉ Uof Q)).card + 1 := rfl
      have hge := (hrank_bounds P hP).1
      omega
    · intro hle
      by_contra hi
      have hsub : Vset.filter (fun Q => rank Q ≤ rank P) ⊆
          Vset.filter (fun Q => i ∉ Uof Q) := by
        intro Q hQ
        rw [mem_filter] at hQ ⊢
        refine ⟨hQ.1, ?_⟩
        by_cases hQP : Q = P
        · rw [hQP]
          exact hi
        rcases hnested Q hQ.1 P hP hQP with ⟨hU, -⟩ | ⟨hU, -⟩
        · intro hiQ
          exact hi ((Finset.ssubset_iff_subset_ne.mp hU).1 hiQ)
        · exfalso
          have hlt := hrank_strict P hP Q hQ.1 hU
          omega
      have hcard := card_le_card hsub
      rw [hcount_le (rank P) (hrank_bounds P hP).1
        (hrank_bounds P hP).2] at hcard
      have heq : aLab i =
          (Vset.filter (fun Q => i ∉ Uof Q)).card + 1 := rfl
      omega
  have hbLab_iff : ∀ P ∈ Vset, ∀ j, j ∈ Vof P ↔ rank P < bLab j := by
    intro P hP j
    constructor
    · intro hj
      have hsub : Vset.filter (fun Q => rank Q ≤ rank P) ⊆
          Vset.filter (fun Q => j ∈ Vof Q) := by
        intro Q hQ
        rw [mem_filter] at hQ ⊢
        refine ⟨hQ.1, ?_⟩
        by_cases hQP : Q = P
        · rw [hQP]
          exact hj
        rcases hnested Q hQ.1 P hP hQP with ⟨-, hV⟩ | ⟨hU, -⟩
        · exact (Finset.ssubset_iff_subset_ne.mp hV).1 hj
        · exfalso
          have hlt := hrank_strict P hP Q hQ.1 hU
          omega
      have hcard := card_le_card hsub
      rw [hcount_le (rank P) (hrank_bounds P hP).1
        (hrank_bounds P hP).2] at hcard
      have heq : bLab j =
          (Vset.filter (fun Q => j ∈ Vof Q)).card + 1 := rfl
      have hge := (hrank_bounds P hP).1
      omega
    · intro hlt
      by_contra hj
      have hsub : Vset.filter (fun Q => j ∈ Vof Q) ⊆
          Vset.filter (fun Q => rank Q < rank P) := by
        intro Q hQ
        rw [mem_filter] at hQ ⊢
        refine ⟨hQ.1, ?_⟩
        by_cases hQP : Q = P
        · rw [hQP] at hQ
          exact absurd hQ.2 hj
        rcases hnested Q hQ.1 P hP hQP with ⟨hU, -⟩ | ⟨-, hV⟩
        · exact hrank_strict Q hQ.1 P hP hU
        · exfalso
          exact hj ((Finset.ssubset_iff_subset_ne.mp hV).1 hQ.2)
      have hcard := card_le_card hsub
      rw [hcount_lt (rank P) (hrank_bounds P hP).1
        (by have h := (hrank_bounds P hP).2; omega)] at hcard
      have heq : bLab j =
          (Vset.filter (fun Q => j ∈ Vof Q)).card + 1 := rfl
      have hge := (hrank_bounds P hP).1
      omega
  -- 标签满射（值域 [1,k]）
  have hexists_notMem_Uof : ∀ P ∈ Vset, ∃ i, i ∉ Uof P := by
    intro P hP
    by_contra hcon
    push Not at hcon
    exact (hspec P hP).2.1 (eq_univ_of_forall hcon)
  have hexists_notMem_Vof : ∀ P ∈ Vset, ∃ j, j ∉ Vof P := by
    intro P hP
    by_contra hcon
    push Not at hcon
    exact (hspec P hP).2.2.2.1 (eq_univ_of_forall hcon)
  have hUof_ssubset_of_rank_lt : ∀ P ∈ Vset, ∀ Q ∈ Vset,
      rank P < rank Q → Uof P ⊂ Uof Q ∧ Vof Q ⊂ Vof P := by
    intro P hP Q hQ hlt
    have hPQ : P ≠ Q := fun heq => by rw [heq] at hlt; omega
    rcases hnested P hP Q hQ hPQ with h | ⟨hU, hV⟩
    · exact h
    · exfalso
      have hlt2 := hrank_strict Q hQ P hP hU
      omega
  have haLab_surj : ∀ m, 1 ≤ m → m ≤ k → ∃ i, aLab i = m := by
    intro m hm1 hm2
    by_cases hmk : m = k
    · subst hmk
      obtain ⟨P, hP, hPrank⟩ := hrank_surj (k - 1) (by omega) le_rfl
      obtain ⟨i, hi⟩ := hexists_notMem_Uof P hP
      refine ⟨i, ?_⟩
      have hgt : ¬ aLab i ≤ k - 1 := by
        intro hle
        exact hi ((haLab_iff P hP i).mpr (by rw [hPrank]; exact hle))
      have hb := haLab_bounds i
      omega
    · obtain ⟨P, hP, hPrank⟩ := hrank_surj m hm1 (by omega)
      by_cases hm1' : m = 1
      · obtain ⟨i, hi⟩ := (hspec P hP).1
        refine ⟨i, ?_⟩
        have hle : aLab i ≤ m := by
          have h := (haLab_iff P hP i).mp hi
          rwa [hPrank] at h
        have hb := haLab_bounds i
        omega
      · obtain ⟨Q, hQ, hQrank⟩ := hrank_surj (m - 1) (by omega) (by omega)
        have hU : Uof Q ⊂ Uof P :=
          (hUof_ssubset_of_rank_lt Q hQ P hP (by omega)).1
        obtain ⟨i, hiP, hiQ⟩ := Finset.exists_of_ssubset hU
        refine ⟨i, ?_⟩
        have hle : aLab i ≤ m := by
          have h := (haLab_iff P hP i).mp hiP
          rwa [hPrank] at h
        have hgt : ¬ aLab i ≤ m - 1 := by
          intro hle'
          exact hiQ ((haLab_iff Q hQ i).mpr (by rw [hQrank]; exact hle'))
        omega
  have hbLab_surj : ∀ m, 1 ≤ m → m ≤ k → ∃ j, bLab j = m := by
    intro m hm1 hm2
    by_cases hmk : m = k
    · subst hmk
      obtain ⟨P, hP, hPrank⟩ := hrank_surj (k - 1) (by omega) le_rfl
      obtain ⟨j, hj⟩ := (hspec P hP).2.2.1
      refine ⟨j, ?_⟩
      have hfilter : Vset.filter (fun Q => j ∈ Vof Q) = Vset := by
        ext Q
        simp only [mem_filter]
        constructor
        · intro h; exact h.1
        · intro hQ
          refine ⟨hQ, ?_⟩
          by_cases hQP : Q = P
          · rw [hQP]; exact hj
          rcases hnested Q hQ P hP hQP with ⟨-, hV⟩ | ⟨hU, -⟩
          · exact (Finset.ssubset_iff_subset_ne.mp hV).1 hj
          · exfalso
            have hlt := hrank_strict P hP Q hQ hU
            have hb := hrank_bounds Q hQ
            omega
      show bLab j = k
      rw [hbLab]
      simp only
      rw [hfilter, hVcard]
      omega
    · obtain ⟨P, hP, hPrank⟩ := hrank_surj m hm1 (by omega)
      by_cases hm1' : m = 1
      · obtain ⟨j, hj⟩ := hexists_notMem_Vof P hP
        refine ⟨j, ?_⟩
        have hle : bLab j ≤ m := by
          by_contra hgt
          push Not at hgt
          exact hj ((hbLab_iff P hP j).mpr (by rw [hPrank]; omega))
        have hb := hbLab_bounds j
        omega
      · obtain ⟨Q, hQ, hQrank⟩ := hrank_surj (m - 1) (by omega) (by omega)
        have hV : Vof P ⊂ Vof Q :=
          (hUof_ssubset_of_rank_lt Q hQ P hP (by omega)).2
        obtain ⟨j, hjQ, hjP⟩ := Finset.exists_of_ssubset hV
        refine ⟨j, ?_⟩
        have hgt : m - 1 < bLab j := by
          have h := (hbLab_iff Q hQ j).mp hjQ
          rwa [hQrank] at h
        have hle : bLab j ≤ m := by
          by_contra hgt'
          push Not at hgt'
          exact hjP ((hbLab_iff P hP j).mpr (by rw [hPrank]; omega))
        omega
  -- k ≤ p, q, r
  have hk_le_p : k ≤ p := by
    have hcard := card_le_card_of_injOn (s := Vset) (t := Icc 1 (p - 1))
      (f := fun P => (Uof P).card)
      (fun P hP => by
        show (Uof P).card ∈ Icc 1 (p - 1)
        rw [mem_Icc]
        refine ⟨card_pos.mpr (hspec P hP).1, ?_⟩
        have hssub : Uof P ⊂ univ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨subset_univ _, (hspec P hP).2.1⟩
        have hlt := card_lt_card hssub
        rw [card_univ, Fintype.card_fin] at hlt
        omega)
      (fun P hP Q hQ hEq => by
        by_contra hPQ
        rcases hnested P hP Q hQ hPQ with ⟨hU, -⟩ | ⟨hU, -⟩
        · have hlt := card_lt_card hU
          simp only at hEq
          omega
        · have hlt := card_lt_card hU
          simp only at hEq
          omega)
    rw [hVcard, Nat.card_Icc] at hcard
    have hp2 := hp.two_le
    omega
  have hk_le_q : k ≤ q := by
    have hcard := card_le_card_of_injOn (s := Vset) (t := Icc 1 (q - 1))
      (f := fun P => (Vof P).card)
      (fun P hP => by
        show (Vof P).card ∈ Icc 1 (q - 1)
        rw [mem_Icc]
        refine ⟨card_pos.mpr (hspec P hP).2.2.1, ?_⟩
        have hssub : Vof P ⊂ univ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨subset_univ _, (hspec P hP).2.2.2.1⟩
        have hlt := card_lt_card hssub
        rw [card_univ, Fintype.card_fin] at hlt
        omega)
      (fun P hP Q hQ hEq => by
        by_contra hPQ
        rcases hnested P hP Q hQ hPQ with ⟨-, hV⟩ | ⟨-, hV⟩
        · have hlt := card_lt_card hV
          simp only at hEq
          omega
        · have hlt := card_lt_card hV
          simp only at hEq
          omega)
    rw [hVcard, Nat.card_Icc] at hcard
    have hq2 := hq.two_le
    omega
  have hk_le_r : k ≤ r := by
    have hcard := card_image_le (s := (univ : Finset (Fin r)))
      (f := plane R a b c)
    rw [card_univ, Fintype.card_fin] at hcard
    exact hcard
  -- γ 标签
  set gLab : Fin r → ℕ := fun t =>
    if plane R a b c t = A0 then 0 else rank (plane R a b c t) with hgLab
  have hgLab_lt : ∀ t, gLab t < k := by
    intro t
    by_cases h : plane R a b c t = A0
    · rw [hgLab]
      simp only [if_pos h]
      omega
    · have hP : plane R a b c t ∈ Vset :=
        mem_erase.mpr ⟨h, hplane_mem t⟩
      rw [hgLab]
      simp only [if_neg h]
      have hb := (hrank_bounds _ hP).2
      omega
  have hgLab_surj : ∀ m, m < k → ∃ t, gLab t = m := by
    intro m hm
    by_cases hm0 : m = 0
    · refine ⟨t0, ?_⟩
      show (if plane R a b c t0 = A0 then 0 else
        rank (plane R a b c t0)) = m
      rw [hm0, if_pos rfl]
    · obtain ⟨P, hP, hPrank⟩ := hrank_surj m (Nat.pos_of_ne_zero hm0)
        (by omega)
      obtain ⟨t, -, ht⟩ := mem_image.mp (mem_erase.mp hP).2
      refine ⟨t, ?_⟩
      have hne : plane R a b c t ≠ A0 := by
        rw [ht]
        exact (mem_erase.mp hP).1
      show (if plane R a b c t = A0 then 0 else
        rank (plane R a b c t)) = m
      rw [if_neg hne, ht]
      exact hPrank
  -- 基线平面成员 ⟺ bLab < aLab
  have hA0_iff : ∀ i j, A0 i j = 1 ↔ bLab j < aLab i := by
    intro i j
    constructor
    · intro hA1
      obtain ⟨t1, ht1⟩ := exists_ind_fibre_eq_zero ha hb hc hfree i j
      have hne : plane R a b c t1 ≠ A0 := by
        intro heq
        have hval : plane R a b c t1 i j = A0 i j :=
          congrFun (congrFun heq i) j
        rw [hA1] at hval
        exact one_ne_zero (hval.symm.trans ht1)
      have hP : plane R a b c t1 ∈ Vset :=
        mem_erase.mpr ⟨hne, hplane_mem t1⟩
      have hD := (hspec _ hP).2.2.2.2 i j
      rw [hA1] at hD
      have hPval : plane R a b c t1 i j = 0 := ht1
      rw [hPval] at hD
      have hi : i ∉ Uof (plane R a b c t1) := by
        by_contra hi
        rw [if_pos hi] at hD
        by_cases hj : j ∈ Vof (plane R a b c t1) <;> simp [hj] at hD
      have hj : j ∉ Vof (plane R a b c t1) := by
        by_contra hj
        rw [if_pos hj] at hD
        by_cases hi' : i ∈ Uof (plane R a b c t1) <;> simp [hi'] at hD
      have h1 : ¬ aLab i ≤ rank (plane R a b c t1) :=
        fun hle => hi ((haLab_iff _ hP i).mpr hle)
      have h2 : ¬ rank (plane R a b c t1) < bLab j :=
        fun hlt => hj ((hbLab_iff _ hP j).mpr hlt)
      omega
    · intro hlt
      obtain ⟨P, hP, hPrank⟩ := hrank_surj (bLab j) (hbLab_bounds j).1
        (by have h := (haLab_bounds i).2; omega)
      have hi : i ∉ Uof P := by
        intro hi
        have h := (haLab_iff P hP i).mp hi
        omega
      have hj : j ∉ Vof P := by
        intro hj
        have h := (hbLab_iff P hP j).mp hj
        omega
      have hD := (hspec P hP).2.2.2.2 i j
      rw [if_neg hi, if_neg hj] at hD
      obtain ⟨t, -, ht⟩ := mem_image.mp (mem_erase.mp hP).2
      subst ht
      have hPval := hplane_val t i j
      have hAval : A0 i j = 0 ∨ A0 i j = 1 := hplane_val t0 i j
      omega
  -- 组装循环模型
  refine ⟨k, hk_le_p, hk_le_q, hk_le_r, hk2,
    fun i => ⟨aLab i % k, Nat.mod_lt _ (by omega)⟩,
    fun j => ⟨bLab j % k, Nat.mod_lt _ (by omega)⟩,
    fun t => ⟨gLab t, hgLab_lt t⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z.val = 0
    · obtain ⟨i, hi⟩ := haLab_surj k (by omega) le_rfl
      exact ⟨i, Fin.ext (by simp [hi, hz])⟩
    · obtain ⟨i, hi⟩ := haLab_surj z.val (Nat.pos_of_ne_zero hz)
        (le_of_lt z.isLt)
      exact ⟨i, Fin.ext (by show aLab i % k = z.val; rw [hi, Nat.mod_eq_of_lt z.isLt])⟩
  · intro z
    by_cases hz : z.val = 0
    · obtain ⟨j, hj⟩ := hbLab_surj k (by omega) le_rfl
      exact ⟨j, Fin.ext (by simp [hj, hz])⟩
    · obtain ⟨j, hj⟩ := hbLab_surj z.val (Nat.pos_of_ne_zero hz)
        (le_of_lt z.isLt)
      exact ⟨j, Fin.ext (by show bLab j % k = z.val; rw [hj, Nat.mod_eq_of_lt z.isLt])⟩
  · intro z
    obtain ⟨t, ht⟩ := hgLab_surj z.val z.isLt
    exact ⟨t, Fin.ext ht⟩
  · intro i j t
    rw [← ind_eq_one_iff]
    have hInterval : InCyclicInterval
        ⟨aLab i % k, Nat.mod_lt _ (by omega)⟩
        ⟨bLab j % k, Nat.mod_lt _ (by omega)⟩ ⟨gLab t, hgLab_lt t⟩ ↔
        (aLab i ≤ gLab t ∧ gLab t < bLab j) ∨
        (bLab j < aLab i ∧ (aLab i ≤ gLab t ∨ gLab t < bLab j)) :=
      inCyclicInterval_iff_of_mem (by omega) (haLab_bounds i).1
        (haLab_bounds i).2 (hbLab_bounds j).1 (hbLab_bounds j).2
        (hgLab_lt t)
    rw [hInterval]
    by_cases hplane : plane R a b c t = A0
    · have hg : gLab t = 0 := if_pos hplane
      have hval : ind R a b c i j t = A0 i j :=
        congrFun (congrFun hplane i) j
      rw [hg, hval, hA0_iff i j]
      have h1 := haLab_bounds i
      have h2 := hbLab_bounds j
      omega
    · have hP : plane R a b c t ∈ Vset :=
        mem_erase.mpr ⟨hplane, hplane_mem t⟩
      have hg : gLab t = rank (plane R a b c t) := if_neg hplane
      have hD := (hspec _ hP).2.2.2.2 i j
      have hiU : i ∈ Uof (plane R a b c t) ↔ aLab i ≤ gLab t := by
        rw [hg]
        exact haLab_iff _ hP i
      have hjV : j ∈ Vof (plane R a b c t) ↔ gLab t < bLab j := by
        rw [hg]
        exact hbLab_iff _ hP j
      simp only [hiU, hjV] at hD
      have hPval := hplane_val t i j
      have hAval : A0 i j = 0 ∨ A0 i j = 1 := hplane_val t0 i j
      have hA0iff := hA0_iff i j
      show plane R a b c t i j = 1 ↔ _
      by_cases h1 : aLab i ≤ gLab t <;> by_cases h2 : gLab t < bLab j <;>
        by_cases h3 : bLab j < aLab i <;>
        simp only [h1, h2, if_true, if_false] at hD <;>
        omega

/-! ## 5. 214 §2 加强（k ≥ 3 三轴纯顶）与 215 §1 无序版

2A 的 `pureTop*_of_cyclicModel` 只用标签重复（`k < 轴素数`）。
note-216 §1 指出 `k ≥ 3` 时三轴纯顶恒有（取标签 0,1,2 的
具体区间），故残余只可能在缺失轴为 2 且 `k = 2` 时存在——
这是开关情形的入口，也是无序版线并/周期结论的关键。 -/


/-- 循环区间模运算：`(z + k - x) % k` 的分段式。 -/
theorem cyclicMod_eq {k x z : ℕ} (hz : z < k) :
    (z + k - x) % k = if x ≤ z then z - x else z + k - x := by
  by_cases h : x ≤ z
  · rw [if_pos h]
    have heq : z + k - x = (z - x) + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]

/-- 循环模型 `k ≥ 3` ⇒ 纯顶 p（标签 α∈{0,1}, β=2, γ=1）。 -/
theorem pureTopP_of_cyclicModel_k_ge_three {R : Finset (Sq p q r)}
    {a b c k : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) (hk : 3 ≤ k)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopP R := by
  obtain ⟨i, hi⟩ := hα ⟨0, by omega⟩
  obtain ⟨i', hi'⟩ := hα ⟨1, by omega⟩
  obtain ⟨j, hj⟩ := hβ ⟨2, by omega⟩
  obtain ⟨t, ht⟩ := hγ ⟨1, by omega⟩
  have hcell : ∀ i₀ : Fin p, α i₀ = ⟨0, by omega⟩ ∨ α i₀ = ⟨1, by omega⟩ →
      mkTop (p := p) (q := q) (r := r) a b c i₀.val j.val t.val ∈ R := by
    intro i₀ hi₀
    rw [hmem i₀ j t, hj, ht]
    rcases hi₀ with h | h <;> rw [h] <;> unfold InCyclicInterval <;> simp only [] <;> rw [cyclicMod_eq (k := k) (by omega), cyclicMod_eq (k := k) (by omega)] <;> simp
  refine ⟨mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val,
    hcell i (Or.inl hi),
    mkTop (p := p) (q := q) (r := r) a b c i'.val j.val t.val,
    hcell i' (Or.inr hi'), rfl, ?_, ?_⟩
  · rw [lowP_mkTop ha i.isLt, lowP_mkTop ha i'.isLt]
  · rw [topP_mkTop ha i.isLt, topP_mkTop ha i'.isLt]
    intro hEq
    have hii : i = i' := Fin.ext hEq
    rw [hii, hi'] at hi
    exact absurd (congrArg Fin.val hi) (by simp)

/-- 循环模型 `k ≥ 3` ⇒ 纯顶 q（标签 α=0, γ=0, β∈{1,2}）。 -/
theorem pureTopQ_of_cyclicModel_k_ge_three {R : Finset (Sq p q r)}
    {a b c k : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) (hk : 3 ≤ k)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopQ R := by
  obtain ⟨i, hi⟩ := hα ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := hβ ⟨1, by omega⟩
  obtain ⟨j', hj'⟩ := hβ ⟨2, by omega⟩
  obtain ⟨t, ht⟩ := hγ ⟨0, by omega⟩
  have hcell : ∀ j₀ : Fin q, β j₀ = ⟨1, by omega⟩ ∨ β j₀ = ⟨2, by omega⟩ →
      mkTop (p := p) (q := q) (r := r) a b c i.val j₀.val t.val ∈ R := by
    intro j₀ hj₀
    rw [hmem i j₀ t, hi, ht]
    rcases hj₀ with h | h <;> rw [h] <;> unfold InCyclicInterval <;> simp only [] <;> rw [cyclicMod_eq (k := k) (by omega), cyclicMod_eq (k := k) (by omega)] <;> simp
  refine ⟨mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val,
    hcell j (Or.inl hj),
    mkTop (p := p) (q := q) (r := r) a b c i.val j'.val t.val,
    hcell j' (Or.inr hj'), rfl, rfl, ?_, ?_⟩
  · rw [lowQ_mkTop hb j.isLt, lowQ_mkTop hb j'.isLt]
  · rw [topQ_mkTop hb j.isLt, topQ_mkTop hb j'.isLt]
    intro hEq
    have hjj : j = j' := Fin.ext hEq
    rw [hjj, hj'] at hj
    exact absurd (congrArg Fin.val hj) (by simp)

/-- 循环模型 `k ≥ 3` ⇒ 纯顶 r（标签 α=0, β=2, γ∈{0,1}）。 -/
theorem pureTopR_of_cyclicModel_k_ge_three {R : Finset (Sq p q r)}
    {a b c k : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) (hk : 3 ≤ k)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopR R := by
  obtain ⟨i, hi⟩ := hα ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := hβ ⟨2, by omega⟩
  obtain ⟨t, ht⟩ := hγ ⟨0, by omega⟩
  obtain ⟨t', ht'⟩ := hγ ⟨1, by omega⟩
  have hcell : ∀ t₀ : Fin r, γ t₀ = ⟨0, by omega⟩ ∨ γ t₀ = ⟨1, by omega⟩ →
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t₀.val ∈ R := by
    intro t₀ ht₀
    rw [hmem i j t₀, hi, hj]
    rcases ht₀ with h | h <;> rw [h] <;> unfold InCyclicInterval <;> simp only [] <;> rw [cyclicMod_eq (k := k) (by omega), cyclicMod_eq (k := k) (by omega)] <;> simp
  refine ⟨mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val,
    hcell t (Or.inl ht),
    mkTop (p := p) (q := q) (r := r) a b c i.val j.val t'.val,
    hcell t' (Or.inr ht'), rfl, rfl, ?_, ?_⟩
  · rw [lowR_mkTop hc t.isLt, lowR_mkTop hc t'.isLt]
  · rw [topR_mkTop hc t.isLt, topR_mkTop hc t'.isLt]
    intro hEq
    have htt : t = t' := Fin.ext hEq
    rw [htt, ht'] at ht
    exact absurd (congrArg Fin.val ht) (by simp)

/-- 剥离残余的循环模型（分类本体代入 2A 剥离）。 -/
theorem cube_lineUnion_or_cyclicModel {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    LineUnion (cube Y a b c) ∨
    ∃ R : Finset (Sq p q r), R ⊆ Y ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ p ∧ k ≤ q ∧
      k ≤ r ∧ ∃ α : Fin p → Fin k, ∃ β : Fin q → Fin k,
      ∃ γ : Fin r → Fin k, Function.Surjective α ∧
      Function.Surjective β ∧ Function.Surjective γ ∧
      ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
        mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
          InCyclicInterval (α i) (β j) (γ t) := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hLU, hfree, hmom⟩ :=
    cube_peeling_scaled_of_fullPrim hp hq hr hpq hpr hqr hs hX ha hb hc
  by_cases hRne : R.Nonempty
  · right
    obtain ⟨k, hkp, hkq, hkr, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
      cyclicClassification214_proved hp hq hr hpq hpr hqr ha hb hc hR
        hRne hfree hmom
    exact ⟨R, fun y hy => (mem_filter.mp (hR hy)).1, k, hk2, hkp, hkq, hkr,
      α, β, γ, hα, hβ, hγ, hmem⟩
  · left
    have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    have hL_eq : L = cube Y a b c := by
      rw [hR0, union_empty] at hunion
      exact hunion
    rwa [hL_eq] at hLU

/-- **215 §1 无序版**：Y 缺奇轴 r 纯顶 ⇒ 每立方线并
（残余 k≥3 给纯顶 r，k=2< r 给纯顶 r，均矛盾）。 -/
theorem lineUnion_cube_of_not_pureTopR_odd {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hr2 : r ≠ 2)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hnot : ¬ PureTopR Y)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    LineUnion (cube Y a b c) := by
  rcases cube_lineUnion_or_cyclicModel hp hq hr hpq hpr hqr hs hX ha hb hc
    with hLU | ⟨R, hRY, k, hk2, -, -, -, α, β, γ, hα, hβ, hγ, hmem⟩
  · exact hLU
  · exfalso
    apply hnot
    apply pureTopR_mono hRY
    by_cases hk3 : 3 ≤ k
    · exact pureTopR_of_cyclicModel_k_ge_three ha hb hc hk3 hα hβ hγ hmem
    · have hk_eq : k = 2 := by omega
      subst hk_eq
      exact pureTopR_of_cyclicModel ha hb hc hk2
        (by have := hr.two_le; omega) hα hβ hmem

/-- Y 缺奇轴 q 纯顶 ⇒ 每立方线并。 -/
theorem lineUnion_cube_of_not_pureTopQ_odd {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hq2 : q ≠ 2)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hnot : ¬ PureTopQ Y)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    LineUnion (cube Y a b c) := by
  rcases cube_lineUnion_or_cyclicModel hp hq hr hpq hpr hqr hs hX ha hb hc
    with hLU | ⟨R, hRY, k, hk2, -, -, -, α, β, γ, hα, hβ, hγ, hmem⟩
  · exact hLU
  · exfalso
    apply hnot
    apply pureTopQ_mono hRY
    by_cases hk3 : 3 ≤ k
    · exact pureTopQ_of_cyclicModel_k_ge_three ha hb hc hk3 hα hβ hγ hmem
    · have hk_eq : k = 2 := by omega
      subst hk_eq
      exact pureTopQ_of_cyclicModel ha hb hc hk2
        (by have := hq.two_le; omega) hα hγ hmem

/-- **216 §1 周期出口（无序版）**：Y 缺纯顶 q、r ⇒ 整顶 p 周期。
残余 k≥3 给纯顶 q；k=2 给奇轴（q、r 至多一为 2）纯顶。 -/
theorem periodP_of_not_pureTopQR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hnotQ : ¬ PureTopQ Y) (hnotR : ¬ PureTopR Y) :
    PeriodP Y := by
  apply periodP_of_cube_lineUnionP hp hq hr
  intro a ha b hb c hc
  rcases cube_lineUnion_or_cyclicModel hp hq hr hpq hpr hqr hs hX ha hb hc
    with hLU | ⟨R, hRY, k, hk2, -, -, -, α, β, γ, hα, hβ, hγ, hmem⟩
  · exact lineUnionP_of_lineUnion_not_pureTopQR hq hr
      (fun y hy => (mem_filter.mp hy).1) hLU hnotQ hnotR
  · exfalso
    by_cases hk3 : 3 ≤ k
    · exact hnotQ (pureTopQ_mono hRY
        (pureTopQ_of_cyclicModel_k_ge_three ha hb hc hk3 hα hβ hγ hmem))
    · have hk_eq : k = 2 := by omega
      subst hk_eq
      by_cases hq2 : q = 2
      · have hr2 : r ≠ 2 := fun h => hqr (by rw [hq2, h])
        exact hnotR (pureTopR_mono hRY
          (pureTopR_of_cyclicModel ha hb hc hk2
            (by have := hr.two_le; omega) hα hβ hmem))
      · exact hnotQ (pureTopQ_mono hRY
          (pureTopQ_of_cyclicModel ha hb hc hk2
            (by have := hq.two_le; omega) hα hγ hmem))

/-! ## 6. 轴置换搬运（rotate / swap23） -/

/-- q 轴整顶周期。 -/
def PeriodQ (X : Finset (Sq p q r)) : Prop :=
  ∀ x ∈ X, ∀ j < q, shiftTopQ x j ∈ X

/-- r 轴整顶周期。 -/
def PeriodR (X : Finset (Sq p q r)) : Prop :=
  ∀ x ∈ X, ∀ t < r, shiftTopR x t ∈ X

theorem pureTopP_image_rotate_iff {S : Finset (Sq p q r)} :
    PureTopP (S.image rotate) ↔ PureTopQ S := by
  constructor
  · rintro ⟨u, hu, u', hu', h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx', (Prod.ext_iff.mp h2).2,
      (Prod.ext_iff.mp h2).1, hlow, htop⟩
  · rintro ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
    exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
      rotate x', mem_image.mpr ⟨x', hx', rfl⟩,
      Prod.ext h2 h1, hlow, htop⟩

theorem pureTopQ_image_rotate_iff {S : Finset (Sq p q r)} :
    PureTopQ (S.image rotate) ↔ PureTopR S := by
  constructor
  · rintro ⟨u, hu, u', hu', h1, h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx', h2, h1, hlow, htop⟩
  · rintro ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
    exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
      rotate x', mem_image.mpr ⟨x', hx', rfl⟩,
      h2, h1, hlow, htop⟩

theorem pureTopR_image_rotate_iff {S : Finset (Sq p q r)} :
    PureTopR (S.image rotate) ↔ PureTopP S := by
  constructor
  · rintro ⟨u, hu, u', hu', h1, h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    have h1' : x.2.1 = x'.2.1 := h1
    have h2' : x.2.2 = x'.2.2 := h2
    exact ⟨x, hx, x', hx', Prod.ext h1' h2', hlow, htop⟩
  · rintro ⟨x, hx, x', hx', h2, hlow, htop⟩
    refine ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
      rotate x', mem_image.mpr ⟨x', hx', rfl⟩, ?_, ?_, hlow, htop⟩
    · show x.2.1 = x'.2.1
      exact (Prod.ext_iff.mp h2).1
    · show x.2.2 = x'.2.2
      exact (Prod.ext_iff.mp h2).2

theorem pureTopP_image_swap23_iff {S : Finset (Sq p q r)} :
    PureTopP (S.image swap23) ↔ PureTopP S := by
  constructor
  · rintro ⟨u, hu, u', hu', h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx',
      Prod.ext (Prod.ext_iff.mp h2).2 (Prod.ext_iff.mp h2).1, hlow, htop⟩
  · rintro ⟨x, hx, x', hx', h2, hlow, htop⟩
    exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
      swap23 x', mem_image.mpr ⟨x', hx', rfl⟩,
      Prod.ext (Prod.ext_iff.mp h2).2 (Prod.ext_iff.mp h2).1, hlow, htop⟩

theorem pureTopQ_image_swap23_iff {S : Finset (Sq p q r)} :
    PureTopQ (S.image swap23) ↔ PureTopR S := by
  constructor
  · rintro ⟨u, hu, u', hu', h1, h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
  · rintro ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
    exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
      swap23 x', mem_image.mpr ⟨x', hx', rfl⟩,
      h1, h2, hlow, htop⟩

theorem pureTopR_image_swap23_iff {S : Finset (Sq p q r)} :
    PureTopR (S.image swap23) ↔ PureTopQ S := by
  constructor
  · rintro ⟨u, hu, u', hu', h1, h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
  · rintro ⟨x, hx, x', hx', h1, h2, hlow, htop⟩
    exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
      swap23 x', mem_image.mpr ⟨x', hx', rfl⟩,
      h1, h2, hlow, htop⟩

theorem fullPrim_image_rotate_iff {S : Finset (Sq p q r)} :
    FullPrimPair (S.image rotate) ↔ FullPrimPair S := by
  constructor
  · rintro ⟨u, hu, u', hu', h1, h2, h3⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx', h3, h1, h2⟩
  · rintro ⟨x, hx, x', hx', h1, h2, h3⟩
    exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
      rotate x', mem_image.mpr ⟨x', hx', rfl⟩, h2, h3, h1⟩

theorem fullPrim_image_swap23_iff {S : Finset (Sq p q r)} :
    FullPrimPair (S.image swap23) ↔ FullPrimPair S := by
  constructor
  · rintro ⟨u, hu, u', hu', h1, h2, h3⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    exact ⟨x, hx, x', hx', h1, h3, h2⟩
  · rintro ⟨x, hx, x', hx', h1, h2, h3⟩
    exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
      swap23 x', mem_image.mpr ⟨x', hx', rfl⟩, h1, h3, h2⟩

theorem fullMarginal_image_rotate_iff {S : Finset (Sq p q r)} :
    SquareStar.FullMarginal (S.image rotate) ↔
    SquareStar.FullMarginal S := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => ?_, fun b => ?_, fun c => ?_⟩
    · obtain ⟨u, hu, hlab⟩ := h3 a
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact ⟨x, hx, hlab⟩
    · obtain ⟨u, hu, hlab⟩ := h1 b
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact ⟨x, hx, hlab⟩
    · obtain ⟨u, hu, hlab⟩ := h2 c
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact ⟨x, hx, hlab⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b => ?_, fun c => ?_, fun a => ?_⟩
    · obtain ⟨x, hx, hlab⟩ := h2 b
      exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩, hlab⟩
    · obtain ⟨x, hx, hlab⟩ := h3 c
      exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩, hlab⟩
    · obtain ⟨x, hx, hlab⟩ := h1 a
      exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩, hlab⟩

theorem fullMarginal_image_swap23_iff {S : Finset (Sq p q r)} :
    SquareStar.FullMarginal (S.image swap23) ↔
    SquareStar.FullMarginal S := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => ?_, fun b => ?_, fun c => ?_⟩
    · obtain ⟨u, hu, hlab⟩ := h1 a
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact ⟨x, hx, hlab⟩
    · obtain ⟨u, hu, hlab⟩ := h3 b
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact ⟨x, hx, hlab⟩
    · obtain ⟨u, hu, hlab⟩ := h2 c
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact ⟨x, hx, hlab⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => ?_, fun c => ?_, fun b => ?_⟩
    · obtain ⟨x, hx, hlab⟩ := h1 a
      exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩, hlab⟩
    · obtain ⟨x, hx, hlab⟩ := h3 c
      exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩, hlab⟩
    · obtain ⟨x, hx, hlab⟩ := h2 b
      exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩, hlab⟩

theorem periodP_image_rotate_iff {S : Finset (Sq p q r)} :
    PeriodP (S.image rotate) ↔ PeriodQ S := by
  constructor
  · intro h x hx j hj
    have hmem := h (rotate x) (mem_image.mpr ⟨x, hx, rfl⟩) j hj
    have heq : shiftTopP (rotate x) j = rotate (shiftTopQ x j) := rfl
    rw [heq] at hmem
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
    have : y = shiftTopQ x j := rotate_injective hyx
    rwa [this] at hy
  · intro h u hu j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have heq : shiftTopP (rotate x) j = rotate (shiftTopQ x j) := rfl
    rw [heq]
    exact mem_image.mpr ⟨shiftTopQ x j, h x hx j hj, rfl⟩

theorem periodQ_image_rotate_iff {S : Finset (Sq p q r)} :
    PeriodQ (S.image rotate) ↔ PeriodR S := by
  constructor
  · intro h x hx t ht
    have hmem := h (rotate x) (mem_image.mpr ⟨x, hx, rfl⟩) t ht
    have heq : shiftTopQ (rotate x) t = rotate (shiftTopR x t) := rfl
    rw [heq] at hmem
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
    have : y = shiftTopR x t := rotate_injective hyx
    rwa [this] at hy
  · intro h u hu t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have heq : shiftTopQ (rotate x) t = rotate (shiftTopR x t) := rfl
    rw [heq]
    exact mem_image.mpr ⟨shiftTopR x t, h x hx t ht, rfl⟩

theorem periodP_image_swap23_iff {S : Finset (Sq p q r)} :
    PeriodP (S.image swap23) ↔ PeriodP S := by
  constructor
  · intro h x hx i hi
    have hmem := h (swap23 x) (mem_image.mpr ⟨x, hx, rfl⟩) i hi
    have heq : shiftTopP (swap23 x) i = swap23 (shiftTopP x i) := rfl
    rw [heq] at hmem
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
    have : y = shiftTopP x i := swap23_injective hyx
    rwa [this] at hy
  · intro h u hu i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have heq : shiftTopP (swap23 x) i = swap23 (shiftTopP x i) := rfl
    rw [heq]
    exact mem_image.mpr ⟨shiftTopP x i, h x hx i hi, rfl⟩

/-- Y 缺纯顶 p、r ⇒ 整顶 q 周期（rotate 搬运）。 -/
theorem periodQ_of_not_pureTopPR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hnotP : ¬ PureTopP Y) (hnotR : ¬ PureTopR Y) :
    PeriodQ Y := by
  rw [← periodP_image_rotate_iff]
  exact periodP_of_not_pureTopQR hq hr hp hqr
    (fun h => hpq h.symm) (fun h => hpr h.symm) (spectralPair_rotate hs)
    (fullPrim_image_rotate_iff.mpr hX)
    (fun h => hnotR (pureTopQ_image_rotate_iff.mp h))
    (fun h => hnotP (pureTopR_image_rotate_iff.mp h))

/-- Y 缺纯顶 p、q ⇒ 整顶 r 周期（rotate 搬运至 q 轴版）。 -/
theorem periodR_of_not_pureTopPQ {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hX : FullPrimPair X)
    (hnotP : ¬ PureTopP Y) (hnotQ : ¬ PureTopQ Y) :
    PeriodR Y := by
  rw [← periodQ_image_rotate_iff]
  exact periodQ_of_not_pureTopPR hq hr hp hqr
    (fun h => hpq h.symm) (fun h => hpr h.symm) (spectralPair_rotate hs)
    (fullPrim_image_rotate_iff.mpr hX)
    (fun h => hnotQ (pureTopP_image_rotate_iff.mp h))
    (fun h => hnotP (pureTopR_image_rotate_iff.mp h))

/-! ## 7. 共指标出口（215 §1 / 216 §1，207 §A 三平方特化）

两岸共同纯顶 q、r ⇒ `(qr)^2 ∣ N`（2A）；p 轴纤维
（固定 q、r 精确坐标）大小 ≤ `p^m`，`m` 为对岸 p 纯标记数
（标记 1 = 低位均匀、标记 2 = 满阶零），且标记预算
`m ≤ v_p(N)`（`pureCount_add_le_padicValNat`）。于是纤维全饱和，
按标记型给显式打包补集（自由 p 坐标 / 低位移 / 顶位移 / 全集）。 -/

/-- 打包判据：`X + T` 无碰撞且基数填满 ⇒ `X` 铺砌。 -/
theorem tilesG_of_packing {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {X T : Finset G}
    (hpack : ∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ T, ∀ t' ∈ T,
      x + t = x' + t' → x = x' ∧ t = t')
    (hcard : X.card * T.card = Fintype.card G) :
    SquareMissing.TilesG X := by
  classical
  refine ⟨(T : Set G), fun z => ?_⟩
  have hinj : Set.InjOn (fun a : G × G => a.1 + a.2)
      ↑(X ×ˢ T) := by
    rintro ⟨x, t⟩ hxt ⟨x', t'⟩ hx't' hsum
    rw [Finset.coe_product] at hxt hx't'
    obtain ⟨hx, ht⟩ := hxt
    obtain ⟨hx', ht'⟩ := hx't'
    obtain ⟨rfl, rfl⟩ := hpack x hx x' hx' t ht t' ht' hsum
    rfl
  have himage : (X ×ˢ T).image (fun a : G × G => a.1 + a.2) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, card_product, hcard]
  have hz : z ∈ (X ×ˢ T).image (fun a : G × G => a.1 + a.2) := by
    rw [himage]
    exact mem_univ z
  obtain ⟨⟨x, t⟩, hxt, hsum⟩ := mem_image.mp hz
  obtain ⟨hx, ht⟩ := mem_product.mp hxt
  refine ⟨(⟨x, hx⟩, ⟨t, ht⟩), hsum, ?_⟩
  rintro ⟨⟨x', hx'⟩, ⟨t', ht'⟩⟩ hsum'
  obtain ⟨rfl, rfl⟩ := hpack x' hx' x hx t' ht' t ht (by rw [hsum', hsum])
  rfl

/-- p 纯标记 2（满阶零）由对岸同 (q,r) 坐标、低位不同的比较给出。 -/
theorem pureMark_two_of_lowP_ne {X Y : Finset (Sq p q r)} {x x' : Sq p q r}
    (hp : p.Prime) (hs : IsSpectralPair X Y)
    (hx : x ∈ X) (hx' : x' ∈ X) (h2 : x.2 = x'.2)
    (hlow : lowP x ≠ lowP x') :
    PrefixRankNorm.PureMark (Y.image rotate) 2 := by
  have hxne : x ≠ x' := fun heq => hlow (by rw [heq])
  apply PrefixRankNorm.pureMark_of_same_H (m := q ^ 2) (n := r ^ 2)
    (r := p) (B := 2) (k := 2) hp (spectralPair_rotate hs)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨x', hx', rfl⟩)
    (fun heq => hxne (rotate_injective heq))
    (congrArg Prod.fst h2 : x.2.1 = x'.2.1)
    (congrArg Prod.snd h2 : x.2.2 = x'.2.2) (by norm_num) le_rfl
  show addOrderOf (x.1 - x'.1) = p ^ 2
  rw [SquareStar.addOrderOf_sub_eq_sq_iff hp x'.1 x.1]
  intro hlab
  apply hlow
  exact congrArg Fin.val hlab.symm

open Classical in
/-- `pureCount Z 2` = 标记 1、2 的指示和。 -/
theorem pureCount_two_eq {m n r : ℕ} [NeZero m] [NeZero n] [NeZero r]
    (Z : Finset (PrefixRankNorm.G m n r 2)) :
    PrefixRankNorm.pureCount Z 2 =
      (if PrefixRankNorm.PureMark Z 1 then 1 else 0) +
      (if PrefixRankNorm.PureMark Z 2 then 1 else 0) := by
  classical
  unfold PrefixRankNorm.pureCount PrefixRankNorm.pureMarks
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  by_cases h1 : PrefixRankNorm.PureMark Z 1 <;>
    by_cases h2 : PrefixRankNorm.PureMark Z 2 <;>
    simp [h1, h2, Finset.filter_insert, Finset.filter_singleton]

/-- p 纤维界：固定 (q,r) 坐标的纤维大小 ≤ `p^(对岸标记数)`。 -/
theorem fibre_card_le {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y)
    (y : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    (X.filter (fun x => x.2 = y)).card ≤
      p ^ PrefixRankNorm.pureCount (Y.image rotate) 2 := by
  classical
  set F := X.filter (fun x => x.2 = y) with hF
  have hFsub : F ⊆ X := filter_subset _ _
  have hF2 : ∀ x ∈ F, x.2 = y := fun x hx => (mem_filter.mp hx).2
  have hmark1 : PureTopP X → PrefixRankNorm.PureMark (Y.image rotate) 1 :=
    fun h => pureMark_rotate_of_pureTopP hp hs h
  by_cases hm1 : PrefixRankNorm.PureMark (Y.image rotate) 1 <;>
    by_cases hm2 : PrefixRankNorm.PureMark (Y.image rotate) 2 <;>
    rw [pureCount_two_eq] <;> simp only [hm1, hm2, if_true, if_false]
  · -- 两标记：x ↦ x.1 单射入 ZMod (p^2)
    have hcard := card_le_card_of_injOn (s := F)
      (t := (univ : Finset (ZMod (p ^ 2)))) (f := fun x => x.1)
      (fun x _ => mem_univ _)
      (fun x hx x' hx' hEq => by
        apply Prod.ext hEq
        rw [hF2 x hx, hF2 x' hx'])
    rw [card_univ, ZMod.card] at hcard
    calc F.card ≤ p ^ 2 := hcard
      _ = p ^ (1 + 1) := by norm_num
  · -- 只有标记 1：纤维内低位恒定，topP 单射
    have hlow : ∀ x ∈ F, ∀ x' ∈ F, lowP x = lowP x' := by
      intro x hx x' hx'
      by_contra hne
      exact hm2 (pureMark_two_of_lowP_ne hp hs (hFsub hx) (hFsub hx')
        (by rw [hF2 x hx, hF2 x' hx']) hne)
    have hcard := card_le_card_of_injOn (s := F) (t := range p)
      (f := topP)
      (fun x _ => mem_range.mpr (topP_lt hp.pos x))
      (fun x hx x' hx' hEq => by
        apply eq_of_low_top (hlow x hx x' hx') hEq <;>
          · have h2 : x.2 = x'.2 := by rw [hF2 x hx, hF2 x' hx']
            simp [lowQ, lowR, topQ, topR, h2])
    rw [card_range] at hcard
    calc F.card ≤ p := hcard
      _ = p ^ (1 + 0) := by norm_num
  · -- 只有标记 2：纤维内低位单射
    have hcard := card_le_card_of_injOn (s := F) (t := range p)
      (f := lowP)
      (fun x _ => mem_range.mpr (lowP_lt hp.pos x))
      (fun x hx x' hx' hEq => by
        by_contra hne
        apply hm1
        apply hmark1
        have h2 : x.2 = x'.2 := by rw [hF2 x hx, hF2 x' hx']
        have htop : topP x ≠ topP x' := by
          intro htopEq
          apply hne
          apply eq_of_low_top hEq htopEq <;>
            simp [lowQ, lowR, topQ, topR, h2]
        exact ⟨x, hFsub hx, x', hFsub hx', h2, hEq, htop⟩)
    rw [card_range] at hcard
    calc F.card ≤ p := hcard
      _ = p ^ (0 + 1) := by norm_num
  · -- 无标记：纤维至多一点
    have hcard : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx x' hx'
      by_contra hne
      have h2 : x.2 = x'.2 := by rw [hF2 x hx, hF2 x' hx']
      by_cases hlow : lowP x = lowP x'
      · apply hm1
        apply hmark1
        have htop : topP x ≠ topP x' := by
          intro htopEq
          apply hne
          apply eq_of_low_top hlow htopEq <;>
            simp [lowQ, lowR, topQ, topR, h2]
        exact ⟨x, hFsub hx, x', hFsub hx', h2, hlow, htop⟩
      · exact hm2 (pureMark_two_of_lowP_ne hp hs (hFsub hx) (hFsub hx')
          h2 hlow)
    calc F.card ≤ 1 := hcard
      _ = p ^ (0 + 0) := by norm_num

/-- **共指标单岸**：共同纯顶 q、r ⇒ X 铺砌（纤维饱和 + 打包补集）。 -/
theorem tilesG_of_common_pureTopQR_one {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hXne : X.Nonempty)
    (hQX : PureTopQ X) (hQY : PureTopQ Y)
    (hRX : PureTopR X) (hRY : PureTopR Y) :
    SquareMissing.TilesG X := by
  classical
  set m : ℕ := PrefixRankNorm.pureCount (Y.image rotate) 2 with hm
  -- 标记预算 m ≤ v_p(N)
  have hcop_p : Nat.Coprime p (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right 2)
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2)
  have hbudget := PureListReflection.pureCount_add_le_padicValNat
    (m := q ^ 2) (n := r ^ 2) (r := p) (B := 2) hp hcop_p
    (spectralPair_rotate hs) (hXne.image rotate) (d := 0) (by norm_num)
  rw [PureListReflection.pureCount_zero, zero_add,
    card_image_of_injective _ rotate_injective] at hbudget
  -- 整除：(qr)^2 * p^m ∣ N
  have hdvd_qr : (q * r) ^ 2 ∣ X.card :=
    sq_mul_sq_dvd_card_of_common_pureTopQR hp hq hr hpq hpr hqr hs
      hQX hQY hRX hRY
  have hdvd_pm : p ^ m ∣ X.card :=
    dvd_trans (pow_dvd_pow p hbudget) pow_padicValNat_dvd
  have hcop : Nat.Coprime ((q * r) ^ 2) (p ^ m) :=
    (Nat.Coprime.mul_left
      ((Nat.coprime_primes hq hp).mpr (fun h => hpq h.symm))
      ((Nat.coprime_primes hr hp).mpr (fun h => hpr h.symm))).pow 2 m
  have hdvd : (q * r) ^ 2 * p ^ m ∣ X.card :=
    hcop.mul_dvd_of_dvd_of_dvd hdvd_qr hdvd_pm
  -- 纤维和上界
  have hsum_eq : X.card = ∑ y : ZMod (q ^ 2) × ZMod (r ^ 2),
      (X.filter (fun x => x.2 = y)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ x.2)
  have hsum_le : X.card ≤ (q * r) ^ 2 * p ^ m := by
    rw [hsum_eq]
    calc ∑ y : ZMod (q ^ 2) × ZMod (r ^ 2),
          (X.filter (fun x => x.2 = y)).card
        ≤ ∑ _y : ZMod (q ^ 2) × ZMod (r ^ 2), p ^ m :=
          Finset.sum_le_sum (fun y _ => fibre_card_le hp hs y)
      _ = (q * r) ^ 2 * p ^ m := by
          rw [Finset.sum_const, card_univ, Fintype.card_prod, ZMod.card,
            ZMod.card, smul_eq_mul]
          ring
  have hcard_eq : X.card = (q * r) ^ 2 * p ^ m :=
    le_antisymm hsum_le (Nat.le_of_dvd (card_pos.mpr hXne) hdvd)
  -- 纤维全饱和
  have hfibre_eq : ∀ y : ZMod (q ^ 2) × ZMod (r ^ 2),
      (X.filter (fun x => x.2 = y)).card = p ^ m := by
    intro y
    by_contra hne
    have hlt : (X.filter (fun x => x.2 = y)).card < p ^ m :=
      lt_of_le_of_ne (fibre_card_le hp hs y) hne
    have hsum_lt : ∑ y' : ZMod (q ^ 2) × ZMod (r ^ 2),
        (X.filter (fun x => x.2 = y')).card <
        ∑ _y' : ZMod (q ^ 2) × ZMod (r ^ 2), p ^ m :=
      Finset.sum_lt_sum (fun y' _ => fibre_card_le hp hs y')
        ⟨y, mem_univ y, hlt⟩
    rw [Finset.sum_const, card_univ, Fintype.card_prod, ZMod.card,
      ZMod.card, smul_eq_mul] at hsum_lt
    have hqr_eq : q ^ 2 * r ^ 2 = (q * r) ^ 2 := by ring
    rw [hqr_eq, ← hsum_eq, hcard_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  -- 按标记型打包
  have hm_eq : m = (if PrefixRankNorm.PureMark (Y.image rotate) 1
        then 1 else 0) +
      (if PrefixRankNorm.PureMark (Y.image rotate) 2 then 1 else 0) :=
    pureCount_two_eq _
  have hambient : Fintype.card (Sq p q r) = (q * r) ^ 2 * p ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
      ZMod.card]
    ring
  by_cases hm1 : PrefixRankNorm.PureMark (Y.image rotate) 1 <;>
    by_cases hm2 : PrefixRankNorm.PureMark (Y.image rotate) 2
  · -- m = 2：X = 全集
    have hm2' : m = 2 := by rw [hm_eq]; simp [hm1, hm2]
    apply tilesG_of_packing (T := {0})
    · intro x _ x' _ t ht t' ht' hsum
      rw [mem_singleton] at ht ht'
      subst ht
      subst ht'
      simp only [add_zero] at hsum
      exact ⟨hsum, rfl⟩
    · rw [hcard_eq, hm2', hambient]
      simp
  · -- m = 1，标记 1：低位移补集
    have hm1' : m = 1 := by rw [hm_eq]; simp [hm1, hm2]
    have hlow_const : ∀ x ∈ X, ∀ x' ∈ X, x.2 = x'.2 → lowP x = lowP x' := by
      intro x hx x' hx' h2
      by_contra hne
      exact hm2 (pureMark_two_of_lowP_ne hp hs hx hx' h2 hne)
    apply tilesG_of_packing
      (T := (range p).image (fun s => (((s : ℕ) : ZMod (p ^ 2)), 0, 0)))
    · intro x hx x' hx' t ht t' ht' hsum
      obtain ⟨s, hs_range, rfl⟩ := mem_image.mp ht
      obtain ⟨s', hs'_range, rfl⟩ := mem_image.mp ht'
      rw [mem_range] at hs_range hs'_range
      have h2 : x.2 = x'.2 := by
        have := congrArg Prod.snd hsum
        simpa using this
      have hlow : lowP x = lowP x' := hlow_const x hx x' hx' h2
      have h1 : x.1 + ((s : ℕ) : ZMod (p ^ 2)) =
          x'.1 + ((s' : ℕ) : ZMod (p ^ 2)) := congrArg Prod.fst hsum
      -- 模 p 约化得 s = s'
      have hcast : ∀ u : ZMod (p ^ 2),
          ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0))
            (ZMod p) u = ((u.val % p : ℕ) : ZMod p) := by
        intro u
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_mod]
      have hmod := congrArg
        (ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0))
          (ZMod p)) h1
      rw [map_add, map_add] at hmod
      simp only [hcast] at hmod
      rw [ZMod.val_natCast_of_lt (show s < p ^ 2 by
          have hp2 := hp.two_le
          nlinarith [hs_range]), Nat.mod_eq_of_lt hs_range,
        ZMod.val_natCast_of_lt (show s' < p ^ 2 by
          have hp2 := hp.two_le
          nlinarith [hs'_range]), Nat.mod_eq_of_lt hs'_range] at hmod
      have hlow_cast : ((x.1.val % p : ℕ) : ZMod p) =
          ((x'.1.val % p : ℕ) : ZMod p) :=
        congrArg (fun n : ℕ => ((n : ℕ) : ZMod p)) hlow
      have hss : ((s : ℕ) : ZMod p) = ((s' : ℕ) : ZMod p) := by
        rw [hlow_cast] at hmod
        exact add_left_cancel hmod
      have hseq : s = s' := by
        have hval := congrArg ZMod.val hss
        rwa [ZMod.val_natCast_of_lt hs_range,
          ZMod.val_natCast_of_lt hs'_range] at hval
      subst hseq
      have hx_eq : x = x' := by
        apply Prod.ext _ h2
        exact add_right_cancel h1
      exact ⟨hx_eq, rfl⟩
    · have hTcard : ((range p).image
          (fun s => ((((s : ℕ) : ZMod (p ^ 2)), 0, 0) : Sq p q r))).card
          = p := by
        rw [card_image_of_injOn, card_range]
        intro s hs_range s' hs'_range hEq
        rw [Finset.mem_coe, mem_range] at hs_range hs'_range
        have h1 : ((s : ℕ) : ZMod (p ^ 2)) = ((s' : ℕ) : ZMod (p ^ 2)) :=
          congrArg Prod.fst hEq
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by
          have hp2 := hp.two_le; nlinarith [hs_range]),
          ZMod.val_natCast_of_lt (by
            have hp2 := hp.two_le; nlinarith [hs'_range])] at hval
        exact hval
      rw [hcard_eq, hm1', hTcard, hambient]
      ring
  · -- m = 1，标记 2：顶位移补集
    have hm1' : m = 1 := by rw [hm_eq]; simp [hm1, hm2]
    have hlow_inj : ∀ x ∈ X, ∀ x' ∈ X, x.2 = x'.2 → lowP x = lowP x' →
        x = x' := by
      intro x hx x' hx' h2 hlow
      by_contra hne
      apply hm1
      apply pureMark_rotate_of_pureTopP hp hs
      have htop : topP x ≠ topP x' := by
        intro htopEq
        apply hne
        apply eq_of_low_top hlow htopEq <;>
          simp [lowQ, lowR, topQ, topR, h2]
      exact ⟨x, hx, x', hx', h2, hlow, htop⟩
    apply tilesG_of_packing
      (T := (range p).image
        (fun i => (((p * i : ℕ) : ZMod (p ^ 2)), 0, 0)))
    · intro x hx x' hx' t ht t' ht' hsum
      obtain ⟨i, hi_range, rfl⟩ := mem_image.mp ht
      obtain ⟨i', hi'_range, rfl⟩ := mem_image.mp ht'
      rw [mem_range] at hi_range hi'_range
      have h2 : x.2 = x'.2 := by
        have := congrArg Prod.snd hsum
        simpa using this
      have h1 : x.1 + ((p * i : ℕ) : ZMod (p ^ 2)) =
          x'.1 + ((p * i' : ℕ) : ZMod (p ^ 2)) := congrArg Prod.fst hsum
      have hcast : ∀ u : ZMod (p ^ 2),
          ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0))
            (ZMod p) u = ((u.val % p : ℕ) : ZMod p) := by
        intro u
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_mod]
      have hmod := congrArg
        (ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0))
          (ZMod p)) h1
      rw [map_add, map_add] at hmod
      simp only [hcast] at hmod
      rw [ZMod.val_natCast_of_lt (show p * i < p ^ 2 by
          have hp2 := hp.two_le
          nlinarith [hi_range, hp.pos]), Nat.mul_mod_right,
        ZMod.val_natCast_of_lt (show p * i' < p ^ 2 by
          have hp2 := hp.two_le
          nlinarith [hi'_range, hp.pos]), Nat.mul_mod_right] at hmod
      simp only [Nat.cast_zero, add_zero] at hmod
      have hlow : lowP x = lowP x' := by
        have hval := congrArg ZMod.val hmod
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos),
          ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hval
        exact hval
      have hx_eq : x = x' := hlow_inj x hx x' hx' h2 hlow
      subst hx_eq
      have hieq : i = i' := by
        have hcancel : ((p * i : ℕ) : ZMod (p ^ 2)) =
            ((p * i' : ℕ) : ZMod (p ^ 2)) := add_left_cancel h1
        have hval := congrArg ZMod.val hcancel
        rw [ZMod.val_natCast_of_lt (by
          have hp2 := hp.two_le; nlinarith [hi_range, hp.pos]),
          ZMod.val_natCast_of_lt (by
            have hp2 := hp.two_le; nlinarith [hi'_range, hp.pos])] at hval
        exact Nat.mul_left_cancel hp.pos hval
      subst hieq
      exact ⟨rfl, rfl⟩
    · have hTcard : ((range p).image
          (fun i => ((((p * i : ℕ) : ZMod (p ^ 2)), 0, 0) :
            Sq p q r))).card = p := by
        rw [card_image_of_injOn, card_range]
        intro i hi_range i' hi'_range hEq
        rw [Finset.mem_coe, mem_range] at hi_range hi'_range
        have h1 : ((p * i : ℕ) : ZMod (p ^ 2)) =
            ((p * i' : ℕ) : ZMod (p ^ 2)) := congrArg Prod.fst hEq
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by
          have hp2 := hp.two_le; nlinarith [hi_range, hp.pos]),
          ZMod.val_natCast_of_lt (by
            have hp2 := hp.two_le; nlinarith [hi'_range, hp.pos])] at hval
        exact Nat.mul_left_cancel hp.pos hval
      rw [hcard_eq, hm1', hTcard, hambient]
      ring
  · -- m = 0：自由 p 坐标补集
    have hm0' : m = 0 := by rw [hm_eq]; simp [hm1, hm2]
    have hfibre_one : ∀ y : ZMod (q ^ 2) × ZMod (r ^ 2),
        ∃! x : Sq p q r, x ∈ X ∧ x.2 = y := by
      intro y
      have hcard : (X.filter (fun x => x.2 = y)).card = 1 := by
        rw [hfibre_eq y, hm0']
        simp
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      refine ⟨x, ?_, ?_⟩
      · have hxmem : x ∈ X.filter (fun x => x.2 = y) := by
          rw [hx]
          exact mem_singleton_self x
        exact ⟨(mem_filter.mp hxmem).1, (mem_filter.mp hxmem).2⟩
      · intro x' hx'
        have hx'mem : x' ∈ X.filter (fun x => x.2 = y) :=
          mem_filter.mpr hx'
        rw [hx] at hx'mem
        exact mem_singleton.mp hx'mem
    apply tilesG_of_packing
      (T := univ.image (fun t : ZMod (p ^ 2) => (t, 0, 0)))
    · intro x hx x' hx' t ht t' ht' hsum
      obtain ⟨u, -, rfl⟩ := mem_image.mp ht
      obtain ⟨u', -, rfl⟩ := mem_image.mp ht'
      have h2 : x.2 = x'.2 := by
        have := congrArg Prod.snd hsum
        simpa using this
      have hx_eq : x = x' := by
        obtain ⟨z, hz, hzuniq⟩ := hfibre_one x.2
        exact (hzuniq x ⟨hx, rfl⟩).trans (hzuniq x' ⟨hx', h2.symm⟩).symm
      subst hx_eq
      have hu_eq : u = u' := by
        have h1 : x.1 + u = x.1 + u' := congrArg Prod.fst hsum
        exact add_left_cancel h1
      subst hu_eq
      exact ⟨rfl, rfl⟩
    · have hTcard : (univ.image
          (fun t : ZMod (p ^ 2) => ((t, 0, 0) : Sq p q r))).card
          = p ^ 2 := by
        rw [card_image_of_injOn, card_univ, ZMod.card]
        intro u _ u' _ hEq
        exact congrArg Prod.fst hEq
      rw [hcard_eq, hm0', hTcard, hambient]
      ring

/-- **共指标出口（q、r 共同）**：两岸都铺砌。 -/
theorem tiles_of_common_pureTopQR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hQY : PureTopQ Y)
    (hRX : PureTopR X) (hRY : PureTopR Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have hQX' := hQX
  obtain ⟨x, hx, -⟩ := hQX'
  have hQY' := hQY
  obtain ⟨y, hy, -⟩ := hQY'
  exact ⟨tilesG_of_common_pureTopQR_one hp hq hr hpq hpr hqr hs ⟨x, hx⟩
      hQX hQY hRX hRY,
    tilesG_of_common_pureTopQR_one hp hq hr hpq hpr hqr hs.symm ⟨y, hy⟩
      hQY hQX hRY hRX⟩

/-- **共指标出口（p、r 共同）**：rotate 搬运至 q、r 版。 -/
theorem tiles_of_common_pureTopPR {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hRX : PureTopR X) (hRY : PureTopR Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := tiles_of_common_pureTopQR hq hr hp hqr
    (fun h => hpq h.symm) (fun h => hpr h.symm)
    (spectralPair_rotate hs)
    (pureTopQ_image_rotate_iff.mpr hRX)
    (pureTopQ_image_rotate_iff.mpr hRY)
    (pureTopR_image_rotate_iff.mpr hPX)
    (pureTopR_image_rotate_iff.mpr hPY)
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
    SquareBatch2D.tilesG_rotate_iff.mp h.2⟩

/-- **共指标出口（p、q 共同）**：rotate 两次搬运至 q、r 版。 -/
theorem tiles_of_common_pureTopPQ {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hQY : PureTopQ Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := tiles_of_common_pureTopPR hq hr hp hqr
    (fun h => hpq h.symm) (fun h => hpr h.symm)
    (spectralPair_rotate hs)
    (pureTopP_image_rotate_iff.mpr hQX)
    (pureTopP_image_rotate_iff.mpr hQY)
    (pureTopR_image_rotate_iff.mpr hPX)
    (pureTopR_image_rotate_iff.mpr hPY)
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
    SquareBatch2D.tilesG_rotate_iff.mp h.2⟩

/-! ## 8. 最小卡点登记与 216 §1 路由组装

以下两个 `Prop` 是显式登记的未证卡点（不是公理；使用处必须
作为假设传入）。`CrossedWedge215` 已在 2A 登记。 -/

/-- **最小卡点（216 §2 开关最终排除，未证）**：共同奇轴在首位、
二元轴居中（`q = 2`）、另一奇轴第三；X 缺二元轴纯顶、Y 缺
第三轴纯顶的交叉型 ⇒ 两岸铺砌。纸面：开关形残余（2A 已闭合
开关形与合并矩非零）经加权折叠单位图与相位矩排除，最终归到
215 楔或周期出口；与楔共用加权折叠基础设施，本批未形式化。 -/
def SwitchReduction216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- **最小卡点（216 §1 单点 J 整周期出口，未证）**：X 整顶
p 周期且缺纯顶 q、r ⇒ 两岸铺砌。纸面：奇轴走 207 canonical
公共补集、二元轴走 216 §3 小包审计；周期商真谱对与补集提回
已在 batch1/2A 闭合（`period_fold_tiles`），缺的是对一切真实
下层伙伴共用的补集供给本体（222 §2），本批未形式化。 -/
def PeriodExit216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PeriodP X → ¬ PureTopQ X → ¬ PureTopR X →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 交叉型（共同轴 p，X 有 q 缺 r、Y 缺 q 有 r）：两缺失轴皆奇
走 215 楔（线并形状由 §5 无序版导出），一缺失轴为 2 走
216 §2 开关卡点（换岸 / swap23 归位）。 -/
theorem crossed_commonP_of_blockers {X Y : Finset (Sq p q r)}
    (hwedge : CrossedWedge215) (hswitch : SwitchReduction216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hfmX : SquareStar.FullMarginal X) (hfmY : SquareStar.FullMarginal Y)
    (hfpX : FullPrimPair X) (hfpY : FullPrimPair Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hnRX : ¬ PureTopR X)
    (hnQY : ¬ PureTopQ Y) (hRY : PureTopR Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  by_cases hq2 : q = 2
  · -- 二元轴居中、缺失在 Y：换岸后合开关卡点形状
    have h := hswitch hp hq hr hpq hpr hqr hq2 hs.symm hfmY hfmX
      hfpY hfpX hPY hPX hRY hnQY hQX hnRX
    exact ⟨h.2, h.1⟩
  · by_cases hr2 : r = 2
    · -- 二元轴第三：swap23 归位到居中
      have h := hswitch (p := p) (q := r) (r := q) hp hr hq hpr hpq
        (fun h => hqr h.symm) hr2 (spectralPair_swap23 hs)
        (fullMarginal_image_swap23_iff.mpr hfmX)
        (fullMarginal_image_swap23_iff.mpr hfmY)
        (fullPrim_image_swap23_iff.mpr hfpX)
        (fullPrim_image_swap23_iff.mpr hfpY)
        (pureTopP_image_swap23_iff.mpr hPX)
        (pureTopP_image_swap23_iff.mpr hPY)
        (pureTopR_image_swap23_iff.mpr hQX)
        (fun h => hnRX (pureTopQ_image_swap23_iff.mp h))
        (pureTopQ_image_swap23_iff.mpr hRY)
        (fun h => hnQY (pureTopR_image_swap23_iff.mp h))
      exact ⟨SquareBatch2D.tilesG_swap23_iff.mp h.1,
        SquareBatch2D.tilesG_swap23_iff.mp h.2⟩
    · -- 两缺失轴皆奇：215 楔
      refine hwedge hp hq hr hpq hpr hqr hs ?_ ?_ hPX hPY hQX hRY
        hnRX hnQY
      · intro a ha b hb c hc
        exact lineUnionPQ_of_lineUnion_not_pureTopR hr
          (fun y hy => (mem_filter.mp hy).1)
          (lineUnion_cube_of_not_pureTopR_odd hp hq hr hpq hpr hqr hr2
            hs.symm hfpY hnRX ha hb hc) hnRX
      · intro a ha b hb c hc
        exact lineUnionPR_of_lineUnion_not_pureTopQ hq
          (fun y hy => (mem_filter.mp hy).1)
          (lineUnion_cube_of_not_pureTopQ_odd hp hq hr hpq hpr hqr hq2
            hs hfpX hnQY ha hb hc) hnQY

/-- 交叉型（共同轴 q，X 有 r 缺 p、Y 缺 r 有 p）：rotate 归到
共同轴 p 版。 -/
theorem crossed_commonQ_of_blockers {X Y : Finset (Sq p q r)}
    (hwedge : CrossedWedge215) (hswitch : SwitchReduction216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hfmX : SquareStar.FullMarginal X) (hfmY : SquareStar.FullMarginal Y)
    (hfpX : FullPrimPair X) (hfpY : FullPrimPair Y)
    (hQX : PureTopQ X) (hQY : PureTopQ Y)
    (hRX : PureTopR X) (hnPX : ¬ PureTopP X)
    (hnRY : ¬ PureTopR Y) (hPY : PureTopP Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := crossed_commonP_of_blockers (p := q) (q := r) (r := p)
    hwedge hswitch hq hr hp hqr (fun h => hpq h.symm)
    (fun h => hpr h.symm) (spectralPair_rotate hs)
    (fullMarginal_image_rotate_iff.mpr hfmX)
    (fullMarginal_image_rotate_iff.mpr hfmY)
    (fullPrim_image_rotate_iff.mpr hfpX)
    (fullPrim_image_rotate_iff.mpr hfpY)
    (pureTopP_image_rotate_iff.mpr hQX)
    (pureTopP_image_rotate_iff.mpr hQY)
    (pureTopQ_image_rotate_iff.mpr hRX)
    (fun h => hnPX (pureTopR_image_rotate_iff.mp h))
    (fun h => hnRY (pureTopQ_image_rotate_iff.mp h))
    (pureTopR_image_rotate_iff.mpr hPY)
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
    SquareBatch2D.tilesG_rotate_iff.mp h.2⟩

/-- 交叉型（共同轴 r，X 有 p 缺 q、Y 缺 p 有 q）：rotate 归到
共同轴 q 版。 -/
theorem crossed_commonR_of_blockers {X Y : Finset (Sq p q r)}
    (hwedge : CrossedWedge215) (hswitch : SwitchReduction216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hfmX : SquareStar.FullMarginal X) (hfmY : SquareStar.FullMarginal Y)
    (hfpX : FullPrimPair X) (hfpY : FullPrimPair Y)
    (hRX : PureTopR X) (hRY : PureTopR Y)
    (hPX : PureTopP X) (hnQX : ¬ PureTopQ X)
    (hnPY : ¬ PureTopP Y) (hQY : PureTopQ Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := crossed_commonQ_of_blockers (p := q) (q := r) (r := p)
    hwedge hswitch hq hr hp hqr (fun h => hpq h.symm)
    (fun h => hpr h.symm) (spectralPair_rotate hs)
    (fullMarginal_image_rotate_iff.mpr hfmX)
    (fullMarginal_image_rotate_iff.mpr hfmY)
    (fullPrim_image_rotate_iff.mpr hfpX)
    (fullPrim_image_rotate_iff.mpr hfpY)
    (pureTopQ_image_rotate_iff.mpr hRX)
    (pureTopQ_image_rotate_iff.mpr hRY)
    (pureTopR_image_rotate_iff.mpr hPX)
    (fun h => hnQX (pureTopP_image_rotate_iff.mp h))
    (fun h => hnPY (pureTopR_image_rotate_iff.mp h))
    (pureTopP_image_rotate_iff.mpr hQY)
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
    SquareBatch2D.tilesG_rotate_iff.mp h.2⟩

/-- 周期出口（周期轴 p、周期岸 Y）：换岸合卡点形状。 -/
theorem periodExitP_of_blocker {X Y : Finset (Sq p q r)}
    (hperiod : PeriodExit216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hfmX : SquareStar.FullMarginal X) (hfmY : SquareStar.FullMarginal Y)
    (hfpX : FullPrimPair X) (hfpY : FullPrimPair Y)
    (hper : PeriodP Y) (hnQY : ¬ PureTopQ Y) (hnRY : ¬ PureTopR Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := hperiod hp hq hr hpq hpr hqr hs.symm hfmY hfmX hfpY hfpX
    hper hnQY hnRY
  exact ⟨h.2, h.1⟩

/-- 周期出口（周期轴 q、周期岸 Y）：rotate 归到 p 版。 -/
theorem periodExitQ_of_blocker {X Y : Finset (Sq p q r)}
    (hperiod : PeriodExit216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hfmX : SquareStar.FullMarginal X) (hfmY : SquareStar.FullMarginal Y)
    (hfpX : FullPrimPair X) (hfpY : FullPrimPair Y)
    (hper : PeriodQ Y) (hnPY : ¬ PureTopP Y) (hnRY : ¬ PureTopR Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := periodExitP_of_blocker (p := q) (q := r) (r := p) hperiod
    hq hr hp hqr (fun h => hpq h.symm) (fun h => hpr h.symm)
    (spectralPair_rotate hs)
    (fullMarginal_image_rotate_iff.mpr hfmX)
    (fullMarginal_image_rotate_iff.mpr hfmY)
    (fullPrim_image_rotate_iff.mpr hfpX)
    (fullPrim_image_rotate_iff.mpr hfpY)
    (periodP_image_rotate_iff.mpr hper)
    (fun h => hnRY (pureTopQ_image_rotate_iff.mp h))
    (fun h => hnPY (pureTopR_image_rotate_iff.mp h))
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
    SquareBatch2D.tilesG_rotate_iff.mp h.2⟩

/-- 周期出口（周期轴 r、周期岸 Y）：rotate 归到 q 版。 -/
theorem periodExitR_of_blocker {X Y : Finset (Sq p q r)}
    (hperiod : PeriodExit216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y)
    (hfmX : SquareStar.FullMarginal X) (hfmY : SquareStar.FullMarginal Y)
    (hfpX : FullPrimPair X) (hfpY : FullPrimPair Y)
    (hper : PeriodR Y) (hnPY : ¬ PureTopP Y) (hnQY : ¬ PureTopQ Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have h := periodExitQ_of_blocker (p := q) (q := r) (r := p) hperiod
    hq hr hp hqr (fun h => hpq h.symm) (fun h => hpr h.symm)
    (spectralPair_rotate hs)
    (fullMarginal_image_rotate_iff.mpr hfmX)
    (fullMarginal_image_rotate_iff.mpr hfmY)
    (fullPrim_image_rotate_iff.mpr hfpX)
    (fullPrim_image_rotate_iff.mpr hfpY)
    (periodQ_image_rotate_iff.mpr hper)
    (fun h => hnQY (pureTopP_image_rotate_iff.mp h))
    (fun h => hnPY (pureTopR_image_rotate_iff.mp h))
  exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
    SquareBatch2D.tilesG_rotate_iff.mp h.2⟩

/-- **bothFull 路由组装（条件于三卡点）**：签名与
`ForwardSupplies.bothFull` 完全匹配（素数/两两不同在外层，
与 `square_forward_of_supplies` 消费方式一致）。216 §1 分流：
共同纯顶两轴走共指标出口（真证）；一岸缺两轴纯顶走整周期
（周期形状真证，出口为卡点）；其余必为交叉型（恰一共同轴、
两岸各缺一轴），奇缺失走 215 楔、二元缺失走 216 §2 开关。 -/
theorem bothFull_of_blockers
    (hwedge : CrossedWedge215) (hswitch : SwitchReduction216)
    (hperiod : PeriodExit216)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ X Y : Finset (Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  intro X Y hs hfmX hfmY hfpX hfpY
  by_cases hPX : PureTopP X <;> by_cases hPY : PureTopP Y <;>
    by_cases hQX : PureTopQ X <;> by_cases hQY : PureTopQ Y <;>
    by_cases hRX : PureTopR X <;> by_cases hRY : PureTopR Y <;>
    first
      | exact tiles_of_common_pureTopPQ hp hq hr hpq hpr hqr hs
          hPX hPY hQX hQY
      | exact tiles_of_common_pureTopPR hp hq hr hpq hpr hqr hs
          hPX hPY hRX hRY
      | exact tiles_of_common_pureTopQR hp hq hr hpq hpr hqr hs
          hQX hQY hRX hRY
      | exact periodExitP_of_blocker hperiod hp hq hr hpq hpr hqr hs
          hfmX hfmY hfpX hfpY
          (periodP_of_not_pureTopQR hp hq hr hpq hpr hqr hs hfpX hQY hRY)
          hQY hRY
      | exact periodExitQ_of_blocker hperiod hp hq hr hpq hpr hqr hs
          hfmX hfmY hfpX hfpY
          (periodQ_of_not_pureTopPR hp hq hr hpq hpr hqr hs hfpX hPY hRY)
          hPY hRY
      | exact periodExitR_of_blocker hperiod hp hq hr hpq hpr hqr hs
          hfmX hfmY hfpX hfpY
          (periodR_of_not_pureTopPQ hp hq hr hpq hpr hqr hs hfpX hPY hQY)
          hPY hQY
      | exact (fun h => ⟨h.2, h.1⟩)
          (periodExitP_of_blocker hperiod hp hq hr hpq hpr hqr hs.symm
            hfmY hfmX hfpY hfpX
            (periodP_of_not_pureTopQR hp hq hr hpq hpr hqr hs.symm hfpY
              hQX hRX) hQX hRX)
      | exact (fun h => ⟨h.2, h.1⟩)
          (periodExitQ_of_blocker hperiod hp hq hr hpq hpr hqr hs.symm
            hfmY hfmX hfpY hfpX
            (periodQ_of_not_pureTopPR hp hq hr hpq hpr hqr hs.symm hfpY
              hPX hRX) hPX hRX)
      | exact (fun h => ⟨h.2, h.1⟩)
          (periodExitR_of_blocker hperiod hp hq hr hpq hpr hqr hs.symm
            hfmY hfmX hfpY hfpX
            (periodR_of_not_pureTopPQ hp hq hr hpq hpr hqr hs.symm hfpY
              hPX hQX) hPX hQX)
      | exact crossed_commonP_of_blockers hwedge hswitch hp hq hr hpq
          hpr hqr hs hfmX hfmY hfpX hfpY hPX hPY hQX hRX hQY hRY
      | exact (fun h => ⟨h.2, h.1⟩)
          (crossed_commonP_of_blockers hwedge hswitch hp hq hr hpq hpr
            hqr hs.symm hfmY hfmX hfpY hfpX hPY hPX hQY hRY hQX hRX)
      | exact crossed_commonQ_of_blockers hwedge hswitch hp hq hr hpq
          hpr hqr hs hfmX hfmY hfpX hfpY hQX hQY hRX hPX hRY hPY
      | exact (fun h => ⟨h.2, h.1⟩)
          (crossed_commonQ_of_blockers hwedge hswitch hp hq hr hpq hpr
            hqr hs.symm hfmY hfmX hfpY hfpX hQY hQX hRY hPY hRX hPX)
      | exact crossed_commonR_of_blockers hwedge hswitch hp hq hr hpq
          hpr hqr hs hfmX hfmY hfpX hfpY hRX hRY hPX hQX hPY hQY
      | exact (fun h => ⟨h.2, h.1⟩)
          (crossed_commonR_of_blockers hwedge hswitch hp hq hr hpq hpr
            hqr hs.symm hfmY hfmX hfpY hfpX hRY hRX hPY hQY hPX hQX)

/-! ## 9. 真调用例（含 2）与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 全集对自身谱、共同纯顶 q、r，
真经共指标出口得两岸铺砌。 -/
theorem example_coindex_235 :
    SquareMissing.TilesG (univ : Finset (Sq 2 3 5)) ∧
    SquareMissing.TilesG (univ : Finset (Sq 2 3 5)) := by
  have hQ : PureTopQ (univ : Finset (Sq 2 3 5)) :=
    ⟨(0, 0, 0), mem_univ _, (0, 3, 0), mem_univ _, rfl, rfl,
      by decide, by decide⟩
  have hR : PureTopR (univ : Finset (Sq 2 3 5)) :=
    ⟨(0, 0, 0), mem_univ _, (0, 0, 5), mem_univ _, rfl, rfl,
      by decide, by decide⟩
  exact tiles_of_common_pureTopQR (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    PaqBRC.ReverseDirection.isSpectralPair_univ_univ hQ hQ hR hR

/-- 例二（含 2）：`Sq 2 3 5` 全集对真经 bothFull 路由组装
（三卡点为显式参数传入；此例实际走共指标支）。 -/
theorem example_bothFull_routing_235
    (hwedge : CrossedWedge215) (hswitch : SwitchReduction216)
    (hperiod : PeriodExit216) :
    SquareMissing.TilesG (univ : Finset (Sq 2 3 5)) ∧
    SquareMissing.TilesG (univ : Finset (Sq 2 3 5)) := by
  have hfm : SquareStar.FullMarginal (univ : Finset (Sq 2 3 5)) := by
    refine ⟨fun a => ⟨(a.val, 0, 0), mem_univ _, ?_⟩,
      fun b => ⟨(0, b.val, 0), mem_univ _, ?_⟩,
      fun c => ⟨(0, 0, c.val), mem_univ _, ?_⟩⟩
    · apply Fin.ext
      show ((a.val : ZMod (2 ^ 2)).val % 2) = a.val
      rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega),
        Nat.mod_eq_of_lt a.isLt]
    · apply Fin.ext
      show ((b.val : ZMod (3 ^ 2)).val % 3) = b.val
      rw [ZMod.val_natCast_of_lt (by have := b.isLt; omega),
        Nat.mod_eq_of_lt b.isLt]
    · apply Fin.ext
      show ((c.val : ZMod (5 ^ 2)).val % 5) = c.val
      rw [ZMod.val_natCast_of_lt (by have := c.isLt; omega),
        Nat.mod_eq_of_lt c.isLt]
  have hfp : FullPrimPair (univ : Finset (Sq 2 3 5)) :=
    ⟨(0, 0, 0), mem_univ _, (1, 1, 1), mem_univ _,
      by decide, by decide, by decide⟩
  exact bothFull_of_blockers hwedge hswitch hperiod (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) univ univ
    PaqBRC.ReverseDirection.isSpectralPair_univ_univ hfm hfm hfp hfp

#check @cyclicClassification214_proved
#check @bothFull_of_blockers
#check @tiles_of_common_pureTopQR
#check @example_coindex_235
#check @example_bothFull_routing_235
#print axioms cyclicClassification214_proved
#print axioms bothFull_of_blockers
#print axioms example_coindex_235
#print axioms example_bothFull_routing_235

end PaqBRC.SquareBatch3A
