module

public import PaqBRC.SquareBatch57B

@[expose] public section

/-!
# 三平方 batch58 项 58B 第二路：219/220/221 投影 offblock 与匹配压缩

派单：batch58 58B 第二路（219/220/221，见仓库
`coordination/BATCH51_NOTE222_MAP.md` §4）。目标原核心
`SquareBatch11C.Modal219CubeCore11`（note-219 §2 offblock 消失 +
局部压缩特征向量）、220 五核心、221 五案核心。真 Fourier/投影
优先，不做 dispatcher wiring，不新造 supply Prop。

## 本批实际结果（均为原投影算子的真定理）

1. **入口矩阵演算**（任意源块 `A ⊆ Y`）：`entry X A x z =
   proj X A (ind {z}) x` 的 Fourier 公式、对角值
   `|A|/|X|`、Hermitian 对称、展开式、块组合律
   `∑_u entry_A x u * entry_B u z = entry_{A∩B} x z`
   （经 2B `proj_proj_inter` 真消费）、列范数恒等式
   `∑_{u∈X} ‖entry_A u z‖² = |A|/|X|`。
2. **内点特征值不可能**：`A ⊆ Y`、谱对下 `proj X A w = α•w`
   （`w` 在 `X` 上非零、`α` 实）⇒ `α = 0 ∨ α = 1`
   （幂等性 `P_A² = P_A`）。故 219 模态核心的结论
   （`0 < α < 1` 特征向量）是矛盾证书：核心成立当且仅当
   其假设矛盾，本批不冒充已证核心本体。
3. **匹配压缩特征向量（offblock 对 ⇒ 219 结论形）**：
   若两点 `x ≠ z ∈ X` 的 `A` 列在 `{x, z}` 外全零
   （offblock 零）、`0 < |A| < |X|` 且比值 `|A|/|X| ≠ 1/2`，
   则列范数恒等式给出 `‖entry_A x z‖² = α(1-α)`，显式
   `w = ind{x} + t·ind{z}`（`t = ±conj(entry)/‖entry‖`，
   符号按 `α ≷ 1/2`）是特征值 `α ± ‖entry‖ ∈ (0,1)` 的
   真特征向量——结论字面即 `Modal219CubeCore11` 的结论形。
   推论：谱对下这种 offblock 对在比值 `≠ 1/2` 时不可能
   出现（与 2 合流），单点 offblock 列在 `0<|A|<|X|` 时
   亦不可能（列范数给 `α = α²`）。这同时适用于 220/221
   的中心块/臂块（任意 `A ⊆ Y`）。
4. **219 臂 offblock 定位**：中心空 + `ProjData11` 下，
   任一臂入口非零 ⇒ 两点至少两个低位相同（差至多一轴）；
   两低位不同 ⇒ 三臂入口全零。立方内同本轴顶位 ⇒ 本臂
   入口行相同（压缩行只依赖顶标签，消费 `ProjData11`
   常数性字段）。
5. **臂比值选择**：中心空、完整低位星形、素数假设下三臂
   基数和 `= |X|`、每臂 `0 < |arm| < |X|`，且至少一臂
   （实为至少两臂）比值 `≠ 1/2`——即 3 的压缩路线在
   比值侧无障碍，障碍只在 offblock 对的导出。
6. **220/221 中心块定位**：`ProjData11` 分拆下四块入口和
   为 Kronecker delta；两低位不同且 `x ≠ z` ⇒ 中心块入口
   亦零（臂入口零 + 分拆）。220/221 本体（网格导出/比较/
   小 `k` 铺砌、一型铺砌/二型否决等）未证，见残余登记。

## 精确残余（未核销，不冒充）

* `Modal219CubeCore11` 本体未证：剩余本体 = 从立方 `≥2`
  支的平面/对型/均匀数据导出某一臂的 offblock 对
  （或单点 offblock 列），或比值恰 `1/2` 臂的边界分析
  （此时压缩特征值恰为 `0,1`，3 的路线失效，须换臂——
  5 保证有比值 `≠1/2` 的臂，但 offblock 对须对该臂导出）。
  本批只闭合「offblock 对 + 比值 `≠1/2` ⇒ 特征向量」
  的压缩半边与定位/比值选择，未以通用假设兜底。
* 220 五核心（`TilesOfBigCube22011`、`TilesOfSqDvd22011`、
  `BinaryComparator22011`、`GridTiles220InjectiveSmallCore11`、
  `GridTiles220NonInjectiveSmallCore11`）与 221 五案核心
  （`Triple221Core11`、`OneType221Core11`、`TwoType221Core11`、
  `ThreeType221Core11`、`NoneType221Core11`）本体未证：
  本批的中心块定位与任意块 offblock 不可能性是其投影侧
  输入，不替代网格/shear/铺砌本体。
* 顶层正反仍条件，不标三平方过 Lean。不改命题、不加实质假设。
-/

namespace PaqBRC.SquareBatch58B2

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 入口矩阵：Fourier 公式、对角、Hermitian、展开、组合 -/

/-- 源块 `A` 投影的入口矩阵元（原 2B 投影作用在单点指示上）。 -/
noncomputable def entry (X A : Finset (Sq p q r)) (x z : Sq p q r) : ℂ :=
  proj X A (ind {z}) x

/-- 入口 Fourier 公式。 -/
theorem entry_formula {X A : Finset (Sq p q r)} {x z : Sq p q r}
    (hz : z ∈ X) :
    entry X A x z = (X.card : ℂ)⁻¹ *
      ∑ y ∈ A, productChar x y * star (productChar z y) := by
  unfold entry proj
  congr 1
  apply sum_congr rfl
  intro y _
  rw [SquareBatch2B.ind_sum (singleton_subset_iff.mpr hz),
    sum_singleton]

/-- 入口对角值 `|A|/|X|`。 -/
theorem entry_diag {X A : Finset (Sq p q r)} {x : Sq p q r}
    (hx : x ∈ X) :
    entry X A x x = (A.card : ℂ) / (X.card : ℂ) := by
  rw [entry_formula hx]
  simp only [mul_comm (productChar x _),
    SquareBatch2B.star_productChar_self, sum_const, nsmul_eq_mul,
    mul_one, div_eq_mul_inv]
  ring

/-- 入口 Hermitian 对称。 -/
theorem entry_hermitian {X A : Finset (Sq p q r)} {x z : Sq p q r}
    (hx : x ∈ X) (hz : z ∈ X) :
    star (entry X A x z) = entry X A z x := by
  rw [entry_formula hz, entry_formula hx]
  simp [star_sum, mul_comm]

/-- 投影展开式：`proj X A v x = ∑_{z∈X} entry X A x z * v z`。 -/
theorem proj_expanded {X A : Finset (Sq p q r)} (v : Sq p q r → ℂ)
    (x : Sq p q r) :
    proj X A v x = ∑ z ∈ X, entry X A x z * v z := by
  classical
  rw [sum_congr rfl (fun z hz => by rw [entry_formula hz])]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold proj
  congr 1
  apply sum_congr rfl
  intro y _
  rw [Finset.mul_sum]

/-- 投影对向量加法线性。 -/
theorem proj_add_vec {X A : Finset (Sq p q r)} (v u : Sq p q r → ℂ)
    (x : Sq p q r) :
    proj X A (fun t => v t + u t) x =
      proj X A v x + proj X A u x := by
  rw [proj_expanded, proj_expanded, proj_expanded,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  ring

/-- 投影对标量乘线性。 -/
theorem proj_smul_vec {X A : Finset (Sq p q r)} (c : ℂ)
    (v : Sq p q r → ℂ) (x : Sq p q r) :
    proj X A (fun t => c * v t) x = c * proj X A v x := by
  rw [proj_expanded, proj_expanded, Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  ring

/-- **块组合律（入口形）**：`∑_u entry_A x u * entry_B u z
= entry_{A∩B} x z`（源块正交，消费 2B `proj_proj_inter`）。 -/
theorem entry_comp {X Y A B : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hA : A ⊆ Y) (hB : B ⊆ Y) (x : Sq p q r) {z : Sq p q r}
    (hz : z ∈ X) :
    ∑ u ∈ X, entry X A x u * entry X B u z =
      entry X (A ∩ B) x z := by
  have h : proj X A (proj X B (ind {z})) x =
      entry X (A ∩ B) x z :=
    SquareBatch2B.proj_proj_inter hs hX hA hB (ind {z}) x
  rw [proj_expanded] at h
  exact h

/-- **列范数恒等式**：`∑_{u∈X} ‖entry_A u z‖² = |A|/|X|`。 -/
theorem entry_column_norm_sq {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y) {z : Sq p q r}
    (hz : z ∈ X) :
    ∑ u ∈ X, ‖entry X A u z‖ ^ 2 =
      (A.card : ℝ) / (X.card : ℝ) := by
  have hX : X.Nonempty := ⟨z, hz⟩
  have hcomp := entry_comp hs hX hA hA z hz (B := A)
  rw [Finset.inter_self, entry_diag hz] at hcomp
  have hterm : ∀ u ∈ X, entry X A z u * entry X A u z =
      ((‖entry X A u z‖ ^ 2 : ℝ) : ℂ) := by
    intro u hu
    rw [← entry_hermitian hu hz, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl hterm, ← Complex.ofReal_sum] at hcomp
  have hcast : ((∑ u ∈ X, ‖entry X A u z‖ ^ 2 : ℝ) : ℂ) =
      (((A.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
    rw [hcomp]
    push_cast
    ring
  exact_mod_cast hcast

/-! ## 2. 内点特征值不可能（219 结论是矛盾证书） -/

/-- **内点特征值不可能**：谱对下 `A ⊆ Y` 的投影特征值
（实数、`X` 上非零特征向量）只能是 `0` 或 `1`。 -/
theorem eigen_eq_zero_or_one {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {w : Sq p q r → ℂ} {α : ℝ}
    (hw : ∃ x ∈ X, w x ≠ 0)
    (heig : ∀ x ∈ X, proj X A w x = (α : ℂ) * w x) :
    α = 0 ∨ α = 1 := by
  obtain ⟨x, hx, hwx⟩ := hw
  have hX : X.Nonempty := ⟨x, hx⟩
  have hidem : proj X A (proj X A w) x = proj X A w x := by
    rw [SquareBatch2B.proj_proj_inter hs hX hA hA, Finset.inter_self]
  have hscale : proj X A (proj X A w) x =
      (α : ℂ) * proj X A w x := by
    rw [SquareBatch2B.proj_congr (v := proj X A w)
      (v' := fun t => (α : ℂ) * w t) heig, proj_smul_vec]
  rw [hscale, heig x hx] at hidem
  -- hidem : α * (α * w x) = α * w x
  have hα : (α : ℂ) * (α : ℂ) = (α : ℂ) := by
    have h := hidem
    rw [← mul_assoc] at h
    exact mul_right_cancel₀ hwx h
  have hαr : α * α = α := by exact_mod_cast hα
  have : α * (α - 1) = 0 := by linarith [hαr]
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- 219 模态结论形在谱对下不可能（`0 < α < 1` 特征向量
不存在）；故 `Modal219CubeCore11` 的结论是矛盾证书，
核心成立 ⟺ 其假设矛盾。 -/
theorem modal_conclusion_impossible {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) :
    ¬ ∃ A : Finset (Sq p q r), A ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ x ∈ X, w x ≠ 0) ∧
        ∀ x ∈ X, proj X A w x = (α : ℂ) * w x := by
  rintro ⟨A, hA, w, α, hα0, hα1, hw, heig⟩
  rcases eigen_eq_zero_or_one hs hA hw heig with h | h <;> linarith

/-! ## 3. offblock 零与匹配压缩特征向量 -/

/-- **offblock 列范数**：`x` 列在 `{x, z}` 外全零 ⇒
`‖entry_A x z‖² = α(1-α)`，`α = |A|/|X|`。 -/
theorem entry_norm_sq_of_offblock_pair {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hoff : ∀ u ∈ X, u ≠ x → u ≠ z → entry X A u x = 0) :
    ‖entry X A x z‖ ^ 2 =
      ((A.card : ℝ) / (X.card : ℝ)) *
        (1 - (A.card : ℝ) / (X.card : ℝ)) := by
  classical
  have hnorm := entry_column_norm_sq hs hA hx
  have hsplit : ∑ u ∈ X, ‖entry X A u x‖ ^ 2 =
      ‖entry X A x x‖ ^ 2 + ‖entry X A z x‖ ^ 2 := by
    have hsub : ({x, z} : Finset (Sq p q r)) ⊆ X := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hzero : ∀ u ∈ X, u ∉ ({x, z} : Finset (Sq p q r)) →
        ‖entry X A u x‖ ^ 2 = 0 := by
      intro u huX hu
      simp only [mem_insert, mem_singleton, not_or] at hu
      rw [hoff u huX hu.1 hu.2]
      simp
    rw [← Finset.sum_subset hsub hzero, sum_pair hxz]
  rw [hsplit] at hnorm
  have hdiag : ‖entry X A x x‖ ^ 2 =
      ((A.card : ℝ) / (X.card : ℝ)) ^ 2 := by
    rw [entry_diag hx]
    rw [show ((A.card : ℂ) / (X.card : ℂ)) =
      (((A.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsymm : ‖entry X A z x‖ = ‖entry X A x z‖ := by
    rw [← entry_hermitian hx hz, norm_star]
  rw [hdiag, hsymm] at hnorm
  have hα : (0:ℝ) ≤ (A.card : ℝ) / (X.card : ℝ) := by positivity
  nlinarith [hnorm]

/-- **匹配压缩特征向量**：offblock 对（两列在 `{x,z}` 外
全零）+ `0 < |A| < |X|` + 比值 `≠ 1/2` ⇒ 显式特征向量，
特征值 `∈ (0,1)`——结论字面即 `Modal219CubeCore11`
结论形。 -/
theorem eigenvector_of_offblock_pair {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hApos : 0 < A.card) (hAlt : A.card < X.card)
    (hratio : (A.card : ℝ) / (X.card : ℝ) ≠ 1 / 2)
    (hoff : ∀ u ∈ X, u ≠ x → u ≠ z →
      entry X A u x = 0 ∧ entry X A u z = 0) :
    ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (∃ t ∈ X, w t ≠ 0) ∧
      ∀ t ∈ X, proj X A w t = (α : ℂ) * w t := by
  classical
  set α₀ : ℝ := (A.card : ℝ) / (X.card : ℝ) with hα₀def
  have hXpos : (0:ℝ) < X.card := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hApos (le_of_lt hAlt))
  have hα0 : 0 < α₀ := by
    rw [hα₀def]; positivity
  have hα1 : α₀ < 1 := by
    rw [hα₀def, div_lt_one hXpos]
    exact_mod_cast hAlt
  set β : ℂ := entry X A x z with hβdef
  have hβsq : ‖β‖ ^ 2 = α₀ * (1 - α₀) :=
    entry_norm_sq_of_offblock_pair hs hA hx hz hxz
      (fun u hu h1 h2 => (hoff u hu h1 h2).1)
  have hβpos : 0 < ‖β‖ := by
    by_contra h
    push Not at h
    have : ‖β‖ = 0 := le_antisymm h (norm_nonneg β)
    rw [this] at hβsq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hβsq
    have hpos := mul_pos hα0 (show (0:ℝ) < 1 - α₀ by linarith)
    linarith [hβsq, hpos]
  have hβne : β ≠ 0 := norm_pos_iff.mp hβpos
  -- 符号选择：α₀ < 1/2 取 +，α₀ > 1/2 取 −
  rcases lt_or_gt_of_ne hratio with hhalf | hhalf
  · -- λ = α₀ + ‖β‖，t = conj β / ‖β‖
    refine ⟨fun t => ind {x} t +
      (star β / (‖β‖ : ℂ)) * ind {z} t, α₀ + ‖β‖,
      by linarith [hα0, hβpos], ?_, ⟨x, hx, ?_⟩, ?_⟩
    · have hlt : ‖β‖ < 1 - α₀ := by
        nlinarith [hβsq, hα0, hα1, hhalf, hβpos,
          mul_pos (show (0:ℝ) < 1 - 2 * α₀ by linarith)
            (show (0:ℝ) < 1 - α₀ by linarith),
          sq_nonneg (‖β‖ - (1 - α₀))]
      linarith
    · simp [ind, hxz]
    · intro t ht
      rw [proj_add_vec, proj_smul_vec]
      show entry X A t x + (star β / (‖β‖ : ℂ)) * entry X A t z = _
      by_cases htx : t = x
      · subst t
        rw [entry_diag hx]
        have hdiag : ((A.card : ℂ) / (X.card : ℂ)) = (α₀ : ℂ) := by
          rw [hα₀def]; push_cast; ring
        rw [hdiag]
        have hβt : β * (star β / (‖β‖ : ℂ)) = (‖β‖ : ℂ) := by
          rw [← mul_div_assoc, Complex.star_def,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          rw [sq, mul_div_cancel_left₀ _ (by exact_mod_cast hβpos.ne')]
        simp only [ind, mem_singleton, if_pos rfl,
          if_neg hxz, mul_zero, mul_one, add_zero]
        push_cast
        rw [mul_comm (star β / (‖β‖ : ℂ)) β, hβt]
        ring
      · by_cases htz : t = z
        · subst t
          rw [entry_diag hz]
          have hdiag : ((A.card : ℂ) / (X.card : ℂ)) = (α₀ : ℂ) := by
            rw [hα₀def]; push_cast; ring
          rw [hdiag, ← entry_hermitian hx hz, ← hβdef]
          simp only [ind, mem_singleton, if_neg (Ne.symm hxz), if_pos rfl, mul_zero, mul_one, add_zero, zero_add]
          have hnormt : (‖β‖ : ℂ) * (star β / (‖β‖ : ℂ)) = star β := by
            rw [mul_div_cancel₀ _ (by exact_mod_cast hβpos.ne')]
          push_cast
          linear_combination -hnormt
        · rw [(hoff t ht htx htz).1, (hoff t ht htx htz).2]
          simp [ind, htx, htz]
  · -- λ = α₀ - ‖β‖，t = -conj β / ‖β‖
    refine ⟨fun t => ind {x} t +
      (-(star β / (‖β‖ : ℂ))) * ind {z} t, α₀ - ‖β‖,
      ?_, by linarith [hα1, hβpos], ⟨x, hx, ?_⟩, ?_⟩
    · have hlt : ‖β‖ < α₀ := by
        nlinarith [hβsq, hα0, hα1, hhalf, hβpos,
          mul_pos (show (0:ℝ) < 2 * α₀ - 1 by linarith)
            (show (0:ℝ) < α₀ by linarith),
          sq_nonneg (‖β‖ - α₀)]
      linarith
    · simp [ind, hxz]
    · intro t ht
      rw [proj_add_vec, proj_smul_vec]
      show entry X A t x + (-(star β / (‖β‖ : ℂ))) * entry X A t z = _
      by_cases htx : t = x
      · subst t
        rw [entry_diag hx]
        have hdiag : ((A.card : ℂ) / (X.card : ℂ)) = (α₀ : ℂ) := by
          rw [hα₀def]; push_cast; ring
        rw [hdiag]
        have hβt : β * (star β / (‖β‖ : ℂ)) = (‖β‖ : ℂ) := by
          rw [← mul_div_assoc, Complex.star_def,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          rw [sq, mul_div_cancel_left₀ _ (by exact_mod_cast hβpos.ne')]
        simp only [ind, mem_singleton, if_pos rfl,
          if_neg hxz, mul_zero, mul_one, add_zero]
        push_cast
        rw [mul_comm (-(star β / (‖β‖ : ℂ))) β, mul_neg, hβt]
        ring
      · by_cases htz : t = z
        · subst t
          rw [entry_diag hz]
          have hdiag : ((A.card : ℂ) / (X.card : ℂ)) = (α₀ : ℂ) := by
            rw [hα₀def]; push_cast; ring
          rw [hdiag, ← entry_hermitian hx hz, ← hβdef]
          simp only [ind, mem_singleton, if_neg (Ne.symm hxz), if_pos rfl, mul_zero, mul_one, add_zero, zero_add]
          have hnormt : (‖β‖ : ℂ) * (star β / (‖β‖ : ℂ)) = star β := by
            rw [mul_div_cancel₀ _ (by exact_mod_cast hβpos.ne')]
          push_cast
          linear_combination -hnormt
        · rw [(hoff t ht htx htz).1, (hoff t ht htx htz).2]
          simp [ind, htx, htz]

/-- **offblock 对不可能（比值 `≠ 1/2`）**：谱对下任意
`A ⊆ Y`（含 220/221 中心块与臂块）不存在比值 `≠1/2` 的
offblock 对——压缩特征向量与内点特征值不可能合流。 -/
theorem no_offblock_pair_of_ratio_ne_half {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hApos : 0 < A.card) (hAlt : A.card < X.card)
    (hratio : (A.card : ℝ) / (X.card : ℝ) ≠ 1 / 2)
    (hoff : ∀ u ∈ X, u ≠ x → u ≠ z →
      entry X A u x = 0 ∧ entry X A u z = 0) : False := by
  obtain ⟨w, α, hα0, hα1, hw, heig⟩ :=
    eigenvector_of_offblock_pair hs hA hx hz hxz hApos hAlt hratio hoff
  exact modal_conclusion_impossible hs ⟨A, hA, w, α, hα0, hα1, hw, heig⟩

/-- **单点 offblock 列不可能**：`0 < |A| < |X|` 时列在
对角外全零与列范数恒等式矛盾（`α = α²`）。 -/
theorem no_offblock_singleton {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {x : Sq p q r} (hx : x ∈ X)
    (hApos : 0 < A.card) (hAlt : A.card < X.card)
    (hoff : ∀ u ∈ X, u ≠ x → entry X A u x = 0) : False := by
  classical
  have hnorm := entry_column_norm_sq hs hA hx
  have hsplit : ∑ u ∈ X, ‖entry X A u x‖ ^ 2 =
      ‖entry X A x x‖ ^ 2 := by
    have hsub : ({x} : Finset (Sq p q r)) ⊆ X := by
      intro u hu
      simp only [mem_singleton] at hu
      rw [hu]; exact hx
    have hzero : ∀ u ∈ X, u ∉ ({x} : Finset (Sq p q r)) →
        ‖entry X A u x‖ ^ 2 = 0 := by
      intro u huX hu
      simp only [mem_singleton] at hu
      rw [hoff u huX hu]
      simp
    rw [← Finset.sum_subset hsub hzero, sum_singleton]
  rw [hsplit, entry_diag hx] at hnorm
  rw [show ((A.card : ℂ) / (X.card : ℂ)) =
    (((A.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm
  set α₀ : ℝ := (A.card : ℝ) / (X.card : ℝ) with hα₀def
  have hXpos : (0:ℝ) < X.card := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hApos (le_of_lt hAlt))
  have hα0 : 0 < α₀ := by rw [hα₀def]; positivity
  have hα1 : α₀ < 1 := by
    rw [hα₀def, div_lt_one hXpos]; exact_mod_cast hAlt
  nlinarith [hnorm, hα0, hα1, mul_pos hα0 (show (0:ℝ) < 1 - α₀ by linarith)]

/-! ## 4. 219 臂 offblock 定位与立方压缩行 -/

/-- 中心空时三臂入口和为 Kronecker delta。 -/
theorem entry_arm_sum_of_centerless {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    {x z : Sq p q r} (hx : x ∈ X) (hxz : x ≠ z) :
    entry X (armP Y) x z + entry X (armQ Y) x z +
      entry X (armR Y) x z = 0 := by
  have h := SquareBatch11C.proj_arm_sum_of_centerless hs hY hcenter
    (ind {z}) hx
  simp only [ind, mem_singleton, if_neg hxz] at h
  exact h

/-- 两低位不同（P、Q）⇒ 三臂入口全零。 -/
theorem entry_arms_eq_zero_of_lowPQ_ne {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x ≠ lowQ z) :
    entry X (armP Y) x z = 0 ∧ entry X (armQ Y) x z = 0 ∧
      entry X (armR Y) x z = 0 := by
  have h1 : entry X (armP Y) x z = 0 := hproj.2.1 x hx z hz hP
  have h2 : entry X (armQ Y) x z = 0 := hproj.2.2.1 x hx z hz hQ
  have hsum := entry_arm_sum_of_centerless hs hY hcenter hx hxz
  rw [h1, h2] at hsum
  exact ⟨h1, h2, by simpa using hsum⟩

/-- 两低位不同（P、R）⇒ 三臂入口全零。 -/
theorem entry_arms_eq_zero_of_lowPR_ne {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hP : lowP x ≠ lowP z) (hR : lowR x ≠ lowR z) :
    entry X (armP Y) x z = 0 ∧ entry X (armQ Y) x z = 0 ∧
      entry X (armR Y) x z = 0 := by
  have h1 : entry X (armP Y) x z = 0 := hproj.2.1 x hx z hz hP
  have h3 : entry X (armR Y) x z = 0 := hproj.2.2.2.1 x hx z hz hR
  have hsum := entry_arm_sum_of_centerless hs hY hcenter hx hxz
  rw [h1, h3] at hsum
  exact ⟨h1, by simpa using hsum, h3⟩

/-- 两低位不同（Q、R）⇒ 三臂入口全零。 -/
theorem entry_arms_eq_zero_of_lowQR_ne {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hQ : lowQ x ≠ lowQ z) (hR : lowR x ≠ lowR z) :
    entry X (armP Y) x z = 0 ∧ entry X (armQ Y) x z = 0 ∧
      entry X (armR Y) x z = 0 := by
  have h2 : entry X (armQ Y) x z = 0 := hproj.2.2.1 x hx z hz hQ
  have h3 : entry X (armR Y) x z = 0 := hproj.2.2.2.1 x hx z hz hR
  have hsum := entry_arm_sum_of_centerless hs hY hcenter hx hxz
  rw [h2, h3] at hsum
  exact ⟨by simpa using hsum, h2, h3⟩

/-- **P 臂入口非零定位**：两点至少两个低位相同
（`lowP` 同且 `lowQ`/`lowR` 至少一同）。 -/
theorem low_eq_of_entry_armP_ne_zero {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hne : entry X (armP Y) x z ≠ 0) :
    lowP x = lowP z ∧ (lowQ x = lowQ z ∨ lowR x = lowR z) := by
  constructor
  · by_contra h
    exact hne (hproj.2.1 x hx z hz h)
  · by_contra h
    push Not at h
    exact hne (entry_arms_eq_zero_of_lowQR_ne hs hY hcenter hproj
      hx hz hxz h.1 h.2).1

/-- **Q 臂入口非零定位**。 -/
theorem low_eq_of_entry_armQ_ne_zero {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hne : entry X (armQ Y) x z ≠ 0) :
    lowQ x = lowQ z ∧ (lowP x = lowP z ∨ lowR x = lowR z) := by
  constructor
  · by_contra h
    exact hne (hproj.2.2.1 x hx z hz h)
  · by_contra h
    push Not at h
    exact hne (entry_arms_eq_zero_of_lowPR_ne hs hY hcenter hproj
      hx hz hxz h.1 h.2).2.1

/-- **R 臂入口非零定位**。 -/
theorem low_eq_of_entry_armR_ne_zero {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hne : entry X (armR Y) x z ≠ 0) :
    lowR x = lowR z ∧ (lowP x = lowP z ∨ lowQ x = lowQ z) := by
  constructor
  · by_contra h
    exact hne (hproj.2.2.2.1 x hx z hz h)
  · by_contra h
    push Not at h
    exact hne (entry_arms_eq_zero_of_lowPQ_ne hs hY hcenter hproj
      hx hz hxz h.1 h.2).2.2

/-- **立方压缩行（P 臂）**：同立方、同 `topP` ⇒ P 臂入口
行相同（压缩只依赖顶标签，消费 `ProjData11` 常数性）。 -/
theorem entry_armP_eq_of_cube_topP_eq {X Y : Finset (Sq p q r)}
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x x' z : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') (ht : topP x = topP x') :
    entry X (armP Y) x z = entry X (armP Y) x' z :=
  hproj.2.2.2.2.1 (ind {z}) x x' h1 h2 h3 ht

/-- **立方压缩行（Q 臂）**。 -/
theorem entry_armQ_eq_of_cube_topQ_eq {X Y : Finset (Sq p q r)}
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x x' z : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') (ht : topQ x = topQ x') :
    entry X (armQ Y) x z = entry X (armQ Y) x' z :=
  hproj.2.2.2.2.2.1 (ind {z}) x x' h1 h2 h3 ht

/-- **立方压缩行（R 臂）**。 -/
theorem entry_armR_eq_of_cube_topR_eq {X Y : Finset (Sq p q r)}
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x x' z : Sq p q r}
    (h1 : lowP x = lowP x') (h2 : lowQ x = lowQ x')
    (h3 : lowR x = lowR x') (ht : topR x = topR x') :
    entry X (armR Y) x z = entry X (armR Y) x' z :=
  hproj.2.2.2.2.2.2.1 (ind {z}) x x' h1 h2 h3 ht

/-! ## 5. 臂基数和与比值选择 -/

/-- 中心空时三臂基数和 `= |X|`。 -/
theorem arm_cards_sum_of_centerless {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (hcenter : (centerCube Y).card = 0) :
    (armP Y).card + (armQ Y).card + (armR Y).card = X.card := by
  have hempty : centerCube Y = ∅ := card_eq_zero.mp hcenter
  have hpart := SquareBatch11C.star_partition hY
  rw [hempty] at hpart
  simp only [Finset.empty_union] at hpart
  have hdisj : Disjoint (armP Y ∪ armQ Y) (armR Y) := by
    rw [Finset.disjoint_union_left]
    exact ⟨SquareBatch2B.disjoint_armP_armR,
      SquareBatch2B.disjoint_armQ_armR⟩
  have hcard : (armP Y ∪ armQ Y ∪ armR Y).card =
      (armP Y).card + (armQ Y).card + (armR Y).card := by
    rw [card_union_of_disjoint hdisj,
      card_union_of_disjoint SquareBatch2B.disjoint_armP_armQ]
  rw [hpart, ← hs.card_eq] at hcard
  omega

/-- **比值选择**：中心空、完整低位星形下至少一臂满足
`0 < |arm| < |X|` 且比值 `≠ 1/2`（压缩路线比值侧无障碍）。 -/
theorem exists_arm_ratio_ne_half {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0) :
    (0 < (armP Y).card ∧ (armP Y).card < X.card ∧
      ((armP Y).card : ℝ) / (X.card : ℝ) ≠ 1 / 2) ∨
    (0 < (armQ Y).card ∧ (armQ Y).card < X.card ∧
      ((armQ Y).card : ℝ) / (X.card : ℝ) ≠ 1 / 2) ∨
    (0 < (armR Y).card ∧ (armR Y).card < X.card ∧
      ((armR Y).card : ℝ) / (X.card : ℝ) ≠ 1 / 2) := by
  have hsum := arm_cards_sum_of_centerless hs hY.1 hcenter
  have hP := SquareBatch2B.armP_pos hp hY
  have hQ := SquareBatch2B.armQ_pos hq hY
  have hR := SquareBatch2B.armR_pos hr hY
  have hPlt : (armP Y).card < X.card := by omega
  have hQlt : (armQ Y).card < X.card := by omega
  have hRlt : (armR Y).card < X.card := by omega
  by_cases hPr : ((armP Y).card : ℝ) / (X.card : ℝ) = 1 / 2
  · by_cases hQr : ((armQ Y).card : ℝ) / (X.card : ℝ) = 1 / 2
    · -- 两臂各半 ⇒ 第三臂为零，与完整星形矛盾
      exfalso
      have hXpos : (0:ℝ) < X.card := by
        exact_mod_cast lt_of_lt_of_le hP (le_of_lt hPlt)
      have hP2 : 2 * (armP Y).card = X.card := by
        have h := hPr
        rw [div_eq_iff (ne_of_gt hXpos)] at h
        have h' : ((2 * (armP Y).card : ℕ) : ℝ) = (X.card : ℝ) := by
          push_cast
          linarith [h]
        exact_mod_cast h'
      have hQ2 : 2 * (armQ Y).card = X.card := by
        have h := hQr
        rw [div_eq_iff (ne_of_gt hXpos)] at h
        have h' : ((2 * (armQ Y).card : ℕ) : ℝ) = (X.card : ℝ) := by
          push_cast
          linarith [h]
        exact_mod_cast h'
      omega
    · exact Or.inr (Or.inl ⟨hQ, hQlt, hQr⟩)
  · exact Or.inl ⟨hP, hPlt, hPr⟩

/-! ## 6. 220/221 中心块定位（分拆入口和） -/

/-- 四块入口和为 Kronecker delta（`ProjData11` 分拆字段）。 -/
theorem entry_partition_sum {X Y : Finset (Sq p q r)}
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) :
    entry X (centerCube Y) x z + entry X (armP Y) x z +
      entry X (armQ Y) x z + entry X (armR Y) x z =
      ind {z} x :=
  hproj.1 (ind {z}) x hx

/-- **220/221 中心块 offblock 定位**：两低位不同（P、Q）
且 `x ≠ z` ⇒ 中心块与 R 臂入口和为零（臂零 + 分拆）；
三低位全不同 ⇒ 中心块入口本身为零。 -/
theorem entry_center_add_armR_eq_zero_of_lowPQ_ne
    {X Y : Finset (Sq p q r)}
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x ≠ lowQ z) :
    entry X (centerCube Y) x z + entry X (armR Y) x z = 0 := by
  have h1 : entry X (armP Y) x z = 0 := hproj.2.1 x hx z hz hP
  have h2 : entry X (armQ Y) x z = 0 := hproj.2.2.1 x hx z hz hQ
  have hsum := entry_partition_sum hproj hx (z := z)
  simp only [ind, mem_singleton, if_neg hxz, h1, h2,
    add_zero] at hsum
  exact hsum

/-- 三低位全不同且 `x ≠ z` ⇒ 中心块入口为零。 -/
theorem entry_center_eq_zero_of_lows_ne {X Y : Finset (Sq p q r)}
    (hproj : SquareBatch11C.ProjData11 p q r X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hP : lowP x ≠ lowP z) (hQ : lowQ x ≠ lowQ z)
    (hR : lowR x ≠ lowR z) :
    entry X (centerCube Y) x z = 0 := by
  have h := entry_center_add_armR_eq_zero_of_lowPQ_ne hproj hx hz hxz hP hQ
  have h3 : entry X (armR Y) x z = 0 := hproj.2.2.2.1 x hx z hz hR
  rw [h3, add_zero] at h
  exact h

/-! ## 7. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2, q = 3, r = 5`）：219 臂比值选择在
具体素数真调用（谱对/星形/中心空为原假设形状）。 -/
theorem example_arm_ratio_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0) :
    (0 < (armP Y).card ∧ (armP Y).card < X.card ∧
      ((armP Y).card : ℝ) / (X.card : ℝ) ≠ 1 / 2) ∨
    (0 < (armQ Y).card ∧ (armQ Y).card < X.card ∧
      ((armQ Y).card : ℝ) / (X.card : ℝ) ≠ 1 / 2) ∨
    (0 < (armR Y).card ∧ (armR Y).card < X.card ∧
      ((armR Y).card : ℝ) / (X.card : ℝ) ≠ 1 / 2) :=
  exists_arm_ratio_ne_half (by norm_num) (by norm_num) (by norm_num)
    hs hY hcenter

/-- 例（含 `2`）：offblock 对不可能在 `(2,3,5)` 任意块
真调用（220/221 中心块同理，`A` 任取 `Y` 子块）。 -/
theorem example_no_offblock_pair_235 {X Y A : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {x z : Sq 2 3 5} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hApos : 0 < A.card) (hAlt : A.card < X.card)
    (hratio : (A.card : ℝ) / (X.card : ℝ) ≠ 1 / 2)
    (hoff : ∀ u ∈ X, u ≠ x → u ≠ z →
      entry X A u x = 0 ∧ entry X A u z = 0) : False :=
  no_offblock_pair_of_ratio_ne_half hs hA hx hz hxz hApos hAlt
    hratio hoff

#check @entry_formula
#check @entry_diag
#check @entry_hermitian
#check @proj_expanded
#check @entry_comp
#check @entry_column_norm_sq
#check @eigen_eq_zero_or_one
#check @modal_conclusion_impossible
#check @entry_norm_sq_of_offblock_pair
#check @eigenvector_of_offblock_pair
#check @no_offblock_pair_of_ratio_ne_half
#check @no_offblock_singleton
#check @entry_arms_eq_zero_of_lowPQ_ne
#check @low_eq_of_entry_armP_ne_zero
#check @entry_armP_eq_of_cube_topP_eq
#check @arm_cards_sum_of_centerless
#check @exists_arm_ratio_ne_half
#check @entry_center_eq_zero_of_lows_ne
#check @example_arm_ratio_235
#check @example_no_offblock_pair_235

#print axioms entry_formula
#print axioms entry_diag
#print axioms entry_hermitian
#print axioms proj_expanded
#print axioms entry_comp
#print axioms entry_column_norm_sq
#print axioms eigen_eq_zero_or_one
#print axioms modal_conclusion_impossible
#print axioms entry_norm_sq_of_offblock_pair
#print axioms eigenvector_of_offblock_pair
#print axioms no_offblock_pair_of_ratio_ne_half
#print axioms no_offblock_singleton
#print axioms entry_arms_eq_zero_of_lowPQ_ne
#print axioms low_eq_of_entry_armP_ne_zero
#print axioms entry_armP_eq_of_cube_topP_eq
#print axioms arm_cards_sum_of_centerless
#print axioms exists_arm_ratio_ne_half
#print axioms entry_center_eq_zero_of_lows_ne
#print axioms example_arm_ratio_235
#print axioms example_no_offblock_pair_235

end PaqBRC.SquareBatch58B2
