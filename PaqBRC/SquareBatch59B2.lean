module

public import PaqBRC.SquareBatch58B2

@[expose] public section

/-!
# 三平方 batch59 项 59B2：note-219/220/221 原投影硬核

派单：batch59 59B2（基线 `dcc6457`，`coordination/
BATCH51_NOTE222_MAP.md` §4）。目标原核心
`SquareBatch11C.Modal219CubeCore11`（note-219 §2）、220 五核心、
221 五案核心。消费 58B2 entry/column norm/offblock、54B 六排列
inactive selected entries、53B singleton 核销（立方全 `≤1` 支已闭，
本批处理 `≥2` 支）。不新造 supply/axiom，不改原命题。

## 本批实际结果

1. **常顶立方压缩（任意块、任意立方大小）**：块 `A ⊆ Y` 在立方
   `C ⊆ X` 上入口恒为对角值 `|A|/|X|`（常顶臂由 `ProjData11`
   行常数性、中心块由中心行常数性）⇒ 列范数给
   `|C| · |A| ≤ |X|`，即比值 `α_A ≤ 1/|C|`。三臂常顶版与
   220/221 中心块版均真证（`block_cube_card_mul_le` 及推论）。
2. **219 二点立方 pair 二分（核心新机制）**：立方恰二点
   `{c, m}`、某臂 `B` 在立方上顶位恒定、纯顶-free（横向两顶位
   真不同）时，`v = ind{c} - ind{m}` 满足 `P_B v = 0`；两横向臂
   列在立方外恒定（两低位异 ⇒ 58B2 定位全零；恰一低位异 ⇒
   54B/53B inactive selected entries + 中心空分拆和），故
   `P_A v, P_C v` 支在立方上且和为零（与 `P_B` 正交），
   `P_A v = λv`、`λ ∈ {0, 1}`（幂等）。于是：
   * 一横向臂在 `v` 上恒等、另一横向臂在 `v` 上为零；
   * 有效横向臂比值 `≥ 1/2`（列范数对角+mate 两项）；
   * 常顶臂比值 `≤ 1/2` 且 **`≠ 1/2`（半比值实际排除）**：
     若 `α_B = 1/2` 则两横向比值和 `1/2`、各 `< 1/2`，
     与有效臂 `≥ 1/2` 矛盾。半比值不靠换臂假设，是实际验证。
   三种常顶轴（Q/R/P）全部实例化，selected entries 分别消费
   54B inactive-Q、53B inactive-R、54B inactive-P 原签名；
   六排列的其余三 selected 形由分拆和导出另一横向臂列恒定。
3. **offblock ⇒ 219 结论形**：任一臂/中心块 offblock 对 +
   比值 `≠ 1/2` 经 58B2 匹配压缩给出原核心结论的特征向量；
   中心块 offblock 对（比值 `≠1/2`）与单点列在谱对下不可能
   （220/221 投影侧输入）。

## 精确残余（未核销，不冒充）

* `Modal219CubeCore11` 本体**未全证**。剩余两支：
  (i) 立方大小 `≥ 3`：常顶臂比值 `≤ 1/k` 已证，但 sum-zero
  子空间维数 `≥ 2`，`P_A` 在其上是真投影分裂，pair 二分
  （一维）不适用；须用均匀/数据方程或第二立方排除分裂。
  (ii) 立方恰二点：有效横向臂比值 `≥ 1/2` 已证、常顶臂
  半比值已排除，但常顶臂列支不在立方对上（off-pair 质量
  `α_B(1-2α_B) > 0`），offblock 对须对有效臂导出
  （或第二立方使二分换边、或 FullPrim 比较点 inactive 分离
  逼有效臂列支收缩）。未导出前不称核心闭合。
* 220 五核心、221 五案核心本体未证：本批给中心块立方压缩界
  `|cube|·|center| ≤ |X|` 与中心块 offblock/单点不可能，
  网格/shear/铺砌本体仍缺，不以投影输入冒充。
* 顶层正反仍条件，不标三平方过 Lean。
-/

namespace PaqBRC.SquareBatch59B2

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 基础：投影减法、两项列范数、比值界 -/

/-- 立方对差向量。 -/
noncomputable def pairVec (c m : Sq p q r) : Sq p q r → ℂ :=
  fun t => ind {c} t - ind {m} t

theorem proj_sub_vec {X A : Finset (Sq p q r)} (v u : Sq p q r → ℂ)
    (x : Sq p q r) :
    proj X A (fun t => v t - u t) x =
      proj X A v x - proj X A u x := by
  rw [SquareBatch58B2.proj_expanded, SquareBatch58B2.proj_expanded,
    SquareBatch58B2.proj_expanded, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  ring

/-- 对角入口范数平方 `= α²`。 -/
theorem norm_entry_diag_sq {X A : Finset (Sq p q r)} {x : Sq p q r}
    (hx : x ∈ X) :
    ‖entry X A x x‖ ^ 2 = ((A.card : ℝ) / (X.card : ℝ)) ^ 2 := by
  rw [SquareBatch58B2.entry_diag hx,
    show ((A.card : ℂ) / (X.card : ℂ)) =
      (((A.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- 列范数两项下界：mate 项 + 对角项 `≤ α`。 -/
theorem two_entry_norm_sq_le {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m) :
    ‖entry X A c m‖ ^ 2 + ‖entry X A m m‖ ^ 2 ≤
      (A.card : ℝ) / (X.card : ℝ) := by
  classical
  have hnorm := SquareBatch58B2.entry_column_norm_sq hs hA hm
  have hsub : ({c, m} : Finset (Sq p q r)) ⊆ X := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (s := ({c, m} : Finset (Sq p q r))) (t := X)
    (f := fun u => ‖entry X A u m‖ ^ 2)
    (fun u _ _ => sq_nonneg _)
  rw [sum_pair hcm, hnorm] at hle
  exact hle

theorem ge_half_of_two_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (h : (1 - α) ^ 2 + α ^ 2 ≤ α) : 1 / 2 ≤ α := by
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (show (0:ℝ) < 1 - α by linarith)
    (show (0:ℝ) < 1 - 2 * α by linarith)]

theorem le_half_of_two_sq_le {α : ℝ} (h0 : 0 < α)
    (h : α ^ 2 + α ^ 2 ≤ α) : α ≤ 1 / 2 := by
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos h0 (show (0:ℝ) < 2 * α - 1 by linarith)]

/-! ## 2. 常顶立方压缩界（219 三臂 + 220/221 中心块） -/

/-- **立方压缩界**：块入口在立方上恒为对角比值 ⇒
`|C| · |A| ≤ |X|`（列范数，58B2 真消费）。 -/
theorem block_cube_card_mul_le {X Y A C : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y) (hC : C ⊆ X)
    (hentry : ∀ x ∈ C, ∀ z ∈ C,
      entry X A x z = (((A.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ)) :
    C.card * A.card ≤ X.card := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · simp [hA0]
  have hzX : z ∈ X := hC hz
  have hXpos : (0:ℝ) < X.card :=
    by exact_mod_cast card_pos.mpr ⟨z, hzX⟩
  set α : ℝ := (A.card : ℝ) / (X.card : ℝ) with hαdef
  have hαpos : 0 < α := by rw [hαdef]; positivity
  have hnorm := SquareBatch58B2.entry_column_norm_sq hs hA hzX
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hC
    (s := C) (t := X) (f := fun u => ‖entry X A u z‖ ^ 2)
    (fun u _ _ => sq_nonneg _)
  rw [hnorm] at hle
  have hsum : ∑ u ∈ C, ‖entry X A u z‖ ^ 2 = C.card * α ^ 2 := by
    rw [sum_congr rfl (fun u hu => by
      rw [hentry u hu z hz, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]), sum_const, nsmul_eq_mul]
  rw [hsum] at hle
  -- C.card * α^2 ≤ α, α > 0 ⇒ C.card * α ≤ 1
  have h1 : (C.card : ℝ) * α ≤ 1 := by
    by_contra hgt
    push Not at hgt
    nlinarith [mul_pos hαpos (show (0:ℝ) < (C.card : ℝ) * α - 1 by
      linarith)]
  have h2 : ((C.card * A.card : ℕ) : ℝ) ≤ (X.card : ℝ) := by
    rw [hαdef] at h1
    rw [Nat.cast_mul, ← div_le_one hXpos]
    have : (C.card : ℝ) * (A.card : ℝ) / (X.card : ℝ) =
        (C.card : ℝ) * ((A.card : ℝ) / (X.card : ℝ)) := by ring
    rw [this]
    exact h1
  exact_mod_cast h2

/-- 行常数版：入口在立方上等于列对角 ⇒ 压缩界。 -/
theorem block_cube_card_mul_le_of_row_const {X Y A C : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y) (hC : C ⊆ X)
    (hrow : ∀ x ∈ C, ∀ z ∈ C, entry X A x z = entry X A z z) :
    C.card * A.card ≤ X.card := by
  apply block_cube_card_mul_le hs hA hC
  intro x hx z hz
  rw [hrow x hx z hz, SquareBatch58B2.entry_diag (hC hz)]
  push_cast
  ring

/-- 立方成员低位。 -/
theorem lows_of_mem_cube {X : Finset (Sq p q r)} {a b c : ℕ}
    {x : Sq p q r} (hx : x ∈ cube X a b c) :
    x ∈ X ∧ lowP x = a ∧ lowQ x = b ∧ lowR x = c := by
  simpa [cube] using hx

/-- **220/221 中心块立方压缩界**：`|cube| · |center| ≤ |X|`。 -/
theorem center_cube_card_mul_le {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hproj : SquareBatch11C.ProjData11 p q r X Y) (a b c : ℕ) :
    (cube X a b c).card * (centerCube Y).card ≤ X.card := by
  apply block_cube_card_mul_le_of_row_const hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  intro x hx z hz
  obtain ⟨-, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨-, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
  exact hproj.2.2.2.2.2.2.2 (ind {z}) x z
    (by rw [hxP, hzP]) (by rw [hxQ, hzQ]) (by rw [hxR, hzR])

/-- **219 Q 臂常顶立方压缩界**。 -/
theorem armQ_cube_card_mul_le_of_topQ_const {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hproj : SquareBatch11C.ProjData11 p q r X Y) (a b c : ℕ)
    (hconst : ∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
      topQ x = topQ z) :
    (cube X a b c).card * (armQ Y).card ≤ X.card := by
  apply block_cube_card_mul_le_of_row_const hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  intro x hx z hz
  obtain ⟨-, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨-, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
  exact hproj.2.2.2.2.2.1 (ind {z}) x z
    (by rw [hxP, hzP]) (by rw [hxQ, hzQ]) (by rw [hxR, hzR])
    (hconst x hx z hz)

/-- **219 P 臂常顶立方压缩界**。 -/
theorem armP_cube_card_mul_le_of_topP_const {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hproj : SquareBatch11C.ProjData11 p q r X Y) (a b c : ℕ)
    (hconst : ∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
      topP x = topP z) :
    (cube X a b c).card * (armP Y).card ≤ X.card := by
  apply block_cube_card_mul_le_of_row_const hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  intro x hx z hz
  obtain ⟨-, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨-, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
  exact hproj.2.2.2.2.1 (ind {z}) x z
    (by rw [hxP, hzP]) (by rw [hxQ, hzQ]) (by rw [hxR, hzR])
    (hconst x hx z hz)

/-- **219 R 臂常顶立方压缩界**。 -/
theorem armR_cube_card_mul_le_of_topR_const {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hproj : SquareBatch11C.ProjData11 p q r X Y) (a b c : ℕ)
    (hconst : ∀ x ∈ cube X a b c, ∀ z ∈ cube X a b c,
      topR x = topR z) :
    (cube X a b c).card * (armR Y).card ≤ X.card := by
  apply block_cube_card_mul_le_of_row_const hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  intro x hx z hz
  obtain ⟨-, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨-, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
  exact hproj.2.2.2.2.2.2.1 (ind {z}) x z
    (by rw [hxP, hzP]) (by rw [hxQ, hzQ]) (by rw [hxR, hzR])
    (hconst x hx z hz)

/-! ## 3. 二点立方 pair 二分（抽象三臂，B 为常顶臂） -/

/-- **pair 二分核心**：`A, B, C` 为中心空三臂的任一排列
（`B` 常顶臂），`lA, lB, lC` 对应低位，`{c, m}` 为二点立方。
selected 列恒定由 53B/54B inactive 原签名供给（实例化处核对），
其余假设均为原投影数据。结论：一横向臂在 `pairVec` 上恒等、
有效臂比值 `≥ 1/2`、常顶臂比值 `< 1/2`（半比值排除）。 -/
theorem pair_dichotomy {X Y A B C : Finset (Sq p q r)}
    (lA lB lC : Sq p q r → ℕ)
    (hs : IsSpectralPair X Y)
    (hAY : A ⊆ Y) (hBY : B ⊆ Y) (hCY : C ⊆ Y)
    (hdisjBA : Disjoint B A)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hApos : 0 < A.card) (hBpos : 0 < B.card) (hCpos : 0 < C.card)
    (hAlt : A.card < X.card) (hClt : C.card < X.card)
    (hcard : A.card + B.card + C.card = X.card)
    (hpart : ∀ w : Sq p q r → ℂ, ∀ x ∈ X,
      proj X A w x + proj X B w x + proj X C w x = w x)
    (hownA : ∀ x ∈ X, ∀ z ∈ X, lA x ≠ lA z → entry X A x z = 0)
    (hownB : ∀ x ∈ X, ∀ z ∈ X, lB x ≠ lB z → entry X B x z = 0)
    (hownC : ∀ x ∈ X, ∀ z ∈ X, lC x ≠ lC z → entry X C x z = 0)
    (hlowA : lA c = lA m) (hlowB : lB c = lB m) (hlowC : lC c = lC m)
    (hrowB : ∀ x : Sq p q r, entry X B c x = entry X B m x)
    (hselected : ∀ x ∈ X, lA x = lA c → lC x = lC c →
      lB x ≠ lB c → entry X A x c = entry X A x m)
    (hmate : ∀ x ∈ X, lA x = lA c → lB x = lB c → lC x = lC c →
      x = c ∨ x = m) :
    ((∀ x ∈ X, proj X A (pairVec c m) x = pairVec c m x) ∨
      (∀ x ∈ X, proj X C (pairVec c m) x = pairVec c m x)) ∧
    (1 / 2 ≤ (A.card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ (C.card : ℝ) / (X.card : ℝ)) ∧
    (B.card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    (B.card : ℝ) / (X.card : ℝ) ≠ 1 / 2 := by
  classical
  have hXpos : (0:ℝ) < X.card :=
    by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have hαApos : (0:ℝ) < (A.card : ℝ) / (X.card : ℝ) := by positivity
  have hαBpos : (0:ℝ) < (B.card : ℝ) / (X.card : ℝ) := by positivity
  have hαCpos : (0:ℝ) < (C.card : ℝ) / (X.card : ℝ) := by positivity
  have hαAlt : (A.card : ℝ) / (X.card : ℝ) < 1 := by
    rw [div_lt_one hXpos]; exact_mod_cast hAlt
  have hαClt : (C.card : ℝ) / (X.card : ℝ) < 1 := by
    rw [div_lt_one hXpos]; exact_mod_cast hClt
  -- 常顶臂列恒定（Hermitian + 行常数）
  have hBcol : ∀ x ∈ X, entry X B x c = entry X B x m := by
    intro x hx
    rw [← SquareBatch58B2.entry_hermitian hc hx, hrowB x,
      SquareBatch58B2.entry_hermitian hm hx]
  -- 分拆入口和为零（x ≠ z）
  have hsum0 : ∀ x ∈ X, ∀ z ∈ X, x ≠ z →
      entry X A x z + entry X B x z + entry X C x z = 0 := by
    intro x hx z hz hxz
    have h := hpart (ind {z}) x hx
    simpa [entry, ind, hxz] using h
  -- 横向臂 A 列在立方外恒定
  have hAcol : ∀ x ∈ X, x ≠ c → x ≠ m →
      entry X A x c = entry X A x m := by
    intro x hx hxc hxm
    by_cases hAe : lA x = lA c
    · by_cases hBe : lB x = lB c
      · by_cases hCe : lC x = lC c
        · rcases hmate x hx hAe hBe hCe with rfl | rfl
          · exact absurd rfl hxc
          · exact absurd rfl hxm
        · -- 恰 C 低异：C 入口零，B 列恒定，分拆和
          have hC1 : entry X C x c = 0 := hownC x hx c hc hCe
          have hC2 : entry X C x m = 0 :=
            hownC x hx m hm (by rw [← hlowC]; exact hCe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hC1, add_zero] at h1
          rw [hC2, add_zero] at h2
          linear_combination h1 - h2 - hBcol x hx
      · by_cases hCe : lC x = lC c
        · exact hselected x hx hAe hCe hBe
        · -- B、C 两低异：B、C 入口零 ⇒ A 入口零
          have hB1 : entry X B x c = 0 := hownB x hx c hc hBe
          have hB2 : entry X B x m = 0 :=
            hownB x hx m hm (by rw [← hlowB]; exact hBe)
          have hC1 : entry X C x c = 0 := hownC x hx c hc hCe
          have hC2 : entry X C x m = 0 :=
            hownC x hx m hm (by rw [← hlowC]; exact hCe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hB1, hC1, add_zero, add_zero] at h1
          rw [hB2, hC2, add_zero, add_zero] at h2
          rw [h1, h2]
    · have h1 : entry X A x c = 0 := hownA x hx c hc hAe
      have h2 : entry X A x m = 0 :=
        hownA x hx m hm (by rw [← hlowA]; exact hAe)
      rw [h1, h2]
  -- 横向臂 C 列在立方外恒定
  have hCcol : ∀ x ∈ X, x ≠ c → x ≠ m →
      entry X C x c = entry X C x m := by
    intro x hx hxc hxm
    by_cases hCe : lC x = lC c
    · by_cases hBe : lB x = lB c
      · by_cases hAe : lA x = lA c
        · rcases hmate x hx hAe hBe hCe with rfl | rfl
          · exact absurd rfl hxc
          · exact absurd rfl hxm
        · -- 恰 A 低异：A 入口零，B 列恒定
          have hA1 : entry X A x c = 0 := hownA x hx c hc hAe
          have hA2 : entry X A x m = 0 :=
            hownA x hx m hm (by rw [← hlowA]; exact hAe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hA1, zero_add] at h1
          rw [hA2, zero_add] at h2
          linear_combination h1 - h2 - hBcol x hx
      · by_cases hAe : lA x = lA c
        · -- selected A 列恒定 + B 列恒定 ⇒ C 列恒定
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          linear_combination h1 - h2 - hselected x hx hAe hCe hBe
            - hBcol x hx
        · -- A、B 两低异 ⇒ C 入口零
          have hA1 : entry X A x c = 0 := hownA x hx c hc hAe
          have hA2 : entry X A x m = 0 :=
            hownA x hx m hm (by rw [← hlowA]; exact hAe)
          have hB1 : entry X B x c = 0 := hownB x hx c hc hBe
          have hB2 : entry X B x m = 0 :=
            hownB x hx m hm (by rw [← hlowB]; exact hBe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          simp only [hA1, hB1, zero_add] at h1
          simp only [hA2, hB2, zero_add] at h2
          rw [h1, h2]
    · have h1 : entry X C x c = 0 := hownC x hx c hc hCe
      have h2 : entry X C x m = 0 :=
        hownC x hx m hm (by rw [← hlowC]; exact hCe)
      rw [h1, h2]
  -- pairVec 的投影
  set v : Sq p q r → ℂ := pairVec c m with hvdef
  have proj_pairVec_apply {D : Finset (Sq p q r)} (x : Sq p q r) :
      proj X D v x = entry X D x c - entry X D x m := by
    rw [hvdef]
    exact proj_sub_vec (ind {c}) (ind {m}) x
  have hv_apply : ∀ x : Sq p q r,
      proj X A v x = entry X A x c - entry X A x m ∧
      proj X B v x = entry X B x c - entry X B x m ∧
      proj X C v x = entry X C x c - entry X C x m := fun x =>
    ⟨proj_pairVec_apply x, proj_pairVec_apply x, proj_pairVec_apply x⟩
  have hBv : ∀ x ∈ X, proj X B v x = 0 := by
    intro x hx
    rw [(hv_apply x).2.1, hBcol x hx, sub_self]
  have hAv_off : ∀ x ∈ X, x ≠ c → x ≠ m → proj X A v x = 0 := by
    intro x hx hxc hxm
    rw [(hv_apply x).1, hAcol x hx hxc hxm, sub_self]
  have hCv_off : ∀ x ∈ X, x ≠ c → x ≠ m → proj X C v x = 0 := by
    intro x hx hxc hxm
    rw [(hv_apply x).2.2, hCcol x hx hxc hxm, sub_self]
  have hsum_v : ∀ x ∈ X, proj X A v x + proj X C v x = v x := by
    intro x hx
    have h := hpart v x hx
    rw [hBv x hx, add_zero] at h
    exact h
  -- P_A v 立方上和为零（与 P_B 正交 + B 压缩恒定）
  have hA_sum : proj X A v c + proj X A v m = 0 := by
    have hBw : proj X B (proj X A v) c = 0 := by
      rw [SquareBatch2B.proj_proj_inter hs ⟨c, hc⟩ hBY hAY v c,
        Finset.disjoint_iff_inter_eq_empty.mp hdisjBA]
      simp [proj]
    rw [SquareBatch58B2.proj_expanded] at hBw
    have hsub : ({c, m} : Finset (Sq p q r)) ⊆ X := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hzero : ∀ u ∈ X, u ∉ ({c, m} : Finset (Sq p q r)) →
        entry X B c u * proj X A v u = 0 := by
      intro u huX hu
      simp only [mem_insert, mem_singleton, not_or] at hu
      rw [hAv_off u huX hu.1 hu.2, mul_zero]
    rw [← Finset.sum_subset hsub hzero, sum_pair hcm] at hBw
    have hdiag_c : entry X B c c =
        (((B.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
      rw [SquareBatch58B2.entry_diag hc]
      push_cast
      ring
    have hdiag_m : entry X B c m =
        (((B.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
      rw [hrowB m, SquareBatch58B2.entry_diag hm]
      push_cast
      ring
    rw [hdiag_c, hdiag_m, ← mul_add] at hBw
    rcases mul_eq_zero.mp hBw with h | h
    · exfalso
      have : (((B.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hαBpos.ne'
      exact this h
    · exact h
  -- P_A v = λ • v（X 上）
  set lam : ℂ := proj X A v c with hlamdef
  have hv_c : v c = 1 := by
    simp [hvdef, pairVec, ind, hcm]
  have hv_m : v m = -1 := by
    simp [hvdef, pairVec, ind, Ne.symm hcm]
  have hlam_apply : ∀ x ∈ X, proj X A v x = lam * v x := by
    intro x hx
    by_cases hxc : x = c
    · subst x
      rw [hv_c, mul_one]
    · by_cases hxm : x = m
      · subst x
        rw [hv_m]
        have : proj X A v m = -lam := by
          linear_combination hA_sum
        rw [this]
        ring
      · rw [hAv_off x hx hxc hxm]
        simp [hvdef, pairVec, ind, hxc, hxm]
  -- 幂等 ⇒ λ ∈ {0, 1}
  have hlam_idem : lam * lam = lam := by
    have h1 : proj X A (proj X A v) c = proj X A v c := by
      rw [SquareBatch2B.proj_proj_inter hs ⟨c, hc⟩ hAY hAY v c,
        Finset.inter_self]
    have h2 : proj X A (proj X A v) c = lam * proj X A v c := by
      rw [SquareBatch2B.proj_congr
        (v := proj X A v) (v' := fun t => lam * v t)
        (fun x hx => hlam_apply x hx) c,
        SquareBatch58B2.proj_smul_vec]
    rw [h2, ← hlamdef] at h1
    exact h1
  have hlam_cases : lam = 0 ∨ lam = 1 := by
    have h : lam * (lam - 1) = 0 := by linear_combination hlam_idem
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
  -- 有效臂比值 ≥ 1/2 的入口计算
  have entry_eq_sub_one_of_proj_eq {D : Finset (Sq p q r)}
      (hD : ∀ x ∈ X, proj X D v x = v x) :
      entry X D c m =
        ((((D.card : ℝ) / (X.card : ℝ)) - 1 : ℝ) : ℂ) := by
    have h := hD c hc
    rw [hv_c, proj_pairVec_apply c,
      SquareBatch58B2.entry_diag hc] at h
    have hdiag : ((D.card : ℂ) / (X.card : ℂ)) =
        (((D.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hdiag] at h
    push_cast at h ⊢
    linear_combination -h
  have ratio_ge_half {D : Finset (Sq p q r)} (hDY : D ⊆ Y)
      (hDpos : (0:ℝ) < (D.card : ℝ) / (X.card : ℝ))
      (hDlt : (D.card : ℝ) / (X.card : ℝ) < 1)
      (hD : ∀ x ∈ X, proj X D v x = v x) :
      1 / 2 ≤ (D.card : ℝ) / (X.card : ℝ) := by
    have hle := two_entry_norm_sq_le hs hDY hc hm hcm
    rw [entry_eq_sub_one_of_proj_eq hD, norm_entry_diag_sq hm] at hle
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    have habs : |(D.card : ℝ) / (X.card : ℝ) - 1| =
        1 - (D.card : ℝ) / (X.card : ℝ) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs] at hle
    exact ge_half_of_two_le hDpos hDlt hle
  -- 常顶臂比值 ≤ 1/2
  have hBle : (B.card : ℝ) / (X.card : ℝ) ≤ 1 / 2 := by
    have hle := two_entry_norm_sq_le hs hBY hc hm hcm
    have hentry : entry X B c m =
        (((B.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
      rw [hrowB m, SquareBatch58B2.entry_diag hm]
      push_cast
      ring
    rw [hentry, norm_entry_diag_sq hm, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at hle
    exact le_half_of_two_sq_le hαBpos hle
  -- 二分收尾
  rcases hlam_cases with hlam | hlam
  · -- λ = 0：P_C v = v
    have hCv : ∀ x ∈ X, proj X C v x = v x := by
      intro x hx
      have hA0 : proj X A v x = 0 := by
        rw [hlam_apply x hx, hlam, zero_mul]
      have h := hsum_v x hx
      rw [hA0, zero_add] at h
      exact h
    have hratio := ratio_ge_half hCY hαCpos hαClt hCv
    refine ⟨Or.inr hCv, Or.inr hratio, hBle, ?_⟩
    intro hBhalf
    have hsumα : (A.card : ℝ) / (X.card : ℝ) +
        (B.card : ℝ) / (X.card : ℝ) +
        (C.card : ℝ) / (X.card : ℝ) = 1 := by
      rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, hcard,
        div_self hXpos.ne']
    linarith
  · -- λ = 1：P_A v = v
    have hAv : ∀ x ∈ X, proj X A v x = v x := by
      intro x hx
      rw [hlam_apply x hx, hlam, one_mul]
    have hratio := ratio_ge_half hAY hαApos hαAlt hAv
    refine ⟨Or.inl hAv, Or.inl hratio, hBle, ?_⟩
    intro hBhalf
    have hsumα : (A.card : ℝ) / (X.card : ℝ) +
        (B.card : ℝ) / (X.card : ℝ) +
        (C.card : ℝ) / (X.card : ℝ) = 1 := by
      rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, hcard,
        div_self hXpos.ne']
    linarith

/-! ## 4. 三常顶轴实例化（54B/53B selected 原签名真消费） -/

/-- 横向顶位不同（纯顶-free + 常顶 + 立方对，Q 常顶版 P 顶）。 -/
theorem topP_ne_of_topQ_const {X : Finset (Sq p q r)}
    (hnoR : ¬ PureTopR X) {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X)
    (hcm : c ≠ m) (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopQ : topQ c = topQ m) :
    topP c ≠ topP m := by
  intro htopP
  have htopR : topR c ≠ topR m := by
    intro htopR
    exact hcm (eq_of_low_top hlowP htopP hlowQ htopQ hlowR htopR)
  exact hnoR ⟨c, hc, m, hm,
    by rw [coordP_eq_cast c, coordP_eq_cast m, hlowP, htopP],
    by rw [coordQ_eq_cast c, coordQ_eq_cast m, hlowQ, htopQ],
    hlowR, htopR⟩

theorem topR_ne_of_topQ_const {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X)
    (hcm : c ≠ m) (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopQ : topQ c = topQ m) :
    topR c ≠ topR m := by
  intro htopR
  have htopP : topP c ≠ topP m := by
    intro htopP
    exact hcm (eq_of_low_top hlowP htopP hlowQ htopQ hlowR htopR)
  exact hnoP ⟨c, hc, m, hm,
    Prod.ext
      (by rw [coordQ_eq_cast c, coordQ_eq_cast m, hlowQ, htopQ])
      (by rw [coordR_eq_cast c, coordR_eq_cast m, hlowR, htopR]),
    hlowP, htopP⟩

theorem topP_ne_of_topR_const {X : Finset (Sq p q r)}
    (hnoQ : ¬ PureTopQ X) {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X)
    (hcm : c ≠ m) (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m) :
    topP c ≠ topP m := by
  intro htopP
  have htopQ : topQ c ≠ topQ m := by
    intro htopQ
    exact hcm (eq_of_low_top hlowP htopP hlowQ htopQ hlowR htopR)
  exact hnoQ ⟨c, hc, m, hm,
    by rw [coordP_eq_cast c, coordP_eq_cast m, hlowP, htopP],
    by rw [coordR_eq_cast c, coordR_eq_cast m, hlowR, htopR],
    hlowQ, htopQ⟩

theorem topQ_ne_of_topR_const {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X)
    (hcm : c ≠ m) (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m) :
    topQ c ≠ topQ m := by
  intro htopQ
  have htopP : topP c ≠ topP m := by
    intro htopP
    exact hcm (eq_of_low_top hlowP htopP hlowQ htopQ hlowR htopR)
  exact hnoP ⟨c, hc, m, hm,
    Prod.ext
      (by rw [coordQ_eq_cast c, coordQ_eq_cast m, hlowQ, htopQ])
      (by rw [coordR_eq_cast c, coordR_eq_cast m, hlowR, htopR]),
    hlowP, htopP⟩

theorem topQ_ne_of_topP_const {X : Finset (Sq p q r)}
    (hnoR : ¬ PureTopR X) {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X)
    (hcm : c ≠ m) (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopP : topP c = topP m) :
    topQ c ≠ topQ m := by
  intro htopQ
  have htopR : topR c ≠ topR m := by
    intro htopR
    exact hcm (eq_of_low_top hlowP htopP hlowQ htopQ hlowR htopR)
  exact hnoR ⟨c, hc, m, hm,
    by rw [coordP_eq_cast c, coordP_eq_cast m, hlowP, htopP],
    by rw [coordQ_eq_cast c, coordQ_eq_cast m, hlowQ, htopQ],
    hlowR, htopR⟩

theorem topR_ne_of_topP_const {X : Finset (Sq p q r)}
    (hnoQ : ¬ PureTopQ X) {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X)
    (hcm : c ≠ m) (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopP : topP c = topP m) :
    topR c ≠ topR m := by
  intro htopR
  have htopQ : topQ c ≠ topQ m := by
    intro htopQ
    exact hcm (eq_of_low_top hlowP htopP hlowQ htopQ hlowR htopR)
  exact hnoQ ⟨c, hc, m, hm,
    by rw [coordP_eq_cast c, coordP_eq_cast m, hlowP, htopP],
    by rw [coordR_eq_cast c, coordR_eq_cast m, hlowR, htopR],
    hlowQ, htopQ⟩

/-- **219 二点立方二分（Q 常顶）**：消费 54B inactive-Q
selected entries。有效臂 P 或 R 比值 `≥ 1/2`，Q 臂比值 `< 1/2`。 -/
theorem pair_dichotomy_topQ_const {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopQ : topQ c = topQ m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x = lowR c → x = c ∨ x = m) :
    ((∀ x ∈ X, proj X (armP Y) (pairVec c m) x = pairVec c m x) ∨
      (∀ x ∈ X, proj X (armR Y) (pairVec c m) x = pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armR Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armQ Y).card : ℝ) / (X.card : ℝ) < 1 / 2 := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr hqr
    hs hY.1
  have hsum := SquareBatch58B2.arm_cards_sum_of_centerless hs hY.1
    hcenter
  have hPpos := SquareBatch2B.armP_pos hp hY
  have hQpos := SquareBatch2B.armQ_pos hq hY
  have hRpos := SquareBatch2B.armR_pos hr hY
  have htopP := topP_ne_of_topQ_const hnoR hc hm hcm hlowP hlowQ hlowR
    htopQ
  have htopR := topR_ne_of_topQ_const hnoP hc hm hcm hlowP hlowQ hlowR
    htopQ
  obtain ⟨h1, h2, h3, h4⟩ := pair_dichotomy
    (A := armP Y) (B := armQ Y) (C := armR Y) lowP lowQ lowR hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
    (Disjoint.symm SquareBatch2B.disjoint_armP_armQ)
    hc hm hcm hPpos hQpos hRpos (by omega) (by omega) hsum
    (fun w x hx => SquareBatch11C.proj_arm_sum_of_centerless hs hY.1
      hcenter w hx)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    hlowP hlowQ hlowR
    (fun x => hproj.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR htopQ)
    (fun x hx hPx hRx hQx =>
      SquareBatch54B.actual_inactive_Q_selected_entries_eq
        hp hq hr hpq hpr hqr hs hY.1 hcenter hx hc hm
        hPx (by rw [hPx, hlowP]) hRx (by rw [hRx, hlowR]) hQx hlowQ
        htopP htopR)
    hmate
  exact ⟨h1, h2, lt_of_le_of_ne h3 h4⟩

/-- **219 二点立方二分（R 常顶）**：消费 53B inactive-R
selected entries。有效臂 P 或 Q 比值 `≥ 1/2`，R 臂比值 `< 1/2`。 -/
theorem pair_dichotomy_topR_const {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x = lowR c → x = c ∨ x = m) :
    ((∀ x ∈ X, proj X (armP Y) (pairVec c m) x = pairVec c m x) ∨
      (∀ x ∈ X, proj X (armQ Y) (pairVec c m) x = pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr hqr
    hs hY.1
  have hsum := SquareBatch58B2.arm_cards_sum_of_centerless hs hY.1
    hcenter
  have hPpos := SquareBatch2B.armP_pos hp hY
  have hQpos := SquareBatch2B.armQ_pos hq hY
  have hRpos := SquareBatch2B.armR_pos hr hY
  have htopP := topP_ne_of_topR_const hnoQ hc hm hcm hlowP hlowQ hlowR
    htopR
  have htopQ := topQ_ne_of_topR_const hnoP hc hm hcm hlowP hlowQ hlowR
    htopR
  obtain ⟨h1, h2, h3, h4⟩ := pair_dichotomy
    (A := armP Y) (B := armR Y) (C := armQ Y) lowP lowR lowQ hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
    (Disjoint.symm SquareBatch2B.disjoint_armP_armR)
    hc hm hcm hPpos hRpos hQpos (by omega) (by omega) (by omega)
    (fun w x hx => by
      have h := SquareBatch11C.proj_arm_sum_of_centerless hs hY.1
        hcenter w hx
      linear_combination h)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    hlowP hlowR hlowQ
    (fun x => hproj.2.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopR)
    (fun x hx hPx hQx hRx =>
      PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_selected_entries_eq
        hp hq hr hpq hpr hqr hs hY.1 hcenter hx hc hm
        hPx (by rw [hPx, hlowP]) hQx (by rw [hQx, hlowQ]) hRx hlowR
        htopP htopQ)
    (fun x hx hPx hRx hQx => hmate x hx hPx hQx hRx)
  exact ⟨h1, h2, lt_of_le_of_ne h3 h4⟩

/-- **219 二点立方二分（P 常顶）**：消费 54B inactive-P
selected entries。有效臂 Q 或 R 比值 `≥ 1/2`，P 臂比值 `< 1/2`。 -/
theorem pair_dichotomy_topP_const {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopP : topP c = topP m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x = lowR c → x = c ∨ x = m) :
    ((∀ x ∈ X, proj X (armQ Y) (pairVec c m) x = pairVec c m x) ∨
      (∀ x ∈ X, proj X (armR Y) (pairVec c m) x = pairVec c m x)) ∧
    (1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armR Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armP Y).card : ℝ) / (X.card : ℝ) < 1 / 2 := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr hqr
    hs hY.1
  have hsum := SquareBatch58B2.arm_cards_sum_of_centerless hs hY.1
    hcenter
  have hPpos := SquareBatch2B.armP_pos hp hY
  have hQpos := SquareBatch2B.armQ_pos hq hY
  have hRpos := SquareBatch2B.armR_pos hr hY
  have htopQ := topQ_ne_of_topP_const hnoR hc hm hcm hlowP hlowQ hlowR
    htopP
  have htopR := topR_ne_of_topP_const hnoQ hc hm hcm hlowP hlowQ hlowR
    htopP
  obtain ⟨h1, h2, h3, h4⟩ := pair_dichotomy
    (A := armQ Y) (B := armP Y) (C := armR Y) lowQ lowP lowR hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
    SquareBatch2B.disjoint_armP_armQ
    hc hm hcm hQpos hPpos hRpos (by omega) (by omega) (by omega)
    (fun w x hx => by
      have h := SquareBatch11C.proj_arm_sum_of_centerless hs hY.1
        hcenter w hx
      linear_combination h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    hlowQ hlowP hlowR
    (fun x => hproj.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR htopP)
    (fun x hx hQx hRx hPx =>
      SquareBatch54B.actual_inactive_P_selected_entries_eq
        hp hq hr hpq hpr hqr hs hY.1 hcenter hx hc hm
        hQx (by rw [hQx, hlowQ]) hRx (by rw [hRx, hlowR]) hPx hlowP
        htopQ htopR)
    (fun x hx hQx hPx hRx => hmate x hx hPx hQx hRx)
  exact ⟨h1, h2, lt_of_le_of_ne h3 h4⟩

/-! ## 5. offblock ⇒ 219 结论形；220/221 中心块不可能 -/

/-- offblock 对（任一 `Y` 子块、比值 `≠ 1/2`）⇒ 原
`Modal219CubeCore11` 结论形特征向量（58B2 匹配压缩真消费）。 -/
theorem modal_conclusion_of_offblock_pair {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hApos : 0 < A.card) (hAlt : A.card < X.card)
    (hratio : (A.card : ℝ) / (X.card : ℝ) ≠ 1 / 2)
    (hoff : ∀ u ∈ X, u ≠ x → u ≠ z →
      entry X A u x = 0 ∧ entry X A u z = 0) :
    ∃ A' : Finset (Sq p q r), A' ⊆ Y ∧
      ∃ w : Sq p q r → ℂ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (∃ t ∈ X, w t ≠ 0) ∧
        ∀ t ∈ X, proj X A' w t = (α : ℂ) * w t := by
  obtain ⟨w, α, hα0, hα1, hw, heig⟩ :=
    SquareBatch58B2.eigenvector_of_offblock_pair hs hA hx hz hxz
      hApos hAlt hratio hoff
  exact ⟨A, hA, w, α, hα0, hα1, hw, heig⟩

/-- **220/221 中心块 offblock 对不可能**（比值 `≠ 1/2`）。 -/
theorem no_center_offblock_pair_of_ratio_ne_half
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X) (hxz : x ≠ z)
    (hpos : 0 < (centerCube Y).card)
    (hlt : (centerCube Y).card < X.card)
    (hratio : ((centerCube Y).card : ℝ) / (X.card : ℝ) ≠ 1 / 2)
    (hoff : ∀ u ∈ X, u ≠ x → u ≠ z →
      entry X (centerCube Y) u x = 0 ∧
        entry X (centerCube Y) u z = 0) : False :=
  SquareBatch58B2.no_offblock_pair_of_ratio_ne_half hs
    (Finset.filter_subset _ _) hx hz hxz hpos hlt hratio hoff

/-- **220/221 中心块单点列不可能**（`0 < |center| < |X|`）。 -/
theorem no_center_offblock_singleton {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) {x : Sq p q r} (hx : x ∈ X)
    (hpos : 0 < (centerCube Y).card)
    (hlt : (centerCube Y).card < X.card)
    (hoff : ∀ u ∈ X, u ≠ x → entry X (centerCube Y) u x = 0) :
    False :=
  SquareBatch58B2.no_offblock_singleton hs (Finset.filter_subset _ _)
    hx hpos hlt hoff

/-! ## 6. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2, q = 3, r = 5`）：Q 常顶二点立方二分真调用。 -/
theorem example_pair_dichotomy_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    {c m : Sq 2 3 5} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopQ : topQ c = topQ m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x = lowR c → x = c ∨ x = m) :
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armR Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armQ Y).card : ℝ) / (X.card : ℝ) < 1 / 2 :=
  (pair_dichotomy_topQ_const (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hcenter hnoP hnoR
    hc hm hcm hlowP hlowQ hlowR htopQ hmate).2

/-- 例（含 `2`）：中心块立方压缩界在 `(2,3,5)` 真调用。 -/
theorem example_center_cube_bound_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y) (a b c : ℕ) :
    (cube X a b c).card * (centerCube Y).card ≤ X.card :=
  center_cube_card_mul_le hs
    (SquareBatch11C.projData11_of_hyps (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY.1)
    a b c

#check @block_cube_card_mul_le
#check @center_cube_card_mul_le
#check @armQ_cube_card_mul_le_of_topQ_const
#check @pair_dichotomy
#check @pair_dichotomy_topQ_const
#check @pair_dichotomy_topR_const
#check @pair_dichotomy_topP_const
#check @modal_conclusion_of_offblock_pair
#check @no_center_offblock_pair_of_ratio_ne_half
#check @example_pair_dichotomy_235
#check @example_center_cube_bound_235

#print axioms block_cube_card_mul_le
#print axioms center_cube_card_mul_le
#print axioms armQ_cube_card_mul_le_of_topQ_const
#print axioms pair_dichotomy
#print axioms pair_dichotomy_topQ_const
#print axioms pair_dichotomy_topR_const
#print axioms pair_dichotomy_topP_const
#print axioms modal_conclusion_of_offblock_pair
#print axioms no_center_offblock_pair_of_ratio_ne_half
#print axioms example_pair_dichotomy_235
#print axioms example_center_cube_bound_235

end PaqBRC.SquareBatch59B2
