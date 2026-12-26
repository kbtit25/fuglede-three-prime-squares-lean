module

public import PaqBRC.SquareBatch59B2

@[expose] public section

/-!
# 三平方 batch60 项 60B3：note-220/221 原五案（四块 pair 接收器）

派单：batch60 60B3（基线 batch59 `741f0d2`，
`coordination/BATCH51_NOTE222_MAP.md` §4）。目标原核心：
220 五核心 `TilesOfBigCube22011`、`TilesOfSqDvd22011`、
`BinaryComparator22011`、`GridTiles220InjectiveSmallCore11`、
`GridTiles220NonInjectiveSmallCore11`；221 五案
`Triple221Core11`、`OneType221Core11`、`TwoType221Core11`、
`ThreeType221Core11`、`NoneType221Core11`（均
`SquareBatch11C` 原签名，本文件不改签名/定义、不新造 supply）。

59B2 的 pair 二分只在中心空（219）成立：selected entries
（53B/54B）假设 `(centerCube Y).card = 0`。220/221 中心为正，
四块分拆为中心 + 三臂。本批把 pair 机制推广到四块：

## 本批实际结果

1. **无条件四块 pair 湮灭 + mate 恒等 + 容量不等式**
   （`mate_capacity`，三常顶方向实例化
   `mate_capacity_topR/Q/P_const`）：同低位二点立方对
   `{c, m}`、常顶臂 `B` 与中心块 `D` 的行在立方上恒定
   （`ProjData11` 原字段）⇒ `P_B v = P_D v = 0`（`X` 上）、
   两横向臂 mate 入口和恰为 `-(α_B + α_D)`、
   `α_B ≤ 1/2`、`α_D ≤ 1/2`，且容量不等式
   `α_B + α_D ≤ √(α_A(1-α_A)) + √(α_C(1-α_C))`
   （两项列范数 `|entry_A c m|² ≤ α_A - α_A²` 等）。
   这是 220/221 中心为正时此前没有的 pair 侧输入。
2. **条件接收器（明确标注，未核销 selected）**
   （`pair_dichotomy_center`，三方向实例化）：若再有
   selected 比较——外点 `x` 低 `A`、低 `C` 同立方、低 `B`
   异时 `entry_A x c = entry_A x m`——则 59B2 二分完整
   恢复：一横向臂在 `v` 上恒等、有效臂比值 `≥ 1/2`、
   常顶臂与中心块比值均 `< 1/2`（严格，中心为正参与）。
   selected 假设是显式假设、不是新 supply 定义；53B/54B
   的 selected 原签名要求中心空，不能直接消费，见残余。

## 精确残余（逐案缺失的比较/容量，不冒充核销）

* 220 `TilesOfBigCube22011`：大立方平面支有常顶 pair，
  本批给容量不等式；缺 selected 比较（外点低常顶轴异时
  有效臂入口相等）与 §§2–4 product 图/shear 铺砌本体。
* 220 `TilesOfSqDvd22011`：缺 §5 特征二入射（模 2 图
  导出）+ shear；pair 容量只给 `α_常顶, α_中心 ≤ 1/2`，
  不替代二元图比较。
* 220 `BinaryComparator22011`：缺的正是二元孔洞比较本身，
  即 selected 形入口相等在 `q = 2` 孔洞标签上的实例；
  本批接收器把缺失压缩到这一条比较，未证明它。
* 220 `GridTiles220InjectiveSmallCore11`：`topQ` 层恒定，
  pair 接收器适用（常顶 Q）；缺 selected（低 Q 异外点
  `entry_armP x c = entry_armP x m`）+ `k ≥ 2` product/
  shear 本体。`k = 1` 的 X 侧铺砌已有
  `SquareBatch7C.tilesG_of_grid_one`，Y 侧 shear 未证。
* 220 `GridTiles220NonInjectiveSmallCore11`：无恒定顶层，
  立方 pair 可为三重型，常顶假设不成立；缺 §1 generic
  孔洞比较导出 `W_d` 恒定（网格导出本体）。
* 221 `Triple221Core11`：三顶全异，无常顶臂，只有中心
  湮灭；缺 §1 局部 `αI + βJ` 特征值排除（等价地两个
  有效臂的 selected 比较同时成立）。
* 221 `OneType221Core11`：常顶 pair 接收器适用；缺
  selected + §2 线长/秩 `m` 分析与显式铺砌/奇旁观者。
* 221 `TwoType221Core11`：两型各有常顶 pair；缺两型
  selected + §§3–5 公共轴模态路由（中心质量算术已在
  11C 数据内，路由本体未证）。
* 221 `ThreeType221Core11`：数值容量不等式成立不矛盾
  （如 `(2,3,5)` 常顶 R：`α_R + α_中心 = 5/12 ≤
  √(1/4·3/4) + √(1/3·2/3)`）；缺二元轴吸收投影核方程
  `1 - 2/D + 4z_D/N = 0` 的导出（§1 tetra 核）。
* 221 `NoneType221Core11`：立方 `≤ 1`，无 pair，接收器
  空转；缺 §1 单点立方局部投影核。

顶层正反仍条件，不标三平方过 Lean。
-/

namespace PaqBRC.SquareBatch60B3

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch59B2 (pairVec proj_sub_vec
  two_entry_norm_sq_le norm_entry_diag_sq ge_half_of_two_le
  le_half_of_two_sq_le)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 无条件四块 mate 恒等与容量不等式 -/

/-- 常顶/中心块 mate 入口 = 对角比值（行恒定真消费）。 -/
theorem entry_mate_eq_ratio {X A : Finset (Sq p q r)}
    {c m : Sq p q r} (hm : m ∈ X)
    (hrow : ∀ x : Sq p q r, entry X A c x = entry X A m x) :
    entry X A c m =
      (((A.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
  rw [hrow m, SquareBatch58B2.entry_diag hm]
  push_cast
  ring

/-- 两项列范数给 mate 入口模长界 `|entry_A c m| ≤ √(α_A(1-α_A))`。 -/
theorem norm_entry_mate_le_sqrt {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m) :
    ‖entry X A c m‖ ≤
      Real.sqrt ((A.card : ℝ) / (X.card : ℝ) *
        (1 - (A.card : ℝ) / (X.card : ℝ))) := by
  have hle := two_entry_norm_sq_le hs hA hc hm hcm
  rw [norm_entry_diag_sq hm] at hle
  have hsq : ‖entry X A c m‖ ^ 2 ≤
      (A.card : ℝ) / (X.card : ℝ) *
        (1 - (A.card : ℝ) / (X.card : ℝ)) := by
    have hα : (0:ℝ) ≤ (A.card : ℝ) / (X.card : ℝ) := by positivity
    nlinarith [hle]
  exact Real.le_sqrt_of_sq_le hsq

/-- **四块 pair 无条件接收器**：`A, C` 横向臂，`B` 常顶臂，
`D` 中心块（行恒定），四块分拆。结论：`P_B v = P_D v = 0`、
mate 入口和恒等、`α_B, α_D ≤ 1/2`、容量不等式。 -/
theorem mate_capacity {X Y A B C D : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hAY : A ⊆ Y) (hBY : B ⊆ Y) (hCY : C ⊆ Y) (hDY : D ⊆ Y)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hBpos : 0 < B.card) (hDpos : 0 < D.card)
    (hpart : ∀ w : Sq p q r → ℂ, ∀ x ∈ X,
      proj X A w x + proj X B w x + proj X C w x +
        proj X D w x = w x)
    (hrowB : ∀ x : Sq p q r, entry X B c x = entry X B m x)
    (hrowD : ∀ x : Sq p q r, entry X D c x = entry X D m x) :
    (∀ x ∈ X, proj X B (pairVec c m) x = 0) ∧
    (∀ x ∈ X, proj X D (pairVec c m) x = 0) ∧
    entry X A c m + entry X C c m =
      -(((B.card : ℝ) / (X.card : ℝ) +
        (D.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) ∧
    (B.card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    (D.card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    (B.card : ℝ) / (X.card : ℝ) + (D.card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt ((A.card : ℝ) / (X.card : ℝ) *
          (1 - (A.card : ℝ) / (X.card : ℝ))) +
        Real.sqrt ((C.card : ℝ) / (X.card : ℝ) *
          (1 - (C.card : ℝ) / (X.card : ℝ))) := by
  classical
  have hXpos : (0:ℝ) < X.card :=
    by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have hcol : ∀ {E : Finset (Sq p q r)},
      (∀ x : Sq p q r, entry X E c x = entry X E m x) →
      ∀ x ∈ X, entry X E x c = entry X E x m := by
    intro E hrow x hx
    rw [← SquareBatch58B2.entry_hermitian hc hx, hrow x,
      SquareBatch58B2.entry_hermitian hm hx]
  have hannihilate : ∀ {E : Finset (Sq p q r)},
      (∀ x : Sq p q r, entry X E c x = entry X E m x) →
      ∀ x ∈ X, proj X E (pairVec c m) x = 0 := by
    intro E hrow x hx
    show proj X E (fun t => ind {c} t - ind {m} t) x = 0
    rw [proj_sub_vec]
    show entry X E x c - entry X E x m = 0
    rw [hcol hrow x hx, sub_self]
  have hmateB := entry_mate_eq_ratio hm hrowB
  have hmateD := entry_mate_eq_ratio hm hrowD
  have hsum : entry X A c m + entry X B c m + entry X C c m +
      entry X D c m = 0 := by
    have h := hpart (ind {m}) c hc
    simpa [entry, ind, hcm] using h
  have hmate : entry X A c m + entry X C c m =
      -(((B.card : ℝ) / (X.card : ℝ) +
        (D.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
    rw [hmateB, hmateD] at hsum
    rw [Complex.ofReal_add]
    linear_combination hsum
  have hratio_le_half : ∀ {E : Finset (Sq p q r)}, E ⊆ Y →
      0 < E.card →
      (∀ x : Sq p q r, entry X E c x = entry X E m x) →
      (E.card : ℝ) / (X.card : ℝ) ≤ 1 / 2 := by
    intro E hEY hEpos hrow
    have hle := two_entry_norm_sq_le hs hEY hc hm hcm
    rw [entry_mate_eq_ratio hm hrow, norm_entry_diag_sq hm,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at hle
    have hαpos : (0:ℝ) < (E.card : ℝ) / (X.card : ℝ) := by
      positivity
    exact le_half_of_two_sq_le hαpos hle
  have hcap : (B.card : ℝ) / (X.card : ℝ) +
        (D.card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt ((A.card : ℝ) / (X.card : ℝ) *
          (1 - (A.card : ℝ) / (X.card : ℝ))) +
        Real.sqrt ((C.card : ℝ) / (X.card : ℝ) *
          (1 - (C.card : ℝ) / (X.card : ℝ))) := by
    have hnorm : ‖(((B.card : ℝ) / (X.card : ℝ) +
        (D.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ)‖ =
        (B.card : ℝ) / (X.card : ℝ) +
          (D.card : ℝ) / (X.card : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have htri : ‖entry X A c m + entry X C c m‖ ≤
        ‖entry X A c m‖ + ‖entry X C c m‖ := norm_add_le _ _
    rw [hmate, norm_neg, hnorm] at htri
    exact le_trans htri (add_le_add
      (norm_entry_mate_le_sqrt hs hAY hc hm hcm)
      (norm_entry_mate_le_sqrt hs hCY hc hm hcm))
  exact ⟨hannihilate hrowB, hannihilate hrowD, hmate,
    hratio_le_half hBY hBpos hrowB,
    hratio_le_half hDY hDpos hrowD, hcap⟩

/-! ## 2. 条件四块 pair 二分（selected 为显式缺失比较） -/

/-- **四块 pair 二分接收器**：59B2 `pair_dichotomy` 的中心为正版。
`B` 常顶臂、`D` 中心块行恒定；`hselected` 是 220/221 尚缺的
selected 比较（53B/54B 原签名要求中心空，不可直接消费）。
结论：一横向臂在 `v` 上恒等、有效臂比值 `≥ 1/2`、
`α_B < 1/2`、`α_D < 1/2`（严格）。 -/
theorem pair_dichotomy_center {X Y A B C D : Finset (Sq p q r)}
    (lA lB lC : Sq p q r → ℕ)
    (hs : IsSpectralPair X Y)
    (hAY : A ⊆ Y) (hBY : B ⊆ Y) (hCY : C ⊆ Y) (hDY : D ⊆ Y)
    (hdisjBA : Disjoint B A)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hApos : 0 < A.card) (hBpos : 0 < B.card)
    (hCpos : 0 < C.card) (hDpos : 0 < D.card)
    (hAlt : A.card < X.card) (hClt : C.card < X.card)
    (hcard : A.card + B.card + C.card + D.card = X.card)
    (hpart : ∀ w : Sq p q r → ℂ, ∀ x ∈ X,
      proj X A w x + proj X B w x + proj X C w x +
        proj X D w x = w x)
    (hownA : ∀ x ∈ X, ∀ z ∈ X, lA x ≠ lA z → entry X A x z = 0)
    (hownB : ∀ x ∈ X, ∀ z ∈ X, lB x ≠ lB z → entry X B x z = 0)
    (hownC : ∀ x ∈ X, ∀ z ∈ X, lC x ≠ lC z → entry X C x z = 0)
    (hlowA : lA c = lA m) (hlowB : lB c = lB m) (hlowC : lC c = lC m)
    (hrowB : ∀ x : Sq p q r, entry X B c x = entry X B m x)
    (hrowD : ∀ x : Sq p q r, entry X D c x = entry X D m x)
    (hselected : ∀ x ∈ X, lA x = lA c → lC x = lC c →
      lB x ≠ lB c → entry X A x c = entry X A x m)
    (hmate : ∀ x ∈ X, lA x = lA c → lB x = lB c → lC x = lC c →
      x = c ∨ x = m) :
    ((∀ x ∈ X, proj X A (pairVec c m) x = pairVec c m x) ∨
      (∀ x ∈ X, proj X C (pairVec c m) x = pairVec c m x)) ∧
    (1 / 2 ≤ (A.card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ (C.card : ℝ) / (X.card : ℝ)) ∧
    (B.card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    (D.card : ℝ) / (X.card : ℝ) < 1 / 2 := by
  classical
  have hXpos : (0:ℝ) < X.card :=
    by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have hαpos : ∀ {E : Finset (Sq p q r)}, 0 < E.card →
      (0:ℝ) < (E.card : ℝ) / (X.card : ℝ) := fun hE => by
    positivity
  have hαApos := hαpos hApos
  have hαBpos := hαpos hBpos
  have hαCpos := hαpos hCpos
  have hαDpos := hαpos hDpos
  have hαAlt : (A.card : ℝ) / (X.card : ℝ) < 1 := by
    rw [div_lt_one hXpos]; exact_mod_cast hAlt
  have hαClt : (C.card : ℝ) / (X.card : ℝ) < 1 := by
    rw [div_lt_one hXpos]; exact_mod_cast hClt
  have hcol : ∀ {E : Finset (Sq p q r)},
      (∀ x : Sq p q r, entry X E c x = entry X E m x) →
      ∀ x ∈ X, entry X E x c = entry X E x m := by
    intro E hrow x hx
    rw [← SquareBatch58B2.entry_hermitian hc hx, hrow x,
      SquareBatch58B2.entry_hermitian hm hx]
  have hBcol := hcol hrowB
  have hDcol := hcol hrowD
  have hsum0 : ∀ x ∈ X, ∀ z ∈ X, x ≠ z →
      entry X A x z + entry X B x z + entry X C x z +
        entry X D x z = 0 := by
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
        · have hC1 : entry X C x c = 0 := hownC x hx c hc hCe
          have hC2 : entry X C x m = 0 :=
            hownC x hx m hm (by rw [← hlowC]; exact hCe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hC1] at h1
          rw [hC2] at h2
          linear_combination h1 - h2 - hBcol x hx - hDcol x hx
      · by_cases hCe : lC x = lC c
        · exact hselected x hx hAe hCe hBe
        · have hB1 : entry X B x c = 0 := hownB x hx c hc hBe
          have hB2 : entry X B x m = 0 :=
            hownB x hx m hm (by rw [← hlowB]; exact hBe)
          have hC1 : entry X C x c = 0 := hownC x hx c hc hCe
          have hC2 : entry X C x m = 0 :=
            hownC x hx m hm (by rw [← hlowC]; exact hCe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hB1, hC1] at h1
          rw [hB2, hC2] at h2
          linear_combination h1 - h2 - hDcol x hx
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
        · have hA1 : entry X A x c = 0 := hownA x hx c hc hAe
          have hA2 : entry X A x m = 0 :=
            hownA x hx m hm (by rw [← hlowA]; exact hAe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hA1] at h1
          rw [hA2] at h2
          linear_combination h1 - h2 - hBcol x hx - hDcol x hx
      · by_cases hAe : lA x = lA c
        · have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          linear_combination h1 - h2 - hselected x hx hAe hCe hBe
            - hBcol x hx - hDcol x hx
        · have hA1 : entry X A x c = 0 := hownA x hx c hc hAe
          have hA2 : entry X A x m = 0 :=
            hownA x hx m hm (by rw [← hlowA]; exact hAe)
          have hB1 : entry X B x c = 0 := hownB x hx c hc hBe
          have hB2 : entry X B x m = 0 :=
            hownB x hx m hm (by rw [← hlowB]; exact hBe)
          have h1 := hsum0 x hx c hc hxc
          have h2 := hsum0 x hx m hm hxm
          rw [hA1, hB1] at h1
          rw [hA2, hB2] at h2
          linear_combination h1 - h2 - hDcol x hx
    · have h1 : entry X C x c = 0 := hownC x hx c hc hCe
      have h2 : entry X C x m = 0 :=
        hownC x hx m hm (by rw [← hlowC]; exact hCe)
      rw [h1, h2]
  set v : Sq p q r → ℂ := pairVec c m with hvdef
  have proj_pairVec_apply {E : Finset (Sq p q r)} (x : Sq p q r) :
      proj X E v x = entry X E x c - entry X E x m := by
    rw [hvdef]
    exact proj_sub_vec (ind {c}) (ind {m}) x
  have hBv : ∀ x ∈ X, proj X B v x = 0 := by
    intro x hx
    rw [proj_pairVec_apply x, hBcol x hx, sub_self]
  have hDv : ∀ x ∈ X, proj X D v x = 0 := by
    intro x hx
    rw [proj_pairVec_apply x, hDcol x hx, sub_self]
  have hAv_off : ∀ x ∈ X, x ≠ c → x ≠ m → proj X A v x = 0 := by
    intro x hx hxc hxm
    rw [proj_pairVec_apply x, hAcol x hx hxc hxm, sub_self]
  have hsum_v : ∀ x ∈ X, proj X A v x + proj X C v x = v x := by
    intro x hx
    have h := hpart v x hx
    rw [hBv x hx, hDv x hx] at h
    linear_combination h
  -- P_A v 立方上和为零（与 P_B 正交 + B 压缩恒定，同 59B2）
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
        (((B.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) :=
      entry_mate_eq_ratio hm hrowB
    rw [hdiag_c, hdiag_m, ← mul_add] at hBw
    rcases mul_eq_zero.mp hBw with h | h
    · exfalso
      have : (((B.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hαBpos.ne'
      exact this h
    · exact h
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
  have entry_eq_sub_one_of_proj_eq {E : Finset (Sq p q r)}
      (hE : ∀ x ∈ X, proj X E v x = v x) :
      entry X E c m =
        ((((E.card : ℝ) / (X.card : ℝ)) - 1 : ℝ) : ℂ) := by
    have h := hE c hc
    rw [hv_c, proj_pairVec_apply c,
      SquareBatch58B2.entry_diag hc] at h
    have hdiag : ((E.card : ℂ) / (X.card : ℂ)) =
        (((E.card : ℝ) / (X.card : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hdiag] at h
    push_cast at h ⊢
    linear_combination -h
  have ratio_ge_half {E : Finset (Sq p q r)} (hEY : E ⊆ Y)
      (hEpos : (0:ℝ) < (E.card : ℝ) / (X.card : ℝ))
      (hElt : (E.card : ℝ) / (X.card : ℝ) < 1)
      (hE : ∀ x ∈ X, proj X E v x = v x) :
      1 / 2 ≤ (E.card : ℝ) / (X.card : ℝ) := by
    have hle := two_entry_norm_sq_le hs hEY hc hm hcm
    rw [entry_eq_sub_one_of_proj_eq hE, norm_entry_diag_sq hm] at hle
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    have habs : |(E.card : ℝ) / (X.card : ℝ) - 1| =
        1 - (E.card : ℝ) / (X.card : ℝ) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs] at hle
    exact ge_half_of_two_le hEpos hElt hle
  have hsumα : (A.card : ℝ) / (X.card : ℝ) +
      (B.card : ℝ) / (X.card : ℝ) +
      (C.card : ℝ) / (X.card : ℝ) +
      (D.card : ℝ) / (X.card : ℝ) = 1 := by
    rw [← add_div, ← add_div, ← add_div, ← Nat.cast_add,
      ← Nat.cast_add, ← Nat.cast_add, hcard, div_self hXpos.ne']
  rcases hlam_cases with hlam | hlam
  · have hCv : ∀ x ∈ X, proj X C v x = v x := by
      intro x hx
      have hA0 : proj X A v x = 0 := by
        rw [hlam_apply x hx, hlam, zero_mul]
      have h := hsum_v x hx
      rw [hA0, zero_add] at h
      exact h
    have hratio := ratio_ge_half hCY hαCpos hαClt hCv
    exact ⟨Or.inr hCv, Or.inr hratio, by linarith, by linarith⟩
  · have hAv : ∀ x ∈ X, proj X A v x = v x := by
      intro x hx
      rw [hlam_apply x hx, hlam, one_mul]
    have hratio := ratio_ge_half hAY hαApos hαAlt hAv
    exact ⟨Or.inl hAv, Or.inl hratio, by linarith, by linarith⟩

/-! ## 3. 三常顶方向实例化（原臂/中心语言） -/

/-- 四块基数和 `= |X|`（星形分拆 + 谱对等基数）。 -/
theorem four_card_sum {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y) :
    (centerCube Y).card + (armP Y).card + (armQ Y).card +
      (armR Y).card = X.card := by
  have hpart := SquareBatch11C.star_partition hY
  have hdisj_cP : Disjoint (centerCube Y) (armP Y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [centerCube, cube, armP, mem_filter] at hy hy'
    exact hy'.2.2.2 hy.2.1
  have hdisj_cQ : Disjoint (centerCube Y) (armQ Y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [centerCube, cube, armQ, mem_filter] at hy hy'
    exact hy'.2.2.2 hy.2.2.1
  have hdisj_cR : Disjoint (centerCube Y) (armR Y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [centerCube, cube, armR, mem_filter] at hy hy'
    exact hy'.2.2.2 hy.2.2.2
  have hdisj1 : Disjoint (centerCube Y ∪ armP Y ∪ armQ Y)
      (armR Y) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨hdisj_cR, SquareBatch2B.disjoint_armP_armR⟩,
      SquareBatch2B.disjoint_armQ_armR⟩
  have hdisj2 : Disjoint (centerCube Y ∪ armP Y) (armQ Y) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hdisj_cQ, SquareBatch2B.disjoint_armP_armQ⟩
  have hcard : (centerCube Y ∪ armP Y ∪ armQ Y ∪ armR Y).card =
      (centerCube Y).card + (armP Y).card + (armQ Y).card +
        (armR Y).card := by
    rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2,
      card_union_of_disjoint hdisj_cP]
  rw [hpart, ← hs.card_eq] at hcard
  omega

/-- **常顶 R 无条件容量**（220 网格常顶 Q 的镜像、221 一/二型
常顶 pair）：中心为正、立方 pair `topR` 恒定 ⇒ 中心与 R 臂
湮灭 `v`、mate 恒等、容量不等式。 -/
theorem mate_capacity_topR_const {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m) :
    (∀ x ∈ X, proj X (armR Y) (pairVec c m) x = 0) ∧
    (∀ x ∈ X, proj X (centerCube Y) (pairVec c m) x = 0) ∧
    entry X (armP Y) c m + entry X (armQ Y) c m =
      -(((armR Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) : ℝ) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt (((armP Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armP Y).card : ℝ) / (X.card : ℝ))) +
        Real.sqrt (((armQ Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armQ Y).card : ℝ) / (X.card : ℝ))) := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mate_capacity
    (A := armP Y) (B := armR Y) (C := armQ Y) (D := centerCube Y)
    hs (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hc hm hcm (SquareBatch2B.armR_pos hr hY) hcenter
    (fun w x hx => by
      have h := hproj.1 w x hx
      linear_combination h)
    (fun x => hproj.2.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopR)
    (fun x => hproj.2.2.2.2.2.2.2 (ind {x}) c m hlowP hlowQ hlowR)
  refine ⟨h1, h2, ?_, h4, h5, h6⟩
  rw [h3]

/-- **常顶 Q 无条件容量**（220 单射层网格 `topQ` 恒定方向）。 -/
theorem mate_capacity_topQ_const {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopQ : topQ c = topQ m) :
    (∀ x ∈ X, proj X (armQ Y) (pairVec c m) x = 0) ∧
    (∀ x ∈ X, proj X (centerCube Y) (pairVec c m) x = 0) ∧
    ((armQ Y).card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    ((armQ Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt (((armP Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armP Y).card : ℝ) / (X.card : ℝ))) +
        Real.sqrt (((armR Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armR Y).card : ℝ) / (X.card : ℝ))) := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY.1
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := mate_capacity
    (A := armP Y) (B := armQ Y) (C := armR Y) (D := centerCube Y)
    hs (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hc hm hcm (SquareBatch2B.armQ_pos hq hY) hcenter
    (fun w x hx => by
      have h := hproj.1 w x hx
      linear_combination h)
    (fun x => hproj.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopQ)
    (fun x => hproj.2.2.2.2.2.2.2 (ind {x}) c m hlowP hlowQ hlowR)
  exact ⟨h1, h2, h4, h5, h6⟩

/-- **常顶 P 无条件容量**。 -/
theorem mate_capacity_topP_const {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopP : topP c = topP m) :
    (∀ x ∈ X, proj X (armP Y) (pairVec c m) x = 0) ∧
    (∀ x ∈ X, proj X (centerCube Y) (pairVec c m) x = 0) ∧
    ((armP Y).card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤ 1 / 2 ∧
    ((armP Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt (((armQ Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armQ Y).card : ℝ) / (X.card : ℝ))) +
        Real.sqrt (((armR Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armR Y).card : ℝ) / (X.card : ℝ))) := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY.1
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := mate_capacity
    (A := armQ Y) (B := armP Y) (C := armR Y) (D := centerCube Y)
    hs (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hc hm hcm (SquareBatch2B.armP_pos hp hY) hcenter
    (fun w x hx => by
      have h := hproj.1 w x hx
      linear_combination h)
    (fun x => hproj.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopP)
    (fun x => hproj.2.2.2.2.2.2.2 (ind {x}) c m hlowP hlowQ hlowR)
  exact ⟨h1, h2, h4, h5, h6⟩

/-- **常顶 R 条件二分接收器**：selected 比较为显式假设
（220/221 缺失项，见文件头残余表）。 -/
theorem pair_dichotomy_center_topR_const {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (hselected : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c →
      entry X (armP Y) x c = entry X (armP Y) x m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x = lowQ c → x = c ∨ x = m) :
    ((∀ x ∈ X, proj X (armP Y) (pairVec c m) x = pairVec c m x) ∨
      (∀ x ∈ X, proj X (armQ Y) (pairVec c m) x =
        pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY.1
  have hsum := four_card_sum hs hY.1
  have hPpos := SquareBatch2B.armP_pos hp hY
  have hQpos := SquareBatch2B.armQ_pos hq hY
  have hRpos := SquareBatch2B.armR_pos hr hY
  exact pair_dichotomy_center
    (A := armP Y) (B := armR Y) (C := armQ Y) (D := centerCube Y)
    lowP lowR lowQ hs
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Disjoint.symm SquareBatch2B.disjoint_armP_armR)
    hc hm hcm hPpos hRpos hQpos hcenter
    (by omega) (by omega) (by omega)
    (fun w x hx => by
      have h := hproj.1 w x hx
      linear_combination h)
    (fun x hx z hz h => hproj.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.2.1 x hx z hz h)
    (fun x hx z hz h => hproj.2.2.1 x hx z hz h)
    hlowP hlowR hlowQ
    (fun x => hproj.2.2.2.2.2.2.1 (ind {x}) c m hlowP hlowQ hlowR
      htopR)
    (fun x => hproj.2.2.2.2.2.2.2 (ind {x}) c m hlowP hlowQ hlowR)
    hselected hmate

/-! ## 4. 真调用例（含 `2`）与验收 -/

/-- 例（含 `(2,3,5)`）：常顶 R 无条件容量真调用。 -/
theorem example_mate_capacity_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq 2 3 5} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m) :
    ((armR Y).card : ℝ) / (X.card : ℝ) +
        ((centerCube Y).card : ℝ) / (X.card : ℝ) ≤
      Real.sqrt (((armP Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armP Y).card : ℝ) / (X.card : ℝ))) +
        Real.sqrt (((armQ Y).card : ℝ) / (X.card : ℝ) *
          (1 - ((armQ Y).card : ℝ) / (X.card : ℝ))) :=
  (mate_capacity_topR_const (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hcenter hc hm
    hcm hlowP hlowQ hlowR htopR).2.2.2.2.2

/-- 例（含 `(2,3,5)`）：常顶 R 条件二分接收器真调用
（selected 为显式假设形状）。 -/
theorem example_pair_dichotomy_center_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq 2 3 5} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (hselected : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c →
      entry X (armP Y) x c = entry X (armP Y) x m)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x = lowQ c → x = c ∨ x = m) :
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 :=
  (pair_dichotomy_center_topR_const (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY
    hcenter hc hm hcm hlowP hlowQ hlowR htopR hselected
    hmate).2

#check @mate_capacity
#check @pair_dichotomy_center
#check @mate_capacity_topR_const
#check @mate_capacity_topQ_const
#check @mate_capacity_topP_const
#check @pair_dichotomy_center_topR_const
#check @example_mate_capacity_235
#check @example_pair_dichotomy_center_235

#print axioms mate_capacity
#print axioms pair_dichotomy_center
#print axioms mate_capacity_topR_const
#print axioms mate_capacity_topQ_const
#print axioms mate_capacity_topP_const
#print axioms pair_dichotomy_center_topR_const
#print axioms example_mate_capacity_235
#print axioms example_pair_dichotomy_center_235

end PaqBRC.SquareBatch60B3
