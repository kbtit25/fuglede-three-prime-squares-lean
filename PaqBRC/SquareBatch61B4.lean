module

public import PaqBRC.SquareBatch60B3
public import PaqBRC.SquareBatch60B2
public import PaqBRC.SquareBatch54B

@[expose] public section

/-!
# 三平方 batch61 项 61B4：note-221 五案（selected 比较的中心修正）

派单：batch61 61B3/61B4 节（只做 221），基线 batch60 `b9e3e17`，
原签名 `coordination/BATCH51_NOTE222_MAP.md` §4：221 五案核心
`Triple221Core11`、`OneType221Core11`、`TwoType221Core11`、
`ThreeType221Core11`、`NoneType221Core11`（`SquareBatch11C`）。
纸稿 `note-221.md` §1–§5 完整。

## 关键发现：53B/54B selected 不能原样搬到中心为正

53B `actual_inactive_R_selected_entries_eq`（54B 搬运 P/Q）的
证明用中心空把四块分拆降为三块。221 中心为正且线并，
四块方程多一项中心相位 `C = centerPhase Y x z`
（`N · entry X (centerCube Y) x z`）。本批把 separation 与
selected 完整推广到带中心版，结论是**精确缺陷公式**而非
无条件 selected：

1. **带中心 separation**（`separation_center_R`）：inactive R
   比较（低 P/Q 同、低 R 异）下，只要 `topP x ≠ topP z`，
   53B 原 bin 系数 `cP Y x z i`（`i ≠ 0`）仍全部相等（记
   `a`）；只要 `topQ x ≠ topQ z`，`cQ` 系数全相等（记
   `b`）。中心项 `C ∈ ℚ(ζ_{r²})` 只进入常数项，不破坏
   分圆 peel——这是 60B3 登记的「缺 selected 比较」中
   真正成立的统一掩码部分。
2. **selected 缺陷公式**（`selected_defect_R`，P/Q 轴经 54B
   置换搬运 `selected_defect_P/Q`）：对同低位、顶 P/Q 均异
   的 pair `{u, v}` 与 inactive 外点 `x`，
   `entry_armP x u - entry_armP x v = N⁻¹(ρ_u - ρ_v)a`，
   其中 `ρ = p-1`（`topP x` 与该点相同）或 `-1`（不同），
   且两条行方程 `ρ_P a + ρ_Q b + C = 0`（u/v 各一）成立。
   推论（`selected_of_centerPhase_eq_zero_R` 等）：selected
   等式在以下任一情形**真成立**：`topP x` 与 u/v 均不同；
   或 `topQ x` 与 u/v 均不同（此时行方程差强制 `a = 0`）；
   或中心相位 `C = 0`。selected 可能失败**仅当**
   `topP x ∈ {topP u, topP v}` 且
   `topQ x ∈ {topQ u, topQ v}` 且 `C ≠ 0`——这是与
   60B3 接收器 `hselected` 的精确差集，不再是整条缺失。
3. **二分接合**（`dichotomy_of_centerPhase_vanishing_R`）：
   常顶 R pair + mate 条件 + inactive 点中心相位全零
   ⇒ 60B3 `pair_dichotomy_center_topR_const` 的
   `hselected` 真供给，得到一横向臂恒等、比值 `≥ 1/2`、
   常顶臂与中心比值 `< 1/2`。中心相位全零的一个真实
   充分条件：中心全由 R 顶线组成
   （`centerPhase_eq_zero_of_R_lines`，线并分解的 R 线
   贡献几何和为零）——对应 note-221 §5 公共中间轴
   「中心全是 C 线」在 inactive C 比较下的情形。
4. **局部块统一形**（`entry_armP_cube` 等，消费 60B2
   `entry_armP_of_uniform`）：同低位立方内均匀臂入口
   对角 `(ℓ-1)a_ℓ/N`、off-diagonal `-a_ℓ/N`，中心入口
   恒 `center/N`——note-221 §1 `α_D I + β_D J` 局部形的
   入口版，三轴齐。

## 精确残余（不冒充核销五案）

* `Triple221Core11`：局部块形已给；缺 §1 唯一角点乘积
  `Q_D Q_E` 的 incoming range 湮灭（吸收中心线后的
  offblock 消失），selected 缺陷在三顶全异 pair 上同理
  只在外点顶位双命中时可能非零。
* `OneType221Core11`：常顶 pair 的 selected 缺陷已精确
  定位；缺 §2 线长/秩 `m` 分析、显式铺砌与奇旁观者
  降阶本体。`C = 0` 支（中心全 inactive 轴线）已可
  直接喂 60B3 二分。
* `TwoType221Core11`：同上；缺 §§3–5 公共轴模态路由。
  公共中间轴支的中心线轴向（§5 中心全 C 线）一旦在
  Lean 内导出，即落入本批 `C = 0` 二分。
* `ThreeType221Core11`：局部块数值形已给（`p·a₀=60` 等
  数据在核心假设内）；缺 §1 tetra 核方程
  `1 - 2/D + 4z_D/N = 0` 的导出与二元轴吸收。
* `NoneType221Core11`：立方 `≤ 1` 无 pair，selected
  空转；缺 §1 单点立方局部投影核。

顶层正反仍条件，不标三平方过 Lean。不改原签名、无新
supply Prop、无 sorry/axiom。
-/

namespace PaqBRC.SquareBatch61B4

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.Wave52TerraB219Inactive (cP cQ)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
set_option linter.unusedSectionVars false

/-! ## 1. 中心相位与 inactive R chart -/

/-- 中心相位：`N · entry X (centerCube Y) x z` 的 Fourier 和。 -/
noncomputable def centerPhase (Y : Finset (Sq p q r))
    (x z : Sq p q r) : ℂ :=
  ∑ y ∈ centerCube Y, productChar x y * star (productChar z y)

theorem entry_centerCube_eq {X Y : Finset (Sq p q r)}
    {x z : Sq p q r} (hz : z ∈ X) :
    entry X (centerCube Y) x z =
      (X.card : ℂ)⁻¹ * centerPhase Y x z := by
  rw [SquareBatch58B2.entry_formula hz]
  rfl

/-- 中心点低位全零（`centerCube` 定义展开）。 -/
theorem low_eq_zero_of_mem_centerCube {Y : Finset (Sq p q r)}
    {y : Sq p q r} (hy : y ∈ centerCube Y) :
    lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = 0 := by
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hy
  exact ⟨h1, h2, h3⟩

/-- inactive R 比较下中心相位只剩 R 坐标相位和。 -/
theorem centerPhase_eq_R_sum {Y : Finset (Sq p q r)}
    {x z : Sq p q r} (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    centerPhase Y x z =
      ∑ y ∈ centerCube Y, ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hyP, hyQ, -⟩ := low_eq_zero_of_mem_centerCube hy
  have hphase : productChar x y * star (productChar z y) =
      ZMod.stdAddChar ((x.1 - z.1) * y.1) *
        ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
    rw [mul_comm, star_productChar_mul]
    rfl
  rw [hphase]
  have hP0 : ZMod.stdAddChar ((x.1 - z.1) * y.1) = 1 := by
    have hdiff : x.1 - z.1 =
        ((p * (topP x) : ℕ) : ZMod (p ^ 2)) -
          ((p * (topP z) : ℕ) : ZMod (p ^ 2)) := by
      rw [coordP_eq_cast x, coordP_eq_cast z, hP]
      push_cast
      ring
    have hy1 : y.1 = ((p * topP y : ℕ) : ZMod (p ^ 2)) := by
      rw [coordP_eq_cast y, hyP]
      simp
    rw [hdiff, hy1, sub_mul]
    have hz1 : ((p * topP x : ℕ) : ZMod (p ^ 2)) *
        ((p * topP y : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [← Nat.cast_mul]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact ⟨topP x * topP y, by ring⟩
    have hz2 : ((p * topP z : ℕ) : ZMod (p ^ 2)) *
        ((p * topP y : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [← Nat.cast_mul]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact ⟨topP z * topP y, by ring⟩
    rw [hz1, hz2, sub_zero, AddChar.map_zero_eq_one]
  have hQ0 : ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) = 1 := by
    have hdiff : x.2.1 - z.2.1 =
        ((q * (topQ x) : ℕ) : ZMod (q ^ 2)) -
          ((q * (topQ z) : ℕ) : ZMod (q ^ 2)) := by
      rw [coordQ_eq_cast x, coordQ_eq_cast z, hQ]
      push_cast
      ring
    have hy1 : y.2.1 = ((q * topQ y : ℕ) : ZMod (q ^ 2)) := by
      rw [coordQ_eq_cast y, hyQ]
      simp
    rw [hdiff, hy1, sub_mul]
    have hz1 : ((q * topQ x : ℕ) : ZMod (q ^ 2)) *
        ((q * topQ y : ℕ) : ZMod (q ^ 2)) = 0 := by
      rw [← Nat.cast_mul]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact ⟨topQ x * topQ y, by ring⟩
    have hz2 : ((q * topQ z : ℕ) : ZMod (q ^ 2)) *
        ((q * topQ y : ℕ) : ZMod (q ^ 2)) = 0 := by
      rw [← Nat.cast_mul]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact ⟨topQ z * topQ y, by ring⟩
    rw [hz1, hz2, sub_zero, AddChar.map_zero_eq_one]
  rw [hP0, hQ0, one_mul, one_mul]

/-- 中心相位在 `ℚ(ζ_{r²})` 中（inactive R）。 -/
theorem centerPhase_mem_adjoin {Y : Finset (Sq p q r)}
    {x z : Sq p q r} (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    centerPhase Y x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (r ^ 2))} : Set ℂ) := by
  rw [centerPhase_eq_R_sum hP hQ]
  exact sum_mem (fun y _ => CoarseChar.memField (dvd_refl (r ^ 2)) _)

/-- 中心相位只依赖低 R 标签（inactive R，消费 53B raw 相位等式）。 -/
theorem centerPhase_eq_of_lowR_eq {Y : Finset (Sq p q r)}
    {x z z' : Sq p q r} (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hP' : lowP x = lowP z') (hQ' : lowQ x = lowQ z')
    (hR : lowR z = lowR z') :
    centerPhase Y x z = centerPhase Y x z' := by
  rw [centerPhase_eq_R_sum hP hQ, centerPhase_eq_R_sum hP' hQ']
  apply Finset.sum_congr rfl
  intro y hy
  exact PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_raw_phase_eq
    rfl hR (low_eq_zero_of_mem_centerCube hy).2.2

/-- 顶位差的自然数代表（53B `sub_cast_top` 的公开重证）。 -/
theorem exists_topDiff {n : ℕ} [NeZero n] (hn : 0 < n)
    {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∃ s < n, (s = 0 ↔ a = b) ∧
      ∀ l : ℕ, (((l + n * a : ℕ) : ZMod (n ^ 2)) -
        ((l + n * b : ℕ) : ZMod (n ^ 2))) =
        ((n * s : ℕ) : ZMod (n ^ 2)) := by
  have hz : (n : ZMod (n ^ 2)) * n = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  by_cases h : b ≤ a
  · refine ⟨a - b, by omega, by omega, fun l => ?_⟩
    have he : ((a - b : ℕ) : ZMod (n ^ 2)) =
        (a : ZMod (n ^ 2)) - b := Nat.cast_sub h
    push_cast
    rw [he]
    ring
  · refine ⟨a + n - b, by omega, by omega, fun l => ?_⟩
    have he : ((a + n - b : ℕ) : ZMod (n ^ 2)) =
        (a : ZMod (n ^ 2)) + n - b := by
      rw [Nat.cast_sub (by omega : b ≤ a + n), Nat.cast_add]
    push_cast
    rw [he]
    linear_combination -hz

/-- `cP` 系数在任意含 `ζ_{r²}` 的分圆域中。 -/
theorem cP_mem_adjoin {H : ℕ} [NeZero H] (hd : r ^ 2 ∣ H)
    {Y : Finset (Sq p q r)} {x z : Sq p q r} (i : ℕ) :
    cP Y x z i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
  sum_mem (fun y _ => CoarseChar.memField hd _)

theorem cQ_mem_adjoin {H : ℕ} [NeZero H] (hd : r ^ 2 ∣ H)
    {Y : Finset (Sq p q r)} {x z : Sq p q r} (i : ℕ) :
    cQ Y x z i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
  sum_mem (fun y _ => CoarseChar.memField hd _)

theorem centerPhase_mem_adjoin' {H : ℕ} [NeZero H] (hd : r ^ 2 ∣ H)
    {Y : Finset (Sq p q r)} {x z : Sq p q r}
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    centerPhase Y x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  rw [centerPhase_eq_R_sum hP hQ]
  exact sum_mem (fun y _ => CoarseChar.memField hd _)

theorem cP_zero {Y : Finset (Sq p q r)} {x z : Sq p q r} :
    cP Y x z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  exact False.elim ((mem_filter.mp (mem_filter.mp hy).1).2.2.2
    (mem_filter.mp hy).2)

theorem cQ_zero {Y : Finset (Sq p q r)} {x z : Sq p q r} :
    cQ Y x z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  exact False.elim ((mem_filter.mp (mem_filter.mp hy).1).2.2.2
    (mem_filter.mp hy).2)

/-- P 臂入口 chart（53B `chartP` 公开重证，入口形）。 -/
theorem entry_armP_chart {X Y : Finset (Sq p q r)} {x z : Sq p q r}
    (hz : z ∈ X) (hp : p.Prime) {s t : ℕ}
    (hP : x.1 - z.1 = ((p * s : ℕ) : ZMod (p ^ 2)))
    (hQ : x.2.1 - z.2.1 = ((q * t : ℕ) : ZMod (q ^ 2))) :
    entry X (armP Y) x z = (X.card : ℂ)⁻¹ *
      ∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i *
        cP Y x z i := by
  classical
  rw [SquareBatch58B2.entry_formula hz]
  congr 1
  have hphase : ∀ y ∈ armP Y,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ lowP y *
          ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
    intro y hy
    have hyq : lowQ y = 0 := (mem_filter.mp hy).2.1
    rw [mul_comm, star_productChar_mul]
    unfold productChar
    change ZMod.stdAddChar ((x.1 - z.1) * y.1) *
        ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) = _
    rw [hP, hQ, stdAddChar_top_mul, stdAddChar_top_mul]
    change (ZMod.stdAddChar (1 : ZMod p)) ^ (s * (y.1.val % p)) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (t * (y.2.1.val % q)) * _ = _
    have e1 : y.1.val % p = lowP y := rfl
    have e2 : y.2.1.val % q = lowQ y := rfl
    rw [e1, e2, hyq]
    simp [pow_mul]
  rw [Finset.sum_congr rfl hphase,
    ← sum_fiberwise_of_maps_to (s := armP Y) (t := range p) (g := lowP)
      (f := fun y => (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ lowP y *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2))
      (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
  apply Finset.sum_congr rfl
  intro i _
  unfold cP
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])

/-- Q 臂入口 chart。 -/
theorem entry_armQ_chart {X Y : Finset (Sq p q r)} {x z : Sq p q r}
    (hz : z ∈ X) (hq : q.Prime) {s t : ℕ}
    (hP : x.1 - z.1 = ((p * s : ℕ) : ZMod (p ^ 2)))
    (hQ : x.2.1 - z.2.1 = ((q * t : ℕ) : ZMod (q ^ 2))) :
    entry X (armQ Y) x z = (X.card : ℂ)⁻¹ *
      ∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ j *
        cQ Y x z j := by
  classical
  rw [SquareBatch58B2.entry_formula hz]
  congr 1
  have hphase : ∀ y ∈ armQ Y,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ lowQ y *
          ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
    intro y hy
    have hyp : lowP y = 0 := (mem_filter.mp hy).2.1
    rw [mul_comm, star_productChar_mul]
    unfold productChar
    change ZMod.stdAddChar ((x.1 - z.1) * y.1) *
        ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) = _
    rw [hP, hQ, stdAddChar_top_mul, stdAddChar_top_mul]
    change (ZMod.stdAddChar (1 : ZMod p)) ^ (s * (y.1.val % p)) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (t * (y.2.1.val % q)) * _ = _
    have e1 : y.1.val % p = lowP y := rfl
    have e2 : y.2.1.val % q = lowQ y := rfl
    rw [e1, e2, hyp]
    simp [pow_mul, mul_comm]
  rw [Finset.sum_congr rfl hphase,
    ← sum_fiberwise_of_maps_to (s := armQ Y) (t := range q) (g := lowQ)
      (f := fun y => (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ lowQ y *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2))
      (fun y _ => mem_range.mpr (lowQ_lt hq.pos y))]
  apply Finset.sum_congr rfl
  intro j _
  unfold cQ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])

/-- 分圆 peel（53B `peel` 公开重证）：`row + v = 0`、系数与
`v` 在互素分圆域中、`F 0 = 0` ⇒ 非零系数全等于 `v`。 -/
theorem peel {n H : ℕ} [NeZero n] [NeZero H]
    (hn : n.Prime) (hc : n.Coprime H) (s : ℕ) (hs : ¬ n ∣ s)
    (F : ℕ → ℂ) (F0 : F 0 = 0) (v : ℂ)
    (hm : ∀ i < n, F i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (hv : v ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (he : (∑ i ∈ range n, (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i *
      F i) + v = 0) :
    ∀ {i}, i < n → i ≠ 0 → F i = v := by
  let G : ℕ → ℂ := fun i => if i = 0 then v else F i
  have hz : ∑ i ∈ range n, (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i *
      G i = 0 := by
    have ht : ∀ i ∈ range n,
        (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i * G i =
          (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i * F i +
            if i = 0 then v else 0 := by
      intro i _
      by_cases hi : i = 0 <;> simp [G, hi, F0]
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp [hn.pos, he]
  have hG : ∀ i < n, G i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
    intro i hi
    by_cases ha : i = 0 <;> simp [G, ha, hv, hm i hi]
  intro i hi he'
  have hh := coeff_eq_of_prime_sum hn hc G hG s hs hz hi hn.pos
  simpa [G, he'] using hh

/-- **带中心 separation（inactive R）**：行方程含中心相位；
`topP` 异 ⇒ `cP` 非零系数全相等，`topQ` 异 ⇒ `cQ` 全相等。
中心为正不破坏 peel（中心项在 `ℚ(ζ_{r²})` 中）。 -/
theorem separation_center_R {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x ≠ lowR z) :
    ∃ s t : ℕ, s < p ∧ t < q ∧
      (s = 0 ↔ topP x = topP z) ∧ (t = 0 ↔ topQ x = topQ z) ∧
      (∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i *
          cP Y x z i) +
        (∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ j *
          cQ Y x z j) + centerPhase Y x z = 0 ∧
      (topP x ≠ topP z → ∀ i < p, i ≠ 0 → cP Y x z i =
        (∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ j *
          cQ Y x z j) + centerPhase Y x z) ∧
      (topQ x ≠ topQ z → ∀ j < q, j ≠ 0 → cQ Y x z j =
        (∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i *
          cP Y x z i) + centerPhase Y x z) ∧
      entry X (armP Y) x z = (X.card : ℂ)⁻¹ *
        ∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i *
          cP Y x z i ∧
      entry X (armQ Y) x z = (X.card : ℂ)⁻¹ *
        ∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ j *
          cQ Y x z j := by
  obtain ⟨s, hslt, hs0, hsp⟩ := exists_topDiff hp.pos
    (topP_lt hp.pos x) (topP_lt hp.pos z)
  obtain ⟨t, htlt, ht0, htq⟩ := exists_topDiff hq.pos
    (topQ_lt hq.pos x) (topQ_lt hq.pos z)
  have pstep : x.1 - z.1 = ((p * s : ℕ) : ZMod (p ^ 2)) := by
    rw [coordP_eq_cast x, coordP_eq_cast z, hP]
    exact hsp (lowP z)
  have qstep : x.2.1 - z.2.1 = ((q * t : ℕ) : ZMod (q ^ 2)) := by
    rw [coordQ_eq_cast x, coordQ_eq_cast z, hQ]
    exact htq (lowQ z)
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY
  have hR0 : entry X (armR Y) x z = 0 :=
    hproj.2.2.2.1 x hx z hz hR
  have hxz : x ≠ z := fun h => hR (congrArg lowR h)
  have hsum := hproj.1 (ind {z}) x hx
  have hind : ind {z} x = 0 := by simp [ind, hxz]
  rw [hind] at hsum
  -- hsum : proj center + proj armP + proj armQ + proj armR = 0
  have hrow : (∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i *
        cP Y x z i) +
      (∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ j *
        cQ Y x z j) + centerPhase Y x z = 0 := by
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
    have eP := entry_armP_chart (Y := Y) hz hp pstep qstep
    have eQ := entry_armQ_chart (Y := Y) hz hq pstep qstep
    have eC := entry_centerCube_eq (X := X) (Y := Y) (x := x) hz
    -- entry = proj ind 定义展开
    have hsum' : entry X (centerCube Y) x z + entry X (armP Y) x z +
        entry X (armQ Y) x z + entry X (armR Y) x z = 0 := hsum
    rw [eC, eP, eQ, hR0, add_zero] at hsum'
    have := congrArg (fun w : ℂ => (X.card : ℂ) * w) hsum'
    simp only [mul_zero] at this
    rw [mul_add, mul_add] at this
    have hcancel : ∀ w : ℂ, (X.card : ℂ) * ((X.card : ℂ)⁻¹ * w) = w :=
      fun w => by field_simp
    rw [hcancel, hcancel, hcancel] at this
    linear_combination this
  refine ⟨s, t, hslt, htlt, hs0, ht0, hrow, ?_, ?_,
    entry_armP_chart (Y := Y) hz hp pstep qstep,
    entry_armQ_chart (Y := Y) hz hq pstep qstep⟩
  · intro htP i hi hi0
    have hsnd : ¬ p ∣ s :=
      fun h => htP (hs0.mp (Nat.eq_zero_of_dvd_of_lt h hslt))
    have hcp : p.Coprime (q * r ^ 2) :=
      ((Nat.coprime_primes hp hq).mpr hpq).mul_right
        (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2)
    have hv : (∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ t) ^ j *
          cQ Y x z j) + centerPhase Y x z ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) := by
      apply add_mem _ (centerPhase_mem_adjoin'
        (Nat.dvd_mul_left (r ^ 2) q) hP hQ)
      apply sum_mem
      intro j _
      apply mul_mem _ (cQ_mem_adjoin (Nat.dvd_mul_left (r ^ 2) q) j)
      exact pow_mem (zeta_pow_mem_adjoin (Nat.dvd_mul_right q (r ^ 2)) t) j
    exact peel hp hcp s hsnd (cP Y x z) cP_zero _
      (fun a _ => cP_mem_adjoin (Nat.dvd_mul_left (r ^ 2) q) a) hv
      (by linear_combination hrow) hi hi0
  · intro htQ j hj hj0
    have htnd : ¬ q ∣ t :=
      fun h => htQ (ht0.mp (Nat.eq_zero_of_dvd_of_lt h htlt))
    have hcq : q.Coprime (p * r ^ 2) :=
      ((Nat.coprime_primes hq hp).mpr hpq.symm).mul_right
        (((Nat.coprime_primes hq hr).mpr hqr).pow_right 2)
    have hv : (∑ i ∈ range p, (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i *
          cP Y x z i) + centerPhase Y x z ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (p * r ^ 2))} : Set ℂ) := by
      apply add_mem _ (centerPhase_mem_adjoin'
        (Nat.dvd_mul_left (r ^ 2) p) hP hQ)
      apply sum_mem
      intro i _
      apply mul_mem _ (cP_mem_adjoin (Nat.dvd_mul_left (r ^ 2) p) i)
      exact pow_mem (zeta_pow_mem_adjoin (Nat.dvd_mul_right p (r ^ 2)) s) i
    exact peel hq hcq t htnd (cQ Y x z) cQ_zero _
      (fun a _ => cQ_mem_adjoin (Nat.dvd_mul_left (r ^ 2) p) a) hv
      (by linear_combination hrow) hj hj0

/-! ## 2. selected 缺陷公式（inactive R） -/

/-- 平坦系数行和（53B `flat_row` 公开重证）。 -/
theorem flat_row {n : ℕ} [NeZero n] (hn : n.Prime)
    {s : ℕ} (hs : s < n) {F : ℕ → ℂ} {a : ℂ} (h0 : F 0 = 0)
    (hF : ∀ i < n, i ≠ 0 → F i = a) :
    (∑ i ∈ range n, (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i * F i) =
      (if s = 0 then (n : ℂ) - 1 else -1) * a := by
  classical
  have h₁ : (∑ i ∈ range n, (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i *
        F i) =
      (∑ i ∈ range n, (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i) * a - a := by
    rw [Finset.sum_mul]
    have ht : ∀ i ∈ range n,
        (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i * F i +
            (if i = 0 then a else 0) =
          (ZMod.stdAddChar (1 : ZMod n) ^ s) ^ i * a := by
      intro i hi_range
      by_cases hi : i = 0
      · simp [hi, h0]
      · simp [hi, hF i (mem_range.mp hi_range) hi]
    have h := Finset.sum_congr rfl ht
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h
    simp only [mem_range.mpr hn.pos, ite_true] at h
    linear_combination h
  rw [h₁]
  split_ifs with h
  · subst s
    simp
    ring
  · have hp : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod n) ^ s) n :=
      (CoarseChar.prim n).pow_of_coprime s
        ((hn.coprime_iff_not_dvd.mpr
          (fun hd => h (Nat.eq_zero_of_dvd_of_lt hd hs))).symm)
    rw [hp.geom_sum_eq_zero hn.one_lt]
    ring

/-- **selected 缺陷公式（inactive R）**：同低位 pair `{u, v}`
（顶 P/Q 均异）与 inactive 外点 `x`。系数平坦、入口由
`ρ·a`、行方程含中心相位 `C`。53B 中心空 selected 是
`C = 0` 特例（见推论）。 -/
theorem selected_defect_R {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (htopP : topP u ≠ topP v) (htopQ : topQ u ≠ topQ v) :
    ∃ a b C : ℂ, a = cP Y x u 1 ∧ b = cQ Y x u 1 ∧
      C = centerPhase Y x u ∧
      (∀ i < p, i ≠ 0 → cP Y x u i = a) ∧
      (∀ j < q, j ≠ 0 → cQ Y x u j = b) ∧
      entry X (armP Y) x u = (X.card : ℂ)⁻¹ *
        ((if topP x = topP u then (p : ℂ) - 1 else -1) * a) ∧
      entry X (armP Y) x v = (X.card : ℂ)⁻¹ *
        ((if topP x = topP v then (p : ℂ) - 1 else -1) * a) ∧
      entry X (armQ Y) x u = (X.card : ℂ)⁻¹ *
        ((if topQ x = topQ u then (q : ℂ) - 1 else -1) * b) ∧
      entry X (armQ Y) x v = (X.card : ℂ)⁻¹ *
        ((if topQ x = topQ v then (q : ℂ) - 1 else -1) * b) ∧
      (if topP x = topP u then (p : ℂ) - 1 else -1) * a +
        (if topQ x = topQ u then (q : ℂ) - 1 else -1) * b + C = 0 ∧
      (if topP x = topP v then (p : ℂ) - 1 else -1) * a +
        (if topQ x = topQ v then (q : ℂ) - 1 else -1) * b + C = 0 := by
  have hRv : lowR x ≠ lowR v := hRuv ▸ hRu
  obtain ⟨su, tu, hsu, htu, hsu0, htu0, hrowu, hflatuP, hflatuQ,
    hePu, heQu⟩ :=
    separation_center_R hp hq hr hpq hpr hqr hs hY hx hu hPu hQu hRu
  obtain ⟨sv, tv, hsv, htv, hsv0, htv0, hrowv, hflatvP, hflatvQ,
    hePv, heQv⟩ :=
    separation_center_R hp hq hr hpq hpr hqr hs hY hx hv hPv hQv hRv
  have hraw := PaqBRC.Wave52TerraB219Inactive.actual_inactive_R_raw_coefficients_eq
    (Y := Y) (x := x) (x' := x) (z := u) (z' := v) rfl hRuv
  have hCeq : centerPhase Y x u = centerPhase Y x v :=
    centerPhase_eq_of_lowR_eq hPu hQu hPv hQv hRuv
  -- 系数平坦：至少一侧顶位不同
  have hflatP : ∀ i < p, i ≠ 0 → cP Y x u i = cP Y x u 1 := by
    by_cases h : topP x = topP u
    · have hv' : topP x ≠ topP v :=
        fun e => htopP (h.symm.trans e)
      intro i hi hi0
      rw [hraw.1 i, hraw.1 1]
      exact (hflatvP hv' i hi hi0).trans
        (hflatvP hv' 1 hp.one_lt (by decide)).symm
    · intro i hi hi0
      exact (hflatuP h i hi hi0).trans
        (hflatuP h 1 hp.one_lt (by decide)).symm
  have hflatQ : ∀ j < q, j ≠ 0 → cQ Y x u j = cQ Y x u 1 := by
    by_cases h : topQ x = topQ u
    · have hv' : topQ x ≠ topQ v :=
        fun e => htopQ (h.symm.trans e)
      intro j hj hj0
      rw [hraw.2 j, hraw.2 1]
      exact (hflatvQ hv' j hj hj0).trans
        (hflatvQ hv' 1 hq.one_lt (by decide)).symm
    · intro j hj hj0
      exact (hflatuQ h j hj hj0).trans
        (hflatuQ h 1 hq.one_lt (by decide)).symm
  -- 行和化为 ρ·a / ρ·b
  have hrowPu : (∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ su) ^ i * cP Y x u i) =
      (if topP x = topP u then (p : ℂ) - 1 else -1) * cP Y x u 1 := by
    rw [flat_row hp hsu cP_zero hflatP]
    by_cases h : topP x = topP u
    · simp [h, hsu0.mpr h]
    · simp [h, show su ≠ 0 from fun e => h (hsu0.mp e)]
  have hrowPv : (∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ sv) ^ i * cP Y x v i) =
      (if topP x = topP v then (p : ℂ) - 1 else -1) * cP Y x u 1 := by
    have hflatPv : ∀ i < p, i ≠ 0 → cP Y x v i = cP Y x u 1 :=
      fun i hi hi0 => by rw [← hraw.1 i]; exact hflatP i hi hi0
    rw [flat_row hp hsv cP_zero hflatPv]
    by_cases h : topP x = topP v
    · simp [h, hsv0.mpr h]
    · simp [h, show sv ≠ 0 from fun e => h (hsv0.mp e)]
  have hrowQu : (∑ j ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q) ^ tu) ^ j * cQ Y x u j) =
      (if topQ x = topQ u then (q : ℂ) - 1 else -1) * cQ Y x u 1 := by
    rw [flat_row hq htu cQ_zero hflatQ]
    by_cases h : topQ x = topQ u
    · simp [h, htu0.mpr h]
    · simp [h, show tu ≠ 0 from fun e => h (htu0.mp e)]
  have hrowQv : (∑ j ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q) ^ tv) ^ j * cQ Y x v j) =
      (if topQ x = topQ v then (q : ℂ) - 1 else -1) * cQ Y x u 1 := by
    have hflatQv : ∀ j < q, j ≠ 0 → cQ Y x v j = cQ Y x u 1 :=
      fun j hj hj0 => by rw [← hraw.2 j]; exact hflatQ j hj hj0
    rw [flat_row hq htv cQ_zero hflatQv]
    by_cases h : topQ x = topQ v
    · simp [h, htv0.mpr h]
    · simp [h, show tv ≠ 0 from fun e => h (htv0.mp e)]
  refine ⟨cP Y x u 1, cQ Y x u 1, centerPhase Y x u, rfl, rfl, rfl,
    hflatP, hflatQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hePu, hrowPu]
  · rw [hePv, hrowPv]
  · rw [heQu, hrowQu]
  · rw [heQv, hrowQv]
  · rw [hrowPu, hrowQu] at hrowu
    linear_combination hrowu
  · rw [hrowPv, hrowQv, ← hCeq] at hrowv
    linear_combination hrowv

/-- **selected 真成立的精确范围（inactive R）**：`topP x`
与 pair 均不同、或 `topQ x` 与 pair 均不同、或中心相位
为零，三者任一 ⇒ `entry_armP x u = entry_armP x v`。
失败仅可能在顶位双命中且中心相位非零时。 -/
theorem selected_P_R {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (htopP : topP u ≠ topP v) (htopQ : topQ u ≠ topQ v)
    (hcase : (topP x ≠ topP u ∧ topP x ≠ topP v) ∨
      (topQ x ≠ topQ u ∧ topQ x ≠ topQ v) ∨
      centerPhase Y x u = 0) :
    entry X (armP Y) x u = entry X (armP Y) x v := by
  obtain ⟨a, b, C, -, -, hC, -, -, hePu, hePv, -, -, hEu, hEv⟩ :=
    selected_defect_R hp hq hr hpq hpr hqr hs hY hx hu hv hPu hPv
      hQu hQv hRu hRuv htopP htopQ
  -- a = 0 或 ρ 相等时入口相等
  have hdone : ∀ ha : a = 0, entry X (armP Y) x u =
      entry X (armP Y) x v := by
    intro ha
    simp [hePu, hePv, ha]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hC0
  · rw [hePu, hePv]
    simp [h1, h2]
  · -- ρ_Q 两侧同为 -1，行方程差强制 a = 0 或 ρ_P 相等
    rw [if_neg h1] at hEu
    rw [if_neg h2] at hEv
    by_cases hρ : (if topP x = topP u then (p : ℂ) - 1 else -1) =
        (if topP x = topP v then (p : ℂ) - 1 else -1)
    · rw [hePu, hePv, hρ]
    · apply hdone
      have hdiff : ((if topP x = topP u then (p : ℂ) - 1 else -1) -
          (if topP x = topP v then (p : ℂ) - 1 else -1)) * a = 0 := by
        linear_combination hEu - hEv
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hρ)
  · -- C = 0：双命中四案行列式非零
    rw [← hC] at hC0
    by_cases hPne : topP x ≠ topP u ∧ topP x ≠ topP v
    · rw [hePu, hePv]
      simp [hPne.1, hPne.2]
    by_cases hQne : topQ x ≠ topQ u ∧ topQ x ≠ topQ v
    · rw [if_neg hQne.1] at hEu
      rw [if_neg hQne.2] at hEv
      by_cases hρ : (if topP x = topP u then (p : ℂ) - 1 else -1) =
          (if topP x = topP v then (p : ℂ) - 1 else -1)
      · rw [hePu, hePv, hρ]
      · apply hdone
        have hdiff : ((if topP x = topP u then (p : ℂ) - 1 else -1) -
            (if topP x = topP v then (p : ℂ) - 1 else -1)) * a = 0 := by
          linear_combination hEu - hEv
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hρ)
    -- 双命中：P 命中一侧、Q 命中一侧
    have hPhit : topP x = topP u ∨ topP x = topP v := by
      by_contra h
      push Not at h
      exact hPne ⟨h.1, h.2⟩
    have hQhit : topQ x = topQ u ∨ topQ x = topQ v := by
      by_contra h
      push Not at h
      exact hQne ⟨h.1, h.2⟩
    have hpqC : (p : ℂ) - q ≠ 0 := by
      have : (p : ℂ) ≠ q := by exact_mod_cast hpq
      exact sub_ne_zero.mpr this
    have hdet : ((p : ℂ) - 1) * ((q : ℂ) - 1) - 1 ≠ 0 := by
      intro h
      have hnat : (p - 1) * (q - 1) = 1 := by
        have e1 : ((p : ℂ) - 1) = ((p - 1 : ℕ) : ℂ) := by
          rw [Nat.cast_sub hp.pos]
          simp
        have e2 : ((q : ℂ) - 1) = ((q - 1 : ℕ) : ℂ) := by
          rw [Nat.cast_sub hq.pos]
          simp
        rw [e1, e2, ← Nat.cast_mul] at h
        have : (((p - 1) * (q - 1) : ℕ) : ℂ) = 1 := by
          linear_combination h
        exact_mod_cast this
      have h1 : p - 1 = 1 :=
        Nat.dvd_one.mp ⟨q - 1, hnat.symm⟩
      have h2 : q - 1 = 1 :=
        Nat.dvd_one.mp ⟨p - 1, by rw [mul_comm]; exact hnat.symm⟩
      exact hpq (by omega)
    apply hdone
    rcases hPhit with hPu' | hPv' <;> rcases hQhit with hQu' | hQv'
    · have hPv'' : ¬ topP x = topP v :=
        fun e => htopP (hPu'.symm.trans e)
      have hQv'' : ¬ topQ x = topQ v :=
        fun e => htopQ (hQu'.symm.trans e)
      rw [if_pos hPu', if_pos hQu', hC0, add_zero] at hEu
      rw [if_neg hPv'', if_neg hQv'', hC0, add_zero] at hEv
      have : ((p : ℂ) - q) * a = 0 := by
        linear_combination hEu + ((q : ℂ) - 1) * hEv
      exact (mul_eq_zero.mp this).resolve_left hpqC
    · have hPv'' : ¬ topP x = topP v :=
        fun e => htopP (hPu'.symm.trans e)
      have hQu'' : ¬ topQ x = topQ u :=
        fun e => htopQ (e.symm.trans hQv')
      rw [if_pos hPu', if_neg hQu'', hC0, add_zero] at hEu
      rw [if_neg hPv'', if_pos hQv', hC0, add_zero] at hEv
      have : (((p : ℂ) - 1) * ((q : ℂ) - 1) - 1) * a = 0 := by
        linear_combination ((q : ℂ) - 1) * hEu + hEv
      exact (mul_eq_zero.mp this).resolve_left hdet
    · have hPu'' : ¬ topP x = topP u :=
        fun e => htopP (e.symm.trans hPv')
      have hQv'' : ¬ topQ x = topQ v :=
        fun e => htopQ (hQu'.symm.trans e)
      rw [if_neg hPu'', if_pos hQu', hC0, add_zero] at hEu
      rw [if_pos hPv', if_neg hQv'', hC0, add_zero] at hEv
      have : (((p : ℂ) - 1) * ((q : ℂ) - 1) - 1) * a = 0 := by
        linear_combination hEu + ((q : ℂ) - 1) * hEv
      exact (mul_eq_zero.mp this).resolve_left hdet
    · have hPu'' : ¬ topP x = topP u :=
        fun e => htopP (e.symm.trans hPv')
      have hQu'' : ¬ topQ x = topQ u :=
        fun e => htopQ (e.symm.trans hQv')
      rw [if_neg hPu'', if_neg hQu'', hC0, add_zero] at hEu
      rw [if_pos hPv', if_pos hQv', hC0, add_zero] at hEv
      have : ((p : ℂ) - q) * a = 0 := by
        linear_combination hEv + ((q : ℂ) - 1) * hEu
      exact (mul_eq_zero.mp this).resolve_left hpqC

/-! ## 3. 二分接合与中心线轴向 -/

/-- **常顶 R pair 二分（中心相位消失支）**：inactive 点中心
相位全零时，本批 selected 真供给 60B3 接收器的
`hselected`，二分结论完整恢复。 -/
theorem dichotomy_of_centerPhase_vanishing_R {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq p q r} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (htopP : topP c ≠ topP m) (htopQ : topQ c ≠ topQ m)
    (hC : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c → centerPhase Y x c = 0)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x = lowQ c → x = c ∨ x = m) :
    ((∀ x ∈ X, proj X (armP Y)
        (SquareBatch59B2.pairVec c m) x =
        SquareBatch59B2.pairVec c m x) ∨
      (∀ x ∈ X, proj X (armQ Y)
        (SquareBatch59B2.pairVec c m) x =
        SquareBatch59B2.pairVec c m x)) ∧
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 :=
  SquareBatch60B3.pair_dichotomy_center_topR_const hp hq hr hpq hpr
    hqr hs hY hcenter hc hm hcm hlowP hlowQ hlowR htopR
    (fun x hx hPx hQx hRx =>
      selected_P_R hp hq hr hpq hpr hqr hs hY.1 hx hc hm hPx
        (hPx.trans hlowP) hQx (hQx.trans hlowQ) hRx hlowR htopP
        htopQ (Or.inr (Or.inr (hC x hx hPx hQx hRx))))
    hmate

/-- R 顶线上的 R 相位几何和为零（`lowR x ≠ lowR z`）。 -/
theorem sum_R_line_phase_eq_zero
    (hr : r.Prime) {x z w : Sq p q r}
    (hR : lowR x ≠ lowR z) (hw : lowR w = 0) :
    ∑ y ∈ lineR w, ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) = 0 := by
  classical
  set k : ℕ := (x.2.2 - z.2.2).val % r with hkdef
  have hklt : k < r := Nat.mod_lt _ hr.pos
  have hk0 : k ≠ 0 := by
    intro hk
    apply hR
    have hval := congrArg (· % r) (ZMod.val_add (x.2.2 - z.2.2) z.2.2)
    rw [sub_add_cancel] at hval
    have hmod : ((x.2.2 - z.2.2).val + z.2.2.val) % (r ^ 2) % r =
        ((x.2.2 - z.2.2).val + z.2.2.val) % r :=
      Nat.mod_mod_of_dvd _ (Dvd.intro r (by ring))
    rw [hmod, Nat.add_mod, ← hkdef, hk, zero_add, Nat.mod_mod] at hval
    exact hval
  have hterm : ∀ t ∈ range r,
      ZMod.stdAddChar ((x.2.2 - z.2.2) * (shiftTopR w t).2.2) =
        (ZMod.stdAddChar (1 : ZMod r) ^ k) ^ t := by
    intro t _
    have hcoord : (shiftTopR w t).2.2 =
        ((r * t : ℕ) : ZMod (r ^ 2)) := by
      show ((lowR w + r * t : ℕ) : ZMod (r ^ 2)) = _
      rw [hw, zero_add]
    rw [hcoord, mul_comm, stdAddChar_top_mul, ← hkdef]
    rw [← pow_mul, mul_comm t k]
  unfold lineR
  rw [sum_image (fun i hi j hj h => by
    simp only [mem_coe, mem_range] at hi hj
    have := congrArg topR h
    rwa [topR_shiftTopR hr.pos w hi, topR_shiftTopR hr.pos w hj]
      at this)]
  rw [Finset.sum_congr rfl hterm]
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod r) ^ k) r :=
    (CoarseChar.prim r).pow_of_coprime k
      ((hr.coprime_iff_not_dvd.mpr
        (fun hd => hk0 (Nat.eq_zero_of_dvd_of_lt hd hklt))).symm)
  exact hprim.geom_sum_eq_zero hr.one_lt

/-- **中心全 R 线 ⇒ 中心相位零**（inactive R）：线并分解的
每条 R 线贡献几何和为零。对应 note-221 §5 公共中间轴
中心全 C 线在 inactive C 比较下的情形。 -/
theorem centerPhase_eq_zero_of_R_lines {Y : Finset (Sq p q r)}
    (hr : r.Prime) {x z : Sq p q r}
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x ≠ lowR z)
    (hlines : ∃ lines : Finset (Finset (Sq p q r)),
      (∀ ℓ ∈ lines, ∃ w, ℓ = lineR w) ∧
      ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
      centerCube Y = lines.biUnion id) :
    centerPhase Y x z = 0 := by
  obtain ⟨lines, hline, hdisj, hcenter⟩ := hlines
  rw [centerPhase_eq_R_sum hP hQ, hcenter, sum_biUnion hdisj]
  apply Finset.sum_eq_zero
  intro ℓ hℓ
  obtain ⟨w, rfl⟩ := hline ℓ hℓ
  have hsub : lineR w ⊆ centerCube Y := by
    rw [hcenter]
    exact subset_biUnion_of_mem id hℓ
  have hw0 : shiftTopR w 0 ∈ centerCube Y :=
    hsub (mem_image.mpr ⟨0, mem_range.mpr hr.pos, rfl⟩)
  have hw : lowR w = 0 := by
    have h := (low_eq_zero_of_mem_centerCube hw0).2.2
    rwa [lowR_shiftTopR hr.pos w hr.pos] at h
  exact sum_R_line_phase_eq_zero hr hR hw

/-! ## 4. 局部块统一形（note-221 §1 入口版） -/

/-- P 臂立方内入口：对角 `|armP|/N`、off-diagonal `-a₀/N`
（消费 60B2 `entry_armP_of_uniform` + ProjData 行常数）。 -/
theorem entry_armP_cube {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) :
    entry X (armP Y) x z =
      if topP x = topP z then ((armP Y).card : ℂ) / (X.card : ℂ)
      else (X.card : ℂ)⁻¹ *
        (-(SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℂ)) := by
  by_cases h : topP x = topP z
  · rw [if_pos h]
    have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
      hqr hs hY.1
    have hrow := hproj.2.2.2.2.1 (ind {z}) x z hP hQ hR h
    show proj X (armP Y) (ind {z}) x = _
    rw [hrow]
    exact SquareBatch58B2.entry_diag hz
  · rw [if_neg h]
    exact SquareBatch60B2.entry_armP_of_uniform hp hq hr huni hz
      hP hQ hR h

/-- Q 臂立方内入口。 -/
theorem entry_armQ_cube {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) :
    entry X (armQ Y) x z =
      if topQ x = topQ z then ((armQ Y).card : ℂ) / (X.card : ℂ)
      else (X.card : ℂ)⁻¹ *
        (-(SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ)) := by
  by_cases h : topQ x = topQ z
  · rw [if_pos h]
    have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
      hqr hs hY.1
    have hrow := hproj.2.2.2.2.2.1 (ind {z}) x z hP hQ hR h
    show proj X (armQ Y) (ind {z}) x = _
    rw [hrow]
    exact SquareBatch58B2.entry_diag hz
  · rw [if_neg h]
    exact SquareBatch60B2.entry_armQ_of_uniform hp hq hr huni hz
      hP hQ hR h

/-- R 臂立方内入口。 -/
theorem entry_armR_cube {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) :
    entry X (armR Y) x z =
      if topR x = topR z then ((armR Y).card : ℂ) / (X.card : ℂ)
      else (X.card : ℂ)⁻¹ *
        (-(SquareStar.aCount (Y.image SquareStar.ePt) 2 : ℂ)) := by
  by_cases h : topR x = topR z
  · rw [if_pos h]
    have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
      hqr hs hY.1
    have hrow := hproj.2.2.2.2.2.2.1 (ind {z}) x z hP hQ hR h
    show proj X (armR Y) (ind {z}) x = _
    rw [hrow]
    exact SquareBatch58B2.entry_diag hz
  · rw [if_neg h]
    exact SquareBatch60B2.entry_armR_of_uniform hp hq hr huni hz
      hP hQ hR h

/-- 中心块立方内入口恒为 `center/N`（`β_D J` 的中心部分）。 -/
theorem entry_centerCube_cube {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) :
    entry X (centerCube Y) x z =
      ((centerCube Y).card : ℂ) / (X.card : ℂ) := by
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq hpr
    hqr hs hY
  have hrow := hproj.2.2.2.2.2.2.2 (ind {z}) x z hP hQ hR
  show proj X (centerCube Y) (ind {z}) x = _
  rw [hrow]
  exact SquareBatch58B2.entry_diag hz

/-! ## 5. inactive P/Q selected（54B 置换搬运） -/

/-- inactive P selected（中心相位消失支）：经 `rotate` 把
`selected_P_R` 搬运到 P 轴，结论臂为原 Q 臂（54B 逐项核对
的 `armP_image_rotate` / `proj_image_perm` 真消费）。 -/
theorem selected_Q_P {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hPu : lowP x ≠ lowP u) (hPuv : lowP u = lowP v)
    (htopQ : topQ u ≠ topQ v) (htopR : topR u ≠ topR v)
    (hC : centerPhase (Y.image rotate) (rotate x) (rotate u) = 0) :
    proj X (armQ Y) (ind {u}) x = proj X (armQ Y) (ind {v}) x := by
  have h := selected_P_R (p := q) (q := r) (r := p) hq hr hp hqr
    (Ne.symm hpq) (Ne.symm hpr) (spectralPair_rotate hs)
    (SquareBatch54B.lowStar_image_rotate hY)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨u, hu, rfl⟩)
    (mem_image.mpr ⟨v, hv, rfl⟩) hQu hQv hRu hRv hPu hPuv htopQ
    htopR (Or.inr (Or.inr hC))
  rw [SquareBatch54B.armP_image_rotate] at h
  have e1 := SquareBatch54B.proj_image_perm rotate_injective
    productChar_rotate (X := X) (A := armQ Y) (u := u) (x := x)
  have e2 := SquareBatch54B.proj_image_perm rotate_injective
    productChar_rotate (X := X) (A := armQ Y) (u := v) (x := x)
  rw [← e1, ← e2]
  exact h

/-- inactive Q selected（中心相位消失支）：经 `swap23` 搬运，
结论臂为原 P 臂。 -/
theorem selected_P_Q {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hRu : lowR x = lowR u) (hRv : lowR x = lowR v)
    (hQu : lowQ x ≠ lowQ u) (hQuv : lowQ u = lowQ v)
    (htopP : topP u ≠ topP v) (htopR : topR u ≠ topR v)
    (hC : centerPhase (Y.image swap23) (swap23 x) (swap23 u) = 0) :
    proj X (armP Y) (ind {u}) x = proj X (armP Y) (ind {v}) x := by
  have h := selected_P_R (p := p) (q := r) (r := q) hp hr hq hpr
    hpq (Ne.symm hqr) (spectralPair_swap23 hs)
    (SquareBatch54B.lowStar_image_swap23 hY)
    (mem_image.mpr ⟨x, hx, rfl⟩) (mem_image.mpr ⟨u, hu, rfl⟩)
    (mem_image.mpr ⟨v, hv, rfl⟩) hPu hPv hRu hRv hQu hQuv htopP
    htopR (Or.inr (Or.inr hC))
  rw [SquareBatch54B.armP_image_swap23] at h
  have e1 := SquareBatch54B.proj_image_perm swap23_injective
    productChar_swap23 (X := X) (A := armP Y) (u := u) (x := x)
  have e2 := SquareBatch54B.proj_image_perm swap23_injective
    productChar_swap23 (X := X) (A := armP Y) (u := v) (x := x)
  rw [← e1, ← e2]
  exact h

/-! ## 6. 含 2 真调用例与验收 -/

/-- 例（含 `(2,3,5)`）：selected 精确范围真调用。 -/
theorem example_selected_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq 2 3 5} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (htopP : topP u ≠ topP v) (htopQ : topQ u ≠ topQ v)
    (hC : centerPhase Y x u = 0) :
    entry X (armP Y) x u = entry X (armP Y) x v :=
  selected_P_R (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY hx hu hv
    hPu hPv hQu hQv hRu hRuv htopP htopQ (Or.inr (Or.inr hC))

/-- 例（含 `(2,3,5)`）：常顶 R 二分（中心相位消失支）真调用。 -/
theorem example_dichotomy_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcenter : 0 < (centerCube Y).card)
    {c m : Sq 2 3 5} (hc : c ∈ X) (hm : m ∈ X) (hcm : c ≠ m)
    (hlowP : lowP c = lowP m) (hlowQ : lowQ c = lowQ m)
    (hlowR : lowR c = lowR m) (htopR : topR c = topR m)
    (htopP : topP c ≠ topP m) (htopQ : topQ c ≠ topQ m)
    (hC : ∀ x ∈ X, lowP x = lowP c → lowQ x = lowQ c →
      lowR x ≠ lowR c → centerPhase Y x c = 0)
    (hmate : ∀ x ∈ X, lowP x = lowP c → lowR x = lowR c →
      lowQ x = lowQ c → x = c ∨ x = m) :
    (1 / 2 ≤ ((armP Y).card : ℝ) / (X.card : ℝ) ∨
      1 / 2 ≤ ((armQ Y).card : ℝ) / (X.card : ℝ)) ∧
    ((armR Y).card : ℝ) / (X.card : ℝ) < 1 / 2 ∧
    ((centerCube Y).card : ℝ) / (X.card : ℝ) < 1 / 2 :=
  (dichotomy_of_centerPhase_vanishing_R (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY
    hcenter hc hm hcm hlowP hlowQ hlowR htopR htopP htopQ hC
    hmate).2

/-- 例（含 `(2,3,5)`）：局部块入口真调用。 -/
theorem example_entry_armP_cube_235 {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {x z : Sq 2 3 5} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z)
    (hR : lowR x = lowR z) (htop : topP x ≠ topP z) :
    entry X (armP Y) x z = (X.card : ℂ)⁻¹ *
      (-(SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℂ)) := by
  rw [entry_armP_cube (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY huni hz hP hQ
    hR, if_neg htop]

#check @separation_center_R
#check @selected_defect_R
#check @selected_P_R
#check @dichotomy_of_centerPhase_vanishing_R
#check @centerPhase_eq_zero_of_R_lines
#check @entry_armP_cube
#check @entry_armQ_cube
#check @entry_armR_cube
#check @entry_centerCube_cube
#check @selected_Q_P
#check @selected_P_Q
#check @example_selected_235
#check @example_dichotomy_235
#check @example_entry_armP_cube_235

#print axioms separation_center_R
#print axioms selected_defect_R
#print axioms selected_P_R
#print axioms dichotomy_of_centerPhase_vanishing_R
#print axioms centerPhase_eq_zero_of_R_lines
#print axioms entry_armP_cube
#print axioms entry_armQ_cube
#print axioms entry_armR_cube
#print axioms entry_centerCube_cube
#print axioms selected_Q_P
#print axioms selected_P_Q
#print axioms example_selected_235
#print axioms example_dichotomy_235
#print axioms example_entry_armP_cube_235

end PaqBRC.SquareBatch61B4
