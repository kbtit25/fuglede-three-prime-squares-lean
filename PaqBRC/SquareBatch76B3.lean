module

public import PaqBRC.SquareBatch75B7

@[expose] public section

/-!
# 三平方 batch76 线 B3：note-221 TwoType 前半

消费 75B7 palette/offblock/inactive zero 与算术。
本文件（公共 P 轴，对型 `01+02`）：
1. 单坐标源臂入口公式（Q 边 / R 边）：`entry absP`
   为 `ζ_p` 多项式、系数在互素分圆域 `Q(ζ_q)` /
   `Q(ζ_r)`；镜像 `absQ`（R 边）、`absR`（Q 边）。
2. 互素场系数分离（消费 `coeff_eq_of_prime_sum`）：
   多项式值落入互素分圆域 ⇒ 非中心系数全相等。
3. 跨型耦合消失：PR 型零和沿 Q 边到 PQ 立方的
   `Q_P` 耦合为零（分离 + incoming 常数性），总和
   给 `Q_R` 耦合亦零；R 边镜像。
4. 同型零和边耦合公式与 palette 匹配（binary
   无序交换单独登记）。
5. local full cube：λ 路由与满立方/中心零二分。
6. 线限制源标签块因子化与迹；秩 = 迹 = 源标签数
   的 Fourier minor 接口与 B1 登记（不假设）。

无新 supply Prop、无 sorry、不改历史定义。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76B3

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks)
open PaqBRC.SquareBatch63B4 (cubeVec applyVec)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 相位分解与单坐标源臂入口公式 -/

/-- `χ_n(↑(n*t)) = ζ_n^t`。 -/
theorem stdAddChar_natCast_mul_prime {n : ℕ} [NeZero n] (t : ℕ) :
    ZMod.stdAddChar ((n * t : ℕ) : ZMod (n ^ 2)) =
      (ZMod.stdAddChar (1 : ZMod n)) ^ t := by
  rw [stdAddChar_natCast_pow, pow_mul, zeta_sq_pow]

/-- 单坐标相位：`χ_p((Δlow + pΔtop)(lowy + p topy))`
在 `Δlow = 0` 时只依赖 `Δtop * lowy`（顶位差 ×
源低位），在 `lowy = 0` 时只依赖 `Δlow * topy`。 -/
theorem stdAddChar_coord_mul {n : ℕ} [NeZero n]
    (dl dt ly ty : ℕ) :
    ZMod.stdAddChar
        (((dl + n * dt : ℕ) : ZMod (n ^ 2)) *
          ((ly + n * ty : ℕ) : ZMod (n ^ 2))) =
      ZMod.stdAddChar ((dl * ly : ℕ) : ZMod (n ^ 2)) *
        (ZMod.stdAddChar (1 : ZMod n)) ^ (dl * ty + dt * ly) := by
  have hn2 : ((n : ZMod (n ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcast : ((dl + n * dt : ℕ) : ZMod (n ^ 2)) *
        ((ly + n * ty : ℕ) : ZMod (n ^ 2)) =
      ((dl * ly + n * (dl * ty + dt * ly) : ℕ) : ZMod (n ^ 2)) := by
    push_cast
    linear_combination (dt * ty : ZMod (n ^ 2)) * hn2
  rw [hcast, Nat.cast_add, AddChar.map_add_eq_mul]
  congr 1
  exact stdAddChar_natCast_mul_prime _

/-- 低位相同时坐标相位只依赖顶位差与源低位。 -/
theorem char_sub_mul_low_eq {n : ℕ} [NeZero n]
    {l tx tz ly ty : ℕ} (htz : tz < n) :
    ZMod.stdAddChar
        ((((l + n * tx : ℕ) : ZMod (n ^ 2)) -
          ((l + n * tz : ℕ) : ZMod (n ^ 2))) *
        ((ly + n * ty : ℕ) : ZMod (n ^ 2))) =
      (ZMod.stdAddChar (1 : ZMod n) ^ (tx + n - tz)) ^ ly := by
  have hn2 : ((n : ZMod (n ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hdiff : ((l + n * tx : ℕ) : ZMod (n ^ 2)) -
        ((l + n * tz : ℕ) : ZMod (n ^ 2)) =
      ((n * (tx + n - tz) : ℕ) : ZMod (n ^ 2)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : tz ≤ tx + n),
      Nat.cast_add]
    push_cast
    linear_combination -hn2
  rw [hdiff]
  have h := stdAddChar_coord_mul (n := n) 0 (tx + n - tz) ly ty
  simpa [pow_mul] using h

/-- 源低位为零时坐标相位只依赖低位差与源顶位。 -/
theorem char_sub_mul_src_low_zero {n : ℕ} [NeZero n]
    {lx lz tx tz ty : ℕ} (hlx : lx < n) (hlz : lz < n) :
    ZMod.stdAddChar
        ((((lx + n * tx : ℕ) : ZMod (n ^ 2)) -
          ((lz + n * tz : ℕ) : ZMod (n ^ 2))) *
        ((0 + n * ty : ℕ) : ZMod (n ^ 2))) =
      (ZMod.stdAddChar (1 : ZMod n) ^ (lx + n - lz)) ^ ty := by
  have hn2 : ((n : ZMod (n ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hprod : (((lx + n * tx : ℕ) : ZMod (n ^ 2)) -
        ((lz + n * tz : ℕ) : ZMod (n ^ 2))) *
        ((0 + n * ty : ℕ) : ZMod (n ^ 2)) =
      ((n * (ty * (lx + n - lz)) : ℕ) : ZMod (n ^ 2)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : lz ≤ lx + n),
      Nat.cast_add]
    push_cast
    linear_combination (ty * (tx - tz - 1) : ZMod (n ^ 2)) * hn2
  rw [hprod, stdAddChar_natCast_mul_prime, ← pow_mul, mul_comm ty, pow_mul]

/-- 入口相位三坐标分解。 -/
theorem productChar_phase (x z y : Sq p q r) :
    productChar x y * star (productChar z y) =
      ZMod.stdAddChar ((x.1 - z.1) * y.1) *
        ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) *
        ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) := by
  rw [mul_comm, star_productChar_mul]
  rfl

theorem phaseP_of_lowP_eq {x z y : Sq p q r}
    (h : lowP x = lowP z) :
    ZMod.stdAddChar ((x.1 - z.1) * y.1) =
      (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^
        lowP y := by
  rw [coordP_eq_cast x, coordP_eq_cast z, coordP_eq_cast y, ← h]
  exact char_sub_mul_low_eq (n := p) (topP_lt (Nat.pos_of_ne_zero (NeZero.ne p)) z)

theorem phaseP_of_lowP_y_zero {x z y : Sq p q r}
    (hy : lowP y = 0) :
    ZMod.stdAddChar ((x.1 - z.1) * y.1) =
      (ZMod.stdAddChar (1 : ZMod p) ^ (lowP x + p - lowP z)) ^
        topP y := by
  rw [coordP_eq_cast x, coordP_eq_cast z, coordP_eq_cast y, hy]
  exact char_sub_mul_src_low_zero (n := p) (lowP_lt (Nat.pos_of_ne_zero (NeZero.ne p)) x) (lowP_lt (Nat.pos_of_ne_zero (NeZero.ne p)) z)

theorem phaseQ_of_lowQ_eq {x z y : Sq p q r}
    (h : lowQ x = lowQ z) :
    ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) =
      (ZMod.stdAddChar (1 : ZMod q) ^ (topQ x + q - topQ z)) ^
        lowQ y := by
  rw [coordQ_eq_cast x, coordQ_eq_cast z, coordQ_eq_cast y, ← h]
  exact char_sub_mul_low_eq (n := q) (topQ_lt (Nat.pos_of_ne_zero (NeZero.ne q)) z)

theorem phaseQ_of_lowQ_y_zero {x z y : Sq p q r}
    (hy : lowQ y = 0) :
    ZMod.stdAddChar ((x.2.1 - z.2.1) * y.2.1) =
      (ZMod.stdAddChar (1 : ZMod q) ^ (lowQ x + q - lowQ z)) ^
        topQ y := by
  rw [coordQ_eq_cast x, coordQ_eq_cast z, coordQ_eq_cast y, hy]
  exact char_sub_mul_src_low_zero (n := q) (lowQ_lt (Nat.pos_of_ne_zero (NeZero.ne q)) x) (lowQ_lt (Nat.pos_of_ne_zero (NeZero.ne q)) z)

theorem phaseR_of_lowR_eq {x z y : Sq p q r}
    (h : lowR x = lowR z) :
    ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) =
      (ZMod.stdAddChar (1 : ZMod r) ^ (topR x + r - topR z)) ^
        lowR y := by
  rw [coordR_eq_cast x, coordR_eq_cast z, coordR_eq_cast y, ← h]
  exact char_sub_mul_low_eq (n := r) (topR_lt (Nat.pos_of_ne_zero (NeZero.ne r)) z)

theorem phaseR_of_lowR_y_zero {x z y : Sq p q r}
    (hy : lowR y = 0) :
    ZMod.stdAddChar ((x.2.2 - z.2.2) * y.2.2) =
      (ZMod.stdAddChar (1 : ZMod r) ^ (lowR x + r - lowR z)) ^
        topR y := by
  rw [coordR_eq_cast x, coordR_eq_cast z, coordR_eq_cast y, hy]
  exact char_sub_mul_src_low_zero (n := r) (lowR_lt (Nat.pos_of_ne_zero (NeZero.ne r)) x) (lowR_lt (Nat.pos_of_ne_zero (NeZero.ne r)) z)

/-! ## §2 系数与单坐标入口公式 -/

/-- Q 边 `absP` 系数：`i ≥ 1` 为源 `lowP = i` 纤维的
`ζ_q` 顶位和，`i = 0` 为吸收中心和。 -/
noncomputable def coeffPQ (Y cP : Finset (Sq p q r))
    (d i : ℕ) : ℂ :=
  if i = 0 then
    ∑ y ∈ cP, (ZMod.stdAddChar (1 : ZMod q) ^ d) ^ topQ y
  else
    ∑ y ∈ (armP Y).filter (fun y => lowP y = i),
      (ZMod.stdAddChar (1 : ZMod q) ^ d) ^ topQ y

/-- R 边 `absP` 系数（`ζ_r` 版）。 -/
noncomputable def coeffPR (Y cP : Finset (Sq p q r))
    (d i : ℕ) : ℂ :=
  if i = 0 then
    ∑ y ∈ cP, (ZMod.stdAddChar (1 : ZMod r) ^ d) ^ topR y
  else
    ∑ y ∈ (armP Y).filter (fun y => lowP y = i),
      (ZMod.stdAddChar (1 : ZMod r) ^ d) ^ topR y

/-- R 边 `absQ` 系数。 -/
noncomputable def coeffQR (Y cQ : Finset (Sq p q r))
    (d i : ℕ) : ℂ :=
  if i = 0 then
    ∑ y ∈ cQ, (ZMod.stdAddChar (1 : ZMod r) ^ d) ^ topR y
  else
    ∑ y ∈ (armQ Y).filter (fun y => lowQ y = i),
      (ZMod.stdAddChar (1 : ZMod r) ^ d) ^ topR y

/-- Q 边 `absR` 系数。 -/
noncomputable def coeffRQ (Y cR : Finset (Sq p q r))
    (d i : ℕ) : ℂ :=
  if i = 0 then
    ∑ y ∈ cR, (ZMod.stdAddChar (1 : ZMod q) ^ d) ^ topQ y
  else
    ∑ y ∈ (armR Y).filter (fun y => lowR y = i),
      (ZMod.stdAddChar (1 : ZMod q) ^ d) ^ topQ y

/-- 系数落在含 `ζ_q` 的分圆域（`q ∣ H`）。 -/
theorem coeffPQ_mem {Y cP : Finset (Sq p q r)} {H : ℕ}
    [NeZero H] (hdvd : q ∣ H) (d i : ℕ) :
    coeffPQ Y cP d i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have hζ : ZMod.stdAddChar (1 : ZMod q) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
    CoarseChar.memField hdvd 1
  unfold coeffPQ
  split <;> apply sum_mem <;> intro y _ <;>
    exact pow_mem (pow_mem hζ d) _

theorem coeffPR_mem {Y cP : Finset (Sq p q r)} {H : ℕ}
    [NeZero H] (hdvd : r ∣ H) (d i : ℕ) :
    coeffPR Y cP d i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have hζ : ZMod.stdAddChar (1 : ZMod r) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
    CoarseChar.memField hdvd 1
  unfold coeffPR
  split <;> apply sum_mem <;> intro y _ <;>
    exact pow_mem (pow_mem hζ d) _

theorem coeffQR_mem {Y cQ : Finset (Sq p q r)} {H : ℕ}
    [NeZero H] (hdvd : r ∣ H) (d i : ℕ) :
    coeffQR Y cQ d i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have hζ : ZMod.stdAddChar (1 : ZMod r) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
    CoarseChar.memField hdvd 1
  unfold coeffQR
  split <;> apply sum_mem <;> intro y _ <;>
    exact pow_mem (pow_mem hζ d) _

theorem coeffRQ_mem {Y cR : Finset (Sq p q r)} {H : ℕ}
    [NeZero H] (hdvd : q ∣ H) (d i : ℕ) :
    coeffRQ Y cR d i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have hζ : ZMod.stdAddChar (1 : ZMod q) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
    CoarseChar.memField hdvd 1
  unfold coeffRQ
  split <;> apply sum_mem <;> intro y _ <;>
    exact pow_mem (pow_mem hζ d) _

/-- 中心点低位全零。 -/
theorem lows_eq_zero_of_mem_center {Y : Finset (Sq p q r)}
    {y : Sq p q r} (hy : y ∈ centerCube Y) :
    lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = 0 := by
  simp only [centerCube, cube, mem_filter] at hy
  exact hy.2

/-- **Q 边 `absP` 单坐标入口公式**：`ζ_p` 多项式、
系数 `coeffPQ` 在 `Q(ζ_q)`。 -/
theorem entry_absP_Qedge {X Y cP : Finset (Sq p q r)}
    (hcP : cP ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) :
    entry X (absP Y cP) x z = (X.card : ℂ)⁻¹ *
      ∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
          coeffPQ Y cP (lowQ x + q - lowQ z) i := by
  classical
  have hppos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hdisj : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm
  have hphase_arm : ∀ y ∈ armP Y,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^
            lowP y *
          (ZMod.stdAddChar (1 : ZMod q) ^
            (lowQ x + q - lowQ z)) ^ topQ y := by
    intro y hy
    obtain ⟨-, hyQ, hyR, -⟩ := mem_filter.mp hy
    rw [productChar_phase, phaseP_of_lowP_eq hP,
      phaseQ_of_lowQ_y_zero hyQ, phaseR_of_lowR_eq hR, hyR,
      pow_zero, mul_one]
  have hphase_c : ∀ y ∈ cP,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod q) ^
          (lowQ x + q - lowQ z)) ^ topQ y := by
    intro y hy
    obtain ⟨hyP, hyQ, hyR⟩ := lows_eq_zero_of_mem_center (hcP hy)
    rw [productChar_phase, phaseP_of_lowP_eq hP, hyP, pow_zero,
      one_mul, phaseQ_of_lowQ_y_zero hyQ, phaseR_of_lowR_eq hR,
      hyR, pow_zero, mul_one]
  have hgroup : ∑ y ∈ armP Y,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^
            lowP y *
          (ZMod.stdAddChar (1 : ZMod q) ^
            (lowQ x + q - lowQ z)) ^ topQ y =
      ∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
          ∑ y ∈ (armP Y).filter (fun y => lowP y = i),
            (ZMod.stdAddChar (1 : ZMod q) ^
              (lowQ x + q - lowQ z)) ^ topQ y := by
    rw [← sum_fiberwise_of_maps_to (s := armP Y) (t := range p)
      (g := lowP)
      (fun y _ => mem_range.mpr (lowP_lt hppos y))]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  have hcoeff : ∀ i ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
          coeffPQ Y cP (lowQ x + q - lowQ z) i =
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
            ∑ y ∈ (armP Y).filter (fun y => lowP y = i),
              (ZMod.stdAddChar (1 : ZMod q) ^
                (lowQ x + q - lowQ z)) ^ topQ y +
          (if i = 0 then
            ∑ y ∈ cP, (ZMod.stdAddChar (1 : ZMod q) ^
              (lowQ x + q - lowQ z)) ^ topQ y else 0) := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      have hempty : (armP Y).filter (fun y => lowP y = 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro y hy
        obtain ⟨-, -, -, hyP⟩ := mem_filter.mp hy
        exact hyP
      simp [coeffPQ, hempty]
    · simp [coeffPQ, hi]
  show entry X (armP Y ∪ cP) x z = _
  rw [SquareBatch62B4.entry_union_disjoint hdisj,
    SquareBatch58B2.entry_formula hz,
    SquareBatch58B2.entry_formula hz,
    sum_congr rfl hphase_arm, sum_congr rfl hphase_c, hgroup,
    sum_congr rfl hcoeff, sum_add_distrib,
    Finset.sum_ite_eq' (range p) 0
      (fun _ => ∑ y ∈ cP, (ZMod.stdAddChar (1 : ZMod q) ^
        (lowQ x + q - lowQ z)) ^ topQ y),
    if_pos (mem_range.mpr hppos)]
  ring

/-- **R 边 `absP` 单坐标入口公式**（系数在 `Q(ζ_r)`）。 -/
theorem entry_absP_Redge {X Y cP : Finset (Sq p q r)}
    (hcP : cP ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    entry X (absP Y cP) x z = (X.card : ℂ)⁻¹ *
      ∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
          coeffPR Y cP (lowR x + r - lowR z) i := by
  classical
  have hppos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hdisj : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm
  have hphase_arm : ∀ y ∈ armP Y,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^
            lowP y *
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ topR y := by
    intro y hy
    obtain ⟨-, hyQ, hyR, -⟩ := mem_filter.mp hy
    rw [productChar_phase, phaseP_of_lowP_eq hP,
      phaseQ_of_lowQ_eq hQ, hyQ, pow_zero, mul_one,
      phaseR_of_lowR_y_zero hyR]
  have hphase_c : ∀ y ∈ cP,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod r) ^
          (lowR x + r - lowR z)) ^ topR y := by
    intro y hy
    obtain ⟨hyP, hyQ, hyR⟩ := lows_eq_zero_of_mem_center (hcP hy)
    rw [productChar_phase, phaseP_of_lowP_eq hP, phaseQ_of_lowQ_eq hQ,
      phaseR_of_lowR_y_zero hyR, hyP, hyQ]; simp only [pow_zero, one_mul]
  have hgroup : ∑ y ∈ armP Y,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^
            lowP y *
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ topR y =
      ∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
          ∑ y ∈ (armP Y).filter (fun y => lowP y = i),
            (ZMod.stdAddChar (1 : ZMod r) ^
              (lowR x + r - lowR z)) ^ topR y := by
    rw [← sum_fiberwise_of_maps_to (s := armP Y) (t := range p)
      (g := lowP)
      (fun y _ => mem_range.mpr (lowP_lt hppos y))]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  have hcoeff : ∀ i ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
          coeffPR Y cP (lowR x + r - lowR z) i =
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP x + p - topP z)) ^ i *
            ∑ y ∈ (armP Y).filter (fun y => lowP y = i),
              (ZMod.stdAddChar (1 : ZMod r) ^
                (lowR x + r - lowR z)) ^ topR y +
          (if i = 0 then
            ∑ y ∈ cP, (ZMod.stdAddChar (1 : ZMod r) ^
              (lowR x + r - lowR z)) ^ topR y else 0) := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      have hempty : (armP Y).filter (fun y => lowP y = 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro y hy
        obtain ⟨-, -, -, hyP⟩ := mem_filter.mp hy
        exact hyP
      simp [coeffPR, hempty]
    · simp [coeffPR, hi]
  show entry X (armP Y ∪ cP) x z = _
  rw [SquareBatch62B4.entry_union_disjoint hdisj,
    SquareBatch58B2.entry_formula hz,
    SquareBatch58B2.entry_formula hz,
    sum_congr rfl hphase_arm, sum_congr rfl hphase_c, hgroup,
    sum_congr rfl hcoeff, sum_add_distrib,
    Finset.sum_ite_eq' (range p) 0
      (fun _ => ∑ y ∈ cP, (ZMod.stdAddChar (1 : ZMod r) ^
        (lowR x + r - lowR z)) ^ topR y),
    if_pos (mem_range.mpr hppos)]
  ring

/-- **R 边 `absQ` 单坐标入口公式**（系数在 `Q(ζ_r)`）。 -/
theorem entry_absQ_Redge {X Y cQ : Finset (Sq p q r)}
    (hcQ : cQ ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    entry X (absQ Y cQ) x z = (X.card : ℂ)⁻¹ *
      ∑ i ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q) ^ (topQ x + q - topQ z)) ^ i *
          coeffQR Y cQ (lowR x + r - lowR z) i := by
  classical
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdisj : Disjoint (armQ Y) cQ :=
    Disjoint.mono (le_refl _) hcQ
      SquareBatch11C.disjoint_center_armQ.symm
  have hphase_arm : ∀ y ∈ armQ Y,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod q) ^ (topQ x + q - topQ z)) ^
            lowQ y *
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ topR y := by
    intro y hy
    obtain ⟨-, hyP, hyR, -⟩ := mem_filter.mp hy
    rw [productChar_phase, phaseP_of_lowP_eq hP, hyP, pow_zero,
      one_mul, phaseQ_of_lowQ_eq hQ, phaseR_of_lowR_y_zero hyR]
  have hphase_c : ∀ y ∈ cQ,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod r) ^
          (lowR x + r - lowR z)) ^ topR y := by
    intro y hy
    obtain ⟨hyP, hyQ, hyR⟩ := lows_eq_zero_of_mem_center (hcQ hy)
    rw [productChar_phase, phaseP_of_lowP_eq hP, phaseQ_of_lowQ_eq hQ,
      phaseR_of_lowR_y_zero hyR, hyP, hyQ]; simp only [pow_zero, one_mul]
  have hgroup : ∑ y ∈ armQ Y,
        (ZMod.stdAddChar (1 : ZMod q) ^ (topQ x + q - topQ z)) ^
            lowQ y *
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ topR y =
      ∑ i ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q) ^ (topQ x + q - topQ z)) ^ i *
          ∑ y ∈ (armQ Y).filter (fun y => lowQ y = i),
            (ZMod.stdAddChar (1 : ZMod r) ^
              (lowR x + r - lowR z)) ^ topR y := by
    rw [← sum_fiberwise_of_maps_to (s := armQ Y) (t := range q)
      (g := lowQ)
      (fun y _ => mem_range.mpr (lowQ_lt hqpos y))]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  have hcoeff : ∀ i ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ (topQ x + q - topQ z)) ^ i *
          coeffQR Y cQ (lowR x + r - lowR z) i =
        (ZMod.stdAddChar (1 : ZMod q) ^ (topQ x + q - topQ z)) ^ i *
            ∑ y ∈ (armQ Y).filter (fun y => lowQ y = i),
              (ZMod.stdAddChar (1 : ZMod r) ^
                (lowR x + r - lowR z)) ^ topR y +
          (if i = 0 then
            ∑ y ∈ cQ, (ZMod.stdAddChar (1 : ZMod r) ^
              (lowR x + r - lowR z)) ^ topR y else 0) := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      have hempty : (armQ Y).filter (fun y => lowQ y = 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro y hy
        obtain ⟨-, -, -, hyQ⟩ := mem_filter.mp hy
        exact hyQ
      simp [coeffQR, hempty]
    · simp [coeffQR, hi]
  show entry X (armQ Y ∪ cQ) x z = _
  rw [SquareBatch62B4.entry_union_disjoint hdisj,
    SquareBatch58B2.entry_formula hz,
    SquareBatch58B2.entry_formula hz,
    sum_congr rfl hphase_arm, sum_congr rfl hphase_c, hgroup,
    sum_congr rfl hcoeff, sum_add_distrib,
    Finset.sum_ite_eq' (range q) 0
      (fun _ => ∑ y ∈ cQ, (ZMod.stdAddChar (1 : ZMod r) ^
        (lowR x + r - lowR z)) ^ topR y),
    if_pos (mem_range.mpr hqpos)]
  ring

/-- **Q 边 `absR` 单坐标入口公式**（系数在 `Q(ζ_q)`）。 -/
theorem entry_absR_Qedge {X Y cR : Finset (Sq p q r)}
    (hcR : cR ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) :
    entry X (absR Y cR) x z = (X.card : ℂ)⁻¹ *
      ∑ i ∈ range r,
        (ZMod.stdAddChar (1 : ZMod r) ^ (topR x + r - topR z)) ^ i *
          coeffRQ Y cR (lowQ x + q - lowQ z) i := by
  classical
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hdisj : Disjoint (armR Y) cR :=
    Disjoint.mono (le_refl _) hcR
      SquareBatch11C.disjoint_center_armR.symm
  have hphase_arm : ∀ y ∈ armR Y,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod r) ^ (topR x + r - topR z)) ^
            lowR y *
          (ZMod.stdAddChar (1 : ZMod q) ^
            (lowQ x + q - lowQ z)) ^ topQ y := by
    intro y hy
    obtain ⟨-, hyP, hyQ, -⟩ := mem_filter.mp hy
    rw [productChar_phase, phaseP_of_lowP_eq hP, hyP, pow_zero,
      one_mul, phaseQ_of_lowQ_y_zero hyQ, phaseR_of_lowR_eq hR,
      mul_comm]
  have hphase_c : ∀ y ∈ cR,
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod q) ^
          (lowQ x + q - lowQ z)) ^ topQ y := by
    intro y hy
    obtain ⟨hyP, hyQ, hyR⟩ := lows_eq_zero_of_mem_center (hcR hy)
    rw [productChar_phase, phaseP_of_lowP_eq hP, hyP, pow_zero,
      one_mul, phaseQ_of_lowQ_y_zero hyQ, phaseR_of_lowR_eq hR,
      hyR, pow_zero, mul_one]
  have hgroup : ∑ y ∈ armR Y,
        (ZMod.stdAddChar (1 : ZMod r) ^ (topR x + r - topR z)) ^
            lowR y *
          (ZMod.stdAddChar (1 : ZMod q) ^
            (lowQ x + q - lowQ z)) ^ topQ y =
      ∑ i ∈ range r,
        (ZMod.stdAddChar (1 : ZMod r) ^ (topR x + r - topR z)) ^ i *
          ∑ y ∈ (armR Y).filter (fun y => lowR y = i),
            (ZMod.stdAddChar (1 : ZMod q) ^
              (lowQ x + q - lowQ z)) ^ topQ y := by
    rw [← sum_fiberwise_of_maps_to (s := armR Y) (t := range r)
      (g := lowR)
      (fun y _ => mem_range.mpr (lowR_lt hrpos y))]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  have hcoeff : ∀ i ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ (topR x + r - topR z)) ^ i *
          coeffRQ Y cR (lowQ x + q - lowQ z) i =
        (ZMod.stdAddChar (1 : ZMod r) ^ (topR x + r - topR z)) ^ i *
            ∑ y ∈ (armR Y).filter (fun y => lowR y = i),
              (ZMod.stdAddChar (1 : ZMod q) ^
                (lowQ x + q - lowQ z)) ^ topQ y +
          (if i = 0 then
            ∑ y ∈ cR, (ZMod.stdAddChar (1 : ZMod q) ^
              (lowQ x + q - lowQ z)) ^ topQ y else 0) := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      have hempty : (armR Y).filter (fun y => lowR y = 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro y hy
        obtain ⟨-, -, -, hyR⟩ := mem_filter.mp hy
        exact hyR
      simp [coeffRQ, hempty]
    · simp [coeffRQ, hi]
  show entry X (armR Y ∪ cR) x z = _
  rw [SquareBatch62B4.entry_union_disjoint hdisj,
    SquareBatch58B2.entry_formula hz,
    SquareBatch58B2.entry_formula hz,
    sum_congr rfl hphase_arm, sum_congr rfl hphase_c, hgroup,
    sum_congr rfl hcoeff, sum_add_distrib,
    Finset.sum_ite_eq' (range r) 0
      (fun _ => ∑ y ∈ cR, (ZMod.stdAddChar (1 : ZMod q) ^
        (lowQ x + q - lowQ z)) ^ topQ y),
    if_pos (mem_range.mpr hrpos)]
  ring

/-! ## §3 入口值分圆域成员 -/

theorem entry_absP_Qedge_mem {X Y cP : Finset (Sq p q r)}
    {H : ℕ} [NeZero H] (hpH : p ∣ H) (hqH : q ∣ H)
    (hcP : cP ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) :
    entry X (absP Y cP) x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  rw [entry_absP_Qedge hcP hz hP hR]
  apply mul_mem (inv_mem (natCast_mem _ _))
  apply sum_mem
  intro i _
  exact mul_mem
    (pow_mem (pow_mem (CoarseChar.memField hpH 1) _) _)
    (coeffPQ_mem hqH _ _)

theorem entry_absP_Redge_mem {X Y cP : Finset (Sq p q r)}
    {H : ℕ} [NeZero H] (hpH : p ∣ H) (hrH : r ∣ H)
    (hcP : cP ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    entry X (absP Y cP) x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  rw [entry_absP_Redge hcP hz hP hQ]
  apply mul_mem (inv_mem (natCast_mem _ _))
  apply sum_mem
  intro i _
  exact mul_mem
    (pow_mem (pow_mem (CoarseChar.memField hpH 1) _) _)
    (coeffPR_mem hrH _ _)

theorem entry_absQ_Redge_mem {X Y cQ : Finset (Sq p q r)}
    {H : ℕ} [NeZero H] (hqH : q ∣ H) (hrH : r ∣ H)
    (hcQ : cQ ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    entry X (absQ Y cQ) x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  rw [entry_absQ_Redge hcQ hz hP hQ]
  apply mul_mem (inv_mem (natCast_mem _ _))
  apply sum_mem
  intro i _
  exact mul_mem
    (pow_mem (pow_mem (CoarseChar.memField hqH 1) _) _)
    (coeffQR_mem hrH _ _)

theorem entry_absR_Qedge_mem {X Y cR : Finset (Sq p q r)}
    {H : ℕ} [NeZero H] (hrH : r ∣ H) (hqH : q ∣ H)
    (hcR : cR ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) :
    entry X (absR Y cR) x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  rw [entry_absR_Qedge hcR hz hP hR]
  apply mul_mem (inv_mem (natCast_mem _ _))
  apply sum_mem
  intro i _
  exact mul_mem
    (pow_mem (pow_mem (CoarseChar.memField hrH 1) _) _)
    (coeffRQ_mem hqH _ _)

/-- 本轴边 `absQ` 入口在 `Q(ζ_{q²})`。 -/
theorem entry_absQ_Qedge_mem {X Y cQ : Finset (Sq p q r)}
    (hcQ : cQ ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hR : lowR x = lowR z) :
    entry X (absQ Y cQ) x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (q ^ 2))} : Set ℂ) := by
  classical
  have hdisj : Disjoint (armQ Y) cQ :=
    Disjoint.mono (le_refl _) hcQ
      SquareBatch11C.disjoint_center_armQ.symm
  have hζq : ZMod.stdAddChar (1 : ZMod q) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q ^ 2))} : Set ℂ) :=
    CoarseChar.memField ⟨q, by ring⟩ 1
  show entry X (armQ Y ∪ cQ) x z ∈ _
  rw [SquareBatch62B4.entry_union_disjoint hdisj,
    SquareBatch58B2.entry_formula hz,
    SquareBatch58B2.entry_formula hz]
  apply add_mem <;> apply mul_mem (inv_mem (natCast_mem _ _)) <;>
    apply sum_mem <;> intro y hy
  · obtain ⟨-, hyP, hyR, -⟩ := mem_filter.mp hy
    rw [productChar_phase, phaseP_of_lowP_eq hP, hyP, pow_zero,
      one_mul, phaseR_of_lowR_eq hR, hyR, pow_zero, mul_one]
    exact CoarseChar.memField (dvd_refl _) _
  · obtain ⟨hyP, hyQ, hyR⟩ := lows_eq_zero_of_mem_center (hcQ hy)
    rw [productChar_phase, phaseP_of_lowP_eq hP, hyP, pow_zero,
      one_mul, phaseQ_of_lowQ_y_zero hyQ, phaseR_of_lowR_eq hR,
      hyR, pow_zero, mul_one]
    exact pow_mem (pow_mem hζq _) _

/-- 本轴边 `absR` 入口在 `Q(ζ_{r²})`。 -/
theorem entry_absR_Redge_mem {X Y cR : Finset (Sq p q r)}
    (hcR : cR ⊆ centerCube Y) {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    entry X (absR Y cR) x z ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (r ^ 2))} : Set ℂ) := by
  classical
  have hdisj : Disjoint (armR Y) cR :=
    Disjoint.mono (le_refl _) hcR
      SquareBatch11C.disjoint_center_armR.symm
  have hζr : ZMod.stdAddChar (1 : ZMod r) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (r ^ 2))} : Set ℂ) :=
    CoarseChar.memField ⟨r, by ring⟩ 1
  show entry X (armR Y ∪ cR) x z ∈ _
  rw [SquareBatch62B4.entry_union_disjoint hdisj,
    SquareBatch58B2.entry_formula hz,
    SquareBatch58B2.entry_formula hz]
  apply add_mem <;> apply mul_mem (inv_mem (natCast_mem _ _)) <;>
    apply sum_mem <;> intro y hy
  · obtain ⟨-, hyP, hyQ, -⟩ := mem_filter.mp hy
    rw [productChar_phase, phaseP_of_lowP_eq hP, phaseQ_of_lowQ_eq hQ,
      hyP, hyQ]; simp only [pow_zero, one_mul]
    exact CoarseChar.memField (dvd_refl _) _
  · obtain ⟨hyP, hyQ, hyR⟩ := lows_eq_zero_of_mem_center (hcR hy)
    rw [productChar_phase, phaseP_of_lowP_eq hP, phaseQ_of_lowQ_eq hQ,
      phaseR_of_lowR_y_zero hyR, hyP, hyQ]; simp only [pow_zero, one_mul]
    exact pow_mem (pow_mem hζr _) _

/-! ## §4 互素场系数分离与两值入口 -/

theorem adjoin_zeta_le_of_dvd {a H : ℕ} [NeZero a] [NeZero H]
    (h : a ∣ H) :
    IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod a)} : Set ℂ) ≤
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
  IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (CoarseChar.memField h 1))

/-- **系数分离**：`ζ_n` 多项式值落入互素分圆域
`Q(ζ_H)`、指数 `u` 不被 `n` 整除时，非中心系数
全相等（消费 `coeff_eq_of_prime_sum`）。 -/
theorem coeff_eq_of_sum_mem {n H : ℕ} [NeZero n] [NeZero H]
    (hn : n.Prime) (hcop : Nat.Coprime n H) {C : ℕ → ℂ}
    (hC : ∀ i < n, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    {u : ℕ} (hu : ¬ n ∣ u) {S : ℂ}
    (hS : S ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    (hsum : ∑ i ∈ range n,
      (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i * C i = S)
    {a b : ℕ} (ha : 1 ≤ a) (ha' : a < n)
    (hb : 1 ≤ b) (hb' : b < n) : C a = C b := by
  classical
  set C' : ℕ → ℂ := fun i => if i = 0 then C 0 - S else C i
    with hC'def
  have hz : ∑ i ∈ range n,
      (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i * C' i = 0 := by
    have hsplit : ∑ i ∈ range n,
          (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i * C' i =
        ∑ i ∈ range n,
            (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i * C i +
          ∑ i ∈ range n, (if i = 0 then -S else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · subst hi; simp [hC'def, sub_eq_add_neg]
      · simp [hC'def, hi]
    rw [hsplit, hsum, Finset.sum_ite_eq' (range n) 0 (fun _ => -S),
      if_pos (mem_range.mpr hn.pos)]
    ring
  have hC' : ∀ i < n, C' i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      simp only [hC'def, if_pos rfl]
      exact sub_mem (hC 0 hn.pos) hS
    · simp only [hC'def, if_neg h0]
      exact hC i hi
  have h := coeff_eq_of_prime_sum hn hcop C' hC' u hu hz ha' hb'
  simp only [hC'def, if_neg (by omega : a ≠ 0),
    if_neg (by omega : b ≠ 0)] at h
  exact h

/-- 系数分离后多项式两值：顶位相等 `(n-1)c`、
不等 `-c`（加中心项）。 -/
theorem sum_pow_coeff_eq {n : ℕ} [NeZero n] (hn : n.Prime)
    {C : ℕ → ℂ} {c : ℂ}
    (hc : ∀ i, 1 ≤ i → i < n → C i = c)
    {tx tz : ℕ} (htx : tx < n) (htz : tz < n) :
    ∑ i ∈ range n,
        (ZMod.stdAddChar (1 : ZMod n) ^ (tx + n - tz)) ^ i * C i =
      C 0 + (if tx = tz then ((n : ℂ) - 1) * c else -c) := by
  classical
  set u := tx + n - tz with hudef
  have hgeom : ∑ i ∈ range n,
      (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i =
      if tx = tz then (n : ℂ) else 0 := by
    by_cases h : tx = tz
    · subst h
      rw [if_pos rfl]
      have hu : u = n := by omega
      rw [hu, (CoarseChar.prim n).pow_eq_one]
      simp
    · rw [if_neg h]
      have hu1 : 1 ≤ u := by omega
      have hu2 : u < 2 * n := by omega
      have hune : u ≠ n := by
        intro he; apply h; omega
      have hndvd : ¬ n ∣ u := by
        rintro ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          push_neg at hk0
          interval_cases k <;> omega
        have hk2 : k < 2 := by
          by_contra hk0
          push_neg at hk0
          have hle := Nat.mul_le_mul_left n hk0
          omega
        interval_cases k <;> omega
      have hprim : IsPrimitiveRoot
          (ZMod.stdAddChar (1 : ZMod n) ^ u) n :=
        (CoarseChar.prim n).pow_of_coprime u
          ((hn.coprime_iff_not_dvd.mpr hndvd).symm)
      exact hprim.geom_sum_eq_zero hn.one_lt
  have hsplit : ∑ i ∈ range n,
        (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i * C i =
      C 0 + c * (∑ i ∈ range n,
        (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i - 1) := by
    have hterm : ∀ i ∈ range n,
        (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i * C i =
          c * (ZMod.stdAddChar (1 : ZMod n) ^ u) ^ i +
            (if i = 0 then C 0 - c else 0) := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; simp
      · rw [hc i (by omega) (mem_range.mp hi), if_neg h0]
        ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' (range n) 0 (fun _ => C 0 - c),
      if_pos (mem_range.mpr hn.pos)]
    ring
  rw [hsplit, hgeom]
  by_cases h : tx = tz <;> simp [h] <;> ring

/-- 立方大小 `≥ 2` 且标签单射时存在标签异于给定值
的点。 -/
theorem exists_ne_of_card_ge_two {S : Finset (Sq p q r)}
    {f : Sq p q r → ℕ} (hcard : 2 ≤ S.card)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, f u = f v → u = v) (t : ℕ) :
    ∃ x ∈ S, f x ≠ t := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  by_cases hu' : f u = t
  · refine ⟨v, hv, fun hv' => huv ?_⟩
    exact hinj u hu v hv (by rw [hu', hv'])
  · exact ⟨u, hu, hu'⟩

/-! ## §5 跨型耦合消失（§5 场交论证） -/

/-- **跨型 Q 边耦合消失**：PQ 型立方 `cube X a b c`
的点 `z` 处，PR 型邻立方 `cube X a b' c`（`b' ≠ b`）
零和向量 `w` 的 `Q_P`、`Q_R` 分量皆零。
`Q_P` 靠系数分离（值在 `Q(ζ_{q²r})`）+ incoming
常数性杀 `p·c`；`Q_R` 靠总和与 inactive `Q_Q` 零。 -/
theorem cross_Qedge_applyVec_eq_zero
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b b' c : ℕ} (hb' : b' ≠ b)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hC'injP : ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
      topP u = topP v → u = v)
    (hC'card : 2 ≤ (cube X a b' c).card)
    (hC'constQ : ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
      topQ u = topQ v)
    {w : Sq p q r → ℂ}
    (hsupp : ∀ t ∈ X, t ∉ cube X a b' c → w t = 0)
    (hsum : ∑ t ∈ cube X a b' c, w t = 0)
    {z : Sq p q r} (hz : z ∈ cube X a b c) :
    applyVec X (absP Y cP) w z = 0 ∧
      applyVec X (absR Y cR) w z = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz hz
  have hzP' : lowP z = a := by
    simp only [cube, mem_filter] at hz; exact hz.2.1
  have hzQ' : lowQ z = b := by
    simp only [cube, mem_filter] at hz; exact hz.2.2.1
  have hzR' : lowR z = c := by
    simp only [cube, mem_filter] at hz; exact hz.2.2.2
  obtain ⟨x0, hx0, hx0top⟩ :=
    exists_ne_of_card_ge_two hC'card hC'injP (topP z)
  obtain ⟨hx0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hx0 hx0
  have hx0P : lowP x0 = a := by
    simp only [cube, mem_filter] at hx0; exact hx0.2.1
  have hx0Q : lowQ x0 = b' := by
    simp only [cube, mem_filter] at hx0; exact hx0.2.2.1
  have hx0R : lowR x0 = c := by
    simp only [cube, mem_filter] at hx0; exact hx0.2.2.2
  -- 系数分离
  set C : ℕ → ℂ := coeffPQ Y cP (b + q - b') with hCdef
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨z, hzX⟩).ne'
  have hentry_mem : entry X (absP Y cP) z x0 ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r))} : Set ℂ) := by
    have htotal := hblocks.entry_sum hs hzX (z := x0)
    have hne : z ≠ x0 := by
      intro he
      apply hb'
      rw [← hx0Q, ← hzQ', he]
    rw [show SquareBatch2B.ind {x0} z = 0 by
      simp [SquareBatch2B.ind, hne]] at htotal
    have hQmem : entry X (absQ Y cQ) z x0 ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r))} : Set ℂ) :=
      adjoin_zeta_le_of_dvd (a := q ^ 2) (H := q ^ 2 * r)
        ⟨r, rfl⟩
        (entry_absQ_Qedge_mem habs.hsubQ hx0X
          (by rw [hzP', hx0P]) (by rw [hzR', hx0R]))
    have hRmem : entry X (absR Y cR) z x0 ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r))} : Set ℂ) :=
      adjoin_zeta_le_of_dvd (a := q * r) (H := q ^ 2 * r)
        ⟨q, by ring⟩
        (entry_absR_Qedge_mem (H := q * r)
          ⟨q, by ring⟩ ⟨r, rfl⟩ habs.hsubR hx0X
          (by rw [hzP', hx0P]) (by rw [hzR', hx0R]))
    have heq : entry X (absP Y cP) z x0 =
        -(entry X (absQ Y cQ) z x0 + entry X (absR Y cR) z x0) := by
      linear_combination htotal
    rw [heq]
    exact neg_mem (add_mem hQmem hRmem)
  have hformula0 := entry_absP_Qedge habs.hsubP hx0X
    (by rw [hzP', hx0P]) (by rw [hzR', hx0R])
  rw [hzQ', hx0Q] at hformula0
  have hSmem : ∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP z + p - topP x0)) ^ i *
          C i ∈ IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r))} : Set ℂ) := by
    have h := mul_mem (natCast_mem _ (X.card)) hentry_mem
    rw [hformula0] at h
    rwa [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at h
  have hcop : Nat.Coprime p (q ^ 2 * r) :=
    (Nat.Coprime.pow_right 2
      ((Nat.coprime_primes hp hq).mpr hpq)).mul_right
      ((Nat.coprime_primes hp hr).mpr hpr)
  have hndvd : ¬ p ∣ topP z + p - topP x0 := by
    have h1 : topP z < p := topP_lt hp.pos z
    have h2 : topP x0 < p := topP_lt hp.pos x0
    rintro ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0; push_neg at hk0
      interval_cases k <;> omega
    have hk2 : k < 2 := by
      by_contra hk0; push_neg at hk0
      have hle := Nat.mul_le_mul_left p hk0
      omega
    interval_cases k <;> omega
  set c0 : ℂ := C 1 with hc0def
  have hc : ∀ i, 1 ≤ i → i < p → C i = c0 := by
    intro i hi hi'
    exact coeff_eq_of_sum_mem hp hcop
      (fun j _ => coeffPQ_mem ⟨q * r, by ring⟩ _ _)
      hndvd hSmem rfl hi hi' le_rfl hp.two_le
  -- 两值入口
  have htwo : ∀ t ∈ cube X a b' c,
      entry X (absP Y cP) z t =
        (X.card : ℂ)⁻¹ * (C 0 +
          (if topP z = topP t then ((p : ℂ) - 1) * c0 else -c0)) := by
    intro t ht
    obtain ⟨htX, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube ht ht
    have htP : lowP t = a := by
      simp only [cube, mem_filter] at ht; exact ht.2.1
    have htQ : lowQ t = b' := by
      simp only [cube, mem_filter] at ht; exact ht.2.2.1
    have htR : lowR t = c := by
      simp only [cube, mem_filter] at ht; exact ht.2.2.2
    rw [entry_absP_Qedge habs.hsubP htX (by rw [hzP', htP])
      (by rw [hzR', htR]), hzQ', htQ]
    congr 1
    exact sum_pow_coeff_eq hp hc (topP_lt hp.pos z)
      (topP_lt hp.pos t)
  -- 入口恒定：匹配存在时 incoming 常数性杀 c0
  have hconst : ∀ t ∈ cube X a b' c,
      entry X (absP Y cP) z t =
        (X.card : ℂ)⁻¹ * (C 0 - c0) := by
    intro t ht
    by_cases hmatch : topP z = topP t
    · -- c0 = 0
      obtain ⟨z2, hz2, hz2top⟩ :=
        exists_ne_of_card_ge_two hCcard hCinjP (topP z)
      obtain ⟨hz2X, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube hz2 hz2
      have htX : t ∈ X := by
        simp only [cube, mem_filter] at ht; exact ht.1
      have htP : lowP t = a := by
        simp only [cube, mem_filter] at ht; exact ht.2.1
      have htQ : lowQ t = b' := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.1
      have htR : lowR t = c := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.2
      have hinc := SquareBatch64C2.entry_absP_const_of_lowQ_ne
        hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1
        htX htP htR (by rw [htQ]; exact hb') hCinjQ
      have heq := hinc z hz z2 hz2
      rw [htwo t ht, if_pos hmatch] at heq
      -- z2 处两值
      have htwo2 : entry X (absP Y cP) z2 t =
          (X.card : ℂ)⁻¹ * (C 0 - c0) := by
        have hz2P : lowP z2 = a := by
          simp only [cube, mem_filter] at hz2; exact hz2.2.1
        have hz2Q : lowQ z2 = b := by
          simp only [cube, mem_filter] at hz2; exact hz2.2.2.1
        have hz2R : lowR z2 = c := by
          simp only [cube, mem_filter] at hz2; exact hz2.2.2.2
        rw [entry_absP_Qedge habs.hsubP htX (by rw [hz2P, htP])
          (by rw [hz2R, htR]), hz2Q, htQ]
        congr 1
        rw [sum_pow_coeff_eq hp hc (topP_lt hp.pos z2)
          (topP_lt hp.pos t),
          if_neg (by rw [← hmatch]; exact hz2top)]
        ring
      rw [htwo2] at heq
      have hc0 : c0 = 0 := by
        have h1 : C 0 + ((p : ℂ) - 1) * c0 = C 0 - c0 :=
          mul_left_cancel₀ (inv_ne_zero hN) heq
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
        have : (p : ℂ) * c0 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hp0
      rw [htwo t ht, if_pos hmatch, hc0]
      ring
    · rw [htwo t ht, if_neg hmatch]
      ring
  have hP0 : applyVec X (absP Y cP) w z = 0 :=
    SquareBatch64C2.applyVec_eq_zero_of_entry_const
      (Finset.filter_subset _ _) hsupp hsum hconst
  have hQ0 : applyVec X (absQ Y cQ) w z = 0 :=
    SquareBatch75B7.applyVec_absQ_eq_zero_of_zero_sum_cube
      hp hq hr hpq hpr hqr hs hY.1 habs.hsubQ hzX hsupp hsum
      hC'constQ
  have htotal := SquareBatch64C2.applyVec_add_add hs hblocks w hzX
  have hwz : w z = 0 := by
    apply hsupp z hzX
    intro hmem
    simp only [cube, mem_filter] at hmem
    rw [hzQ'] at hmem
    exact hb' hmem.2.2.1.symm
  refine ⟨hP0, by linear_combination htotal - hP0 - hQ0 + hwz⟩

/-- **跨型 R 边耦合消失**（镜像）：PR 型立方点 `z` 处，
PQ 型邻立方零和向量的 `Q_P`、`Q_Q` 分量皆零。 -/
theorem cross_Redge_applyVec_eq_zero
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c c' : ℕ} (hc' : c' ≠ c)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hC'injP : ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
      topP u = topP v → u = v)
    (hC'card : 2 ≤ (cube X a b c').card)
    (hC'constR : ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
      topR u = topR v)
    {w : Sq p q r → ℂ}
    (hsupp : ∀ t ∈ X, t ∉ cube X a b c' → w t = 0)
    (hsum : ∑ t ∈ cube X a b c', w t = 0)
    {z : Sq p q r} (hz : z ∈ cube X a b c) :
    applyVec X (absP Y cP) w z = 0 ∧
      applyVec X (absQ Y cQ) w z = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨hzX, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz hz
  have hzP' : lowP z = a := by
    simp only [cube, mem_filter] at hz; exact hz.2.1
  have hzQ' : lowQ z = b := by
    simp only [cube, mem_filter] at hz; exact hz.2.2.1
  have hzR' : lowR z = c := by
    simp only [cube, mem_filter] at hz; exact hz.2.2.2
  obtain ⟨x0, hx0, hx0top⟩ :=
    exists_ne_of_card_ge_two hC'card hC'injP (topP z)
  obtain ⟨hx0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hx0 hx0
  have hx0P : lowP x0 = a := by
    simp only [cube, mem_filter] at hx0; exact hx0.2.1
  have hx0Q : lowQ x0 = b := by
    simp only [cube, mem_filter] at hx0; exact hx0.2.2.1
  have hx0R : lowR x0 = c' := by
    simp only [cube, mem_filter] at hx0; exact hx0.2.2.2
  set C : ℕ → ℂ := coeffPR Y cP (c + r - c') with hCdef
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨z, hzX⟩).ne'
  have hentry_mem : entry X (absP Y cP) z x0 ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) := by
    have htotal := hblocks.entry_sum hs hzX (z := x0)
    have hne : z ≠ x0 := by
      intro he
      apply hc'
      rw [← hx0R, ← hzR', he]
    rw [show SquareBatch2B.ind {x0} z = 0 by
      simp [SquareBatch2B.ind, hne]] at htotal
    have hQmem : entry X (absQ Y cQ) z x0 ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) :=
      adjoin_zeta_le_of_dvd (a := q * r) (H := q * r ^ 2)
        ⟨r, by ring⟩
        (entry_absQ_Redge_mem (H := q * r)
          ⟨r, rfl⟩ ⟨q, by ring⟩ habs.hsubQ hx0X
          (by rw [hzP', hx0P]) (by rw [hzQ', hx0Q]))
    have hRmem : entry X (absR Y cR) z x0 ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) :=
      adjoin_zeta_le_of_dvd (a := r ^ 2) (H := q * r ^ 2)
        ⟨q, by ring⟩
        (entry_absR_Redge_mem habs.hsubR hx0X
          (by rw [hzP', hx0P]) (by rw [hzQ', hx0Q]))
    have heq : entry X (absP Y cP) z x0 =
        -(entry X (absQ Y cQ) z x0 + entry X (absR Y cR) z x0) := by
      linear_combination htotal
    rw [heq]
    exact neg_mem (add_mem hQmem hRmem)
  have hformula0 := entry_absP_Redge habs.hsubP hx0X
    (by rw [hzP', hx0P]) (by rw [hzQ', hx0Q])
  rw [hzR', hx0R] at hformula0
  have hSmem : ∑ i ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^ (topP z + p - topP x0)) ^ i *
          C i ∈ IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) := by
    have h := mul_mem (natCast_mem _ (X.card)) hentry_mem
    rw [hformula0] at h
    rwa [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at h
  have hcop : Nat.Coprime p (q * r ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_right
      (Nat.Coprime.pow_right 2
        ((Nat.coprime_primes hp hr).mpr hpr))
  have hndvd : ¬ p ∣ topP z + p - topP x0 := by
    have h1 : topP z < p := topP_lt hp.pos z
    have h2 : topP x0 < p := topP_lt hp.pos x0
    rintro ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0; push_neg at hk0
      interval_cases k <;> omega
    have hk2 : k < 2 := by
      by_contra hk0; push_neg at hk0
      have hle := Nat.mul_le_mul_left p hk0
      omega
    interval_cases k <;> omega
  set c0 : ℂ := C 1 with hc0def
  have hc : ∀ i, 1 ≤ i → i < p → C i = c0 := by
    intro i hi hi'
    exact coeff_eq_of_sum_mem hp hcop
      (fun j _ => coeffPR_mem ⟨q * r, by ring⟩ _ _)
      hndvd hSmem rfl hi hi' le_rfl hp.two_le
  have htwo : ∀ t ∈ cube X a b c',
      entry X (absP Y cP) z t =
        (X.card : ℂ)⁻¹ * (C 0 +
          (if topP z = topP t then ((p : ℂ) - 1) * c0 else -c0)) := by
    intro t ht
    obtain ⟨htX, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube ht ht
    have htP : lowP t = a := by
      simp only [cube, mem_filter] at ht; exact ht.2.1
    have htQ : lowQ t = b := by
      simp only [cube, mem_filter] at ht; exact ht.2.2.1
    have htR : lowR t = c' := by
      simp only [cube, mem_filter] at ht; exact ht.2.2.2
    rw [entry_absP_Redge habs.hsubP htX (by rw [hzP', htP])
      (by rw [hzQ', htQ]), hzR', htR]
    congr 1
    exact sum_pow_coeff_eq hp hc (topP_lt hp.pos z)
      (topP_lt hp.pos t)
  have hconst : ∀ t ∈ cube X a b c',
      entry X (absP Y cP) z t =
        (X.card : ℂ)⁻¹ * (C 0 - c0) := by
    intro t ht
    by_cases hmatch : topP z = topP t
    · obtain ⟨z2, hz2, hz2top⟩ :=
        exists_ne_of_card_ge_two hCcard hCinjP (topP z)
      have htX : t ∈ X := by
        simp only [cube, mem_filter] at ht; exact ht.1
      have htP : lowP t = a := by
        simp only [cube, mem_filter] at ht; exact ht.2.1
      have htQ : lowQ t = b := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.1
      have htR : lowR t = c' := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.2
      have hinc := SquareBatch64C2.entry_absP_const_of_lowR_ne
        hp hq hr hpq hpr hqr hs hY habs huni2 harmR ha2
        htX htP htQ (by rw [htR]; exact hc') hCinjR
      have heq := hinc z hz z2 hz2
      rw [htwo t ht, if_pos hmatch] at heq
      have htwo2 : entry X (absP Y cP) z2 t =
          (X.card : ℂ)⁻¹ * (C 0 - c0) := by
        have hz2P : lowP z2 = a := by
          simp only [cube, mem_filter] at hz2; exact hz2.2.1
        have hz2Q : lowQ z2 = b := by
          simp only [cube, mem_filter] at hz2; exact hz2.2.2.1
        have hz2R : lowR z2 = c := by
          simp only [cube, mem_filter] at hz2; exact hz2.2.2.2
        rw [entry_absP_Redge habs.hsubP htX (by rw [hz2P, htP])
          (by rw [hz2Q, htQ]), hz2R, htR]
        congr 1
        rw [sum_pow_coeff_eq hp hc (topP_lt hp.pos z2)
          (topP_lt hp.pos t),
          if_neg (by rw [← hmatch]; exact hz2top)]
        ring
      rw [htwo2] at heq
      have hc0 : c0 = 0 := by
        have h1 : C 0 + ((p : ℂ) - 1) * c0 = C 0 - c0 :=
          mul_left_cancel₀ (inv_ne_zero hN) heq
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
        have : (p : ℂ) * c0 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hp0
      rw [htwo t ht, if_pos hmatch, hc0]
      ring
    · rw [htwo t ht, if_neg hmatch]
      ring
  have hP0 : applyVec X (absP Y cP) w z = 0 :=
    SquareBatch64C2.applyVec_eq_zero_of_entry_const
      (Finset.filter_subset _ _) hsupp hsum hconst
  have hR0 : applyVec X (absR Y cR) w z = 0 :=
    SquareBatch75B7.applyVec_absR_eq_zero_of_zero_sum_cube
      hp hq hr hpq hpr hqr hs hY.1 habs.hsubR hzX hsupp hsum
      hC'constR
  have htotal := SquareBatch64C2.applyVec_add_add hs hblocks w hzX
  have hwz : w z = 0 := by
    apply hsupp z hzX
    intro hmem
    simp only [cube, mem_filter] at hmem
    rw [hzR'] at hmem
    exact hc' hmem.2.2.2.symm
  refine ⟨hP0, by linear_combination htotal - hP0 - hR0 + hwz⟩

/-! ## §6 同型零和边耦合与 palette 匹配 -/

/-- **同型 PQ–PQ R 边耦合公式**：存在系数 `c0 d0`
（只依赖 `ΔlowR`），使任意零和 `w`（支在
`cube X a b c`）与邻立方点 `z` 处
`Q_P w (z) = (p c0 / N) · (topP 匹配质量)`、
`Q_Q w (z) = (q d0 / N) · (topQ 匹配质量)`、
`Q_R w (z) = 0`。系数分离：`c0` 值域
`Q(ζ_{qr²})`、`d0` 值域 `Q(ζ_{pr²})`。 -/
theorem same_PQ_Redge_coupling
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {a b c c' : ℕ} (hc' : c' ≠ c)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v) :
    ∃ c0 d0 : ℂ, ∀ (w : Sq p q r → ℂ),
      (∀ t ∈ X, t ∉ cube X a b c → w t = 0) →
      (∑ t ∈ cube X a b c, w t = 0) →
      ∀ z ∈ cube X a b c',
        applyVec X (absP Y cP) w z =
            (X.card : ℂ)⁻¹ * (p * c0) *
              ∑ t ∈ cube X a b c,
                (if topP t = topP z then w t else 0) ∧
          applyVec X (absQ Y cQ) w z =
            (X.card : ℂ)⁻¹ * (q * d0) *
              ∑ t ∈ cube X a b c,
                (if topQ t = topQ z then w t else 0) ∧
          applyVec X (absR Y cR) w z = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  -- 任取邻立方点 z0 定系数（分离与 z 无关，只依赖 ΔlowR）
  -- 若邻立方空则结论空真，系数取 0
  by_cases hC' : (cube X a b c').Nonempty
  · obtain ⟨z0, hz0⟩ := hC'
    obtain ⟨hz0X, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
    have hz0P : lowP z0 = a := by
      simp only [cube, mem_filter] at hz0; exact hz0.2.1
    have hz0Q : lowQ z0 = b := by
      simp only [cube, mem_filter] at hz0; exact hz0.2.2.1
    have hz0R : lowR z0 = c' := by
      simp only [cube, mem_filter] at hz0; exact hz0.2.2.2
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨z0, hz0X⟩).ne'
    -- P 系数分离
    set CP : ℕ → ℂ := coeffPR Y cP (c' + r - c) with hCPdef
    obtain ⟨x0, hx0, hx0top⟩ :=
      exists_ne_of_card_ge_two hCcard hCinjP (topP z0)
    obtain ⟨hx0X, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube hx0 hx0
    have hx0P : lowP x0 = a := by
      simp only [cube, mem_filter] at hx0; exact hx0.2.1
    have hx0Q : lowQ x0 = b := by
      simp only [cube, mem_filter] at hx0; exact hx0.2.2.1
    have hx0R : lowR x0 = c := by
      simp only [cube, mem_filter] at hx0; exact hx0.2.2.2
    have hentryP_mem : entry X (absP Y cP) z0 x0 ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) := by
      have htotal := hblocks.entry_sum hs hz0X (z := x0)
      have hne : z0 ≠ x0 := by
        intro he; apply hc'
        rw [← hz0R, ← hx0R, he]
      rw [show SquareBatch2B.ind {x0} z0 = 0 by
        simp [SquareBatch2B.ind, hne]] at htotal
      have hQmem : entry X (absQ Y cQ) z0 x0 ∈
          IntermediateField.adjoin ℚ
            ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) :=
        adjoin_zeta_le_of_dvd (a := q * r) (H := q * r ^ 2)
          ⟨r, by ring⟩
          (entry_absQ_Redge_mem (H := q * r)
            ⟨r, rfl⟩ ⟨q, by ring⟩ habs.hsubQ hx0X
            (by rw [hz0P, hx0P]) (by rw [hz0Q, hx0Q]))
      have hRmem : entry X (absR Y cR) z0 x0 ∈
          IntermediateField.adjoin ℚ
            ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) :=
        adjoin_zeta_le_of_dvd (a := r ^ 2) (H := q * r ^ 2)
          ⟨q, by ring⟩
          (entry_absR_Redge_mem habs.hsubR hx0X
            (by rw [hz0P, hx0P]) (by rw [hz0Q, hx0Q]))
      have heq : entry X (absP Y cP) z0 x0 =
          -(entry X (absQ Y cQ) z0 x0 +
            entry X (absR Y cR) z0 x0) := by
        linear_combination htotal
      rw [heq]
      exact neg_mem (add_mem hQmem hRmem)
    have hformulaP := entry_absP_Redge habs.hsubP hx0X
      (by rw [hz0P, hx0P]) (by rw [hz0Q, hx0Q])
    rw [hz0R, hx0R] at hformulaP
    have hSmemP : ∑ i ∈ range p,
          (ZMod.stdAddChar (1 : ZMod p) ^
            (topP z0 + p - topP x0)) ^ i * CP i ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) := by
      have h := mul_mem (natCast_mem _ (X.card)) hentryP_mem
      rw [hformulaP] at h
      rwa [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at h
    have hcopP : Nat.Coprime p (q * r ^ 2) :=
      ((Nat.coprime_primes hp hq).mpr hpq).mul_right
        (Nat.Coprime.pow_right 2
          ((Nat.coprime_primes hp hr).mpr hpr))
    have hndvdP : ¬ p ∣ topP z0 + p - topP x0 := by
      have h1 : topP z0 < p := topP_lt hp.pos z0
      have h2 : topP x0 < p := topP_lt hp.pos x0
      rintro ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0; push_neg at hk0
        interval_cases k <;> omega
      have hk2 : k < 2 := by
        by_contra hk0; push_neg at hk0
        have hle := Nat.mul_le_mul_left p hk0
        omega
      interval_cases k <;> omega
    set c0 : ℂ := CP 1 with hc0def
    have hcP : ∀ i, 1 ≤ i → i < p → CP i = c0 := by
      intro i hi hi'
      exact coeff_eq_of_sum_mem hp hcopP
        (fun j _ => coeffPR_mem ⟨q * r, by ring⟩ _ _)
        hndvdP hSmemP rfl hi hi' le_rfl hp.two_le
    -- Q 系数分离
    set CQ : ℕ → ℂ := coeffQR Y cQ (c' + r - c) with hCQdef
    obtain ⟨x1, hx1, hx1top⟩ :=
      exists_ne_of_card_ge_two hCcard hCinjQ (topQ z0)
    obtain ⟨hx1X, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube hx1 hx1
    have hx1P : lowP x1 = a := by
      simp only [cube, mem_filter] at hx1; exact hx1.2.1
    have hx1Q : lowQ x1 = b := by
      simp only [cube, mem_filter] at hx1; exact hx1.2.2.1
    have hx1R : lowR x1 = c := by
      simp only [cube, mem_filter] at hx1; exact hx1.2.2.2
    have hentryQ_mem : entry X (absQ Y cQ) z0 x1 ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (p * r ^ 2))} : Set ℂ) := by
      have htotal := hblocks.entry_sum hs hz0X (z := x1)
      have hne : z0 ≠ x1 := by
        intro he; apply hc'
        rw [← hz0R, ← hx1R, he]
      rw [show SquareBatch2B.ind {x1} z0 = 0 by
        simp [SquareBatch2B.ind, hne]] at htotal
      have hPmem : entry X (absP Y cP) z0 x1 ∈
          IntermediateField.adjoin ℚ
            ({ZMod.stdAddChar (1 : ZMod (p * r ^ 2))} : Set ℂ) :=
        adjoin_zeta_le_of_dvd (a := p * r) (H := p * r ^ 2)
          ⟨r, by ring⟩
          (entry_absP_Redge_mem (H := p * r)
            ⟨r, rfl⟩ ⟨p, by ring⟩ habs.hsubP hx1X
            (by rw [hz0P, hx1P]) (by rw [hz0Q, hx1Q]))
      have hRmem : entry X (absR Y cR) z0 x1 ∈
          IntermediateField.adjoin ℚ
            ({ZMod.stdAddChar (1 : ZMod (p * r ^ 2))} : Set ℂ) :=
        adjoin_zeta_le_of_dvd (a := r ^ 2) (H := p * r ^ 2)
          ⟨p, by ring⟩
          (entry_absR_Redge_mem habs.hsubR hx1X
            (by rw [hz0P, hx1P]) (by rw [hz0Q, hx1Q]))
      have heq : entry X (absQ Y cQ) z0 x1 =
          -(entry X (absP Y cP) z0 x1 +
            entry X (absR Y cR) z0 x1) := by
        linear_combination htotal
      rw [heq]
      exact neg_mem (add_mem hPmem hRmem)
    have hformulaQ := entry_absQ_Redge habs.hsubQ hx1X
      (by rw [hz0P, hx1P]) (by rw [hz0Q, hx1Q])
    rw [hz0R, hx1R] at hformulaQ
    have hSmemQ : ∑ i ∈ range q,
          (ZMod.stdAddChar (1 : ZMod q) ^
            (topQ z0 + q - topQ x1)) ^ i * CQ i ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (p * r ^ 2))} : Set ℂ) := by
      have h := mul_mem (natCast_mem _ (X.card)) hentryQ_mem
      rw [hformulaQ] at h
      rwa [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at h
    have hcopQ : Nat.Coprime q (p * r ^ 2) :=
      ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).mul_right
        (Nat.Coprime.pow_right 2
          ((Nat.coprime_primes hq hr).mpr hqr))
    have hndvdQ : ¬ q ∣ topQ z0 + q - topQ x1 := by
      have h1 : topQ z0 < q := topQ_lt hq.pos z0
      have h2 : topQ x1 < q := topQ_lt hq.pos x1
      rintro ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0; push_neg at hk0
        interval_cases k <;> omega
      have hk2 : k < 2 := by
        by_contra hk0; push_neg at hk0
        have hle := Nat.mul_le_mul_left q hk0
        omega
      interval_cases k <;> omega
    set d0 : ℂ := CQ 1 with hd0def
    have hcQ : ∀ i, 1 ≤ i → i < q → CQ i = d0 := by
      intro i hi hi'
      exact coeff_eq_of_sum_mem hq hcopQ
        (fun j _ => coeffQR_mem ⟨p * r, by ring⟩ _ _)
        hndvdQ hSmemQ rfl hi hi' le_rfl hq.two_le
    refine ⟨c0, d0, fun w hsupp hsum z hz => ?_⟩
    obtain ⟨hzX, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube hz hz
    have hzP : lowP z = a := by
      simp only [cube, mem_filter] at hz; exact hz.2.1
    have hzQ : lowQ z = b := by
      simp only [cube, mem_filter] at hz; exact hz.2.2.1
    have hzR : lowR z = c' := by
      simp only [cube, mem_filter] at hz; exact hz.2.2.2
    have htwoP : ∀ t ∈ cube X a b c,
        entry X (absP Y cP) z t =
          (X.card : ℂ)⁻¹ * (CP 0 - c0 +
            (if topP t = topP z then p * c0 else 0)) := by
      intro t ht
      obtain ⟨htX, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube ht ht
      have htP : lowP t = a := by
        simp only [cube, mem_filter] at ht; exact ht.2.1
      have htQ : lowQ t = b := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.1
      have htR : lowR t = c := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.2
      rw [entry_absP_Redge habs.hsubP htX (by rw [hzP, htP])
        (by rw [hzQ, htQ]), hzR, htR]
      congr 1
      rw [sum_pow_coeff_eq hp hcP (topP_lt hp.pos z)
        (topP_lt hp.pos t)]
      by_cases hm : topP t = topP z
      · rw [if_pos hm.symm, if_pos hm]; ring
      · rw [if_neg (fun h => hm h.symm), if_neg hm]; ring
    have htwoQ : ∀ t ∈ cube X a b c,
        entry X (absQ Y cQ) z t =
          (X.card : ℂ)⁻¹ * (CQ 0 - d0 +
            (if topQ t = topQ z then q * d0 else 0)) := by
      intro t ht
      obtain ⟨htX, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube ht ht
      have htP : lowP t = a := by
        simp only [cube, mem_filter] at ht; exact ht.2.1
      have htQ : lowQ t = b := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.1
      have htR : lowR t = c := by
        simp only [cube, mem_filter] at ht; exact ht.2.2.2
      rw [entry_absQ_Redge habs.hsubQ htX (by rw [hzP, htP])
        (by rw [hzQ, htQ]), hzR, htR]
      congr 1
      rw [sum_pow_coeff_eq hq hcQ (topQ_lt hq.pos z)
        (topQ_lt hq.pos t)]
      by_cases hm : topQ t = topQ z
      · rw [if_pos hm.symm, if_pos hm]; ring
      · rw [if_neg (fun h => hm h.symm), if_neg hm]; ring
    have happly : ∀ (A : Finset (Sq p q r)) (γ κ : ℂ)
        (f : Sq p q r → ℕ),
        (∀ t ∈ cube X a b c, entry X A z t =
          (X.card : ℂ)⁻¹ * (γ +
            (if f t = f z then κ else 0))) →
        applyVec X A w z =
          (X.card : ℂ)⁻¹ * κ *
            ∑ t ∈ cube X a b c, (if f t = f z then w t else 0) := by
      intro A γ κ f hentry
      have hrestrict : applyVec X A w z =
          ∑ t ∈ cube X a b c, entry X A z t * w t := by
        unfold applyVec
        exact (Finset.sum_subset (Finset.filter_subset _ _)
          (fun t htX htC => by
            rw [hsupp t htX htC, mul_zero])).symm
      rw [hrestrict]
      have hterm : ∀ t ∈ cube X a b c,
          entry X A z t * w t =
            (X.card : ℂ)⁻¹ * γ * w t +
              (X.card : ℂ)⁻¹ * κ *
                (if f t = f z then w t else 0) := by
        intro t ht
        rw [hentry t ht]
        by_cases hm : f t = f z <;> simp [hm] <;> ring
      rw [sum_congr rfl hterm, sum_add_distrib, ← Finset.mul_sum,
        hsum, mul_zero, zero_add, Finset.mul_sum]
    refine ⟨happly _ _ _ _ htwoP, happly _ _ _ _ htwoQ, ?_⟩
    exact SquareBatch75B7.applyVec_absR_eq_zero_of_zero_sum_cube
      hp hq hr hpq hpr hqr hs hY.1 habs.hsubR hzX hsupp hsum
      hCconstR
  · refine ⟨0, 0, fun w hsupp hsum z hz => absurd ⟨z, hz⟩ hC'⟩

/-- 匹配质量方程：同型边总耦合为零给
`p c0 · M_P + q d0 · M_Q = 0`。 -/
theorem same_PQ_match_equation
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {a b c c' : ℕ} (hc' : c' ≠ c)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v) :
    ∃ c0 d0 : ℂ, ∀ (w : Sq p q r → ℂ),
      (∀ t ∈ X, t ∉ cube X a b c → w t = 0) →
      (∑ t ∈ cube X a b c, w t = 0) →
      ∀ z ∈ cube X a b c',
        p * c0 * ∑ t ∈ cube X a b c,
            (if topP t = topP z then w t else 0) +
          q * d0 * ∑ t ∈ cube X a b c,
            (if topQ t = topQ z then w t else 0) = 0 := by
  classical
  obtain ⟨c0, d0, hcoup⟩ := same_PQ_Redge_coupling hp hq hr
    hpq hpr hqr hs hY habs hc' hCinjP hCinjQ hCcard hCconstR
  refine ⟨c0, d0, fun w hsupp hsum z hz => ?_⟩
  obtain ⟨hP, hQ, hR⟩ := hcoup w hsupp hsum z hz
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have hzX : z ∈ X := by
    simp only [cube, mem_filter] at hz; exact hz.1
  have hzR : lowR z = c' := by
    simp only [cube, mem_filter] at hz; exact hz.2.2.2
  have htotal := SquareBatch64C2.applyVec_add_add hs hblocks w hzX
  have hwz : w z = 0 := by
    apply hsupp z hzX
    intro hmem
    simp only [cube, mem_filter] at hmem
    rw [hzR] at hmem
    exact hc' hmem.2.2.2
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨z, hzX⟩).ne'
  have hsum0 : (X.card : ℂ)⁻¹ *
      (p * c0 * ∑ t ∈ cube X a b c,
          (if topP t = topP z then w t else 0) +
        q * d0 * ∑ t ∈ cube X a b c,
          (if topQ t = topQ z then w t else 0)) = 0 := by
    have h := htotal
    rw [hP, hQ, hR, hwz] at h
    linear_combination h
  exact (mul_eq_zero.mp hsum0).resolve_left (inv_ne_zero hN)

/-- **palette 分组**（`k ≥ 3`）：同型边或耦合系数
全零（任意零和边消失），或每邻立方点的 topP/topQ
匹配同点或一侧无匹配。满 palette 时后者即有序
profile 相同（B4 消费）。binary `k = 2` 时匹配方程
退化为 `(p c0 - q d0) · M_P = 0`（无序交换，
见 `same_PQ_match_equation` 与零和 `M_Q = -M_P`）。 -/
theorem same_PQ_palette_grouping
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {a b c c' : ℕ} (hc' : c' ≠ c)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 3 ≤ (cube X a b c).card)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v) :
    (∀ (w : Sq p q r → ℂ),
      (∀ t ∈ X, t ∉ cube X a b c → w t = 0) →
      (∑ t ∈ cube X a b c, w t = 0) →
      ∀ z ∈ cube X a b c',
        applyVec X (absP Y cP) w z = 0 ∧
          applyVec X (absQ Y cQ) w z = 0) ∨
    (∀ z ∈ cube X a b c',
      (∃ t ∈ cube X a b c, topP t = topP z ∧ topQ t = topQ z) ∨
      (¬ ∃ t ∈ cube X a b c, topP t = topP z) ∨
      (¬ ∃ t ∈ cube X a b c, topQ t = topQ z)) := by
  classical
  obtain ⟨c0, d0, hcoup⟩ := same_PQ_Redge_coupling hp hq hr
    hpq hpr hqr hs hY habs hc' hCinjP hCinjQ
    (by omega) hCconstR
  have hmatch : ∀ (w : Sq p q r → ℂ),
      (∀ t ∈ X, t ∉ cube X a b c → w t = 0) →
      (∑ t ∈ cube X a b c, w t = 0) →
      ∀ z ∈ cube X a b c',
        p * c0 * ∑ t ∈ cube X a b c,
            (if topP t = topP z then w t else 0) +
          q * d0 * ∑ t ∈ cube X a b c,
            (if topQ t = topQ z then w t else 0) = 0 := by
    intro w hsupp hsum z hz
    obtain ⟨hP, hQ, hR⟩ := hcoup w hsupp hsum z hz
    have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
      hp hq hr hpq hpr hqr hs hY.1 habs
    have hzX : z ∈ X := by
      simp only [cube, mem_filter] at hz; exact hz.1
    have hzR : lowR z = c' := by
      simp only [cube, mem_filter] at hz; exact hz.2.2.2
    have htotal := SquareBatch64C2.applyVec_add_add hs hblocks w hzX
    have hwz : w z = 0 := by
      apply hsupp z hzX
      intro hmem
      simp only [cube, mem_filter] at hmem
      rw [hzR] at hmem
      exact hc' hmem.2.2.2
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨z, hzX⟩).ne'
    have hsum0 : (X.card : ℂ)⁻¹ *
        (p * c0 * ∑ t ∈ cube X a b c,
            (if topP t = topP z then w t else 0) +
          q * d0 * ∑ t ∈ cube X a b c,
            (if topQ t = topQ z then w t else 0)) = 0 := by
      have h := htotal
      rw [hP, hQ, hR, hwz] at h
      linear_combination h
    exact (mul_eq_zero.mp hsum0).resolve_left (inv_ne_zero hN)
  by_cases hzero : p * c0 = 0 ∧ q * d0 = 0
  · left
    intro w hsupp hsum z hz
    obtain ⟨hP, hQ, -⟩ := hcoup w hsupp hsum z hz
    constructor
    · rw [hP, hzero.1]; simp
    · rw [hQ, hzero.2]; simp
  · right
    intro z hz
    by_contra hcon
    push_neg at hcon
    obtain ⟨hnotboth, ⟨tP, htP, htPmatch⟩, ⟨tQ, htQ, htQmatch⟩⟩ :=
      hcon
    have htPne : tP ≠ tQ := by
      intro he
      exact hnotboth tP htP htPmatch (by rw [he]; exact htQmatch)
    obtain ⟨t3, ht3, ht3P, ht3Q⟩ :
        ∃ t3 ∈ cube X a b c, t3 ≠ tP ∧ t3 ≠ tQ := by
      by_contra hnone
      push_neg at hnone
      have hsub : cube X a b c ⊆ {tP, tQ} := by
        intro t ht
        by_cases h1 : t = tP
        · simp [h1]
        · have h2 : t = tQ := hnone t ht h1
          simp [h2]
      have hcardle := Finset.card_le_card hsub
      rw [Finset.card_pair htPne] at hcardle
      omega
    have hpc : p * c0 = 0 := by
      have hw : ∀ t ∈ X, t ∉ cube X a b c →
          ((if t = tP then (1 : ℂ) else 0) -
            (if t = t3 then 1 else 0)) = 0 := by
        intro t _ htC
        have h1 : t ≠ tP := fun he => htC (he ▸ htP)
        have h2 : t ≠ t3 := fun he => htC (he ▸ ht3)
        simp [h1, h2]
      have hsumw : ∑ t ∈ cube X a b c,
          ((if t = tP then (1 : ℂ) else 0) -
            (if t = t3 then 1 else 0)) = 0 := by
        rw [sum_sub_distrib,
          Finset.sum_ite_eq' (cube X a b c) tP (fun _ => (1 : ℂ)),
          Finset.sum_ite_eq' (cube X a b c) t3 (fun _ => (1 : ℂ)),
          if_pos htP, if_pos ht3]
        ring
      have heq := hmatch _ hw hsumw z hz
      have hMP : ∑ t ∈ cube X a b c,
          (if topP t = topP z then
            ((if t = tP then (1 : ℂ) else 0) -
              (if t = t3 then 1 else 0)) else 0) = 1 := by
        rw [Finset.sum_eq_single tP]
        · simp [htPmatch, Ne.symm ht3P]
        · intro t ht htne
          by_cases hm : topP t = topP z
          · exfalso
            exact htne (hCinjP t ht tP htP
              (by rw [hm, htPmatch]))
          · simp [hm]
        · intro h; exact absurd htP h
      have hMQ : ∑ t ∈ cube X a b c,
          (if topQ t = topQ z then
            ((if t = tP then (1 : ℂ) else 0) -
              (if t = t3 then 1 else 0)) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        by_cases hm : topQ t = topQ z
        · have htQt : topQ t = topQ tQ := by
            rw [hm, htQmatch]
          have hteq : t = tQ := hCinjQ t ht tQ htQ htQt
          rw [if_pos hm, hteq]; simp [Ne.symm htPne, Ne.symm ht3Q]
        · simp [hm]
      rw [hMP, hMQ] at heq
      simpa using heq
    have hqd : q * d0 = 0 := by
      have hw : ∀ t ∈ X, t ∉ cube X a b c →
          ((if t = tQ then (1 : ℂ) else 0) -
            (if t = t3 then 1 else 0)) = 0 := by
        intro t _ htC
        have h1 : t ≠ tQ := fun he => htC (he ▸ htQ)
        have h2 : t ≠ t3 := fun he => htC (he ▸ ht3)
        simp [h1, h2]
      have hsumw : ∑ t ∈ cube X a b c,
          ((if t = tQ then (1 : ℂ) else 0) -
            (if t = t3 then 1 else 0)) = 0 := by
        rw [sum_sub_distrib,
          Finset.sum_ite_eq' (cube X a b c) tQ (fun _ => (1 : ℂ)),
          Finset.sum_ite_eq' (cube X a b c) t3 (fun _ => (1 : ℂ)),
          if_pos htQ, if_pos ht3]
        ring
      have heq := hmatch _ hw hsumw z hz
      have hMP : ∑ t ∈ cube X a b c,
          (if topP t = topP z then
            ((if t = tQ then (1 : ℂ) else 0) -
              (if t = t3 then 1 else 0)) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        by_cases hm : topP t = topP z
        · have htPt : topP t = topP tP := by
            rw [hm, htPmatch]
          have hteq : t = tP := hCinjP t ht tP htP htPt
          rw [if_pos hm, hteq]; simp [htPne, Ne.symm ht3P]
        · simp [hm]
      have hMQ : ∑ t ∈ cube X a b c,
          (if topQ t = topQ z then
            ((if t = tQ then (1 : ℂ) else 0) -
              (if t = t3 then 1 else 0)) else 0) = 1 := by
        rw [Finset.sum_eq_single tQ]
        · simp [htQmatch, Ne.symm ht3Q]
        · intro t ht htne
          by_cases hm : topQ t = topQ z
          · exfalso
            exact htne (hCinjQ t ht tQ htQ
              (by rw [hm, htQmatch]))
          · simp [hm]
        · intro h; exact absurd htQ h
      rw [hMP, hMQ] at heq
      simpa using heq
    exact hzero ⟨hpc, hqd⟩

/-! ## §7 local full cube（incoming range 路由） -/

/-- 常数向量支撑在立方内且局部特征值 `γ ∈ [0,1)`
时 `γ = 0`（投影幂等，58B2 特征值不可能）。 -/
theorem eq_zero_of_cubeVec_supported
    {X Y A C : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    (hC : C ⊆ X) (hCne : C.Nonempty) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hinside : ∀ x ∈ C, cubeVec X A C x = (γ : ℂ))
    (houtside : ∀ x ∈ X, x ∉ C → cubeVec X A C x = 0) :
    γ = 0 := by
  classical
  obtain ⟨x0, hx0⟩ := hCne
  have heig : ∀ x ∈ X,
      SquareBatch2B.proj X A (SquareBatch2B.ind C) x =
        (γ : ℂ) * SquareBatch2B.ind C x := by
    intro x hx
    have hproj : SquareBatch2B.proj X A (SquareBatch2B.ind C) x =
        cubeVec X A C x := by
      rw [SquareBatch58B2.proj_expanded]
      unfold cubeVec
      rw [← Finset.sum_subset hC
        (fun t htX htC => by
          simp [SquareBatch2B.ind, htC])]
      apply sum_congr rfl
      intro t ht
      simp [SquareBatch2B.ind, ht]
    rw [hproj]
    by_cases hxC : x ∈ C
    · rw [hinside x hxC]
      simp [SquareBatch2B.ind, hxC]
    · rw [houtside x hx hxC]
      simp [SquareBatch2B.ind, hxC]
  rcases SquareBatch58B2.eigen_eq_zero_or_one hs hA
      ⟨x0, hC hx0, by simp [SquareBatch2B.ind, hx0]⟩ heig with
    h | h
  · exact h
  · linarith

/-- **inactive R 邻区常数耦合消失**：PQ 立方常数向量
在 R 邻点处 `Q_P/Q_Q` 分量为零（唯一角点
`Q_R Q_P/Q_R Q_Q` + `Q_R` 局部常数矩阵）。 -/
theorem cubeVec_eq_zero_of_Rneighbor_PQ
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (habsR : 0 < (absR Y cR).card)
    {a b c : ℕ} (hCne : (cube X a b c).Nonempty)
    (hconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    {x : Sq p q r} (hx : x ∈ X)
    (hxP : lowP x = a) (hxQ : lowQ x = b) (hxR : lowR x ≠ c) :
    cubeVec X (absP Y cP) (cube X a b c) x = 0 ∧
      cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
  classical
  obtain ⟨z0, hz0⟩ := hCne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  have hz0P : lowP z0 = a := by
    simp only [cube, mem_filter] at hz0; exact hz0.2.1
  have hz0Q : lowQ z0 = b := by
    simp only [cube, mem_filter] at hz0; exact hz0.2.2.1
  have hz0R : lowR z0 = c := by
    simp only [cube, mem_filter] at hz0; exact hz0.2.2.2
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hβ : ((absR Y cR).card : ℂ) / (X.card : ℂ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast habsR.ne') hN
  have hsum_zero : ∀ A : Finset (Sq p q r),
      (∑ w ∈ cube X a b c,
        entry X (absR Y cR) z0 w * entry X A w x = 0) →
      cubeVec X A (cube X a b c) x = 0 := by
    intro A hcorner
    have hconst : ∀ w ∈ cube X a b c,
        entry X (absR Y cR) z0 w =
          ((absR Y cR).card : ℂ) / (X.card : ℂ) :=
      fun w hw => SquareBatch63B4.entry_absR_cube_const
        hp hq hr hpq hpr hqr hs hY habs.hsubR huni2 hz0 hw
        (hconstR z0 hz0 w hw)
    rw [sum_congr rfl (fun w hw => by rw [hconst w hw]),
      ← Finset.mul_sum] at hcorner
    have hsum : ∑ w ∈ cube X a b c, entry X A w x = 0 :=
      (mul_eq_zero.mp hcorner).resolve_left hβ
    unfold cubeVec
    have hstar : star (∑ w ∈ cube X a b c, entry X A x w) = 0 := by
      rw [star_sum]
      rw [← hsum]
      apply sum_congr rfl
      intro w hw
      obtain ⟨hwX, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube hw hw
      exact SquareBatch58B2.entry_hermitian hx hwX
    exact star_eq_zero.mp hstar
  constructor
  · apply hsum_zero
    have h := SquareBatch62B4.incoming_annihilation_R_P
      hp hq hr hpq hpr hqr hs hY.1 habs hz0X hx
      (by rw [hz0R]; exact Ne.symm hxR)
      (by rw [hz0P, hxP]) (by rw [hz0Q, hxQ])
    rwa [hz0P, hz0Q, hz0R] at h
  · apply hsum_zero
    have h := SquareBatch63B4.incoming_annihilation_R_Q
      hp hq hr hpq hpr hqr hs hY.1 habs hz0X hx
      (by rw [hz0R]; exact Ne.symm hxR)
      (by rw [hz0P, hxP]) (by rw [hz0Q, hxQ])
    rwa [hz0P, hz0Q, hz0R] at h

/-- **跨型 Q 邻区常数耦合消失**：PQ 立方常数向量在
PR 型 Q 邻立方点处 `Q_R/Q_P` 分量为零（跨型零和
耦合消失给常数性，唯一角点 `Q_Q Q_R` 给平均零）。 -/
theorem cubeVec_eq_zero_of_Qneighbor_PR
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (habsQ : 0 < (absQ Y cQ).card)
    {a b b' c : ℕ} (hb' : b' ≠ b)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hC'injP : ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
      topP u = topP v → u = v)
    (hC'constQ : ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
      topQ u = topQ v)
    {x : Sq p q r} (hx : x ∈ cube X a b' c) :
    cubeVec X (absR Y cR) (cube X a b c) x = 0 ∧
      cubeVec X (absP Y cP) (cube X a b c) x = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨hxX, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hx hx
  have hxP : lowP x = a := by
    simp only [cube, mem_filter] at hx; exact hx.2.1
  have hxQ : lowQ x = b' := by
    simp only [cube, mem_filter] at hx; exact hx.2.2.1
  have hxR : lowR x = c := by
    simp only [cube, mem_filter] at hx; exact hx.2.2.2
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  -- 平均零
  have havg : ∑ t ∈ cube X a b' c,
      cubeVec X (absR Y cR) (cube X a b c) t = 0 := by
    unfold cubeVec
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hzX, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube hz hz
    have hzP : lowP z = a := by
      simp only [cube, mem_filter] at hz; exact hz.2.1
    have hzQ : lowQ z = b := by
      simp only [cube, mem_filter] at hz; exact hz.2.2.1
    have hzR : lowR z = c := by
      simp only [cube, mem_filter] at hz; exact hz.2.2.2
    have hcorner := SquareBatch63B4.incoming_annihilation_Q_R
      hp hq hr hpq hpr hqr hs hY.1 habs hxX hzX
      (by rw [hxQ, hzQ]; exact hb')
      (by rw [hxP, hzP]) (by rw [hxR, hzR])
    rw [hxP, hxQ, hxR] at hcorner
    have hconst : ∀ w ∈ cube X a b' c,
        entry X (absQ Y cQ) x w =
          ((absQ Y cQ).card : ℂ) / (X.card : ℂ) := by
      intro w hw
      obtain ⟨hwX, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube hw hw
      have hwP : lowP w = a := by
        simp only [cube, mem_filter] at hw; exact hw.2.1
      have hwQ : lowQ w = b' := by
        simp only [cube, mem_filter] at hw; exact hw.2.2.1
      have hwR : lowR w = c := by
        simp only [cube, mem_filter] at hw; exact hw.2.2.2
      have h1 : entry X (absQ Y cQ) w x =
          entry X (absQ Y cQ) x x :=
        SquareBatch62B4.entry_absQ_eq_of_cube_topQ_eq
          hp hq hr hpq hpr hqr hs hY.1 habs.hsubQ
          (by rw [hwP, hxP]) (by rw [hwQ, hxQ])
          (by rw [hwR, hxR]) (hC'constQ w hw x hx)
      have h2 := SquareBatch58B2.entry_hermitian
        (A := absQ Y cQ) hxX hwX
      have h3 := congrArg star h1
      rw [← h2, star_star] at h3
      rw [h3, SquareBatch58B2.entry_diag hxX]; simp
    rw [sum_congr rfl (fun w hw => by rw [hconst w hw]),
      ← Finset.mul_sum] at hcorner
    exact (mul_eq_zero.mp hcorner).resolve_left
      (div_ne_zero (by exact_mod_cast habsQ.ne') hN)
  -- 常数性（card ≥ 2 时跨型零和耦合；card = 1 时平均即结论）
  have hR0 : cubeVec X (absR Y cR) (cube X a b c) x = 0 := by
    by_cases hcard : 2 ≤ (cube X a b' c).card
    · have hconst : ∀ t ∈ cube X a b' c,
          cubeVec X (absR Y cR) (cube X a b c) t =
            cubeVec X (absR Y cR) (cube X a b c) x := by
        intro t ht
        obtain ⟨htX, -, -, -⟩ :=
          SquareBatch75B7.lows_eq_of_mem_cube ht ht
        set w : Sq p q r → ℂ := fun s =>
          (if s = t then 1 else 0) - (if s = x then 1 else 0)
          with hwdef
        have hsupp : ∀ s ∈ X, s ∉ cube X a b' c → w s = 0 := by
          intro s _ hsC
          have h1 : s ≠ t := fun he => hsC (he ▸ ht)
          have h2 : s ≠ x := fun he => hsC (he ▸ hx)
          simp [hwdef, h1, h2]
        have hsumw : ∑ s ∈ cube X a b' c, w s = 0 := by
          rw [sum_sub_distrib,
            Finset.sum_ite_eq' (cube X a b' c) t (fun _ => (1 : ℂ)),
            Finset.sum_ite_eq' (cube X a b' c) x (fun _ => (1 : ℂ)),
            if_pos ht, if_pos hx]
          ring
        have hcoup : ∀ z ∈ cube X a b c,
            applyVec X (absR Y cR) w z = 0 := by
          intro z hz
          exact (cross_Qedge_applyVec_eq_zero hp hq hr hpq hpr hqr
            hs hY habs huni1 harmQ ha1 hb' hCinjP hCinjQ hCcard
            hC'injP hcard hC'constQ hsupp hsumw hz).2
        have hsumz : ∑ z ∈ cube X a b c,
            applyVec X (absR Y cR) w z = 0 :=
          Finset.sum_eq_zero hcoup
        unfold applyVec at hsumz
        rw [Finset.sum_comm] at hsumz
        have hrestrict : ∑ s ∈ X, ∑ z ∈ cube X a b c,
              entry X (absR Y cR) z s * w s =
            ∑ s ∈ cube X a b' c, ∑ z ∈ cube X a b c,
              entry X (absR Y cR) z s * w s :=
          (Finset.sum_subset (Finset.filter_subset _ _)
            (fun s hsX hsC => by
              rw [hsupp s hsX hsC]
              simp)).symm
        rw [hrestrict] at hsumz
        have hterm : ∀ s ∈ cube X a b' c,
            ∑ z ∈ cube X a b c, entry X (absR Y cR) z s * w s =
              star (cubeVec X (absR Y cR) (cube X a b c) s) * w s := by
          intro s hs
          obtain ⟨hsX, -, -, -⟩ :=
            SquareBatch75B7.lows_eq_of_mem_cube hs hs
          unfold cubeVec
          rw [star_sum, Finset.sum_mul]
          apply sum_congr rfl
          intro z hz
          obtain ⟨hzX, -, -, -⟩ :=
            SquareBatch75B7.lows_eq_of_mem_cube hz hz
          rw [← SquareBatch58B2.entry_hermitian hsX hzX]
        rw [sum_congr rfl hterm] at hsumz
        have hws : ∑ s ∈ cube X a b' c,
            star (cubeVec X (absR Y cR) (cube X a b c) s) * w s =
            star (cubeVec X (absR Y cR) (cube X a b c) t) -
              star (cubeVec X (absR Y cR) (cube X a b c) x) := by
          have h1 : ∑ s ∈ cube X a b' c,
              star (cubeVec X (absR Y cR) (cube X a b c) s) *
                (if s = t then (1 : ℂ) else 0) =
              star (cubeVec X (absR Y cR) (cube X a b c) t) := by
            rw [Finset.sum_eq_single t]
            · simp
            · intro s _ hsne; simp [hsne]
            · intro h; exact absurd ht h
          have h2 : ∑ s ∈ cube X a b' c,
              star (cubeVec X (absR Y cR) (cube X a b c) s) *
                (if s = x then (1 : ℂ) else 0) =
              star (cubeVec X (absR Y cR) (cube X a b c) x) := by
            rw [Finset.sum_eq_single x]
            · simp
            · intro s _ hsne; simp [hsne]
            · intro h; exact absurd hx h
          have hsplit : ∀ s ∈ cube X a b' c,
              star (cubeVec X (absR Y cR) (cube X a b c) s) * w s =
                star (cubeVec X (absR Y cR) (cube X a b c) s) *
                    (if s = t then (1 : ℂ) else 0) -
                  star (cubeVec X (absR Y cR) (cube X a b c) s) *
                    (if s = x then (1 : ℂ) else 0) := by
            intro s _
            simp only [hwdef]
            ring
          rw [sum_congr rfl hsplit, sum_sub_distrib, h1, h2]
        rw [hws] at hsumz
        have hstar : star (cubeVec X (absR Y cR) (cube X a b c) t) =
            star (cubeVec X (absR Y cR) (cube X a b c) x) := by
          linear_combination hsumz
        have h := congrArg star hstar
        rwa [star_star, star_star] at h
      have hsumconst : ∑ t ∈ cube X a b' c,
          cubeVec X (absR Y cR) (cube X a b c) t =
          (cube X a b' c).card *
            cubeVec X (absR Y cR) (cube X a b c) x := by
        rw [sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsumconst] at havg
      exact (mul_eq_zero.mp havg).resolve_left
        (by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne')
    · have hcard1 : (cube X a b' c).card = 1 := by
        have hpos := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      rw [hy] at havg
      simp at havg
      have hxeq : x = y := by
        have : x ∈ ({y} : Finset (Sq p q r)) := hy ▸ hx
        simpa using this
      rw [hxeq]
      exact havg
  refine ⟨hR0, ?_⟩
  have htotal := SquareBatch63B4.cubeVec_add_add hs hblocks
    (C := cube X a b c) hxX
  have hxC : x ∉ cube X a b c := by
    intro hmem
    simp only [cube, mem_filter] at hmem
    rw [hxQ] at hmem
    exact hb' hmem.2.2.1
  rw [if_neg hxC] at htotal
  have hQ0 : cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
    unfold cubeVec
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hzX, -, -, -⟩ :=
      SquareBatch75B7.lows_eq_of_mem_cube hz hz
    have hzQ : lowQ z = b := by
      simp only [cube, mem_filter] at hz; exact hz.2.2.1
    exact hblocks.hoffB x hxX z hzX (by rw [hxQ, hzQ]; exact hb')
  linear_combination htotal - hQ0 - hR0

/-- PQ 立方 inactive `Q_R` 常数向量路由二分：
若所有 P 邻立方 `λ_P` 分子正、所有 PQ 型 Q 邻立方
`λ_Q` 分子正（PR 型 Q 邻区由跨型常数耦合消失），
则 `Q_R 1_C` 支撑在 `C` 内，特征值
`k|absR|/N ∈ (0,1)` 不可能。 -/
theorem local_PQ_inactive_supported_false
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (habsQ : 0 < (absQ Y cQ).card)
    (habsR : 0 < (absR Y cR).card)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (hshapeP : ∀ a' : ℕ,
      ∀ u ∈ cube X a' b c, ∀ v ∈ cube X a' b c,
        topP u = topP v → u = v)
    (hshapeQinjP : ∀ b' : ℕ,
      ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topP u = topP v → u = v)
    (hshapeQ : ∀ b' : ℕ,
      (∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topQ u = topQ v → u = v) ∨
      (∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topQ u = topQ v))
    (hlamP : ∀ a' : ℕ, a' ≠ a →
      (cube X a' b c).Nonempty →
      0 < (p - (cube X a' b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a' b c).card * cP.card)
    (hlamQ : ∀ b' : ℕ, b' ≠ b →
      (∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topQ u = topQ v → u = v) →
      (cube X a b' c).Nonempty →
      0 < (q - (cube X a b' c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X a b' c).card * cQ.card) :
    False := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have hCne : (cube X a b c).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨z0, hz0⟩ := hCne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  set k := (cube X a b c).card with hkdef
  have hkp : k ≤ p :=
    SquareBatch63B4.card_cube_le_of_topP_inj hp hCinjP
  have hkq : k ≤ q :=
    SquareBatch63B4.card_cube_le_of_topQ_inj hq hCinjQ
  set NP := (p - k) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 + k * cP.card
    with hNPdef
  set NQ := (q - k) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 + k * cQ.card
    with hNQdef
  set NR := k * (absR Y cR).card with hNRdef
  have hPval : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x =
        (NP : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch63B4.cubeVec_absP_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubP huni0 harmP hx hCinjP,
      SquareBatch63B4.lambdaP_num_eq_natCast hkp]
  have hQval : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        (NQ : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch63B4.cubeVec_absQ_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubQ huni1 harmQ hx hCinjQ,
      SquareBatch63B4.lambdaQ_num_eq_natCast hkq]
  have hRval : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        (NR : ℂ) / X.card := by
    intro x hx
    rw [SquareBatch63B4.cubeVec_absR_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubR huni2 hx hCconstR]
    push_cast [hNRdef]
    ring
  have hNpos : 0 < X.card := Finset.card_pos.mpr ⟨z0, hz0X⟩
  have hN : (X.card : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hsum_num : NP + NQ + NR = X.card := by
    have htotal := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hz0X
    rw [if_pos hz0, hPval z0 hz0, hQval z0 hz0,
      hRval z0 hz0] at htotal
    have hmul := congrArg (fun t : ℂ => t * X.card) htotal
    simp only [add_mul, div_mul_cancel₀ _ hN, one_mul] at hmul
    exact_mod_cast hmul
  have hNPQpos : 0 < NP + NQ := by
    by_contra hcon
    have hzero : NP + NQ = 0 := Nat.eq_zero_of_not_pos hcon
    obtain ⟨hNP0, hNQ0⟩ := Nat.add_eq_zero.mp hzero
    have hkp_eq : k = p := by
      have h1 : (p - k) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 = 0 :=
        (Nat.add_eq_zero.mp hNP0).1
      rcases Nat.mul_eq_zero.mp h1 with h | h
      · omega
      · omega
    have hkq_eq : k = q := by
      have h1 : (q - k) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 = 0 :=
        (Nat.add_eq_zero.mp hNQ0).1
      rcases Nat.mul_eq_zero.mp h1 with h | h
      · omega
      · omega
    exact hpq (hkp_eq ▸ hkq_eq)
  have hNRpos : 0 < NR := Nat.mul_pos (by omega) habsR
  have hγ0 : (0 : ℝ) ≤ NR / X.card :=
    div_nonneg (by exact_mod_cast hNRpos.le)
      (by exact_mod_cast hNpos.le)
  have hγ1 : (NR : ℝ) / X.card < 1 := by
    rw [div_lt_one (by exact_mod_cast hNpos)]
    exact_mod_cast (by omega : NR < X.card)
  have hinside : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        ((NR / X.card : ℝ) : ℂ) := by
    intro x hx
    rw [hRval x hx]
    push_cast
    ring
  have houtside : ∀ x ∈ X, x ∉ cube X a b c →
      cubeVec X (absR Y cR) (cube X a b c) x = 0 := by
    intro x hx hxC
    by_cases hR : lowR x = c
    · by_cases hP : lowP x = a
      · by_cases hQ : lowQ x = b
        · exact absurd (by
            simp only [cube, mem_filter]
            exact ⟨hx, hP, hQ, hR⟩) hxC
        · -- Q 邻区
          have hxmem : x ∈ cube X a (lowQ x) c := by
            simp only [cube, mem_filter]
            exact ⟨hx, hP, trivial, hR⟩
          rcases hshapeQ (lowQ x) with hinjQ | hconstQ
          · unfold cubeVec
            apply Finset.sum_eq_zero
            intro z hz
            obtain ⟨hzX, -, -, -⟩ :=
              SquareBatch75B7.lows_eq_of_mem_cube hz hz
            have hzP : lowP z = a := by
              simp only [cube, mem_filter] at hz; exact hz.2.1
            have hzQ : lowQ z = b := by
              simp only [cube, mem_filter] at hz; exact hz.2.2.1
            have hzR : lowR z = c := by
              simp only [cube, mem_filter] at hz; exact hz.2.2.2
            have hcardle : (cube X a (lowQ x) c).card ≤ q :=
              SquareBatch63B4.card_cube_le_of_topQ_inj hq hinjQ
            have hlam : ((q : ℂ) - (cube X a (lowQ x) c).card) *
                  SquareStar.aCount (Y.image SquareStar.ePt) 1 +
                (cube X a (lowQ x) c).card * cQ.card ≠ 0 := by
              rw [SquareBatch63B4.lambdaQ_num_eq_natCast hcardle]
              exact_mod_cast
                (hlamQ (lowQ x) hQ hinjQ ⟨x, hxmem⟩).ne'
            exact SquareBatch63B4.incoming_R_eq_zero_of_lambdaQ_ne
              hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1
              hzX hzP hzR (by rw [hzQ]; exact Ne.symm hQ)
              hinjQ hlam x hxmem
          · exact (cubeVec_eq_zero_of_Qneighbor_PR hp hq hr
              hpq hpr hqr hs hY habs huni1 harmQ ha1 habsQ hQ
              hCinjP hCinjQ hCcard (hshapeQinjP (lowQ x))
              hconstQ hxmem).1
      · by_cases hQ : lowQ x = b
        · -- P 邻区
          have hxmem : x ∈ cube X (lowP x) b c := by
            simp only [cube, mem_filter]
            exact ⟨hx, trivial, hQ, hR⟩
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, -, -, -⟩ :=
            SquareBatch75B7.lows_eq_of_mem_cube hz hz
          have hzP : lowP z = a := by
            simp only [cube, mem_filter] at hz; exact hz.2.1
          have hzQ : lowQ z = b := by
            simp only [cube, mem_filter] at hz; exact hz.2.2.1
          have hzR : lowR z = c := by
            simp only [cube, mem_filter] at hz; exact hz.2.2.2
          have hcardle : (cube X (lowP x) b c).card ≤ p :=
            SquareBatch63B4.card_cube_le_of_topP_inj hp
              (hshapeP (lowP x))
          have hlam : ((p : ℂ) - (cube X (lowP x) b c).card) *
                SquareStar.aCount (Y.image SquareStar.ePt) 0 +
              (cube X (lowP x) b c).card * cP.card ≠ 0 := by
            rw [SquareBatch63B4.lambdaP_num_eq_natCast hcardle]
            exact_mod_cast
              (hlamP (lowP x) hP ⟨x, hxmem⟩).ne'
          exact SquareBatch63B4.incoming_R_eq_zero_of_lambdaP_ne
            hp hq hr hpq hpr hqr hs hY habs huni0 harmP ha0
            hzX hzQ hzR (by rw [hzP]; exact Ne.symm hP)
            (hshapeP (lowP x)) hlam x hxmem
        · exact (SquareBatch75B7.cubeVec_eq_zero_of_two_lows_ne
            hs hblocks hx).2.2 hP hQ
    · unfold cubeVec
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨hzX, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube hz hz
      have hzR : lowR z = c := by
        simp only [cube, mem_filter] at hz; exact hz.2.2.2
      exact hblocks.hoffC x hx z hzX (by rw [hzR]; exact hR)
  have hγ := eq_zero_of_cubeVec_supported hs hblocks.hC
    (Finset.filter_subset _ _) ⟨z0, hz0⟩ hγ0 hγ1 hinside houtside
  have hγpos : (0 : ℝ) < NR / X.card :=
    div_pos (by exact_mod_cast hNRpos) (by exact_mod_cast hNpos)
  linarith

/-- **中心轴二分（PQ 支）**：PQ 立方存在且邻立方
形状如上时，中心不能同时有 P、Q 分量
（`z_P > 0 ∧ z_Q > 0` 不可能）。 -/
theorem not_centerP_and_centerQ_of_PQ_cube
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (habsQ : 0 < (absQ Y cQ).card)
    (habsR : 0 < (absR Y cR).card)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (hshapeP : ∀ a' : ℕ,
      ∀ u ∈ cube X a' b c, ∀ v ∈ cube X a' b c,
        topP u = topP v → u = v)
    (hshapeQinjP : ∀ b' : ℕ,
      ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topP u = topP v → u = v)
    (hshapeQ : ∀ b' : ℕ,
      (∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topQ u = topQ v → u = v) ∨
      (∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topQ u = topQ v))
    (hzP : 0 < cP.card) (hzQ : 0 < cQ.card) :
    False :=
  local_PQ_inactive_supported_false hp hq hr hpq hpr hqr
    hs hY habs huni0 huni1 huni2 harmP harmQ ha0 ha1
    habsQ habsR hCinjP hCinjQ hCcard hCconstR
    hshapeP hshapeQinjP hshapeQ
    (fun a' _ hne => by
      obtain ⟨x, hx⟩ := hne
      have hpos : 0 < (cube X a' b c).card * cP.card :=
        Nat.mul_pos (Finset.card_pos.mpr ⟨x, hx⟩) hzP
      omega)
    (fun b' _ _ hne => by
      obtain ⟨x, hx⟩ := hne
      have hpos : 0 < (cube X a b' c).card * cQ.card :=
        Nat.mul_pos (Finset.card_pos.mpr ⟨x, hx⟩) hzQ
      omega)

/-- PQ 立方三块常数行和分子数据（满立方消费形）。 -/
theorem pq_lambda_data
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (hCne : (cube X a b c).Nonempty) :
    ∃ NP NQ NR : ℕ,
      NP = (p - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a b c).card * cP.card ∧
      NQ = (q - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X a b c).card * cQ.card ∧
      NR = (cube X a b c).card * (absR Y cR).card ∧
      NP + NQ + NR = X.card ∧
      (∀ x ∈ cube X a b c,
        cubeVec X (absP Y cP) (cube X a b c) x =
          (NP : ℂ) / X.card) ∧
      (∀ x ∈ cube X a b c,
        cubeVec X (absQ Y cQ) (cube X a b c) x =
          (NQ : ℂ) / X.card) ∧
      (∀ x ∈ cube X a b c,
        cubeVec X (absR Y cR) (cube X a b c) x =
          (NR : ℂ) / X.card) := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  obtain ⟨z0, hz0⟩ := hCne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  have hkp : (cube X a b c).card ≤ p :=
    SquareBatch63B4.card_cube_le_of_topP_inj hp hCinjP
  have hkq : (cube X a b c).card ≤ q :=
    SquareBatch63B4.card_cube_le_of_topQ_inj hq hCinjQ
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have htotal := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hz0X
    rw [if_pos hz0,
      SquareBatch63B4.cubeVec_absP_of_mem_cube hp hq hr
        hpq hpr hqr hs hY habs.hsubP huni0 harmP hz0 hCinjP,
      SquareBatch63B4.cubeVec_absQ_of_mem_cube hp hq hr
        hpq hpr hqr hs hY habs.hsubQ huni1 harmQ hz0 hCinjQ,
      SquareBatch63B4.cubeVec_absR_of_mem_cube hp hq hr
        hpq hpr hqr hs hY habs.hsubR huni2 hz0 hCconstR,
      SquareBatch63B4.lambdaP_num_eq_natCast hkp,
      SquareBatch63B4.lambdaQ_num_eq_natCast hkq] at htotal
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨z0, hz0X⟩).ne'
    have hmul := congrArg (fun t : ℂ => t * X.card) htotal
    simp only [add_mul, div_mul_cancel₀ _ hN, one_mul] at hmul
    push_cast at hmul
    exact_mod_cast hmul
  · intro x hx
    rw [SquareBatch63B4.cubeVec_absP_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubP huni0 harmP hx hCinjP,
      SquareBatch63B4.lambdaP_num_eq_natCast hkp]
  · intro x hx
    rw [SquareBatch63B4.cubeVec_absQ_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubQ huni1 harmQ hx hCinjQ,
      SquareBatch63B4.lambdaQ_num_eq_natCast hkq]
  · intro x hx
    rw [SquareBatch63B4.cubeVec_absR_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubR huni2 hx hCconstR]
    push_cast
    ring

/-- **local full cube（中心 P 支）**：`z_P > 0` 时
PQ 立方满 `q` 且 `z_Q = 0`。`Q_Q 1_C` 路由：
P 邻区 incoming（`λ_P > 0`）、R 邻区 inactive
常数耦合、其余 offblock；支撑 + `λ_Q < 1`
（`λ_R > 0`）给 `λ_Q = 0`。 -/
theorem full_PQ_cube_of_centerP_pos
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (habsR : 0 < (absR Y cR).card)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (hshapeP : ∀ a' : ℕ,
      ∀ u ∈ cube X a' b c, ∀ v ∈ cube X a' b c,
        topP u = topP v → u = v)
    (hzPpos : 0 < cP.card) :
    (cube X a b c).card = q ∧ cQ.card = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have hCne : (cube X a b c).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨z0, hz0⟩ := hCne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  obtain ⟨NP, NQ, NR, -, hNQdef, hNRdef, hsum_num, -, hQval, -⟩ :=
    pq_lambda_data hp hq hr hpq hpr hqr hs hY habs
      huni0 huni1 huni2 harmP harmQ hCinjP hCinjQ hCconstR ⟨z0, hz0⟩
  have hNpos : 0 < X.card := Finset.card_pos.mpr ⟨z0, hz0X⟩
  have hNRpos : 0 < NR := by
    rw [hNRdef]
    exact Nat.mul_pos (by omega) habsR
  have hγ0 : (0 : ℝ) ≤ NQ / X.card :=
    div_nonneg (by positivity) (by exact_mod_cast hNpos.le)
  have hγ1 : (NQ : ℝ) / X.card < 1 := by
    rw [div_lt_one (by exact_mod_cast hNpos)]
    exact_mod_cast (by omega : NQ < X.card)
  have hinside : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        ((NQ / X.card : ℝ) : ℂ) := by
    intro x hx
    rw [hQval x hx]
    push_cast
    ring
  have houtside : ∀ x ∈ X, x ∉ cube X a b c →
      cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
    intro x hx hxC
    by_cases hQ : lowQ x = b
    · by_cases hP : lowP x = a
      · by_cases hR : lowR x = c
        · exact absurd (by
            simp only [cube, mem_filter]
            exact ⟨hx, hP, hQ, hR⟩) hxC
        · exact (cubeVec_eq_zero_of_Rneighbor_PQ hp hq hr
            hpq hpr hqr hs hY habs huni2 habsR ⟨z0, hz0⟩
            hCconstR hx hP hQ hR).2
      · by_cases hR : lowR x = c
        · have hxmem : x ∈ cube X (lowP x) b c := by
            simp only [cube, mem_filter]
            exact ⟨hx, trivial, hQ, hR⟩
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, -, -, -⟩ :=
            SquareBatch75B7.lows_eq_of_mem_cube hz hz
          have hzP : lowP z = a := by
            simp only [cube, mem_filter] at hz; exact hz.2.1
          have hzQ : lowQ z = b := by
            simp only [cube, mem_filter] at hz; exact hz.2.2.1
          have hzR : lowR z = c := by
            simp only [cube, mem_filter] at hz; exact hz.2.2.2
          have hcardle : (cube X (lowP x) b c).card ≤ p :=
            SquareBatch63B4.card_cube_le_of_topP_inj hp
              (hshapeP (lowP x))
          have hlam : ((p : ℂ) - (cube X (lowP x) b c).card) *
                SquareStar.aCount (Y.image SquareStar.ePt) 0 +
              (cube X (lowP x) b c).card * cP.card ≠ 0 := by
            rw [SquareBatch63B4.lambdaP_num_eq_natCast hcardle]
            have hpos : 0 < (p - (cube X (lowP x) b c).card) *
                  SquareStar.aCount (Y.image SquareStar.ePt) 0 +
                (cube X (lowP x) b c).card * cP.card := by
              have h1 : 0 < (cube X (lowP x) b c).card * cP.card :=
                Nat.mul_pos (Finset.card_pos.mpr ⟨x, hxmem⟩) hzPpos
              omega
            exact_mod_cast hpos.ne'
          exact SquareBatch63B4.incoming_Q_eq_zero_of_lambdaP_ne
            hp hq hr hpq hpr hqr hs hY habs huni0 harmP ha0
            hzX hzQ hzR (by rw [hzP]; exact Ne.symm hP)
            (hshapeP (lowP x)) hlam x hxmem
        · exact (SquareBatch75B7.cubeVec_eq_zero_of_two_lows_ne
            hs hblocks hx).2.1 hP hR
    · unfold cubeVec
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨hzX, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube hz hz
      have hzQ : lowQ z = b := by
        simp only [cube, mem_filter] at hz; exact hz.2.2.1
      exact hblocks.hoffB x hx z hzX (by rw [hzQ]; exact hQ)
  have hγ := eq_zero_of_cubeVec_supported hs hblocks.hB
    (Finset.filter_subset _ _) ⟨z0, hz0⟩ hγ0 hγ1 hinside houtside
  have hNQ0 : NQ = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < NQ / X.card :=
      div_pos (by exact_mod_cast Nat.pos_of_ne_zero hne)
        (by exact_mod_cast hNpos)
    linarith
  rw [hNQdef] at hNQ0
  obtain ⟨h1, h2⟩ := Nat.add_eq_zero.mp hNQ0
  have hkq : (cube X a b c).card ≤ q :=
    SquareBatch63B4.card_cube_le_of_topQ_inj hq hCinjQ
  constructor
  · rcases Nat.mul_eq_zero.mp h1 with h | h
    · omega
    · omega
  · rcases Nat.mul_eq_zero.mp h2 with h | h
    · omega
    · exact h

/-- **local full cube（中心 Q 支）**：`z_Q > 0` 时
PQ 立方满 `p` 且 `z_P = 0`。`Q_P 1_C` 路由：
Q 邻区 PQ 型 incoming（`λ_Q > 0`）、PR 型跨型常数
耦合、R 邻区 inactive 常数耦合、其余 offblock。 -/
theorem full_PQ_cube_of_centerQ_pos
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (habsQ : 0 < (absQ Y cQ).card)
    (habsR : 0 < (absR Y cR).card)
    {a b c : ℕ}
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : 2 ≤ (cube X a b c).card)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (hshapeQinjP : ∀ b' : ℕ,
      ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topP u = topP v → u = v)
    (hshapeQ : ∀ b' : ℕ,
      (∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topQ u = topQ v → u = v) ∨
      (∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
        topQ u = topQ v))
    (hzQ : 0 < cQ.card) :
    (cube X a b c).card = p ∧ cP.card = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have hCne : (cube X a b c).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨z0, hz0⟩ := hCne
  obtain ⟨hz0X, -, -, -⟩ :=
    SquareBatch75B7.lows_eq_of_mem_cube hz0 hz0
  obtain ⟨NP, NQ, NR, hNPdef, hNQdef, -, hsum_num, hPval, -, -⟩ :=
    pq_lambda_data hp hq hr hpq hpr hqr hs hY habs
      huni0 huni1 huni2 harmP harmQ hCinjP hCinjQ hCconstR ⟨z0, hz0⟩
  have hNpos : 0 < X.card := Finset.card_pos.mpr ⟨z0, hz0X⟩
  have hNQpos : 0 < NQ := by
    rw [hNQdef]
    have h1 : 0 < (cube X a b c).card * cQ.card :=
      Nat.mul_pos (by omega) hzQ
    omega
  have hγ0 : (0 : ℝ) ≤ NP / X.card :=
    div_nonneg (by positivity) (by exact_mod_cast hNpos.le)
  have hγ1 : (NP : ℝ) / X.card < 1 := by
    rw [div_lt_one (by exact_mod_cast hNpos)]
    exact_mod_cast (by omega : NP < X.card)
  have hinside : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x =
        ((NP / X.card : ℝ) : ℂ) := by
    intro x hx
    rw [hPval x hx]
    push_cast
    ring
  have houtside : ∀ x ∈ X, x ∉ cube X a b c →
      cubeVec X (absP Y cP) (cube X a b c) x = 0 := by
    intro x hx hxC
    by_cases hP : lowP x = a
    · by_cases hQ : lowQ x = b
      · by_cases hR : lowR x = c
        · exact absurd (by
            simp only [cube, mem_filter]
            exact ⟨hx, hP, hQ, hR⟩) hxC
        · exact (cubeVec_eq_zero_of_Rneighbor_PQ hp hq hr
            hpq hpr hqr hs hY habs huni2 habsR ⟨z0, hz0⟩
            hCconstR hx hP hQ hR).1
      · by_cases hR : lowR x = c
        · have hxmem : x ∈ cube X a (lowQ x) c := by
            simp only [cube, mem_filter]
            exact ⟨hx, hP, trivial, hR⟩
          rcases hshapeQ (lowQ x) with hinjQ | hconstQ
          · unfold cubeVec
            apply Finset.sum_eq_zero
            intro z hz
            obtain ⟨hzX, -, -, -⟩ :=
              SquareBatch75B7.lows_eq_of_mem_cube hz hz
            have hzP : lowP z = a := by
              simp only [cube, mem_filter] at hz; exact hz.2.1
            have hzQ' : lowQ z = b := by
              simp only [cube, mem_filter] at hz; exact hz.2.2.1
            have hzR : lowR z = c := by
              simp only [cube, mem_filter] at hz; exact hz.2.2.2
            have hcardle : (cube X a (lowQ x) c).card ≤ q :=
              SquareBatch63B4.card_cube_le_of_topQ_inj hq hinjQ
            have hlam : ((q : ℂ) - (cube X a (lowQ x) c).card) *
                  SquareStar.aCount (Y.image SquareStar.ePt) 1 +
                (cube X a (lowQ x) c).card * cQ.card ≠ 0 := by
              rw [SquareBatch63B4.lambdaQ_num_eq_natCast hcardle]
              have hpos : 0 < (q - (cube X a (lowQ x) c).card) *
                    SquareStar.aCount (Y.image SquareStar.ePt) 1 +
                  (cube X a (lowQ x) c).card * cQ.card := by
                have h1 : 0 < (cube X a (lowQ x) c).card * cQ.card :=
                  Nat.mul_pos (Finset.card_pos.mpr ⟨x, hxmem⟩) hzQ
                omega
              exact_mod_cast hpos.ne'
            exact SquareBatch63B4.incoming_P_eq_zero_of_lambdaQ_ne
              hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1
              hzX hzP hzR (by rw [hzQ']; exact Ne.symm hQ)
              hinjQ hlam x hxmem
          · exact (cubeVec_eq_zero_of_Qneighbor_PR hp hq hr
              hpq hpr hqr hs hY habs huni1 harmQ ha1 habsQ hQ
              hCinjP hCinjQ hCcard (hshapeQinjP (lowQ x))
              hconstQ hxmem).2
        · exact (SquareBatch75B7.cubeVec_eq_zero_of_two_lows_ne
            hs hblocks hx).1 hQ hR
    · unfold cubeVec
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨hzX, -, -, -⟩ :=
        SquareBatch75B7.lows_eq_of_mem_cube hz hz
      have hzP : lowP z = a := by
        simp only [cube, mem_filter] at hz; exact hz.2.1
      exact hblocks.hoffA x hx z hzX (by rw [hzP]; exact hP)
  have hγ := eq_zero_of_cubeVec_supported hs hblocks.hA
    (Finset.filter_subset _ _) ⟨z0, hz0⟩ hγ0 hγ1 hinside houtside
  have hNP0 : NP = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < NP / X.card :=
      div_pos (by exact_mod_cast Nat.pos_of_ne_zero hne)
        (by exact_mod_cast hNpos)
    linarith
  rw [hNPdef] at hNP0
  obtain ⟨h1, h2⟩ := Nat.add_eq_zero.mp hNP0
  have hkp : (cube X a b c).card ≤ p :=
    SquareBatch63B4.card_cube_le_of_topP_inj hp hCinjP
  constructor
  · rcases Nat.mul_eq_zero.mp h1 with h | h
    · omega
    · omega
  · rcases Nat.mul_eq_zero.mp h2 with h | h
    · omega
    · exact h

/-- **binary 无序交换**（`k = 2`）：邻点 `z` 的 topP
匹配点 `tP` 与 topQ 匹配点 `tQ` 不同时，零和测试
向量 `δ_{tP} - δ_{tQ}` 的匹配质量为 `M_P = 1`、
`M_Q = -1`，匹配方程退化为 `p c0 = q d0`。
即 binary palette 只能无序交换，不能有序错配。 -/
theorem same_PQ_binary_swap
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {a b c c' : ℕ} (hc' : c' ≠ c)
    (hCinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hCinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hCcard : (cube X a b c).card = 2)
    (hCconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    {z tP tQ : Sq p q r} (hz : z ∈ cube X a b c')
    (htP : tP ∈ cube X a b c) (htQ : tQ ∈ cube X a b c)
    (htPmatch : topP tP = topP z)
    (htQmatch : topQ tQ = topQ z)
    (htPne : tP ≠ tQ) :
    ∃ c0 d0 : ℂ, p * c0 = q * d0 ∧
      ∀ (w : Sq p q r → ℂ),
        (∀ t ∈ X, t ∉ cube X a b c → w t = 0) →
        (∑ t ∈ cube X a b c, w t = 0) →
        ∀ z' ∈ cube X a b c',
          p * c0 * ∑ t ∈ cube X a b c,
              (if topP t = topP z' then w t else 0) +
            q * d0 * ∑ t ∈ cube X a b c,
              (if topQ t = topQ z' then w t else 0) = 0 := by
  classical
  obtain ⟨c0, d0, hmatch⟩ := same_PQ_match_equation hp hq hr
    hpq hpr hqr hs hY habs hc' hCinjP hCinjQ
    (by omega) hCconstR
  refine ⟨c0, d0, ?_, hmatch⟩
  set w : Sq p q r → ℂ := fun t =>
    (if t = tP then 1 else 0) - (if t = tQ then 1 else 0) with hwdef
  have hsupp : ∀ t ∈ X, t ∉ cube X a b c → w t = 0 := by
    intro t _ htC
    have h1 : t ≠ tP := fun he => htC (he ▸ htP)
    have h2 : t ≠ tQ := fun he => htC (he ▸ htQ)
    simp [hwdef, h1, h2]
  have hsumw : ∑ t ∈ cube X a b c, w t = 0 := by
    rw [sum_sub_distrib,
      Finset.sum_ite_eq' (cube X a b c) tP (fun _ => (1 : ℂ)),
      Finset.sum_ite_eq' (cube X a b c) tQ (fun _ => (1 : ℂ)),
      if_pos htP, if_pos htQ]
    ring
  have heq := hmatch w hsupp hsumw z hz
  have hMP : ∑ t ∈ cube X a b c,
      (if topP t = topP z then w t else 0) = 1 := by
    rw [Finset.sum_eq_single tP]
    · simp [hwdef, htPmatch, htPne]
    · intro t ht htne
      by_cases hm : topP t = topP z
      · exfalso
        exact htne (hCinjP t ht tP htP (by rw [hm, htPmatch]))
      · simp [hm]
    · intro h; exact absurd htP h
  have hMQ : ∑ t ∈ cube X a b c,
      (if topQ t = topQ z then w t else 0) = -1 := by
    rw [Finset.sum_eq_single tQ]
    · simp [hwdef, htQmatch, Ne.symm htPne]
    · intro t ht htne
      by_cases hm : topQ t = topQ z
      · exfalso
        exact htne (hCinjQ t ht tQ htQ (by rw [hm, htQmatch]))
      · simp [hm]
    · intro h; exact absurd htQ h
  rw [hMP, hMQ] at heq
  linear_combination heq

/-! ## §8 线限制源标签块：因子化、迹与 B1 接口 -/

/-- **源标签块入口公式**：`A_s = {y ∈ armQ Y :
lowQ y = s}` 在低 P/Q 相同两点间的入口只经
`ζ_q^{s ΔtopQ}` 与源 `topR` 标签相位
`ζ_r^{ΔlowR · topR y}`。 -/
theorem entry_armQ_filter_lowQ
    {X Y : Finset (Sq p q r)} {s : ℕ}
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    entry X ((armQ Y).filter (fun y => lowQ y = s)) x z =
      (X.card : ℂ)⁻¹ *
        ((ZMod.stdAddChar (1 : ZMod q) ^
            (topQ x + q - topQ z)) ^ s *
          ∑ y ∈ (armQ Y).filter (fun y => lowQ y = s),
            (ZMod.stdAddChar (1 : ZMod r) ^
              (lowR x + r - lowR z)) ^ topR y) := by
  classical
  have hphase : ∀ y ∈ (armQ Y).filter (fun y => lowQ y = s),
      productChar x y * star (productChar z y) =
        (ZMod.stdAddChar (1 : ZMod q) ^
            (topQ x + q - topQ z)) ^ s *
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ topR y := by
    intro y hy
    obtain ⟨hyarm, hyQeq⟩ := mem_filter.mp hy
    obtain ⟨-, hyP, hyR, -⟩ := mem_filter.mp hyarm
    rw [productChar_phase, phaseP_of_lowP_eq hP, hyP, pow_zero,
      one_mul, phaseQ_of_lowQ_eq hQ, hyQeq,
      phaseR_of_lowR_y_zero hyR]
  rw [SquareBatch58B2.entry_formula hz, sum_congr rfl hphase,
    ← Finset.mul_sum]

/-- **源标签因子化**：入口写成至多
`d = |topR(A_s)|` 个分离项之和
`∑_τ (m_τ/N) φ_τ(x) ψ_τ(z)`，其中 `m_τ` 为源
标签 `τ` 的重数，`φ_τ(x) = ζ_q^{s·topQ x}
ζ_r^{lowR x·τ}`，`ψ_τ(z)` 为共轭相位
（正指数写法）。故限制矩阵秩 `≤ d` 的因子化输入
无条件成立；秩恰为 `d` 需 B1 Fourier minor。 -/
theorem entry_armQ_filter_lowQ_eq_sum_labels
    {X Y : Finset (Sq p q r)} {s : ℕ}
    {x z : Sq p q r} (hz : z ∈ X)
    (hP : lowP x = lowP z) (hQ : lowQ x = lowQ z) :
    entry X ((armQ Y).filter (fun y => lowQ y = s)) x z =
      ∑ τ ∈ ((armQ Y).filter (fun y => lowQ y = s)).image topR,
        ((X.card : ℂ)⁻¹ *
            (((armQ Y).filter (fun y => lowQ y = s)).filter
              (fun y => topR y = τ)).card) *
          ((ZMod.stdAddChar (1 : ZMod q) ^ (s * topQ x)) *
            (ZMod.stdAddChar (1 : ZMod r) ^ (lowR x * τ))) *
          ((ZMod.stdAddChar (1 : ZMod q) ^ (s * (q - topQ z))) *
            (ZMod.stdAddChar (1 : ZMod r) ^ ((r - lowR z) * τ))) := by
  classical
  set A := (armQ Y).filter (fun y => lowQ y = s) with hAdef
  rw [entry_armQ_filter_lowQ hz hP hQ]
  have hgroup : ∑ y ∈ A,
        (ZMod.stdAddChar (1 : ZMod r) ^
          (lowR x + r - lowR z)) ^ topR y =
      ∑ τ ∈ A.image topR,
        ((A.filter (fun y => topR y = τ)).card : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ τ := by
    rw [← sum_fiberwise_of_maps_to (s := A) (t := A.image topR)
      (g := topR) (fun y hy => mem_image.mpr ⟨y, hy, rfl⟩)]
    apply sum_congr rfl
    intro τ _
    have hconst : ∑ y ∈ A.filter (fun y => topR y = τ),
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ topR y =
        ∑ _y ∈ A.filter (fun y => topR y = τ),
          (ZMod.stdAddChar (1 : ZMod r) ^
            (lowR x + r - lowR z)) ^ τ :=
      sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro τ _
  have htopQz : topQ z < q :=
    topQ_lt (Nat.pos_of_ne_zero (NeZero.ne q)) z
  have hlowRz : lowR z < r :=
    lowR_lt (Nat.pos_of_ne_zero (NeZero.ne r)) z
  have hexpQ : (topQ x + q - topQ z) * s =
      s * topQ x + s * (q - topQ z) := by
    have h1 : topQ x + q - topQ z = topQ x + (q - topQ z) := by
      omega
    rw [h1]
    ring
  have hexpR : (lowR x + r - lowR z) * τ =
      lowR x * τ + (r - lowR z) * τ := by
    have h1 : lowR x + r - lowR z = lowR x + (r - lowR z) := by
      omega
    rw [h1]
    ring
  have hphaseQ : (ZMod.stdAddChar (1 : ZMod q) ^
        (topQ x + q - topQ z)) ^ s =
      (ZMod.stdAddChar (1 : ZMod q) ^ (s * topQ x)) *
        (ZMod.stdAddChar (1 : ZMod q) ^ (s * (q - topQ z))) := by
    rw [← pow_mul, hexpQ, pow_add]
  have hphaseR : (ZMod.stdAddChar (1 : ZMod r) ^
        (lowR x + r - lowR z)) ^ τ =
      (ZMod.stdAddChar (1 : ZMod r) ^ (lowR x * τ)) *
        (ZMod.stdAddChar (1 : ZMod r) ^ ((r - lowR z) * τ)) := by
    rw [← pow_mul, hexpR, pow_add]
  rw [hphaseQ, hphaseR]
  ring

/-- 源标签块迹与标签数基本界（75B7 迹公式消费）。 -/
theorem armQ_source_label_trace
    {X Y S : Finset (Sq p q r)} {s : ℕ} (hS : S ⊆ X) :
    (∑ x ∈ S,
        entry X ((armQ Y).filter (fun y => lowQ y = s)) x x =
      (S.card : ℂ) *
        ((armQ Y).filter (fun y => lowQ y = s)).card / X.card) ∧
    (((armQ Y).filter (fun y => lowQ y = s)).image topR).card ≤
      ((armQ Y).filter (fun y => lowQ y = s)).card ∧
    (((armQ Y).filter (fun y => lowQ y = s)).Nonempty →
      0 < (((armQ Y).filter (fun y => lowQ y = s)).image
        topR).card) := by
  refine ⟨SquareBatch75B7.entry_restrict_trace hS,
    Finset.card_image_le, fun hne => ?_⟩
  obtain ⟨y, hy⟩ := hne
  exact Finset.card_pos.mpr
    ⟨topR y, mem_image.mpr ⟨y, hy, rfl⟩⟩

/-- 标签数 `d = 1` 时源 `topR` 恒定（`d_B = 1` 形）。 -/
theorem topR_const_of_image_card_eq_one
    {A : Finset (Sq p q r)}
    (h : (A.image topR).card = 1) :
    ∀ u ∈ A, ∀ v ∈ A, topR u = topR v := by
  obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp h
  intro u hu v hv
  have hu' : topR u ∈ A.image topR := mem_image.mpr ⟨u, hu, rfl⟩
  have hv' : topR v ∈ A.image topR := mem_image.mpr ⟨v, hv, rfl⟩
  rw [hτ] at hu' hv'
  simp only [mem_singleton] at hu' hv'
  rw [hu', hv']

/-- **B1 接口登记（条件形，不假设）**：若 B1
Chebotarev/Fourier minor 给限制矩阵秩恰为源标签数
`d`（`hB1_minor_rank_eq_labels`），且线限制幂等给
秩 = 迹（`hIdem_rank_eq_trace`，75B7 幂等 + 线性
代数步），迹侧由 `armQ_source_label_trace` 为
`m·β`，则 `d = m·β`。B3 不假设 minor 本身。 -/
theorem source_label_count_eq_of_B1_interface
    {d rank m : ℕ} {trace β : ℚ}
    (hB1_minor_rank_eq_labels : rank = d)
    (hIdem_rank_eq_trace : (rank : ℚ) = trace)
    (htrace : trace = m * β) :
    (d : ℚ) = m * β := by
  rw [← hB1_minor_rank_eq_labels, hIdem_rank_eq_trace, htrace]

/-! ## §9 回归（真调用）与残余登记 -/

/-- 回归：系数分离在 `(n,H) = (5,6)` 真调用。 -/
example {C : ℕ → ℂ} {S : ℂ}
    (hC : ∀ i < 5, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod 6)} : Set ℂ))
    (hS : S ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod 6)} : Set ℂ))
    (hsum : ∑ i ∈ range 5,
      (ZMod.stdAddChar (1 : ZMod 5) ^ 1) ^ i * C i = S) :
    C 1 = C 2 :=
  coeff_eq_of_sum_mem (by norm_num) (by norm_num) hC
    (by norm_num) hS hsum (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- 回归：两值和在 `n = 5` 真调用。 -/
example {C : ℕ → ℂ} {c : ℂ}
    (hc : ∀ i, 1 ≤ i → i < 5 → C i = c) :
    ∑ i ∈ range 5,
        (ZMod.stdAddChar (1 : ZMod 5) ^ (1 + 5 - 2)) ^ i * C i =
      C 0 + -c := by
  have h := sum_pow_coeff_eq (by norm_num) hc
    (tx := 1) (tz := 2) (by norm_num) (by norm_num)
  simpa using h

/-- 回归：源标签因子化在 `(2,3,5)` 真调用。 -/
example {X Y : Finset (Sq 2 3 5)} {x z : Sq 2 3 5}
    (hz : z ∈ X) (hP : lowP x = lowP z)
    (hQ : lowQ x = lowQ z) :
    entry X ((armQ Y).filter (fun y => lowQ y = 1)) x z =
      ∑ τ ∈ ((armQ Y).filter (fun y => lowQ y = 1)).image topR,
        ((X.card : ℂ)⁻¹ *
            (((armQ Y).filter (fun y => lowQ y = 1)).filter
              (fun y => topR y = τ)).card) *
          ((ZMod.stdAddChar (1 : ZMod 3) ^ (1 * topQ x)) *
            (ZMod.stdAddChar (1 : ZMod 5) ^ (lowR x * τ))) *
          ((ZMod.stdAddChar (1 : ZMod 3) ^ (1 * (3 - topQ z))) *
            (ZMod.stdAddChar (1 : ZMod 5) ^ ((5 - lowR z) * τ))) :=
  entry_armQ_filter_lowQ_eq_sum_labels hz hP hQ

/-- 回归：源标签迹在 `(2,3,5)` 真调用。 -/
example {X Y S : Finset (Sq 2 3 5)} (hS : S ⊆ X) :
    (∑ x ∈ S,
        entry X ((armQ Y).filter (fun y => lowQ y = 1)) x x =
      (S.card : ℂ) *
        ((armQ Y).filter (fun y => lowQ y = 1)).card / X.card) ∧
    (((armQ Y).filter (fun y => lowQ y = 1)).image topR).card ≤
      ((armQ Y).filter (fun y => lowQ y = 1)).card ∧
    (((armQ Y).filter (fun y => lowQ y = 1)).Nonempty →
      0 < (((armQ Y).filter (fun y => lowQ y = 1)).image
        topR).card) :=
  armQ_source_label_trace hS

/-- 回归：B1 接口条件形真调用（不假设 minor）。 -/
example : ((2 : ℕ) : ℚ) = 4 * (1 / 2 : ℚ) :=
  source_label_count_eq_of_B1_interface
    (d := 2) (rank := 2) (m := 4) (trace := 2) (β := 1 / 2)
    rfl (by norm_num) (by norm_num)

/-- 回归：标签数 1 给源 topR 恒定。 -/
example {A : Finset (Sq 2 3 5)}
    (h : (A.image topR).card = 1) :
    ∀ u ∈ A, ∀ v ∈ A, topR u = topR v :=
  topR_const_of_image_card_eq_one h

/-!
### 残余登记（B3 未闭合项，勿标 TwoType 已闭）

已闭（公共 P 轴、对型 `01+02`）：
- 单坐标源臂入口公式与互素分圆域系数分离；
- 跨型 Q/R 边零和耦合消失；
- 同型 PQ–PQ R 边耦合公式、匹配方程、`k ≥ 3`
  palette 分组、binary `k = 2` 无序交换方程
  `p c0 = q d0`；
- PQ 立方 inactive 常数向量路由二分、中心 P/Q
  不能同正（邻立方形状假设下）；
- 中心 P 正 ⇒ PQ 立方满 q 且 z_Q = 0；中心 Q 正
  ⇒ PQ 立方满 p 且 z_P = 0（邻立方形状假设下）；
- 源标签块入口公式、至多 d 项因子化、迹公式、
  d = 1 时源 topR 恒定；B1 minor 接口条件形。

残余：
1. 邻立方形状假设（topP 单射、Q 邻立方 PQ/PR
   二分）尚未从 75B7 palette 分类 + 全局
   pure same-type 假设逐立方导出并对齐
   `TwoType221Core11` 的假设包；单点/空邻立方
   与纯 P 顶比较的排除亦在此对齐步。
2. PR 立方镜像的 local full（中心 P 正 ⇒ 满 r、
   中心 R 正 ⇒ 满 p）与中心 P/R、Q/R 二分未写；
   需镜像 `cubeVec_eq_zero_of_Rneighbor_PQ` 的
   Q 邻区版与跨型 R 边常数耦合版。
3. 线限制秩 = 迹 = 源标签数未无条件闭合：
   因子化只给秩 ≤ d 的输入形；秩恰 d 需 B1
   Chebotarev/Fourier minor（任意子集指数），
   秩 = 迹需线限制幂等（off-line 消失，依赖
   palette 分组/满立方路由的全局组装）+ 幂等
   矩阵秩 = 迹的线性代数步。接口已登记为
   `source_label_count_eq_of_B1_interface`
   的显式假设，未假设 minor。
4. 单个源模式 `s` 的线保持（mode uniqueness）
   与整线满（full-line）结论未证；聚合块
   off-line 消失不自动给单模式保持。
5. 公共轴为 Q/R 时的轴置换对齐、§§3–5 三种
   排序的几何输入组装与矛盾收尾属 B4；
   `TwoType221Core11` 本身未由 B3 闭合。
-/

#check @cross_Qedge_applyVec_eq_zero
#check @cross_Redge_applyVec_eq_zero
#check @same_PQ_Redge_coupling
#check @same_PQ_palette_grouping
#check @same_PQ_binary_swap
#check @local_PQ_inactive_supported_false
#check @not_centerP_and_centerQ_of_PQ_cube
#check @full_PQ_cube_of_centerP_pos
#check @full_PQ_cube_of_centerQ_pos
#check @entry_armQ_filter_lowQ_eq_sum_labels
#check @armQ_source_label_trace
#check @source_label_count_eq_of_B1_interface

#print axioms cross_Qedge_applyVec_eq_zero
#print axioms cross_Redge_applyVec_eq_zero
#print axioms same_PQ_Redge_coupling
#print axioms same_PQ_palette_grouping
#print axioms same_PQ_binary_swap
#print axioms local_PQ_inactive_supported_false
#print axioms not_centerP_and_centerQ_of_PQ_cube
#print axioms full_PQ_cube_of_centerP_pos
#print axioms full_PQ_cube_of_centerQ_pos
#print axioms entry_armQ_filter_lowQ_eq_sum_labels
#print axioms armQ_source_label_trace
#print axioms source_label_count_eq_of_B1_interface

end PaqBRC.SquareBatch76B3
