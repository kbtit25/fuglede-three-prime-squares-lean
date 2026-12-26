module

public import PaqBRC.SquareBatch63B4

@[expose] public section

/-!
# 三平方 batch64 项 64C2：note-221 §§1–5 吸收投影/局部块推进

派单 batch64 C1/C2 节 221 部分，基线 batch63 `0a85a77`。
消费 63B4 receivers（局部块可逆、范数/正交恒等式、平面
强制、零和/tetra 特征值、外质量公式），不重做其机制。
原 5+5 core 签名（`SquareBatch11C` 221 五案）不改；
本批真证推进：

1. **R 轴局部形补齐 + incoming 常数性**：63B4 只有 P/Q
   轴 `αI+βJ` 形与 R inactive 常数形；补 R 轴形、
   `cubeVec` R 值、顶 R 单射基数界、`λ_R` 分子自然数形。
   关键新引理：局部块湮灭的 incoming 向量必为常数
   （`α≠0` 即可，不需 `λ≠0`）——零和向量与之配对为零，
   这是 §1「outside coupling is constant」的入口形。
2. **triple 矛盾（§1）**：三顶全单射立方、零和非零 `w`：
   三块 `Q_D w` 在立方外逐点消失（异一轴靠 incoming
   常数性、异两轴靠 offblock、本轴靠三块和恒等式），
   外质量公式给 `α_P(1−α_P)‖w‖²=0`，与 mask 数据
   `0 < p·a₀ < N` 矛盾。`p·a₀<N` 是 triple mask 的
   数组数据（纸稿由三轴 mask 恒等式导出），在此显式
   作为假设登记，不冒充已从 `TripleType` 导出。
3. **none-type 矛盾（§1）**：每立方 `≤1` 时全立方平面
   （任一朝向），邻立方 `λ_P/λ_Q` 分子恒正，63B4 平面
   矛盾定理直接给 `False`。单点对角幂等单列：对角
   `|abs_D|/N`、三对角和 1、范数恒等式，外耦合消失时
   对角只能 0 或 1。
4. **three-type / two-type / one-type 数组路由**：tetra
   核方程 `1−2/D+4z_D/N=0` 奇轴不可能、二元轴迫
   `z₂=0`；`{2,3,5}` 计数矛盾。二型公共最小/最大/
   中间轴的秩-中心质量算术（§§3–5 本体数组步）。
   一型：`L∣EF` 的四值枚举、nonfull `E=2,m∈{2,3}`、
   `F∣L`、`a_F` 不被 `F` 整除、`N=4mF`、`D∤N`
   （奇旁观者删除的整除输入）。

残余（不冒充核销）：一型显式铺砌构造（`S` tile +
`z(f,d)` shear packing → `TilesG X∧TilesG Y`）、二型
秩数据 `d_C=m_Cβ` 等从真实 projector 导出的几何步、
triple mask `p·a₀<N` 从 `TripleType` 的导出、每立方
`k=`较小活跃素数的全称版。`C=0`（中心质量零）只在
63B4 已证处引用，本批不新假设。atlas S3 cross period
未决与本批无关、未触碰。无新 supply Prop、无
sorry/axiom。顶层正反仍条件。
-/

namespace PaqBRC.SquareBatch64C2

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks entry_union_disjoint entry_empty
  entry_center_subset_const lows_of_mem_cube)
open PaqBRC.SquareBatch63B4 (cubeVec applyVec)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
set_option linter.unusedSectionVars false

/-! ## 1. 通用数组引理：湮灭 ⇒ 常数；三块 applyVec 和 -/

/-- **湮灭向量常数性**（§1「own-edge kernel at most
constants」）：局部块 `αI+βJ`（`α≠0`）湮灭的向量在
立方上恒定。不需常数行和 `λ≠0`（那是 63B4 逐点消失
的更强条件）；零和向量与常数向量配对为零。 -/
theorem eq_const_of_annihilated_local {α : Type*} [DecidableEq α]
    {s : Finset α} {E : α → α → ℂ} {v : α → ℂ} {a b : ℂ}
    (hE : ∀ x ∈ s, ∀ w ∈ s, E x w = (if x = w then a else 0) + b)
    (ha : a ≠ 0)
    (hann : ∀ x ∈ s, ∑ w ∈ s, E x w * v w = 0) :
    ∀ x ∈ s, ∀ x' ∈ s, v x = v x' := by
  classical
  have hrow : ∀ x ∈ s, a * v x + b * ∑ w ∈ s, v w = 0 := by
    intro x hx
    have h := hann x hx
    rw [Finset.sum_congr rfl (g := fun w =>
      ((if x = w then a else 0) + b) * v w)
      (fun w hw => by rw [hE x hx w hw])] at h
    rw [Finset.sum_congr rfl (g := fun w =>
      (if x = w then a * v w else 0) + b * v w)
      (fun w _ => by by_cases hxx : x = w <;> simp [hxx] <;> ring)] at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hsingle : ∑ w ∈ s, (if x = w then a * v w else 0) =
        a * v x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hwx
        simp [Ne.symm hwx]
      · intro hxs
        exact absurd hx hxs
    rw [hsingle] at h
    exact h
  intro x hx x' hx'
  have h1 := hrow x hx
  have h2 := hrow x' hx'
  have : a * v x = a * v x' := by linear_combination h1 - h2
  exact mul_left_cancel₀ ha this

/-- 三块 `applyVec` 总和 = 原向量（投影和恒等，入口形）。 -/
theorem applyVec_add_add {X Y cP cQ cR : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hblocks : AbsBlocks X Y (absP Y cP) (absQ Y cQ)
      (absR Y cR) lowP lowQ lowR)
    (w : Sq p q r → ℂ) {x : Sq p q r} (hx : x ∈ X) :
    applyVec X (absP Y cP) w x + applyVec X (absQ Y cQ) w x +
        applyVec X (absR Y cR) w x = w x := by
  classical
  unfold applyVec
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun z => ind {z} x * w z)
    (fun z _ => by rw [← add_mul, ← add_mul,
      hblocks.entry_sum hs hx])]
  by_cases hxw : w x = 0
  · rw [hxw]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hzx : z = x
    · subst hzx; simp [ind, hxw]
    · simp [ind, Ne.symm hzx]
  · rw [Finset.sum_eq_single x]
    · simp [ind]
    · intro z _ hzx
      simp [ind, Ne.symm hzx]
    · intro h
      exact absurd hx h

/-- 常数入口与零和向量配对为零：`entry A y z` 对
`z ∈ C` 恒定、`w` 支在 `C` 内零和 ⇒ `(Q_A w)(y)=0`。 -/
theorem applyVec_eq_zero_of_entry_const {X A C : Finset (Sq p q r)}
    {w : Sq p q r → ℂ} {y : Sq p q r} {t : ℂ}
    (hC : C ⊆ X)
    (hsupp : ∀ z ∈ X, z ∉ C → w z = 0)
    (hsum : ∑ z ∈ C, w z = 0)
    (hconst : ∀ z ∈ C, entry X A y z = t) :
    applyVec X A w y = 0 := by
  classical
  unfold applyVec
  rw [← Finset.sum_subset hC
    (fun z hzX hzC => by rw [hsupp z hzX hzC, mul_zero])]
  rw [Finset.sum_congr rfl (g := fun z => t * w z)
    (fun z hz => by rw [hconst z hz]), ← Finset.mul_sum, hsum,
    mul_zero]

/-! ## 2. R 轴局部形与 incoming 常数性（六向） -/

/-- **局部形 R**（§1 `α_R I + β_R J`，63B4 缺的第三轴）：
顶 R 单射的立方内
`entry absR x w = (if x = w then r·a₂/N else 0) + (z_R−a₂)/N`。 -/
theorem entry_absR_cube_form {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcR : cR ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harm : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {x w : Sq p q r}
    (hx : x ∈ cube X a b c) (hw : w ∈ cube X a b c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v) :
    entry X (absR Y cR) x w =
      (if x = w then
        (r : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 2 /
          (X.card : ℂ) else 0) +
      ((cR.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 2) /
        (X.card : ℂ) := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
  have hdisj : Disjoint (armR Y) cR :=
    Disjoint.mono (le_refl _) hcR
      SquareBatch11C.disjoint_center_armR.symm
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have harm_entry := SquareBatch61B4.entry_armR_cube hp hq hr hpq
    hpr hqr hs hY huni hwX (hxP.trans hwP.symm)
    (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)
  have hc_entry : entry X cR x w = (cR.card : ℂ) / X.card := by
    rw [entry_center_subset_const hcR (hxP.trans hwP.symm)
      (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)]
    exact SquareBatch58B2.entry_diag hwX
  have harmC : ((armR Y).card : ℂ) =
      ((r : ℂ) - 1) *
        SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [harm, Nat.cast_mul, Nat.cast_sub hr.pos]
    simp
  show entry X (armR Y ∪ cR) x w = _
  rw [entry_union_disjoint hdisj, harm_entry, hc_entry, harmC]
  by_cases htop : topR x = topR w
  · have hxw : x = w := hinj x hx w hw htop
    rw [if_pos htop, if_pos hxw]
    field_simp
    ring
  · have hxw : x ≠ w := fun e => htop (congrArg topR e)
    rw [if_neg htop, if_neg hxw]
    field_simp
    ring

/-- `cubeVec` R 在顶 R 单射立方内 = 常数行和 `λ_R`。 -/
theorem cubeVec_absR_of_mem_cube_inj {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcR : cR ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harm : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v) :
    cubeVec X (absR Y cR) (cube X a b c) x =
      (((r : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        (cube X a b c).card * cR.card) / (X.card : ℂ) :=
  SquareBatch62B4.const_diag_R hp hq hr hpq hpr hqr hs hY hcR
    huni harm hx
    (fun w hw hne htop => hne (hinj w hw x hx htop))

/-- 顶 R 单射的立方大小 `≤ r`。 -/
theorem card_cube_le_of_topR_inj (hr : r.Prime)
    {X : Finset (Sq p q r)} {a b c : ℕ}
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v) :
    (cube X a b c).card ≤ r := by
  have h1 : (cube X a b c).card =
      ((cube X a b c).image topR).card :=
    (Finset.card_image_of_injOn
      (fun u hu v hv h => hinj u hu v hv h)).symm
  have h2 : (cube X a b c).image topR ⊆ Finset.range r := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (topR_lt hr.pos u)
  calc (cube X a b c).card = ((cube X a b c).image topR).card := h1
    _ ≤ (Finset.range r).card := Finset.card_le_card h2
    _ = r := Finset.card_range r

/-- `λ_R` 分子在 `k ≤ r` 时是自然数 cast。 -/
theorem lambdaR_num_eq_natCast {k a2 z : ℕ} (hk : k ≤ r) :
    ((r : ℂ) - k) * a2 + k * z =
      (((r - k) * a2 + k * z : ℕ) : ℂ) := by
  push_cast [Nat.cast_sub hk]
  ring

/-- incoming 常数性通用形：局部块 `B`（`αI+βJ`，`α≠0`）
湮灭 incoming 向量 `entry A · y` ⇒ 其在立方上恒定。 -/
theorem entry_const_in_cube {X A B C : Finset (Sq p q r)}
    {y : Sq p q r} {α β : ℂ}
    (hform : ∀ x ∈ C, ∀ w ∈ C,
      entry X B x w = (if x = w then α else 0) + β)
    (hα : α ≠ 0)
    (hann : ∀ x ∈ C,
      ∑ w ∈ C, entry X B x w * entry X A w y = 0) :
    ∀ z ∈ C, ∀ z' ∈ C, entry X A z y = entry X A z' y :=
  eq_const_of_annihilated_local hform hα hann

/-- **incoming P 常数性（Q 边）**：`y` 在 Q 邻立方时，
`entry absP z y` 对 `z` 在目标立方上恒定（不需 `λ_Q≠0`）。 -/
theorem entry_absP_const_of_lowQ_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harm : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ} {y : Sq p q r} (hy : y ∈ X)
    (hyP : lowP y = a) (hyR : lowR y = c) (hyQ : lowQ y ≠ b)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v) :
    ∀ z ∈ cube X a b c, ∀ z' ∈ cube X a b c,
      entry X (absP Y cP) z y = entry X (absP Y cP) z' y := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply entry_const_in_cube
      (B := absQ Y cQ) (A := absP Y cP)
      (α := (q : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card)
      (β := ((cQ.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 1) / X.card)
    · intro x hx w hw
      exact SquareBatch63B4.entry_absQ_cube_form hp hq hr hpq hpr
        hqr hs hY habs.hsubQ huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hq.pos.ne')
        (by exact_mod_cast ha1.ne')
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_Q_P hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hy
        (by rw [hxQ]; exact fun e => hyQ e.symm)
        (by rw [hxP, hyP]) (by rw [hxR, hyR])
      rwa [hxP, hxQ, hxR] at h
  · intro z hz
    exact absurd ⟨z, hz⟩ hcube

/-- incoming 常数性：`entry_absP_const_of_lowR_ne`（§1，邻边 incoming
向量在目标立方上恒定，不需行和非零）。 -/
theorem entry_absP_const_of_lowR_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harm : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {y : Sq p q r} (hy : y ∈ X)
    (hyP : lowP y = a) (hyQ : lowQ y = b) (hyR : lowR y ≠ c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v) :
    ∀ z ∈ cube X a b c, ∀ z' ∈ cube X a b c,
      entry X (absP Y cP) z y = entry X (absP Y cP) z' y := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply entry_const_in_cube
      (B := absR Y cR) (A := absP Y cP)
      (α := (r : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 2 / X.card)
      (β := ((cR.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 2) / X.card)
    · intro x hx w hw
      exact entry_absR_cube_form hp hq hr hpq hpr
        hqr hs hY habs.hsubR huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hr.pos.ne')
        (by exact_mod_cast ha2.ne')
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_R_P hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hy
        (by rw [hxR]; exact fun e => hyR e.symm)
        (by rw [hxP, hyP]) (by rw [hxQ, hyQ])
      rwa [hxP, hxQ, hxR] at h
  · intro z hz
    exact absurd ⟨z, hz⟩ hcube


/-- incoming 常数性：`entry_absQ_const_of_lowP_ne`（§1，邻边 incoming
向量在目标立方上恒定，不需行和非零）。 -/
theorem entry_absQ_const_of_lowP_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {y : Sq p q r} (hy : y ∈ X)
    (hyQ : lowQ y = b) (hyR : lowR y = c) (hyP : lowP y ≠ a)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v) :
    ∀ z ∈ cube X a b c, ∀ z' ∈ cube X a b c,
      entry X (absQ Y cQ) z y = entry X (absQ Y cQ) z' y := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply entry_const_in_cube
      (B := absP Y cP) (A := absQ Y cQ)
      (α := (p : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
      (β := ((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) / X.card)
    · intro x hx w hw
      exact SquareBatch63B4.entry_absP_cube_form hp hq hr hpq hpr
        hqr hs hY habs.hsubP huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hp.pos.ne')
        (by exact_mod_cast ha0.ne')
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_P_Q hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hy
        (by rw [hxP]; exact fun e => hyP e.symm)
        (by rw [hxQ, hyQ]) (by rw [hxR, hyR])
      rwa [hxP, hxQ, hxR] at h
  · intro z hz
    exact absurd ⟨z, hz⟩ hcube


/-- incoming 常数性：`entry_absQ_const_of_lowR_ne`（§1，邻边 incoming
向量在目标立方上恒定，不需行和非零）。 -/
theorem entry_absQ_const_of_lowR_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harm : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {y : Sq p q r} (hy : y ∈ X)
    (hyP : lowP y = a) (hyQ : lowQ y = b) (hyR : lowR y ≠ c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v) :
    ∀ z ∈ cube X a b c, ∀ z' ∈ cube X a b c,
      entry X (absQ Y cQ) z y = entry X (absQ Y cQ) z' y := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply entry_const_in_cube
      (B := absR Y cR) (A := absQ Y cQ)
      (α := (r : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 2 / X.card)
      (β := ((cR.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 2) / X.card)
    · intro x hx w hw
      exact entry_absR_cube_form hp hq hr hpq hpr
        hqr hs hY habs.hsubR huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hr.pos.ne')
        (by exact_mod_cast ha2.ne')
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch63B4.incoming_annihilation_R_Q hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hy
        (by rw [hxR]; exact fun e => hyR e.symm)
        (by rw [hxP, hyP]) (by rw [hxQ, hyQ])
      rwa [hxP, hxQ, hxR] at h
  · intro z hz
    exact absurd ⟨z, hz⟩ hcube


/-- incoming 常数性：`entry_absR_const_of_lowP_ne`（§1，邻边 incoming
向量在目标立方上恒定，不需行和非零）。 -/
theorem entry_absR_const_of_lowP_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {y : Sq p q r} (hy : y ∈ X)
    (hyQ : lowQ y = b) (hyR : lowR y = c) (hyP : lowP y ≠ a)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v) :
    ∀ z ∈ cube X a b c, ∀ z' ∈ cube X a b c,
      entry X (absR Y cR) z y = entry X (absR Y cR) z' y := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply entry_const_in_cube
      (B := absP Y cP) (A := absR Y cR)
      (α := (p : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
      (β := ((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) / X.card)
    · intro x hx w hw
      exact SquareBatch63B4.entry_absP_cube_form hp hq hr hpq hpr
        hqr hs hY habs.hsubP huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hp.pos.ne')
        (by exact_mod_cast ha0.ne')
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_P_R hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hy
        (by rw [hxP]; exact fun e => hyP e.symm)
        (by rw [hxQ, hyQ]) (by rw [hxR, hyR])
      rwa [hxP, hxQ, hxR] at h
  · intro z hz
    exact absurd ⟨z, hz⟩ hcube


/-- incoming 常数性：`entry_absR_const_of_lowQ_ne`（§1，邻边 incoming
向量在目标立方上恒定，不需行和非零）。 -/
theorem entry_absR_const_of_lowQ_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harm : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ} {y : Sq p q r} (hy : y ∈ X)
    (hyP : lowP y = a) (hyR : lowR y = c) (hyQ : lowQ y ≠ b)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v) :
    ∀ z ∈ cube X a b c, ∀ z' ∈ cube X a b c,
      entry X (absR Y cR) z y = entry X (absR Y cR) z' y := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply entry_const_in_cube
      (B := absQ Y cQ) (A := absR Y cR)
      (α := (q : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card)
      (β := ((cQ.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 1) / X.card)
    · intro x hx w hw
      exact SquareBatch63B4.entry_absQ_cube_form hp hq hr hpq hpr
        hqr hs hY habs.hsubQ huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hq.pos.ne')
        (by exact_mod_cast ha1.ne')
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch63B4.incoming_annihilation_Q_R hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hy
        (by rw [hxQ]; exact fun e => hyQ e.symm)
        (by rw [hxP, hyP]) (by rw [hxR, hyR])
      rwa [hxP, hxQ, hxR] at h
  · intro z hz
    exact absurd ⟨z, hz⟩ hcube

/-! ## 3. triple 型：零和向量外耦合消失与矛盾（§1） -/

/-- **triple 外耦合消失**（§1）：三顶全单射立方内零和
向量 `w`，三块 `Q_D w` 在立方外逐点为零。异两轴靠
本轴消失/offblock，异一轴靠 incoming 常数性（另两块）
+ 三块和恒等式（本块）。不假设中心质量为零。 -/
theorem applyVec_eq_zero_outside_triple_cube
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
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {w : Sq p q r → ℂ}
    (hsupp : ∀ z ∈ X, z ∉ cube X a b c → w z = 0)
    (hsum : ∑ z ∈ cube X a b c, w z = 0)
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    {y : Sq p q r} (hy : y ∈ X) (hyC : y ∉ cube X a b c) :
    applyVec X (absP Y cP) w y = 0 ∧
      applyVec X (absQ Y cQ) w y = 0 ∧
      applyVec X (absR Y cR) w y = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have hsum3 := applyVec_add_add hs hblocks w hy
  rw [hsupp y hy hyC] at hsum3
  -- 入口恒定 ⇒ applyVec 零（共轭转置）
  have hconst_apply : ∀ {A : Finset (Sq p q r)} {t : ℂ},
      (∀ z ∈ cube X a b c, entry X A z y = t) →
      applyVec X A w y = 0 := by
    intro A t ht
    apply applyVec_eq_zero_of_entry_const (A := A) (C := cube X a b c)
      (Finset.filter_subset _ _)
      hsupp hsum (t := star t)
    intro z hz
    obtain ⟨hzX, -, -, -⟩ := lows_of_mem_cube hz
    have hstar := SquareBatch63B4.star_entry (A := A) hy hzX
    rw [ht z hz] at hstar
    rw [← hstar, star_star]
  -- 入口逐点零 ⇒ applyVec 零
  have hzero_apply : ∀ {A : Finset (Sq p q r)},
      (∀ z ∈ cube X a b c, entry X A y z = 0) →
      applyVec X A w y = 0 :=
    fun h => applyVec_eq_zero_of_entry_const
      (Finset.filter_subset _ _) hsupp hsum h
  -- 本轴消失
  have hP0 : lowP y ≠ a → applyVec X (absP Y cP) w y = 0 :=
    fun h => hzero_apply (fun z hz => by
      obtain ⟨hzX, hzP, -, -⟩ := lows_of_mem_cube hz
      exact hblocks.hoffA y hy z hzX (by rw [hzP]; exact h))
  have hQ0 : lowQ y ≠ b → applyVec X (absQ Y cQ) w y = 0 :=
    fun h => hzero_apply (fun z hz => by
      obtain ⟨hzX, -, hzQ, -⟩ := lows_of_mem_cube hz
      exact hblocks.hoffB y hy z hzX (by rw [hzQ]; exact h))
  have hR0 : lowR y ≠ c → applyVec X (absR Y cR) w y = 0 :=
    fun h => hzero_apply (fun z hz => by
      obtain ⟨hzX, -, -, hzR⟩ := lows_of_mem_cube hz
      exact hblocks.hoffC y hy z hzX (by rw [hzR]; exact h))
  -- ≥2 轴 offblock
  have hPQ : lowP y ≠ a → lowQ y ≠ b →
      applyVec X (absR Y cR) w y = 0 :=
    fun h1 h2 => hzero_apply (fun z hz => by
      obtain ⟨hzX, hzP, hzQ, -⟩ := lows_of_mem_cube hz
      exact SquareBatch63B4.entry_C_eq_zero_of_fg_ne hs hblocks
        hy hzX (by rw [hzP]; exact h1) (by rw [hzQ]; exact h2))
  have hPR : lowP y ≠ a → lowR y ≠ c →
      applyVec X (absQ Y cQ) w y = 0 :=
    fun h1 h2 => hzero_apply (fun z hz => by
      obtain ⟨hzX, hzP, -, hzR⟩ := lows_of_mem_cube hz
      exact hblocks.entry_B_eq_zero_of_fh_ne hs hy hzX
        (by rw [hzP]; exact h1) (by rw [hzR]; exact h2))
  have hQR : lowQ y ≠ b → lowR y ≠ c →
      applyVec X (absP Y cP) w y = 0 :=
    fun h1 h2 => hzero_apply (fun z hz => by
      obtain ⟨hzX, -, hzQ, hzR⟩ := lows_of_mem_cube hz
      exact SquareBatch63B4.entry_A_eq_zero_of_gh_ne hs hblocks
        hy hzX (by rw [hzQ]; exact h1) (by rw [hzR]; exact h2))
  by_cases hP : lowP y = a <;> by_cases hQ : lowQ y = b <;>
    by_cases hR : lowR y = c
  · exact absurd (Finset.mem_filter.mpr ⟨hy, hP, hQ, hR⟩) hyC
  · -- 异 R：P/Q 常数性，R 由和
    have h1 : applyVec X (absP Y cP) w y = 0 := by
      by_cases hC : (cube X a b c).Nonempty
      · obtain ⟨z0, hz0⟩ := hC
        exact hconst_apply (fun z hz =>
          entry_absP_const_of_lowR_ne hp hq hr hpq hpr hqr hs hY
            habs huni2 harmR ha2 hy hP hQ hR hinjR z hz z0 hz0)
      · exact hzero_apply (fun z hz => absurd ⟨z, hz⟩ hC)
    have h2 : applyVec X (absQ Y cQ) w y = 0 := by
      by_cases hC : (cube X a b c).Nonempty
      · obtain ⟨z0, hz0⟩ := hC
        exact hconst_apply (fun z hz =>
          entry_absQ_const_of_lowR_ne hp hq hr hpq hpr hqr hs hY
            habs huni2 harmR ha2 hy hP hQ hR hinjR z hz z0 hz0)
      · exact hzero_apply (fun z hz => absurd ⟨z, hz⟩ hC)
    exact ⟨h1, h2, by linear_combination hsum3 - h1 - h2⟩
  · -- 异 Q：P/R 常数性，Q 由和
    have h1 : applyVec X (absP Y cP) w y = 0 := by
      by_cases hC : (cube X a b c).Nonempty
      · obtain ⟨z0, hz0⟩ := hC
        exact hconst_apply (fun z hz =>
          entry_absP_const_of_lowQ_ne hp hq hr hpq hpr hqr hs hY
            habs huni1 harmQ ha1 hy hP hR hQ hinjQ z hz z0 hz0)
      · exact hzero_apply (fun z hz => absurd ⟨z, hz⟩ hC)
    have h3 : applyVec X (absR Y cR) w y = 0 := by
      by_cases hC : (cube X a b c).Nonempty
      · obtain ⟨z0, hz0⟩ := hC
        exact hconst_apply (fun z hz =>
          entry_absR_const_of_lowQ_ne hp hq hr hpq hpr hqr hs hY
            habs huni1 harmQ ha1 hy hP hR hQ hinjQ z hz z0 hz0)
      · exact hzero_apply (fun z hz => absurd ⟨z, hz⟩ hC)
    exact ⟨h1, by linear_combination hsum3 - h1 - h3, h3⟩
  · exact ⟨hQR hQ hR, hQ0 hQ, hR0 hR⟩
  · -- 异 P：Q/R 常数性，P 由和
    have h2 : applyVec X (absQ Y cQ) w y = 0 := by
      by_cases hC : (cube X a b c).Nonempty
      · obtain ⟨z0, hz0⟩ := hC
        exact hconst_apply (fun z hz =>
          entry_absQ_const_of_lowP_ne hp hq hr hpq hpr hqr hs hY
            habs huni0 harmP ha0 hy hQ hR hP hinjP z hz z0 hz0)
      · exact hzero_apply (fun z hz => absurd ⟨z, hz⟩ hC)
    have h3 : applyVec X (absR Y cR) w y = 0 := by
      by_cases hC : (cube X a b c).Nonempty
      · obtain ⟨z0, hz0⟩ := hC
        exact hconst_apply (fun z hz =>
          entry_absR_const_of_lowP_ne hp hq hr hpq hpr hqr hs hY
            habs huni0 harmP ha0 hy hQ hR hP hinjP z hz z0 hz0)
      · exact hzero_apply (fun z hz => absurd ⟨z, hz⟩ hC)
    exact ⟨by linear_combination hsum3 - h2 - h3, h2, h3⟩
  · exact ⟨hP0 hP, hPR hP hR, hR0 hR⟩
  · exact ⟨hP0 hP, hQ0 hQ, hPQ hP hQ⟩
  · exact ⟨hP0 hP, hQ0 hQ, hR0 hR⟩

/-- **triple 矛盾**（§1 本体）：三顶全单射、大小 `≥2`
的立方 + mask 数据 `p·a₀ < N`（纸稿三轴 mask 恒等式
给 `0<α_P<1`；从 `TripleType` 导出此不等式是登记
残余）⇒ `False`。零和对比向量外耦合全消失与外质量
`α_P(1−α_P)‖w‖²>0` 矛盾。 -/
theorem triple_cube_contradiction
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
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} (hk : 2 ≤ (cube X a b c).card)
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hmask : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
      X.card) :
    False := by
  classical
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ :=
    Finset.one_lt_card.mp hk
  obtain ⟨hx1X, -, -, -⟩ := lows_of_mem_cube hx1
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  set w : Sq p q r → ℂ := fun z =>
    (if z = x1 then 1 else 0) - (if z = x2 then 1 else 0) with hwdef
  have hsupp : ∀ z ∈ X, z ∉ cube X a b c → w z = 0 := by
    intro z _ hzC
    have hz1 : z ≠ x1 := fun e => hzC (e.symm ▸ hx1)
    have hz2 : z ≠ x2 := fun e => hzC (e.symm ▸ hx2)
    simp [hwdef, hz1, hz2]
  have hsum : ∑ z ∈ cube X a b c, w z = 0 := by
    rw [Finset.sum_congr rfl (g := fun z =>
      (if z = x1 then (1 : ℂ) else 0) -
        (if z = x2 then (1 : ℂ) else 0)) (fun z _ => rfl),
      Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq', hx1, hx2]
  have hnorm : ∑ z ∈ cube X a b c, star (w z) * w z = 2 := by
    have hsub : ({x1, x2} : Finset (Sq p q r)) ⊆ cube X a b c := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx1
      · exact hx2
    rw [← Finset.sum_subset hsub (fun z hzC hznot => by
      have hz1 : z ≠ x1 := fun e => hznot (by simp [e])
      have hz2 : z ≠ x2 := fun e => hznot (by simp [e])
      simp [hwdef, hz1, hz2])]
    rw [Finset.sum_pair hx12]
    simp [hwdef, hx12, Ne.symm hx12]
    norm_num
  -- 外质量公式
  set μ : ℝ := (p * SquareStar.aCount (Y.image SquareStar.ePt) 0 :
    ℝ) / X.card with hμdef
  have hNpos : 0 < X.card := Finset.card_pos.mpr ⟨x1, hx1X⟩
  have hμpos : 0 < μ := by
    rw [hμdef]
    apply div_pos _ (by exact_mod_cast hNpos)
    exact_mod_cast Nat.mul_pos hp.pos ha0
  have hμlt : μ < 1 := by
    rw [hμdef, div_lt_one (by exact_mod_cast hNpos)]
    exact_mod_cast hmask
  have heig : ∀ x ∈ cube X a b c,
      applyVec X (absP Y cP) w x = (μ : ℂ) * w x := by
    intro x hx
    rw [SquareBatch63B4.applyVec_absP_of_zero_sum_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubP huni0 harmP hsupp hsum hinjP hx]
    congr 1
    rw [hμdef]
    push_cast
    ring
  have hmass := SquareBatch63B4.outside_mass_of_local_eigen (C := cube X a b c) hs
    ⟨x1, hx1X⟩ hblocks.hA (Finset.filter_subset _ _) hsupp heig
  have hout : ∑ x ∈ X \ cube X a b c,
      star (applyVec X (absP Y cP) w x) *
        applyVec X (absP Y cP) w x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨hxX, hxC⟩ := Finset.mem_sdiff.mp hx
    rw [(applyVec_eq_zero_outside_triple_cube hp hq hr hpq hpr hqr
      hs hY habs huni0 huni1 huni2 harmP harmQ harmR ha0 ha1 ha2
      hsupp hsum hinjP hinjQ hinjR hxX hxC).1]
    simp
  rw [hout, hnorm] at hmass
  -- (μ:ℂ)(1-μ)·2 = 0 与 0<μ<1 矛盾
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have h1μC : (1 : ℂ) - μ ≠ 0 := by
    have h : (1 : ℝ) - μ ≠ 0 := by positivity
    exact_mod_cast h
  rcases mul_eq_zero.mp hmass.symm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hμC h
    · exact h1μC h
  · norm_num at h

/-! ## 4. none 型矛盾与单点对角幂等（§1） -/

/-- **none 型矛盾**（§1）：每立方 `≤1` 时全立方同向
平面，邻立方常数行和分子恒正（`k≤1<D`），63B4 平面
矛盾定理给 `False`。中心质量不假设为零，只用
inactive 块 `absR` 非空。 -/
theorem none_type_contradiction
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
    (hle : ∀ a b c : ℕ, (cube X a b c).card ≤ 1)
    (hX : X.Nonempty) :
    False := by
  classical
  obtain ⟨x0, hx0⟩ := hX
  have hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) := by
    intro a b c
    have h1 := Finset.card_le_one.mp (hle a b c)
    exact ⟨fun u hu v hv _ => h1 u hu v hv,
      fun u hu v hv _ => h1 u hu v hv,
      fun u hu v hv => by rw [h1 u hu v hv]⟩
  apply SquareBatch63B4.planar_lambda_contradiction hp hq hr hpq
    hpr hqr hs hY habs huni0 huni1 huni2 harmP harmQ ha0 ha1
    habsR hplanar
    (a := lowP x0) (b := lowQ x0) (c := lowR x0)
    ⟨x0, by simp [cube, hx0]⟩
  · intro a' ha'
    obtain ⟨x, hx⟩ := ha'
    have hk1 : (cube X a' (lowQ x0) (lowR x0)).card = 1 :=
      le_antisymm (hle _ _ _) (Finset.card_pos.mpr ⟨x, hx⟩)
    rw [hk1]
    have hpos : 0 < (p - 1) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 + cP.card :=
      Nat.add_pos_left (Nat.mul_pos (by have := hp.two_le; omega) ha0) _
    have hcast : ((p : ℂ) - 1) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (1 : ℂ) * cP.card =
        (((p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          cP.card : ℕ) : ℂ) := by
      push_cast [Nat.cast_sub hp.pos]
      ring
    simp only [Nat.cast_one]
    rw [hcast]
    exact_mod_cast hpos.ne'
  · intro b' hb'
    obtain ⟨x, hx⟩ := hb'
    have hk1 : (cube X (lowP x0) b' (lowR x0)).card = 1 :=
      le_antisymm (hle _ _ _) (Finset.card_pos.mpr ⟨x, hx⟩)
    rw [hk1]
    have hpos : 0 < (q - 1) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 + cQ.card :=
      Nat.add_pos_left (Nat.mul_pos (by have := hq.two_le; omega) ha1) _
    have hcast : ((q : ℂ) - 1) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (1 : ℂ) * cQ.card =
        (((q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          cQ.card : ℕ) : ℂ) := by
      push_cast [Nat.cast_sub hq.pos]
      ring
    simp only [Nat.cast_one]
    rw [hcast]
    exact_mod_cast hpos.ne'

/-- **单点对角幂等**（§1 singleton diagonal）：单点
立方常数向量 `u_A=Q_A 1_{x}` 外耦合消失时，对角
`|A|/N` 满足 `(|A|/N)²=|A|/N`，故 `|A|=0` 或
`|A|=N`。三块皆非空时不可能（见推论）。 -/
theorem singleton_diag_idempotent {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y)
    {x : Sq p q r} (hx : x ∈ X)
    (hout : ∀ y ∈ X, y ≠ x → cubeVec X A {x} y = 0) :
    A.card = 0 ∨ A.card = X.card := by
  classical
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hux : cubeVec X A {x} x = (A.card : ℂ) / X.card := by
    unfold cubeVec
    rw [Finset.sum_singleton, SquareBatch58B2.entry_diag hx]
  have hnorm := SquareBatch63B4.sum_star_cubeVec_mul hs hX hA hA
    (C := {x}) (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.inter_self] at hnorm
  have hrhs : (∑ z ∈ ({x} : Finset (Sq p q r)),
      ∑ z' ∈ ({x} : Finset (Sq p q r)), entry X A z z') =
      (A.card : ℂ) / X.card := by
    rw [Finset.sum_singleton, Finset.sum_singleton,
      SquareBatch58B2.entry_diag hx]
  rw [hrhs] at hnorm
  have hlhs : (∑ y ∈ X, star (cubeVec X A {x} y) *
      cubeVec X A {x} y) =
      ((A.card : ℂ) / X.card) ^ 2 := by
    rw [Finset.sum_eq_single x]
    · rw [hux]
      have hstar : star ((A.card : ℂ) / X.card) =
          (A.card : ℂ) / X.card := by simp
      rw [hstar]; ring
    · intro y hy hyx
      rw [hout y hy hyx]; simp
    · intro h
      exact absurd hx h
  rw [hlhs] at hnorm
  set t : ℂ := (A.card : ℂ) / X.card with htdef
  have ht : t = 0 ∨ t = 1 := by
    have h : t * (t - 1) = 0 := by linear_combination hnorm
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
  rcases ht with h | h
  · left
    rw [htdef, div_eq_zero_iff] at h
    rcases h with h | h
    · exact_mod_cast h
    · exact absurd h hN
  · right
    rw [htdef, div_eq_one_iff_eq hN] at h
    exact_mod_cast h

/-- 单点三对角和为 1：`|absP|/N+|absQ|/N+|absR|/N=1`
（63B4 `card_abs_add` 的对角形）。 -/
theorem singleton_diag_sum {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x : Sq p q r} (hx : x ∈ X) :
    entry X (absP Y cP) x x + entry X (absQ Y cQ) x x +
        entry X (absR Y cR) x x = 1 := by
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  rw [SquareBatch58B2.entry_diag hx, SquareBatch58B2.entry_diag hx,
    SquareBatch58B2.entry_diag hx]
  have hcard := SquareBatch63B4.card_abs_add hp hq hr hpq hpr hqr
    hs hY habs
  field_simp
  have hcast : ((absP Y cP).card : ℂ) + (absQ Y cQ).card +
      (absR Y cR).card = X.card := by exact_mod_cast hcard
  linear_combination hcast

/-- 单点外耦合消失 + 另块非空 ⇒ 矛盾（对角幂等推论）。 -/
theorem singleton_outside_contradiction
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x : Sq p q r} (hx : x ∈ X)
    (hP : 0 < (absP Y cP).card) (hQ : 0 < (absQ Y cQ).card)
    (hout : ∀ y ∈ X, y ≠ x → cubeVec X (absP Y cP) {x} y = 0) :
    False := by
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY habs
  rcases singleton_diag_idempotent hs ⟨x, hx⟩ hblocks.hA hx hout
    with h | h
  · omega
  · have hcard := SquareBatch63B4.card_abs_add hp hq hr hpq hpr
      hqr hs hY habs
    omega

/-! ## 5. three-type / two-type 数组路由（§§1,3–5 算术本体）

以下为纸稿秩/中心质量数据的数组步：假设是真实
projector 秩与 mask 恒等式给出的数值数据（其几何
导出登记为残余），结论是纸稿的算术排除。 -/

/-- **tetra 核方程奇轴不可能**（§1）：`D` 奇素数时
`1−2/D+4z/N=0` 无解（`z≥0`，左端 `>0`）。 -/
theorem tetra_kernel_odd_impossible {D z N : ℕ}
    (hD : D.Prime) (hD2 : D ≠ 2) (hN : 0 < N)
    (h : (1 : ℚ) - 2 / D + 4 * z / N = 0) : False := by
  have hD3 : 3 ≤ D := by
    have := hD.two_le; omega
  have h1 : (0 : ℚ) ≤ 4 * z / N := by positivity
  have h2 : (2 : ℚ) / D < 1 := by
    rw [div_lt_one (by exact_mod_cast hD.pos)]
    exact_mod_cast (by omega : 2 < D)
  linarith

/-- **tetra 核方程二元轴迫中心质量零**（§1）：
`D=2` 时方程给 `z=0`，与二元中心线质量 `z₂>0` 矛盾。 -/
theorem tetra_kernel_binary_impossible {z N : ℕ}
    (hz : 0 < z) (hN : 0 < N)
    (h : (1 : ℚ) - 2 / 2 + 4 * z / N = 0) : False := by
  have h1 : (0 : ℚ) < 4 * z / N := by
    apply div_pos _ (by exact_mod_cast hN)
    positivity
  norm_num at h
  rcases h with h | h <;> omega

/-- **three-type `{2,3,5}` 计数矛盾**（§1）：
`m=N/60≥2` 给 `N≥120`，立方 `≤3` 给 `N≤90`。 -/
theorem three_type_counting_impossible {N m : ℕ}
    (hN : 60 * m = N) (hm : 2 ≤ m) (hle : N ≤ 90) : False := by
  omega

/-- **二型公共最小轴算术排除**（§3）：`BC ∣ m−1`、
`2≤m≤min(B,C)` 不可能。 -/
theorem two_type_smallest_impossible {B C m : ℕ}
    (hB : B.Prime) (hC : C.Prime) (hm : 2 ≤ m)
    (hmB : m ≤ B) (hmC : m ≤ C) (hdvd : B * C ∣ m - 1) :
    False := by
  have hpos : 0 < m - 1 := by omega
  have hle : B * C ≤ m - 1 := Nat.le_of_dvd hpos hdvd
  have hBC : B < B * C := by
    have hC2 := hC.two_le
    nlinarith [hB.pos]
  omega

/-- **二型公共最大轴算术排除**（§§4–5）：`A∣a_B`、
`C∣a_B`（`A,C` 不同素数）给 `AC≤a_B≤AB`，与
`B<C` 矛盾。 -/
theorem two_type_largest_impossible {A B C aB : ℕ}
    (hA : A.Prime) (hC : C.Prime) (hAC : A ≠ C)
    (haB : 0 < aB) (hdvdA : A ∣ aB) (hdvdC : C ∣ aB)
    (hle : aB ≤ A * B) (hBC : B < C) : False := by
  have hcop : Nat.Coprime A C :=
    (Nat.coprime_primes hA hC).mpr hAC
  have hdvd : A * C ∣ aB :=
    hcop.mul_dvd_of_dvd_of_dvd hdvdA hdvdC
  have hle2 : A * C ≤ aB := Nat.le_of_dvd haB hdvd
  have hlt : A * B < A * C :=
    Nat.mul_lt_mul_of_pos_left hBC hA.pos
  omega

/-- **二型公共中间轴秩二分**（§5）：`β∈(0,1)`，
`d_C=m_Cβ`、`d_B=m_B(1−β)` 为正整数，满线时
`m_C=C`/`m_B=B`，`m_B≤B<C`、`m_C≤C`。则或
`β=1/2,m_B=m_C=2,d_B=d_C=1`，或 `β=1/B,m_C=B,
d_C=1,d_B≥2`。其余三组合被互素性排除。 -/
theorem two_type_middle_rank_dichotomy {B C mB mC dB dC : ℕ}
    {β : ℚ}
    (hB : B.Prime) (hC : C.Prime) (hBC : B < C)
    (hmB : 0 < mB) (hmC : 0 < mC)
    (hmBle : mB ≤ B) (hmCle : mC ≤ C)
    (hdB : 0 < dB) (hdC : 0 < dC)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (heqC : (dC : ℚ) = mC * β)
    (heqB : (dB : ℚ) = mB * (1 - β))
    (hfullC : 2 ≤ dC → mC = C)
    (hfullB : 2 ≤ dB → mB = B) :
    (β = 1 / 2 ∧ mB = 2 ∧ mC = 2 ∧ dB = 1 ∧ dC = 1) ∨
      (β = 1 / B ∧ mC = B ∧ dC = 1 ∧ 2 ≤ dB) := by
  have hdClt : dC < mC := by
    have h : (dC : ℚ) < mC := by
      rw [heqC]
      have hmCq : (0 : ℚ) < mC := by exact_mod_cast hmC
      nlinarith
    exact_mod_cast h
  have hdBlt : dB < mB := by
    have h : (dB : ℚ) < mB := by
      rw [heqB]
      have hmBq : (0 : ℚ) < mB := by exact_mod_cast hmB
      nlinarith
    exact_mod_cast h
  by_cases hdC1 : dC = 1
  · by_cases hdB1 : dB = 1
    · -- 两秩皆 1：1/mB + 1/mC = 1，mB,mC ≥ 2
      left
      have hmC2 : 2 ≤ mC := by omega
      have hmB2 : 2 ≤ mB := by omega
      have hβC : β = 1 / mC := by
        rw [hdC1] at heqC
        norm_num at heqC
        rw [eq_div_iff (by exact_mod_cast hmC.ne')]
        linear_combination -heqC
      have hβB : 1 - β = 1 / mB := by
        rw [hdB1] at heqB
        norm_num at heqB
        rw [eq_div_iff (by exact_mod_cast hmB.ne')]
        linear_combination -heqB
      have hsum : (1 : ℚ) / mB + 1 / mC = 1 := by
        rw [← hβB, ← hβC]; ring
      have hnat : mB + mC = mB * mC := by
        have hmBq : (mB : ℚ) ≠ 0 := by exact_mod_cast hmB.ne'
        have hmCq : (mC : ℚ) ≠ 0 := by exact_mod_cast hmC.ne'
        field_simp at hsum
        have h : ((mB + mC : ℕ) : ℚ) = ((mB * mC : ℕ) : ℚ) := by
          push_cast
          linarith [hsum]
        exact_mod_cast h
      have hmBeq : mB = 2 := by nlinarith [hnat, hmB2, hmC2]
      have hmCeq : mC = 2 := by nlinarith [hnat, hmB2, hmC2]
      refine ⟨?_, hmBeq, hmCeq, hdB1, hdC1⟩
      rw [hβC, hmCeq]
      norm_num
    · -- dC=1, dB≥2：β=1/B, mC=B
      right
      have hdB2 : 2 ≤ dB := by omega
      have hmBeq : mB = B := hfullB hdB2
      have hβC : β = 1 / mC := by
        rw [hdC1] at heqC
        norm_num at heqC
        rw [eq_div_iff (by exact_mod_cast hmC.ne')]
        linear_combination -heqC
      -- B(mC-1) = dB·mC
      have hnat : B * (mC - 1) = dB * mC := by
        have h1 : (dB : ℚ) = B * (1 - 1 / mC) := by
          rw [heqB, hmBeq, hβC]
        have hmCq : (mC : ℚ) ≠ 0 := by exact_mod_cast hmC.ne'
        field_simp at h1
        have h : ((B * (mC - 1) : ℕ) : ℚ) =
            ((dB * mC : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_sub hmC]
          push_cast
          linarith [h1]
        exact_mod_cast h
      have hdvd : B ∣ dB * mC := ⟨mC - 1, by rw [hnat]⟩
      have hcop : Nat.Coprime B dB := by
        rw [Nat.Prime.coprime_iff_not_dvd hB]
        intro hdvdB
        have := Nat.le_of_dvd hdB hdvdB
        omega
      have hdvd_mC : B ∣ mC :=
        (Nat.Coprime.dvd_mul_left hcop).mp hdvd
      obtain ⟨k, hk⟩ := hdvd_mC
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, mul_zero] at hk; omega
        · exact h
      -- k(B-dB)=1
      have hkey : k * (B - dB) = 1 := by
        have hdBltB : dB < B := by omega
        have h2 : B * (B * k - 1) = dB * (B * k) := by
          rw [← hk]; exact hnat
        have h3 : B * (B * k - 1) = B * (dB * k) := by
          rw [h2]; ring
        have h4 : B * k - 1 = dB * k :=
          Nat.mul_left_cancel hB.pos h3
        rw [Nat.mul_sub]
        have h5 : k * B = B * k := by ring
        have h6 : k * dB = dB * k := by ring
        omega
      have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right hkey
      have hmCeq : mC = B := by rw [hk, hk1, mul_one]
      refine ⟨?_, hmCeq, hdC1, hdB2⟩
      rw [hβC, hmCeq]
  · have hdC2 : 2 ≤ dC := by omega
    have hmCeq : mC = C := hfullC hdC2
    by_cases hdB1 : dB = 1
    · -- dC≥2, dB=1：mB(C-dC)=C，C 素数不可能
      exfalso
      have hβC : β = dC / C := by
        rw [hmCeq] at heqC
        rw [eq_div_iff (by exact_mod_cast hC.pos.ne')]
        linear_combination -heqC
      have hnat : mB * (C - dC) = C := by
        have h1 : (1 : ℚ) = mB * (1 - dC / C) := by
          calc (1 : ℚ) = (dB : ℚ) := by rw [hdB1]; norm_num
            _ = mB * (1 - β) := heqB
            _ = mB * (1 - dC / C) := by rw [hβC]
        have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast hC.pos.ne'
        field_simp at h1
        have h : ((mB * (C - dC) : ℕ) : ℚ) = (C : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : dC ≤ C)]
          push_cast
          linarith [h1]
        exact_mod_cast h
      have hdvd : C ∣ mB * (C - dC) := ⟨1, by rw [hnat, mul_one]⟩
      rcases (Nat.Prime.dvd_mul hC).mp hdvd with h | h
      · have := Nat.le_of_dvd hmB h
        omega
      · have hpos : 0 < C - dC := by omega
        have := Nat.le_of_dvd hpos h
        omega
    · -- 两秩皆 ≥2：B·dC + C·dB = B·C，B∣dB 不可能
      exfalso
      have hdB2 : 2 ≤ dB := by omega
      have hmBeq : mB = B := hfullB hdB2
      have hnat : B * dC + C * dB = B * C := by
        have hβC : β = dC / C := by
          rw [hmCeq] at heqC
          rw [eq_div_iff (by exact_mod_cast hC.pos.ne')]
          linear_combination -heqC
        have h1 : (dB : ℚ) = B * (1 - dC / C) := by
          rw [heqB, hmBeq, hβC]
        have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast hC.pos.ne'
        field_simp at h1
        have h : ((B * dC + C * dB : ℕ) : ℚ) =
            ((B * C : ℕ) : ℚ) := by
          push_cast
          linarith [h1]
        exact_mod_cast h
      have hdvd : B ∣ C * dB := by
        refine ⟨C - dC, ?_⟩
        have hdCltC : dC < C := by omega
        rw [Nat.mul_sub]
        omega
      have hcop : Nat.Coprime B C :=
        (Nat.coprime_primes hB hC).mpr (by omega)
      have hdvd_dB : B ∣ dB :=
        (Nat.Coprime.dvd_mul_left hcop).mp hdvd
      have := Nat.le_of_dvd hdB hdvd_dB
      omega

/-- **二型中间轴中心质量比为负**（§5）：`β=1/B`、
`B≥3`、`A≥B+2`、`C≥B+4` 时
`(1−β)/A+β/B+β/C−β<0`，与中心质量正矛盾。 -/
theorem two_type_middle_center_ratio_neg {B A C : ℕ}
    (hB : 3 ≤ B) (hA : B + 2 ≤ A) (hC : B + 4 ≤ C) :
    (1 - 1 / (B : ℚ)) / A + (1 / B) / B + (1 / B) / C -
      1 / B < 0 := by
  have hBq : (3 : ℚ) ≤ B := by exact_mod_cast hB
  have hAq : (B : ℚ) + 2 ≤ A := by exact_mod_cast hA
  have hCq : (B : ℚ) + 4 ≤ C := by exact_mod_cast hC
  have hBpos : (0 : ℚ) < B := by linarith
  have hApos : (0 : ℚ) < A := by linarith
  have hCpos : (0 : ℚ) < C := by linarith
  have h1 : (1 - 1 / (B : ℚ)) / A ≤ (1 - 1 / B) / (B + 2) := by
    apply div_le_div_of_nonneg_left _ (by linarith) hAq
    have hle1 : (1 : ℚ) / B ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hBpos.le
    linarith
  have h2 : (1 / (B : ℚ)) / C ≤ (1 / B) / (B + 4) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hCq
  have h3 : (1 - 1 / (B : ℚ)) / (B + 2) + (1 / B) / B +
      (1 / B) / (B + 4) - 1 / B < 0 := by
    have heq : (1 - 1 / (B : ℚ)) / (B + 2) + (1 / B) / B +
        (1 / B) / (B + 4) - 1 / B =
        (-(B : ℚ) ^ 2 - 4 * B + 8) / (B ^ 2 * (B + 2) * (B + 4)) := by
      field_simp
      ring
    rw [heq]
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith [hBq]
  linarith

/-! ## 6. one-type 数组步：tile 大小、nonfull、奇旁观者（§2） -/

/-- **一型 `S` tile 大小四值**（§2 full `m=D`）：
`L ∣ E·F`（`E,F` 不同素数）⇒ `L∈{1,E,F,EF}`。 -/
theorem card_eq_of_dvd_prime_mul {E F L : ℕ}
    (hE : E.Prime) (hF : F.Prime) (hEF : E ≠ F)
    (hdvd : L ∣ E * F) :
    L = 1 ∨ L = E ∨ L = F ∨ L = E * F := by
  by_cases hEL : E ∣ L
  · obtain ⟨k, hk⟩ := hEL
    have hkF : k ∣ F := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      have h : E * F = E * (k * t) := by
        rw [ht, hk]; ring
      exact Nat.mul_left_cancel hE.pos h
    rcases (Nat.dvd_prime hF).mp hkF with h | h
    · right; left; rw [hk, h, mul_one]
    · right; right; right; rw [hk, h]
  · have hcop : Nat.Coprime L E := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hE]
      exact hEL
    have hLF : L ∣ F :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
    rcases (Nat.dvd_prime hF).mp hLF with h | h
    · left; exact h
    · right; right; left; exact h

/-- **nonfull 投影差整性排除 `E≥3`**（§2）：
`−1/(m−1)` 为整数、`m≥3` 不可能。 -/
theorem nonfull_proj_diff_not_int {m : ℕ} (hm : 3 ≤ m)
    {k : ℤ} (hk : (k : ℚ) = -1 / (m - 1 : ℕ)) : False := by
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hk
    norm_num at hk
    have hpos : (0 : ℚ) < 1 / (m - 1 : ℕ) :=
      one_div_pos.mpr (by exact_mod_cast (by omega : 0 < m - 1))
    rw [neg_div] at hk
    linarith
  have habs : (1 : ℚ) ≤ |(k : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast abs_pos.mpr hk0
  rw [hk] at habs
  have hlt : |(1 : ℚ) / (m - 1 : ℕ)| < 1 := by
    rw [abs_div, abs_one, abs_of_nonneg (by positivity)]
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < m - 1))]
    exact_mod_cast (by omega : 1 < m - 1)
  rw [neg_div, abs_neg] at habs
  linarith

/-- **nonfull `E=2` 线长**（§2）：`−2/(m−1)` 整性
（`(m−1)∣2`）、`m≥2` ⇒ `m=2∨m=3`。 -/
theorem nonfull_line_length {m : ℕ} (hm : 2 ≤ m)
    (hdvd : m - 1 ∣ 2) : m = 2 ∨ m = 3 := by
  have hle : m - 1 ≤ 2 :=
    Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- 奇素数不整除 2 的幂（小值版）。 -/
theorem odd_prime_not_dvd_pow_two {F : ℕ} (hF : F.Prime)
    (hF2 : F ≠ 2) (k : ℕ) (hk : k ≤ 3) : ¬ F ∣ 2 ^ k := by
  intro hdvd
  have h : F ∣ 2 := by
    interval_cases k
    · norm_num at hdvd
      have := hF.two_le; omega
    · simpa using hdvd
    · have h2 : (2 : ℕ) ^ 2 = 2 * 2 := by norm_num
      rw [h2] at hdvd
      rcases (Nat.Prime.dvd_mul hF).mp hdvd with h | h <;> exact h
    · have h2 : (2 : ℕ) ^ 3 = 2 * (2 * 2) := by norm_num
      rw [h2] at hdvd
      rcases (Nat.Prime.dvd_mul hF).mp hdvd with h | h
      · exact h
      · rcases (Nat.Prime.dvd_mul hF).mp h with h | h <;> exact h
  rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
  · have := hF.two_le; omega
  · exact hF2 h

/-- **nonfull `a_F` 不被 `F` 整除**（§2）：`E=2`、
`F·a_F=2(m−1)L`、`L=F∨2F`、`m∈{2,3}`、`F` 奇素数
⇒ `¬F∣a_F`（迫真实 full E 线的数组输入）。 -/
theorem nonfull_aF_not_dvd {F m L aF : ℕ}
    (hF : F.Prime) (hF2 : F ≠ 2)
    (hm : m = 2 ∨ m = 3) (hL : L = F ∨ L = 2 * F)
    (heq : F * aF = 2 * (m - 1) * L) :
    ¬ F ∣ aF := by
  have haF : aF = 2 * (m - 1) ∨ aF = 4 * (m - 1) := by
    rcases hL with h | h
    · left
      apply Nat.mul_left_cancel hF.pos
      rw [heq, h]; ring
    · right
      apply Nat.mul_left_cancel hF.pos
      rw [heq, h]; ring
  intro hdvd
  rcases hm with rfl | rfl <;> rcases haF with h | h <;>
    rw [h] at hdvd <;> norm_num at hdvd
  · -- F ∣ 2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · have := hF.two_le; omega
    · exact hF2 h
  · exact odd_prime_not_dvd_pow_two hF hF2 2 (by norm_num) (by
      norm_num; exact hdvd)
  · exact odd_prime_not_dvd_pow_two hF hF2 2 (by norm_num) (by
      norm_num; exact hdvd)
  · exact odd_prime_not_dvd_pow_two hF hF2 3 (by norm_num) (by
      norm_num; exact hdvd)

/-- **奇旁观者整除输入**（§2 nonfull 结尾）：
`N=4mF`、`m∈{2,3}`、`m<D`、`D` 奇素数 `≠F`
⇒ `D∤N`（奇旁观者删除 `delete_spectral_pair_of_not_dvd`
的整除假设；删除本体不在本批重做）。 -/
theorem odd_spectator_not_dvd {D F m N : ℕ}
    (hD : D.Prime) (hF : F.Prime) (hD2 : D ≠ 2) (hDF : D ≠ F)
    (hm : m = 2 ∨ m = 3) (hmD : m < D)
    (hN : N = 4 * m * F) :
    ¬ D ∣ N := by
  intro hdvd
  rw [hN] at hdvd
  rcases (Nat.Prime.dvd_mul hD).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hD).mp h with h | h
    · exact odd_prime_not_dvd_pow_two hD hD2 2 (by norm_num) (by
        norm_num; exact h)
    · have hle := Nat.le_of_dvd (by rcases hm with rfl | rfl <;> norm_num) h
      omega
  · rcases (Nat.dvd_prime hF).mp h with h | h
    · have := hD.two_le; omega
    · exact hDF h

/-! ## 7. 含 2 真调用例与验收 -/

/-- 例（含 `(2,3,5)`）：triple 矛盾真调用。 -/
theorem example_triple_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (2 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (3 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (harmR : (armR Y).card =
      (5 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} (hk : 2 ≤ (cube X a b c).card)
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hmask : 2 * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
      X.card) :
    False :=
  triple_cube_contradiction (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hY habs huni0 huni1 huni2 harmP harmQ harmR ha0 ha1 ha2
    hk hinjP hinjQ hinjR hmask

/-- 例（含 `(2,3,5)`）：none 型矛盾真调用。 -/
theorem example_none_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmP : (armP Y).card =
      (2 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (3 - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (habsR : 0 < (absR Y cR).card)
    (hle : ∀ a b c : ℕ, (cube X a b c).card ≤ 1)
    (hX : X.Nonempty) :
    False :=
  none_type_contradiction (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hY habs huni0 huni1 huni2 harmP harmQ ha0 ha1 habsR
    hle hX

/-- 例：二型中间轴 `{B,A,C}={2,3,5}`、`β=1/2` 中心比
`z_C/N=1/60`（§5 数值真调用）。 -/
theorem example_middle_center_ratio_235 :
    (1 - 1 / (2 : ℚ)) / 3 + (1 / 2) / 2 + (1 / 2) / 5 -
      1 / 2 = 1 / 60 := by norm_num

/-- 例：一型 `L∣2·3` 四值真调用。 -/
theorem example_one_type_card {L : ℕ} (hdvd : L ∣ 2 * 3) :
    L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 2 * 3 :=
  card_eq_of_dvd_prime_mul (by norm_num) (by norm_num)
    (by norm_num) hdvd

/-- 例：奇旁观者 `5∤24`（`D=5,F=3,m=2`）真调用。 -/
theorem example_odd_spectator_532 : ¬ (5 : ℕ) ∣ 24 :=
  odd_spectator_not_dvd (F := 3) (m := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num)
    (by norm_num)

#check @eq_const_of_annihilated_local
#check @applyVec_add_add
#check @entry_absR_cube_form
#check @entry_absP_const_of_lowQ_ne
#check @entry_absP_const_of_lowR_ne
#check @entry_absQ_const_of_lowP_ne
#check @entry_absQ_const_of_lowR_ne
#check @entry_absR_const_of_lowP_ne
#check @entry_absR_const_of_lowQ_ne
#check @applyVec_eq_zero_outside_triple_cube
#check @triple_cube_contradiction
#check @none_type_contradiction
#check @singleton_diag_idempotent
#check @singleton_diag_sum
#check @singleton_outside_contradiction
#check @tetra_kernel_odd_impossible
#check @tetra_kernel_binary_impossible
#check @three_type_counting_impossible
#check @two_type_smallest_impossible
#check @two_type_largest_impossible
#check @two_type_middle_rank_dichotomy
#check @two_type_middle_center_ratio_neg
#check @card_eq_of_dvd_prime_mul
#check @nonfull_proj_diff_not_int
#check @nonfull_line_length
#check @nonfull_aF_not_dvd
#check @odd_spectator_not_dvd
#check @example_triple_235
#check @example_none_235
#check @example_middle_center_ratio_235
#check @example_one_type_card
#check @example_odd_spectator_532

#print axioms eq_const_of_annihilated_local
#print axioms applyVec_add_add
#print axioms entry_absR_cube_form
#print axioms entry_absP_const_of_lowQ_ne
#print axioms entry_absP_const_of_lowR_ne
#print axioms entry_absQ_const_of_lowP_ne
#print axioms entry_absQ_const_of_lowR_ne
#print axioms entry_absR_const_of_lowP_ne
#print axioms entry_absR_const_of_lowQ_ne
#print axioms applyVec_eq_zero_outside_triple_cube
#print axioms triple_cube_contradiction
#print axioms none_type_contradiction
#print axioms singleton_diag_idempotent
#print axioms singleton_diag_sum
#print axioms singleton_outside_contradiction
#print axioms tetra_kernel_odd_impossible
#print axioms tetra_kernel_binary_impossible
#print axioms three_type_counting_impossible
#print axioms two_type_smallest_impossible
#print axioms two_type_largest_impossible
#print axioms two_type_middle_rank_dichotomy
#print axioms two_type_middle_center_ratio_neg
#print axioms card_eq_of_dvd_prime_mul
#print axioms nonfull_proj_diff_not_int
#print axioms nonfull_line_length
#print axioms nonfull_aF_not_dvd
#print axioms odd_spectator_not_dvd
#print axioms example_triple_235
#print axioms example_none_235
#print axioms example_middle_center_ratio_235
#print axioms example_one_type_card
#print axioms example_odd_spectator_532

end PaqBRC.SquareBatch64C2
