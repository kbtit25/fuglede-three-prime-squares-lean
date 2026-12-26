module

public import PaqBRC.SquareBatch62B4

@[expose] public section

/-!
# 三平方 batch63 项 63B4：note-221 五核心（谱比较 → 数组约束）

派单 batch63 B3/B4 节 B4 部分，基线 batch62 `7dfb84d`，
原签名 `coordination/BATCH51_NOTE222_MAP.md` §4：221 五案核心
`Triple221Core11`、`OneType221Core11`、`TwoType221Core11`、
`ThreeType221Core11`、`NoneType221Core11`（`SquareBatch11C`）。
纸稿 `note-221.md` §1–§5。62B4 已交付吸收分拆、唯一角点
incoming 湮灭、mode-axis、常数对角行和与 tetra 方程；
本批把谱比较继续推到数组约束，不 blanket 假设中心为零：

1. **局部块可逆 ⇒ incoming 逐点消失**：匹配立方上局部块
   `αI + βJ`（`α = D·a_D/N > 0`），常数行和 `λ ≠ 0` 时
   块可逆，62B4 湮灭和升级为 incoming 入口逐点为零。
2. **常数向量范数/正交恒等式**：`u_A = Q_A 1_C` 的
   `‖u_A‖² = k·λ_A`、不同块交叉内积为零（投影幂等/
   正交的入口形），以及局部特征向量外质量公式
   `Σ_{outside} |Q_A w|² = μ(1-μ)‖w‖²`。
3. **平面立方强制（§1 末段本体）**：全立方同向平面
   （顶 P/Q 单射、顶 R 常数）时，若某立方与邻立方常数
   行和皆非零且 inactive 块非空，则与 2 的正交恒等式
   矛盾；取最大立方得较小活跃素数 `p < q` 时
   `k = p ∧ z_P = 0`（中心 P 线质量为零是导出结论，
   不是假设）。一般地 `z_P = 0 ∨ z_Q = 0`。
4. **triple / tetra / singleton 数组形**：零和向量局部
   特征值 `α_D = D·a_D/N` 与外质量精确公式；tetra
   对比向量特征值 `2α_D`；单点立方对角 `|abs_D|/N`
   与三块和为 1。

未核销五案核心：§2 一型显式铺砌/奇旁观者、§§3–5
二型混合朝向模态路由、triple 完整排除、three-type
`{2,3,5}` 组装、none-type 单点全局矛盾仍缺；本批
交付其数组约束本体与平面强制。不改原签名、无新
supply Prop、无 sorry/axiom。顶层正反仍条件。
-/

namespace PaqBRC.SquareBatch63B4

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch2B (proj ind)
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks entry_union_disjoint entry_empty
  entry_center_subset_const lows_of_mem_cube)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
set_option linter.unusedSectionVars false

/-! ## 1. 通用数组引理：局部块可逆与特征向量外质量 -/

/-- **局部块可逆**（§1 `αI + βJ` 本体）：`α ≠ 0` 且常数
行和 `α + kβ ≠ 0` 时，湮灭方程 `E v = 0` 只有零解。
先对行求和得 `(α + kβ) Σv = 0`，再逐行得 `α v_x = 0`。 -/
theorem eq_zero_of_annihilated_local {α : Type*} [DecidableEq α]
    {s : Finset α} {E : α → α → ℂ} {v : α → ℂ} {a b : ℂ}
    (hE : ∀ x ∈ s, ∀ w ∈ s, E x w = (if x = w then a else 0) + b)
    (ha : a ≠ 0) (hlam : a + (s.card : ℂ) * b ≠ 0)
    (hann : ∀ x ∈ s, ∑ w ∈ s, E x w * v w = 0) :
    ∀ w ∈ s, v w = 0 := by
  classical
  have hsum : (a + (s.card : ℂ) * b) * ∑ w ∈ s, v w = 0 := by
    have h1 : ∑ x ∈ s, ∑ w ∈ s, E x w * v w = 0 :=
      Finset.sum_eq_zero hann
    rw [Finset.sum_comm] at h1
    rw [← h1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.sum_congr rfl (g := fun x =>
      ((if x = w then a else 0) + b) * v w)
      (fun x hx => by rw [hE x hx w hw])]
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hite : ∑ x ∈ s, (if x = w then a else (0 : ℂ)) = a := by
      rw [Finset.sum_ite_eq' s w (fun _ => a)]
      simp [hw]
    rw [hite]
  have hvsum : ∑ w ∈ s, v w = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hlam
  intro w hw
  have hrow := hann w hw
  rw [Finset.sum_congr rfl (g := fun u =>
    ((if w = u then a else 0) + b) * v u)
    (fun u hu => by rw [hE w hw u hu])] at hrow
  rw [Finset.sum_congr rfl (g := fun u =>
    (if w = u then a else (0 : ℂ)) * v u + b * v u)
    (fun u _ => add_mul _ _ _), Finset.sum_add_distrib] at hrow
  have h1 : ∑ u ∈ s, (if w = u then a else (0 : ℂ)) * v u =
      a * v w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hu
      rw [if_neg (Ne.symm hu), zero_mul]
    · intro hws
      exact absurd hw hws
  have h2 : ∑ u ∈ s, b * v u = b * ∑ u ∈ s, v u := by
    rw [Finset.mul_sum]
  rw [h1, h2, hvsum, mul_zero, add_zero] at hrow
  exact (mul_eq_zero.mp hrow).resolve_left ha

/-- 入口共轭对称：`conj (entry X A x z) = entry X A z x`。 -/
theorem star_entry {X A : Finset (Sq p q r)} {x z : Sq p q r}
    (hx : x ∈ X) (hz : z ∈ X) :
    star (entry X A x z) = entry X A z x := by
  rw [SquareBatch58B2.entry_formula hz,
    SquareBatch58B2.entry_formula hx, star_mul, star_sum, mul_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro y _
    rw [star_mul, star_star, mul_comm]

/-- 立方常数向量在块 `A` 下的像：`u_A(x) = Σ_{z∈C} entry`。 -/
noncomputable def cubeVec (X A C : Finset (Sq p q r))
    (x : Sq p q r) : ℂ :=
  ∑ z ∈ C, entry X A x z

/-- **块正交/范数恒等式**（投影幂等入口形）：
`Σ_x conj(u_A x)·u_B x = Σ_{z,z'∈C} entry X (A∩B) z z'`。
`A = B` 给范数（行和），`A ∩ B = ∅` 给交叉正交。 -/
theorem sum_star_cubeVec_mul {X Y A B C : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hA : A ⊆ Y) (hB : B ⊆ Y) (hC : C ⊆ X) :
    ∑ x ∈ X, star (cubeVec X A C x) * cubeVec X B C x =
      ∑ z ∈ C, ∑ z' ∈ C, entry X (A ∩ B) z z' := by
  classical
  unfold cubeVec
  rw [Finset.sum_congr rfl (g := fun x =>
    ∑ z ∈ C, ∑ z' ∈ C,
      star (entry X A x z) * entry X B x z')
    (fun x _ => by rw [star_sum, Finset.sum_mul_sum])]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z' hz'
  rw [← SquareBatch58B2.entry_comp hs hX hA hB z (hC hz')]
  apply Finset.sum_congr rfl
  intro x hx
  rw [star_entry hx (hC hz)]

/-! ## 2. 吸收块局部形与 incoming 逐点消失 -/

/-- 吸收块基数：臂 + 同轴中心线质量。 -/
theorem card_absP {Y cP : Finset (Sq p q r)}
    (hcP : cP ⊆ centerCube Y) :
    (absP Y cP).card = (armP Y).card + cP.card :=
  Finset.card_union_of_disjoint
    (Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm)

theorem card_absQ {Y cQ : Finset (Sq p q r)}
    (hcQ : cQ ⊆ centerCube Y) :
    (absQ Y cQ).card = (armQ Y).card + cQ.card :=
  Finset.card_union_of_disjoint
    (Disjoint.mono (le_refl _) hcQ
      SquareBatch11C.disjoint_center_armQ.symm)

theorem card_absR {Y cR : Finset (Sq p q r)}
    (hcR : cR ⊆ centerCube Y) :
    (absR Y cR).card = (armR Y).card + cR.card :=
  Finset.card_union_of_disjoint
    (Disjoint.mono (le_refl _) hcR
      SquareBatch11C.disjoint_center_armR.symm)

/-- **局部形 P**（§1 `α_P I + β_P J`）：顶 P 单射的立方内
`entry absP x w = (if x = w then p·a₀/N else 0) + (z_P−a₀)/N`，
`z_P = |cP|` 为吸收中心 P 线质量（不假设为零）。 -/
theorem entry_absP_cube_form {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {x w : Sq p q r}
    (hx : x ∈ cube X a b c) (hw : w ∈ cube X a b c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v) :
    entry X (absP Y cP) x w =
      (if x = w then
        (p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          (X.card : ℂ) else 0) +
      ((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) /
        (X.card : ℂ) := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
  have hdisj : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have harm_entry := SquareBatch61B4.entry_armP_cube hp hq hr hpq
    hpr hqr hs hY huni hwX (hxP.trans hwP.symm)
    (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)
  have hc_entry : entry X cP x w = (cP.card : ℂ) / X.card := by
    rw [entry_center_subset_const hcP (hxP.trans hwP.symm)
      (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)]
    exact SquareBatch58B2.entry_diag hwX
  have harmC : ((armP Y).card : ℂ) =
      ((p : ℂ) - 1) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [harm, Nat.cast_mul, Nat.cast_sub hp.pos]
    simp
  show entry X (armP Y ∪ cP) x w = _
  rw [entry_union_disjoint hdisj, harm_entry, hc_entry, harmC]
  by_cases htop : topP x = topP w
  · have hxw : x = w := hinj x hx w hw htop
    rw [if_pos htop, if_pos hxw]
    field_simp
    ring
  · have hxw : x ≠ w := fun e => htop (congrArg topP e)
    rw [if_neg htop, if_neg hxw]
    field_simp
    ring

/-- **局部形 Q**（§1 `α_Q I + β_Q J`）。 -/
theorem entry_absQ_cube_form {X Y cQ : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcQ : cQ ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harm : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ} {x w : Sq p q r}
    (hx : x ∈ cube X a b c) (hw : w ∈ cube X a b c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v) :
    entry X (absQ Y cQ) x w =
      (if x = w then
        (q : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 1 /
          (X.card : ℂ) else 0) +
      ((cQ.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 1) /
        (X.card : ℂ) := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
  have hdisj : Disjoint (armQ Y) cQ :=
    Disjoint.mono (le_refl _) hcQ
      SquareBatch11C.disjoint_center_armQ.symm
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have harm_entry := SquareBatch61B4.entry_armQ_cube hp hq hr hpq
    hpr hqr hs hY huni hwX (hxP.trans hwP.symm)
    (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)
  have hc_entry : entry X cQ x w = (cQ.card : ℂ) / X.card := by
    rw [entry_center_subset_const hcQ (hxP.trans hwP.symm)
      (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)]
    exact SquareBatch58B2.entry_diag hwX
  have harmC : ((armQ Y).card : ℂ) =
      ((q : ℂ) - 1) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    rw [harm, Nat.cast_mul, Nat.cast_sub hq.pos]
    simp
  show entry X (armQ Y ∪ cQ) x w = _
  rw [entry_union_disjoint hdisj, harm_entry, hc_entry, harmC]
  by_cases htop : topQ x = topQ w
  · have hxw : x = w := hinj x hx w hw htop
    rw [if_pos htop, if_pos hxw]
    field_simp
    ring
  · have hxw : x ≠ w := fun e => htop (congrArg topQ e)
    rw [if_neg htop, if_neg hxw]
    field_simp
    ring

/-- **inactive 块局部常数形**（§1 正的常数矩阵）：
顶 R 常数的立方内 `entry absR x w = |absR|/N` 恒定。 -/
theorem entry_absR_cube_const {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcR : cR ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {x w : Sq p q r}
    (hx : x ∈ cube X a b c) (hw : w ∈ cube X a b c)
    (hconst : topR x = topR w) :
    entry X (absR Y cR) x w =
      ((absR Y cR).card : ℂ) / (X.card : ℂ) := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
  have hdisj : Disjoint (armR Y) cR :=
    Disjoint.mono (le_refl _) hcR
      SquareBatch11C.disjoint_center_armR.symm
  have harm_entry := SquareBatch61B4.entry_armR_cube hp hq hr hpq
    hpr hqr hs hY huni hwX (hxP.trans hwP.symm)
    (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)
  have hc_entry : entry X cR x w = (cR.card : ℂ) / X.card := by
    rw [entry_center_subset_const hcR (hxP.trans hwP.symm)
      (hxQ.trans hwQ.symm) (hxR.trans hwR.symm)]
    exact SquareBatch58B2.entry_diag hwX
  show entry X (armR Y ∪ cR) x w = _
  rw [entry_union_disjoint hdisj, harm_entry, if_pos hconst,
    hc_entry, card_absR hcR]
  push_cast
  ring

/-- 唯一角点（Q 边，R incoming）：62B4 缺的第六个方向。 -/
theorem incoming_annihilation_Q_R {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hQ : lowQ x ≠ lowQ z) (hP : lowP x = lowP z)
    (hR : lowR x = lowR z) :
    ∑ w ∈ cube X (lowP x) (lowQ x) (lowR x),
        entry X (absQ Y cQ) x w * entry X (absR Y cR) w z = 0 := by
  have h2 : AbsBlocks X Y (absQ Y cQ) (absR Y cR) (absP Y cP)
      lowQ lowR lowP :=
    (SquareBatch62B4.absBlocks_of_centerAbsorption hp hq hr hpq
      hpr hqr hs hY habs).rotate
  have h := h2.incoming_annihilation hs hx hz hQ hR hP
  convert h using 2
  ext w
  simp only [cube, mem_filter]
  tauto

/-- 唯一角点（R 边，Q incoming）。 -/
theorem incoming_annihilation_R_Q {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hR : lowR x ≠ lowR z) (hP : lowP x = lowP z)
    (hQ : lowQ x = lowQ z) :
    ∑ w ∈ cube X (lowP x) (lowQ x) (lowR x),
        entry X (absR Y cR) x w * entry X (absQ Y cQ) w z = 0 := by
  have h2 : AbsBlocks X Y (absR Y cR) (absQ Y cQ) (absP Y cP)
      lowR lowQ lowP :=
    (SquareBatch62B4.absBlocks_of_centerAbsorption hp hq hr hpq
      hpr hqr hs hY habs).rotate.rotate.swapBC
  have h := h2.incoming_annihilation hs hx hz hR hQ hP
  convert h using 2
  ext w
  simp only [cube, mem_filter]
  tauto


/-! ## 3. incoming 逐点消失与入口零型 -/

/-- **incoming P 逐点消失**（§1）：目标立方顶 Q 单射、
常数行和分子 `((q−k)a₁ + k·z_Q) ≠ 0` 时，沿 Q 边
incoming 的 `Q_P` 入口在目标立方上逐点为零。
`z_Q = |cQ|` 不假设为零；行和非零是唯一条件。 -/
theorem incoming_P_eq_zero_of_lambdaQ_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harm : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ} {z : Sq p q r} (hz : z ∈ X)
    (hzP : lowP z = a) (hzR : lowR z = c) (hzQ : lowQ z ≠ b)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hlam : ((q : ℂ) - (cube X a b c).card) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      (cube X a b c).card * cQ.card ≠ 0) :
    ∀ w ∈ cube X a b c, entry X (absP Y cP) w z = 0 := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply eq_zero_of_annihilated_local
      (E := entry X (absQ Y cQ))
      (v := fun w => entry X (absP Y cP) w z)
      (a := (q : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card)
      (b := ((cQ.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 1) / X.card)
    · intro x hx w hw
      exact entry_absQ_cube_form hp hq hr hpq hpr hqr hs hY
        habs.hsubQ huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hq.pos.ne')
        (by exact_mod_cast ha1.ne')
    · have hcalc : (q : ℂ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 /
            (X.card : ℂ) +
          (cube X a b c).card *
            (((cQ.card : ℂ) -
              SquareStar.aCount (Y.image SquareStar.ePt) 1) /
              (X.card : ℂ)) =
          (((q : ℂ) - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 1 +
            (cube X a b c).card * cQ.card) / (X.card : ℂ) := by
        field_simp
        ring
      rw [hcalc]
      exact div_ne_zero hlam hN
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_Q_P hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hz
        (by rw [hxQ]; exact Ne.symm hzQ)
        (by rw [hxP, hzP]) (by rw [hxR, hzR])
      rwa [hxP, hxQ, hxR] at h
  · intro w hw
    exact absurd ⟨w, hw⟩ hcube

/-- **incoming Q 逐点消失**（§1）：目标立方顶 P 单射、
`((p−k)a₀ + k·z_P) ≠ 0` 时沿 P 边 incoming 的 `Q_Q`
入口逐点为零。 -/
theorem incoming_Q_eq_zero_of_lambdaP_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {z : Sq p q r} (hz : z ∈ X)
    (hzQ : lowQ z = b) (hzR : lowR z = c) (hzP : lowP z ≠ a)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hlam : ((p : ℂ) - (cube X a b c).card) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      (cube X a b c).card * cP.card ≠ 0) :
    ∀ w ∈ cube X a b c, entry X (absQ Y cQ) w z = 0 := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply eq_zero_of_annihilated_local
      (E := entry X (absP Y cP))
      (v := fun w => entry X (absQ Y cQ) w z)
      (a := (p : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
      (b := ((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) / X.card)
    · intro x hx w hw
      exact entry_absP_cube_form hp hq hr hpq hpr hqr hs hY
        habs.hsubP huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hp.pos.ne')
        (by exact_mod_cast ha0.ne')
    · have hcalc : (p : ℂ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            (X.card : ℂ) +
          (cube X a b c).card *
            (((cP.card : ℂ) -
              SquareStar.aCount (Y.image SquareStar.ePt) 0) /
              (X.card : ℂ)) =
          (((p : ℂ) - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            (cube X a b c).card * cP.card) / (X.card : ℂ) := by
        field_simp
        ring
      rw [hcalc]
      exact div_ne_zero hlam hN
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_P_Q hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hz
        (by rw [hxP]; exact Ne.symm hzP)
        (by rw [hxQ, hzQ]) (by rw [hxR, hzR])
      rwa [hxP, hxQ, hxR] at h
  · intro w hw
    exact absurd ⟨w, hw⟩ hcube

/-- **incoming R 逐点消失（P 边）**：同上，`Q_R` 入口。 -/
theorem incoming_R_eq_zero_of_lambdaP_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {z : Sq p q r} (hz : z ∈ X)
    (hzQ : lowQ z = b) (hzR : lowR z = c) (hzP : lowP z ≠ a)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hlam : ((p : ℂ) - (cube X a b c).card) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      (cube X a b c).card * cP.card ≠ 0) :
    ∀ w ∈ cube X a b c, entry X (absR Y cR) w z = 0 := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply eq_zero_of_annihilated_local
      (E := entry X (absP Y cP))
      (v := fun w => entry X (absR Y cR) w z)
      (a := (p : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
      (b := ((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) / X.card)
    · intro x hx w hw
      exact entry_absP_cube_form hp hq hr hpq hpr hqr hs hY
        habs.hsubP huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hp.pos.ne')
        (by exact_mod_cast ha0.ne')
    · have hcalc : (p : ℂ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            (X.card : ℂ) +
          (cube X a b c).card *
            (((cP.card : ℂ) -
              SquareStar.aCount (Y.image SquareStar.ePt) 0) /
              (X.card : ℂ)) =
          (((p : ℂ) - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            (cube X a b c).card * cP.card) / (X.card : ℂ) := by
        field_simp
        ring
      rw [hcalc]
      exact div_ne_zero hlam hN
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_P_R hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hz
        (by rw [hxP]; exact Ne.symm hzP)
        (by rw [hxQ, hzQ]) (by rw [hxR, hzR])
      rwa [hxP, hxQ, hxR] at h
  · intro w hw
    exact absurd ⟨w, hw⟩ hcube

/-- **incoming R 逐点消失（Q 边）**。 -/
theorem incoming_R_eq_zero_of_lambdaQ_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harm : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ} {z : Sq p q r} (hz : z ∈ X)
    (hzP : lowP z = a) (hzR : lowR z = c) (hzQ : lowQ z ≠ b)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hlam : ((q : ℂ) - (cube X a b c).card) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      (cube X a b c).card * cQ.card ≠ 0) :
    ∀ w ∈ cube X a b c, entry X (absR Y cR) w z = 0 := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply eq_zero_of_annihilated_local
      (E := entry X (absQ Y cQ))
      (v := fun w => entry X (absR Y cR) w z)
      (a := (q : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card)
      (b := ((cQ.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 1) / X.card)
    · intro x hx w hw
      exact entry_absQ_cube_form hp hq hr hpq hpr hqr hs hY
        habs.hsubQ huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hq.pos.ne')
        (by exact_mod_cast ha1.ne')
    · have hcalc : (q : ℂ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 /
            (X.card : ℂ) +
          (cube X a b c).card *
            (((cQ.card : ℂ) -
              SquareStar.aCount (Y.image SquareStar.ePt) 1) /
              (X.card : ℂ)) =
          (((q : ℂ) - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 1 +
            (cube X a b c).card * cQ.card) / (X.card : ℂ) := by
        field_simp
        ring
      rw [hcalc]
      exact div_ne_zero hlam hN
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have h := incoming_annihilation_Q_R hp hq hr
        hpq hpr hqr hs hY.1 habs hxX hz
        (by rw [hxQ]; exact Ne.symm hzQ)
        (by rw [hxP, hzP]) (by rw [hxR, hzR])
      rwa [hxP, hxQ, hxR] at h
  · intro w hw
    exact absurd ⟨w, hw⟩ hcube

/-- ≥2 轴 offblock（P 块）：低 Q/R 双异 ⇒ `Q_P` 入口零。 -/
theorem entry_A_eq_zero_of_gh_ne
    {X Y A B C : Finset (Sq p q r)} {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y) (habs : AbsBlocks X Y A B C f g h)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hg : g x ≠ g z) (hh : h x ≠ h z) :
    entry X A x z = 0 :=
  habs.rotate.rotate.entry_B_eq_zero_of_fh_ne hs hx hz hh hg

/-- ≥2 轴 offblock（R 块）：低 P/Q 双异 ⇒ `Q_R` 入口零。 -/
theorem entry_C_eq_zero_of_fg_ne
    {X Y A B C : Finset (Sq p q r)} {f g h : Sq p q r → ℕ}
    (hs : IsSpectralPair X Y) (habs : AbsBlocks X Y A B C f g h)
    {x z : Sq p q r} (hx : x ∈ X) (hz : z ∈ X)
    (hf : f x ≠ f z) (hg : g x ≠ g z) :
    entry X C x z = 0 :=
  habs.rotate.entry_B_eq_zero_of_fh_ne hs hx hz hg hf

/-! ## 4. cubeVec 值与总和 -/

/-- 三块 cubeVec 总和 = 立方指示函数（投影和恒等）。 -/
theorem cubeVec_add_add {X Y cP cQ cR C : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y)
    (hblocks : AbsBlocks X Y (absP Y cP) (absQ Y cQ)
      (absR Y cR) lowP lowQ lowR)
    {x : Sq p q r} (hx : x ∈ X) :
    cubeVec X (absP Y cP) C x + cubeVec X (absQ Y cQ) C x +
        cubeVec X (absR Y cR) C x =
      if x ∈ C then 1 else 0 := by
  classical
  unfold cubeVec
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun z => ind {z} x)
    (fun z _ => hblocks.entry_sum hs hx)]
  by_cases hxC : x ∈ C
  · rw [if_pos hxC, Finset.sum_eq_single x]
    · simp [ind]
    · intro z _ hzx
      simp [ind, Ne.symm hzx]
    · intro h
      exact absurd hxC h
  · rw [if_neg hxC]
    apply Finset.sum_eq_zero
    intro z hz
    have hne : x ≠ z := by
      intro e
      apply hxC
      rw [e]
      exact hz
    simp [ind, hne]

/-- cubeVec P 在立方内 = 常数行和 `λ_P`（62B4 const_diag）。 -/
theorem cubeVec_absP_of_mem_cube {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v) :
    cubeVec X (absP Y cP) (cube X a b c) x =
      (((p : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a b c).card * cP.card) / (X.card : ℂ) :=
  SquareBatch62B4.const_diag_P hp hq hr hpq hpr hqr hs hY hcP
    huni harm hx
    (fun w hw hne htop => hne (hinj w hw x hx htop))

/-- cubeVec Q 在立方内 = 常数行和 `λ_Q`。 -/
theorem cubeVec_absQ_of_mem_cube {X Y cQ : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcQ : cQ ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harm : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v) :
    cubeVec X (absQ Y cQ) (cube X a b c) x =
      (((q : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X a b c).card * cQ.card) / (X.card : ℂ) :=
  SquareBatch62B4.const_diag_Q hp hq hr hpq hpr hqr hs hY hcQ
    huni harm hx
    (fun w hw hne htop => hne (hinj w hw x hx htop))

/-- cubeVec R 在顶 R 常数立方内 = `k·|absR|/N`。 -/
theorem cubeVec_absR_of_mem_cube {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcR : cR ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hconst : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v) :
    cubeVec X (absR Y cR) (cube X a b c) x =
      (cube X a b c).card * ((absR Y cR).card : ℂ) /
        (X.card : ℂ) := by
  unfold cubeVec
  rw [Finset.sum_congr rfl (g := fun _ =>
    ((absR Y cR).card : ℂ) / (X.card : ℂ))
    (fun w hw => entry_absR_cube_const hp hq hr hpq hpr hqr hs
      hY hcR huni hx hw (hconst x hx w hw)),
    Finset.sum_const, nsmul_eq_mul]
  ring


/-! ## 5. 平面立方强制（§1 末段） -/

/-- 顶 P 单射的立方大小 `≤ p`。 -/
theorem card_cube_le_of_topP_inj (hp : p.Prime)
    {X : Finset (Sq p q r)} {a b c : ℕ}
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v) :
    (cube X a b c).card ≤ p := by
  have h1 : (cube X a b c).card =
      ((cube X a b c).image topP).card :=
    (Finset.card_image_of_injOn
      (fun u hu v hv h => hinj u hu v hv h)).symm
  have h2 : (cube X a b c).image topP ⊆ Finset.range p := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (topP_lt hp.pos u)
  calc (cube X a b c).card = ((cube X a b c).image topP).card := h1
    _ ≤ (Finset.range p).card := Finset.card_le_card h2
    _ = p := Finset.card_range p

/-- 顶 Q 单射的立方大小 `≤ q`。 -/
theorem card_cube_le_of_topQ_inj (hq : q.Prime)
    {X : Finset (Sq p q r)} {a b c : ℕ}
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v) :
    (cube X a b c).card ≤ q := by
  have h1 : (cube X a b c).card =
      ((cube X a b c).image topQ).card :=
    (Finset.card_image_of_injOn
      (fun u hu v hv h => hinj u hu v hv h)).symm
  have h2 : (cube X a b c).image topQ ⊆ Finset.range q := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (topQ_lt hq.pos u)
  calc (cube X a b c).card = ((cube X a b c).image topQ).card := h1
    _ ≤ (Finset.range q).card := Finset.card_le_card h2
    _ = q := Finset.card_range q

/-- `λ_P` 分子在 `k ≤ p` 时是自然数 cast（故 `λ_P` 实）。 -/
theorem lambdaP_num_eq_natCast {k a0 z : ℕ} (hk : k ≤ p) :
    ((p : ℂ) - k) * a0 + k * z =
      (((p - k) * a0 + k * z : ℕ) : ℂ) := by
  push_cast [Nat.cast_sub hk]
  ring

theorem lambdaQ_num_eq_natCast {k a1 z : ℕ} (hk : k ≤ q) :
    ((q : ℂ) - k) * a1 + k * z =
      (((q - k) * a1 + k * z : ℕ) : ℂ) := by
  push_cast [Nat.cast_sub hk]
  ring


/-- **外区常数耦合消失**（§1）：全立方同向平面、邻立方
常数行和非零时，立方 `C = cube X a b c` 的常数向量在
`C` 与 inactive R 邻区之外，`Q_P/Q_Q` 分量逐点为零。
P/Q 邻区靠局部块可逆的 incoming 逐点消失，其余靠
本轴/≥2 轴 offblock 与总和恒等式。 -/
theorem cubeVec_eq_zero_outside_planar
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    {a b c : ℕ}
    (hlamP : ∀ a' : ℕ, (cube X a' b c).Nonempty →
      ((p : ℂ) - (cube X a' b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a' b c).card * cP.card ≠ 0)
    (hlamQ : ∀ b' : ℕ, (cube X a b' c).Nonempty →
      ((q : ℂ) - (cube X a b' c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X a b' c).card * cQ.card ≠ 0)
    {x : Sq p q r} (hx : x ∈ X) (hxC : x ∉ cube X a b c)
    (hxD : ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ≠ c)) :
    cubeVec X (absP Y cP) (cube X a b c) x = 0 ∧
      cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have htotal := cubeVec_add_add hs hblocks (C := cube X a b c) hx
  rw [if_neg hxC] at htotal
  -- x 所在立方
  have hx_cube : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
    simp [cube, hx]
  by_cases hPeq : lowP x = a
  · by_cases hQeq : lowQ x = b
    · -- lowR x ≠ c 即 D 区，排除；lowR x = c 则 x ∈ C，排除
      by_cases hReq : lowR x = c
      · exact absurd (by
          simp [cube, hx, hPeq, hQeq, hReq]) hxC
      · exact absurd ⟨hPeq, hQeq, hReq⟩ hxD
    · by_cases hReq : lowR x = c
      · -- Q 邻区：incoming P/R 逐点消失，总和给 Q 分量零
        have hP0 : cubeVec X (absP Y cP) (cube X a b c) x = 0 := by
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          have h := incoming_P_eq_zero_of_lambdaQ_ne hp hq hr hpq
            hpr hqr hs hY habs huni1 harmQ ha1 hzX hzP hzR
            (by rw [hzQ]; exact Ne.symm hQeq)
            (hplanar a (lowQ x) c).2.1
            (hlamQ (lowQ x) ⟨x, by
              simp [cube, hx, hPeq, hReq]⟩)
          exact h x (by simp [cube, hx, hPeq, hReq])
        have hR0 : cubeVec X (absR Y cR) (cube X a b c) x = 0 := by
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          have h := incoming_R_eq_zero_of_lambdaQ_ne hp hq hr hpq
            hpr hqr hs hY habs huni1 harmQ ha1 hzX hzP hzR
            (by rw [hzQ]; exact Ne.symm hQeq)
            (hplanar a (lowQ x) c).2.1
            (hlamQ (lowQ x) ⟨x, by
              simp [cube, hx, hPeq, hReq]⟩)
          exact h x (by simp [cube, hx, hPeq, hReq])
        refine ⟨hP0, ?_⟩
        rw [hP0, hR0] at htotal
        simpa using htotal
      · -- (a, ≠b, ≠c)：P 靠 ≥2 轴，Q 靠本轴
        constructor <;> unfold cubeVec <;>
          apply Finset.sum_eq_zero <;> intro z hz
        · obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          exact entry_A_eq_zero_of_gh_ne hs hblocks hx hzX
            (by rw [hzQ]; exact hQeq) (by rw [hzR]; exact hReq)
        · obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          exact hblocks.hoffB x hx z hzX (by rw [hzQ]; exact hQeq)
  · by_cases hQeq : lowQ x = b
    · by_cases hReq : lowR x = c
      · -- P 邻区：incoming Q/R 逐点消失，总和给 P 分量零
        have hQ0 : cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          have h := incoming_Q_eq_zero_of_lambdaP_ne hp hq hr hpq
            hpr hqr hs hY habs huni0 harmP ha0 hzX hzQ hzR
            (by rw [hzP]; exact Ne.symm hPeq)
            (hplanar (lowP x) b c).1
            (hlamP (lowP x) ⟨x, by
              simp [cube, hx, hQeq, hReq]⟩)
          exact h x (by simp [cube, hx, hQeq, hReq])
        have hR0 : cubeVec X (absR Y cR) (cube X a b c) x = 0 := by
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          have h := incoming_R_eq_zero_of_lambdaP_ne hp hq hr hpq
            hpr hqr hs hY habs huni0 harmP ha0 hzX hzQ hzR
            (by rw [hzP]; exact Ne.symm hPeq)
            (hplanar (lowP x) b c).1
            (hlamP (lowP x) ⟨x, by
              simp [cube, hx, hQeq, hReq]⟩)
          exact h x (by simp [cube, hx, hQeq, hReq])
        refine ⟨?_, hQ0⟩
        rw [hQ0, hR0] at htotal
        simpa using htotal
      · -- (≠a, b, ≠c)：P 靠本轴，Q 靠 ≥2 轴
        constructor <;> unfold cubeVec <;>
          apply Finset.sum_eq_zero <;> intro z hz
        · obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          exact hblocks.hoffA x hx z hzX (by rw [hzP]; exact hPeq)
        · obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          exact hblocks.entry_B_eq_zero_of_fh_ne hs hx hzX
            (by rw [hzP]; exact hPeq) (by rw [hzR]; exact hReq)
    · -- (≠a, ≠b, ·)：P/Q 皆靠本轴
      constructor <;> unfold cubeVec <;>
        apply Finset.sum_eq_zero <;> intro z hz
      · obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
        exact hblocks.hoffA x hx z hzX (by rw [hzP]; exact hPeq)
      · obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
        exact hblocks.hoffB x hx z hzX (by rw [hzQ]; exact hQeq)


/-- **inactive 邻区**（§1「along inactive D killed by own
positive constant diagonal」）：`x` 在 R 邻立方时，
`Q_R` 常数分量为零且 `Q_Q` 分量 = `−Q_P` 分量。
湮灭和 + `Q_R` 局部常数 `|absR|/N > 0` 给邻立方上
`u_P/u_Q` 平均为零，`u_R` 在邻立方恒定，总和恒等式
遂杀死 `u_R`。中心质量不假设为零，只用 `absR` 非空。 -/
theorem cubeVec_Dreg {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (habsR : 0 < (absR Y cR).card)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ X)
    (hxP : lowP x = a) (hxQ : lowQ x = b) (hxR : lowR x ≠ c)
    (hconst : ∀ u ∈ cube X a b (lowR x),
      ∀ v ∈ cube X a b (lowR x), topR u = topR v) :
    cubeVec X (absR Y cR) (cube X a b c) x = 0 ∧
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        -cubeVec X (absP Y cP) (cube X a b c) x := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have hx_cube : x ∈ cube X a b (lowR x) := by
    simp [cube, hx, hxP, hxQ]
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hbeta : ((absR Y cR).card : ℂ) / (X.card : ℂ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast habsR.ne') hN
  -- 邻立方上 u_P 平均为零
  have havgP : ∑ w ∈ cube X a b (lowR x),
      cubeVec X (absP Y cP) (cube X a b c) w = 0 := by
    unfold cubeVec
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
    have hann := SquareBatch62B4.incoming_annihilation_R_P hp hq
      hr hpq hpr hqr hs hY.1 habs hx hzX
      (by rw [hzR]; exact hxR) (by rw [hxP, hzP])
      (by rw [hxQ, hzQ])
    rw [hxP, hxQ] at hann
    have hfactor : ((absR Y cR).card : ℂ) / (X.card : ℂ) *
        ∑ w ∈ cube X a b (lowR x), entry X (absP Y cP) w z = 0 := by
      rw [Finset.mul_sum]
      rw [← hann]
      apply Finset.sum_congr rfl
      intro w hw
      rw [entry_absR_cube_const hp hq hr hpq hpr hqr hs hY
        habs.hsubR huni2 hx_cube hw (hconst x hx_cube w hw)]
    exact (mul_eq_zero.mp hfactor).resolve_left hbeta
  have havgQ : ∑ w ∈ cube X a b (lowR x),
      cubeVec X (absQ Y cQ) (cube X a b c) w = 0 := by
    unfold cubeVec
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
    have hann := incoming_annihilation_R_Q hp hq
      hr hpq hpr hqr hs hY.1 habs hx hzX
      (by rw [hzR]; exact hxR) (by rw [hxP, hzP])
      (by rw [hxQ, hzQ])
    rw [hxP, hxQ] at hann
    have hfactor : ((absR Y cR).card : ℂ) / (X.card : ℂ) *
        ∑ w ∈ cube X a b (lowR x), entry X (absQ Y cQ) w z = 0 := by
      rw [Finset.mul_sum]
      rw [← hann]
      apply Finset.sum_congr rfl
      intro w hw
      rw [entry_absR_cube_const hp hq hr hpq hpr hqr hs hY
        habs.hsubR huni2 hx_cube hw (hconst x hx_cube w hw)]
    exact (mul_eq_zero.mp hfactor).resolve_left hbeta
  -- u_R 在邻立方恒定
  have huR_const : ∀ w ∈ cube X a b (lowR x),
      cubeVec X (absR Y cR) (cube X a b c) w =
        cubeVec X (absR Y cR) (cube X a b c) x := by
    intro w hw
    obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
    unfold cubeVec
    apply Finset.sum_congr rfl
    intro z hz
    exact SquareBatch62B4.entry_absR_eq_of_cube_topR_eq hp hq hr
      hpq hpr hqr hs hY.1 habs.hsubR
      (by rw [hwP, hxP]) (by rw [hwQ, hxQ]) (by rw [hwR])
      (hconst w hw x hx_cube)
  -- 总和恒等式在邻立方求和
  have hsum_total : ∑ w ∈ cube X a b (lowR x),
      (cubeVec X (absP Y cP) (cube X a b c) w +
        cubeVec X (absQ Y cQ) (cube X a b c) w +
        cubeVec X (absR Y cR) (cube X a b c) w) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
    have h := cubeVec_add_add hs hblocks (C := cube X a b c) hwX
    have hwC : w ∉ cube X a b c := by
      intro hmem
      obtain ⟨-, -, -, hR'⟩ := lows_of_mem_cube hmem
      exact hxR (hwR.symm.trans hR')
    rwa [if_neg hwC] at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, havgP,
    havgQ, Finset.sum_congr rfl (g := fun _ =>
      cubeVec X (absR Y cR) (cube X a b c) x) huR_const,
    Finset.sum_const, nsmul_eq_mul] at hsum_total
  have hkpos : ((cube X a b (lowR x)).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hx_cube⟩).ne'
  have huR0 : cubeVec X (absR Y cR) (cube X a b c) x = 0 := by
    have h2 : ((cube X a b (lowR x)).card : ℂ) *
        cubeVec X (absR Y cR) (cube X a b c) x = 0 := by
      linear_combination hsum_total
    exact (mul_eq_zero.mp h2).resolve_left hkpos
  refine ⟨huR0, ?_⟩
  have h := cubeVec_add_add hs hblocks (C := cube X a b c) hx
  have hxC : x ∉ cube X a b c := by
    intro hmem
    obtain ⟨-, -, -, hR'⟩ := lows_of_mem_cube hmem
    exact hxR hR'
  rw [if_neg hxC, huR0] at h
  linear_combination h


/-- **平面常数对角矛盾**（§1 末段本体）：全立方同向平面
（顶 P/Q 单射、顶 R 常数）、inactive 块 `absR` 非空时，
任一非空立方 `C` 不能与全部 P/Q 邻立方同时有非零常数
行和。否则 `u_P = Q_P 1_C`、`u_Q = Q_Q 1_C` 在 `C` 外
只剩 R 邻区的零和分量且互为负，正交恒等式
`⟨u_P,u_Q⟩ = 0` 与范数 `‖u_P‖² = kλ_P` 给
`λ_P + λ_Q = 1`，与行和总和
`λ_P + λ_Q + k|absR|/N = 1`、`|absR| > 0` 矛盾。
中心质量 `z_P/z_Q` 全程不假设为零。 -/
theorem planar_lambda_contradiction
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
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    {a b c : ℕ} (hCne : (cube X a b c).Nonempty)
    (hlamP : ∀ a' : ℕ, (cube X a' b c).Nonempty →
      ((p : ℂ) - (cube X a' b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a' b c).card * cP.card ≠ 0)
    (hlamQ : ∀ b' : ℕ, (cube X a b' c).Nonempty →
      ((q : ℂ) - (cube X a b' c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X a b' c).card * cQ.card ≠ 0) :
    False := by
  classical
  obtain ⟨x0, hx0⟩ := hCne
  obtain ⟨hx0X, -, -, -⟩ := lows_of_mem_cube hx0
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
  have hk : ((cube X a b c).card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0⟩).ne'
  -- λ_P / λ_Q 及其非零、实性
  set lamP : ℂ := (((p : ℂ) - (cube X a b c).card) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
    (cube X a b c).card * cP.card) / (X.card : ℂ) with hlamPdef
  set lamQ : ℂ := (((q : ℂ) - (cube X a b c).card) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
    (cube X a b c).card * cQ.card) / (X.card : ℂ) with hlamQdef
  have hlamP_ne : lamP ≠ 0 :=
    div_ne_zero (hlamP a ⟨x0, hx0⟩) hN
  have hstar_lamP : star lamP = lamP := by
    rw [hlamPdef, lambdaP_num_eq_natCast
      (card_cube_le_of_topP_inj hp (hplanar a b c).1)]
    simp
  -- 立方内 cubeVec 值
  have huP_C : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x = lamP :=
    fun x hx => cubeVec_absP_of_mem_cube hp hq hr hpq hpr hqr hs
      hY habs.hsubP huni0 harmP hx (hplanar a b c).1
  have huQ_C : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x = lamQ :=
    fun x hx => cubeVec_absQ_of_mem_cube hp hq hr hpq hpr hqr hs
      hY habs.hsubQ huni1 harmQ hx (hplanar a b c).2.1
  have huR_C : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        (cube X a b c).card * ((absR Y cR).card : ℂ) /
          (X.card : ℂ) :=
    fun x hx => cubeVec_absR_of_mem_cube hp hq hr hpq hpr hqr hs
      hY habs.hsubR huni2 hx (hplanar a b c).2.2
  have hrowsum : lamP + lamQ +
      (cube X a b c).card * ((absR Y cR).card : ℂ) /
        (X.card : ℂ) = 1 := by
    have h := cubeVec_add_add hs hblocks (C := cube X a b c) hx0X
    rw [if_pos hx0, huP_C x0 hx0, huQ_C x0 hx0,
      huR_C x0 hx0] at h
    exact h
  -- 区域分解
  set Dreg : Finset (Sq p q r) := X.filter
    (fun x => lowP x = a ∧ lowQ x = b ∧ lowR x ≠ c) with hDregdef
  have hdisj : Disjoint (cube X a b c) Dreg := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    obtain ⟨-, -, -, hxR⟩ := lows_of_mem_cube hxC
    exact (Finset.mem_filter.mp hxD).2.2.2 hxR
  have hsub : cube X a b c ∪ Dreg ⊆ X :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have hdecomp : ∀ F : Sq p q r → ℂ,
      ∑ x ∈ X, F x = ∑ x ∈ cube X a b c, F x +
        ∑ x ∈ Dreg, F x + ∑ x ∈ X \ (cube X a b c ∪ Dreg), F x := by
    intro F
    have h1 := Finset.sum_sdiff hsub (f := F)
    rw [Finset.sum_union hdisj] at h1
    linear_combination -h1
  have hrest : ∀ F : Sq p q r → ℂ,
      (∀ x ∈ X, x ∉ cube X a b c →
        ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ≠ c) → F x = 0) →
      ∑ x ∈ X \ (cube X a b c ∪ Dreg), F x = 0 := by
    intro F hF
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨hxX, hxnot⟩ := Finset.mem_sdiff.mp hx
    rw [Finset.mem_union, not_or] at hxnot
    apply hF x hxX hxnot.1
    intro hD
    exact hxnot.2 (Finset.mem_filter.mpr ⟨hxX, hD⟩)
  have houtside : ∀ x ∈ X, x ∉ cube X a b c →
      ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ≠ c) →
      cubeVec X (absP Y cP) (cube X a b c) x = 0 ∧
        cubeVec X (absQ Y cQ) (cube X a b c) x = 0 :=
    fun x hx hxC hxD => cubeVec_eq_zero_outside_planar hp hq hr
      hpq hpr hqr hs hY habs huni0 huni1 harmP harmQ ha0 ha1
      hplanar hlamP hlamQ hx hxC hxD
  have hDreg_val : ∀ x ∈ Dreg,
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        -cubeVec X (absP Y cP) (cube X a b c) x := by
    intro x hx
    obtain ⟨hxX, hxP, hxQ, hxR⟩ := Finset.mem_filter.mp hx
    exact (cubeVec_Dreg hp hq hr hpq hpr hqr hs hY habs huni2
      habsR hxX hxP hxQ hxR (hplanar a b (lowR x)).2.2).2
  -- 交叉正交
  have hcross : ∑ x ∈ X,
      star (cubeVec X (absP Y cP) (cube X a b c) x) *
        cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
    rw [sum_star_cubeVec_mul (C := cube X a b c) hs ⟨x0, hx0X⟩
      hblocks.hA hblocks.hB (Finset.filter_subset _ _)]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro z' _
    have hinter : absP Y cP ∩ absQ Y cQ = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hblocks.hdisjAB
    rw [hinter]
    exact entry_empty X z z'
  -- 范数
  have hnorm : ∑ x ∈ X,
      star (cubeVec X (absP Y cP) (cube X a b c) x) *
        cubeVec X (absP Y cP) (cube X a b c) x =
      (cube X a b c).card * lamP := by
    rw [sum_star_cubeVec_mul (C := cube X a b c) hs ⟨x0, hx0X⟩
      hblocks.hA hblocks.hA (Finset.filter_subset _ _),
      Finset.inter_self]
    have hinner : (∑ z ∈ cube X a b c, ∑ z' ∈ cube X a b c,
        entry X (absP Y cP) z z') =
        ∑ _z ∈ cube X a b c, lamP :=
      Finset.sum_congr rfl (fun z hz => huP_C z hz)
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
  -- 分解交叉项与范数项
  set S : ℂ := ∑ x ∈ Dreg,
    star (cubeVec X (absP Y cP) (cube X a b c) x) *
      cubeVec X (absP Y cP) (cube X a b c) x with hSdef
  have hcross' : (cube X a b c).card * lamP * lamQ - S = 0 := by
    have h := hdecomp (fun x =>
      star (cubeVec X (absP Y cP) (cube X a b c) x) *
        cubeVec X (absQ Y cQ) (cube X a b c) x)
    rw [hcross] at h
    have hCpart : ∑ x ∈ cube X a b c,
        star (cubeVec X (absP Y cP) (cube X a b c) x) *
          cubeVec X (absQ Y cQ) (cube X a b c) x =
        (cube X a b c).card * lamP * lamQ := by
      rw [Finset.sum_congr rfl (g := fun _ => lamP * lamQ)
        (fun x hx => by rw [huP_C x hx, huQ_C x hx, hstar_lamP]),
        Finset.sum_const, nsmul_eq_mul]
      ring
    have hDpart : ∑ x ∈ Dreg,
        star (cubeVec X (absP Y cP) (cube X a b c) x) *
          cubeVec X (absQ Y cQ) (cube X a b c) x = -S := by
      rw [hSdef, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [hDreg_val x hx]
      ring
    have hRpart : ∑ x ∈ X \ (cube X a b c ∪ Dreg),
        star (cubeVec X (absP Y cP) (cube X a b c) x) *
          cubeVec X (absQ Y cQ) (cube X a b c) x = 0 :=
      hrest _ (fun x hx hxC hxD => by
        rw [(houtside x hx hxC hxD).1]
        simp)
    rw [hCpart, hDpart, hRpart] at h
    linear_combination -h
  have hnorm' : (cube X a b c).card * lamP ^ 2 + S =
      (cube X a b c).card * lamP := by
    have h := hdecomp (fun x =>
      star (cubeVec X (absP Y cP) (cube X a b c) x) *
        cubeVec X (absP Y cP) (cube X a b c) x)
    rw [hnorm] at h
    have hCpart : ∑ x ∈ cube X a b c,
        star (cubeVec X (absP Y cP) (cube X a b c) x) *
          cubeVec X (absP Y cP) (cube X a b c) x =
        (cube X a b c).card * lamP ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ => lamP ^ 2)
        (fun x hx => by
          rw [huP_C x hx, hstar_lamP]; ring),
        Finset.sum_const, nsmul_eq_mul]
    have hRpart : ∑ x ∈ X \ (cube X a b c ∪ Dreg),
        star (cubeVec X (absP Y cP) (cube X a b c) x) *
          cubeVec X (absP Y cP) (cube X a b c) x = 0 :=
      hrest _ (fun x hx hxC hxD => by
        rw [(houtside x hx hxC hxD).1]
        simp)
    rw [hCpart, hRpart] at h
    linear_combination -h
  -- 代数收尾
  have hfactor : (cube X a b c).card * lamP * (lamP + lamQ - 1) =
      0 := by
    linear_combination hnorm' + hcross'
  have hsum1 : lamP + lamQ = 1 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hk
      · exact absurd h hlamP_ne
    · linear_combination h
  rw [hsum1] at hrowsum
  have hzero : (cube X a b c).card * ((absR Y cR).card : ℂ) /
      (X.card : ℂ) = 0 := by
    linear_combination hrowsum
  exact (div_ne_zero (mul_ne_zero hk
    (by exact_mod_cast habsR.ne')) hN) hzero


/-- **中心质量二选一**（§1 数组约束）：同向平面、
`absR` 非空时，吸收中心 P 线与 Q 线质量至少一为零。
两者皆正时每个非空立方行和分子
`(D−k)a_D + k·z_D ≥ k·z_D > 0`，与平面矛盾定理冲突。
这是导出结论，不是中心为零假设。 -/
theorem center_mass_P_or_Q_eq_zero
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
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    (hX : X.Nonempty) :
    cP.card = 0 ∨ cQ.card = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hzP, hzQ⟩ := hcon
  have hzP' : 0 < cP.card := Nat.pos_of_ne_zero hzP
  have hzQ' : 0 < cQ.card := Nat.pos_of_ne_zero hzQ
  obtain ⟨x0, hx0⟩ := hX
  have hCne : (cube X (lowP x0) (lowQ x0) (lowR x0)).Nonempty :=
    ⟨x0, by simp [cube, hx0]⟩
  apply planar_lambda_contradiction hp hq hr hpq hpr hqr hs hY
    habs huni0 huni1 huni2 harmP harmQ ha0 ha1 habsR hplanar
    hCne
  · intro a' ha'
    obtain ⟨x, hx⟩ := ha'
    have hk1 : 1 ≤ (cube X a' (lowQ x0) (lowR x0)).card :=
      Finset.card_pos.mpr ⟨x, hx⟩
    have hkple : (cube X a' (lowQ x0) (lowR x0)).card ≤ p :=
      card_cube_le_of_topP_inj hp (hplanar a' _ _).1
    rw [lambdaP_num_eq_natCast hkple]
    have hpos : 0 < (p - (cube X a' (lowQ x0) (lowR x0)).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a' (lowQ x0) (lowR x0)).card * cP.card :=
      Nat.add_pos_right _ (Nat.mul_pos hk1 hzP')
    exact_mod_cast hpos.ne'
  · intro b' hb'
    obtain ⟨x, hx⟩ := hb'
    have hk1 : 1 ≤ (cube X (lowP x0) b' (lowR x0)).card :=
      Finset.card_pos.mpr ⟨x, hx⟩
    have hkqle : (cube X (lowP x0) b' (lowR x0)).card ≤ q :=
      card_cube_le_of_topQ_inj hq (hplanar _ b' _).2.1
    rw [lambdaQ_num_eq_natCast hkqle]
    have hpos : 0 < (q - (cube X (lowP x0) b' (lowR x0)).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X (lowP x0) b' (lowR x0)).card * cQ.card :=
      Nat.add_pos_right _ (Nat.mul_pos hk1 hzQ')
    exact_mod_cast hpos.ne'

/-- **最大立方强制**（§1「k = smaller active prime 且
中心质量零」的最大立方版）：`p < q`、同向平面、`absR`
非空时，存在大小恰 `p` 的立方且中心 P 线质量为零。
取最大立方：邻立方行和若皆非零与平面矛盾定理冲突；
P 邻行和为零给邻立方大小 `p`、`z_P = 0`，最大性传回；
Q 邻行和为零给大小 `q > p ≥ k`，与最大性冲突。 -/
theorem exists_max_cube_eq_p_and_centerP_eq_zero
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hpq_lt : p < q)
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
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    (hX : X.Nonempty) :
    ∃ a b c : ℕ, (cube X a b c).Nonempty ∧
      (cube X a b c).card = p ∧ cP.card = 0 := by
  classical
  obtain ⟨x0, hx0⟩ := hX
  -- 最大立方
  set s : Finset (ℕ × ℕ × ℕ) :=
    Finset.range p ×ˢ Finset.range q ×ˢ Finset.range r with hsdef
  have hsne : s.Nonempty :=
    ⟨(lowP x0, lowQ x0, lowR x0), by
      simp [hsdef, lowP_lt hp.pos x0, lowQ_lt hq.pos x0,
        lowR_lt hr.pos x0]⟩
  obtain ⟨⟨a, b, c⟩, habc, hmax⟩ := Finset.exists_max_image s
    (fun t => (cube X t.1 t.2.1 t.2.2).card) hsne
  have hCne : (cube X a b c).Nonempty := by
    have h1 : 1 ≤ (cube X (lowP x0) (lowQ x0) (lowR x0)).card :=
      Finset.card_pos.mpr ⟨x0, by simp [cube, hx0]⟩
    have h2 := hmax (lowP x0, lowQ x0, lowR x0) (by
      simp [hsdef, lowP_lt hp.pos x0, lowQ_lt hq.pos x0,
        lowR_lt hr.pos x0])
    exact Finset.card_pos.mp (lt_of_lt_of_le h1 h2)
  have hkple : (cube X a b c).card ≤ p :=
    card_cube_le_of_topP_inj hp (hplanar a b c).1
  -- 邻行和不能皆非零
  by_cases hlamP : ∀ a' : ℕ, (cube X a' b c).Nonempty →
      ((p : ℂ) - (cube X a' b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a' b c).card * cP.card ≠ 0
  · by_cases hlamQ : ∀ b' : ℕ, (cube X a b' c).Nonempty →
        ((q : ℂ) - (cube X a b' c).card) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          (cube X a b' c).card * cQ.card ≠ 0
    · exact absurd (planar_lambda_contradiction hp hq hr hpq hpr
        hqr hs hY habs huni0 huni1 huni2 harmP harmQ ha0 ha1
        habsR hplanar hCne hlamP hlamQ) (not_false)
    · -- Q 邻行和为零：大小 q，与最大性冲突
      push_neg at hlamQ
      obtain ⟨b', hb'ne, hb'0⟩ := hlamQ
      obtain ⟨x, hx⟩ := hb'ne
      obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
      have hk1 : 1 ≤ (cube X a b' c).card :=
        Finset.card_pos.mpr ⟨x, hx⟩
      have hkqle : (cube X a b' c).card ≤ q :=
        card_cube_le_of_topQ_inj hq (hplanar a b' c).2.1
      rw [lambdaQ_num_eq_natCast hkqle] at hb'0
      have hnat : (q - (cube X a b' c).card) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          (cube X a b' c).card * cQ.card = 0 := by
        exact_mod_cast hb'0
      have h1 := Nat.add_eq_zero.mp hnat
      have hkq : (cube X a b' c).card = q := by
        rcases Nat.mul_eq_zero.mp h1.1 with h | h
        · omega
        · omega
      have hb'lt : b' < q := by
        rw [← hxQ]
        exact lowQ_lt hq.pos x
      obtain ⟨ha_lt, hb_lt, hc_lt⟩ := by
        simpa [hsdef] using habc
      have hle := hmax (a, b', c) (by
        simp [hsdef, ha_lt, hb'lt, hc_lt])
      simp only [] at hle
      omega
  · -- P 邻行和为零：邻大小 p、z_P = 0，最大性传回
    push_neg at hlamP
    obtain ⟨a', ha'ne, ha'0⟩ := hlamP
    obtain ⟨x, hx⟩ := ha'ne
    obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
    have hk1 : 1 ≤ (cube X a' b c).card :=
      Finset.card_pos.mpr ⟨x, hx⟩
    have hkple' : (cube X a' b c).card ≤ p :=
      card_cube_le_of_topP_inj hp (hplanar a' b c).1
    rw [lambdaP_num_eq_natCast hkple'] at ha'0
    have hnat : (p - (cube X a' b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a' b c).card * cP.card = 0 := by
      exact_mod_cast ha'0
    have h1 := Nat.add_eq_zero.mp hnat
    have hkp : (cube X a' b c).card = p := by
      rcases Nat.mul_eq_zero.mp h1.1 with h | h
      · omega
      · omega
    have hzP : cP.card = 0 := by
      rcases Nat.mul_eq_zero.mp h1.2 with h | h
      · omega
      · exact h
    have ha'lt : a' < p := by
      rw [← hxP]
      exact lowP_lt hp.pos x
    obtain ⟨ha_lt, hb_lt, hc_lt⟩ := by
      simpa [hsdef] using habc
    have hle := hmax (a', b, c) (by
      simp [hsdef, ha'lt, hb_lt, hc_lt])
    simp only [] at hle
    exact ⟨a, b, c, hCne, by omega, hzP⟩


/-! ## 6. 局部特征向量外质量（triple / tetra / singleton） -/

/-- 块投影作用于向量 `w` 的入口形：`(Q_A w)(x)`。 -/
noncomputable def applyVec (X A : Finset (Sq p q r))
    (w : Sq p q r → ℂ) (x : Sq p q r) : ℂ :=
  ∑ z ∈ X, entry X A x z * w z

/-- 投影范数恒等式：`‖Q_A w‖² = ⟨w, Q_A w⟩`（入口形）。 -/
theorem sum_star_applyVec_mul {X Y A : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y)
    (w : Sq p q r → ℂ) :
    ∑ x ∈ X, star (applyVec X A w x) * applyVec X A w x =
      ∑ z ∈ X, star (w z) * applyVec X A w z := by
  classical
  unfold applyVec
  rw [Finset.sum_congr rfl (g := fun x =>
    ∑ z ∈ X, ∑ z' ∈ X,
      star (entry X A x z * w z) * (entry X A x z' * w z'))
    (fun x _ => by rw [star_sum, Finset.sum_mul_sum])]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z' hz'
  have hcomp : ∑ x ∈ X, entry X A z x * entry X A x z' =
      entry X A z z' := by
    have h := SquareBatch58B2.entry_comp hs hX hA hA z hz'
    rwa [Finset.inter_self] at h
  have hLHS : (∑ x ∈ X,
        star (entry X A x z * w z) * (entry X A x z' * w z')) =
      star (w z) * w z' *
        ∑ x ∈ X, entry X A z x * entry X A x z' := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [star_mul, star_entry hx hz]
    ring
  rw [hLHS, hcomp]
  ring

/-- **局部特征向量外质量公式**（§1 特征值排除本体）：
`w` 支在 `C` 内、`Q_A w` 在 `C` 内等于 `μ·w`（`μ` 实）
时，`C` 外质量恰 `μ(1−μ)·‖w‖²_C`。特别 `μ = 1` 时
`Q_A w` 在 `C` 外逐点为零（见下推论），`μ ∈ (0,1)`
时外质量严格为正（`w ≠ 0`）。 -/
theorem outside_mass_of_local_eigen {X Y A C : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y)
    (hC : C ⊆ X) {w : Sq p q r → ℂ} {μ : ℝ}
    (hsupp : ∀ z ∈ X, z ∉ C → w z = 0)
    (heig : ∀ x ∈ C, applyVec X A w x = (μ : ℂ) * w x) :
    ∑ x ∈ X \ C, star (applyVec X A w x) * applyVec X A w x =
      (μ : ℂ) * (1 - μ) *
        ∑ z ∈ C, star (w z) * w z := by
  classical
  have htotal := sum_star_applyVec_mul hs hX hA w
  have hsplit : ∑ x ∈ X,
        star (applyVec X A w x) * applyVec X A w x =
      ∑ x ∈ C, star (applyVec X A w x) * applyVec X A w x +
        ∑ x ∈ X \ C, star (applyVec X A w x) *
          applyVec X A w x := by
    have h := Finset.sum_sdiff hC
      (f := fun x => star (applyVec X A w x) *
        applyVec X A w x)
    linear_combination -h
  have hCpart : ∑ x ∈ C,
        star (applyVec X A w x) * applyVec X A w x =
      (μ : ℂ) ^ 2 * ∑ z ∈ C, star (w z) * w z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [heig x hx, star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have hrhs : ∑ z ∈ X, star (w z) * applyVec X A w z =
      (μ : ℂ) * ∑ z ∈ C, star (w z) * w z := by
    rw [← Finset.sum_subset hC (fun z hzX hzC => by
      rw [hsupp z hzX hzC]
      simp), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [heig z hz]
    ring
  rw [hsplit, hCpart, hrhs] at htotal
  linear_combination htotal

/-- `Σ star(f)·f = 0` ⇒ `f` 逐点为零。 -/
theorem eq_zero_of_sum_star_mul_self_eq_zero
    {s : Finset (Sq p q r)} {f : Sq p q r → ℂ}
    (h : ∑ x ∈ s, star (f x) * f x = 0) :
    ∀ x ∈ s, f x = 0 := by
  have hre : ∑ x ∈ s, Complex.normSq (f x) = 0 := by
    have h2 : ∑ x ∈ s, (star (f x) * f x).re = 0 := by
      have h3 := congrArg Complex.reAddGroupHom h
      simpa [map_sum] using h3
    rw [← h2]
    apply Finset.sum_congr rfl
    intro x _
    simp [Complex.normSq_apply, Complex.mul_re]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Complex.normSq_nonneg (f x))).mp hre
  intro x hx
  exact Complex.normSq_eq_zero.mp (h3 x hx)

/-- `μ = 1` 局部特征向量在 `C` 外逐点消失。 -/
theorem applyVec_eq_zero_outside_of_local_eigen_one
    {X Y A C : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty) (hA : A ⊆ Y)
    (hC : C ⊆ X) {w : Sq p q r → ℂ}
    (hsupp : ∀ z ∈ X, z ∉ C → w z = 0)
    (heig : ∀ x ∈ C, applyVec X A w x = w x) :
    ∀ x ∈ X, x ∉ C → applyVec X A w x = 0 := by
  intro x hx hxC
  have hmass := outside_mass_of_local_eigen hs hX hA hC hsupp
    (μ := 1) (fun y hy => by rw [heig y hy]; simp)
  simp at hmass
  exact eq_zero_of_sum_star_mul_self_eq_zero hmass x
    (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)

/-- **triple 零和特征值**（§1 三重型）：顶 P 单射立方内
零和向量 `w`（支在立方内）满足
`(Q_P w)(x) = (p·a₀/N)·w(x)`（`x` 在立方内）。
与外质量公式合得外质量 `α_P(1−α_P)‖w‖²`，
`α_P = p·a₀/N`；三轴 `α` 和为 1 是 mask 数组约束，
完整排除仍缺邻区耦合组装（见文件头残余）。 -/
theorem applyVec_absP_of_zero_sum_cube {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {w : Sq p q r → ℂ}
    (hsupp : ∀ z ∈ X, z ∉ cube X a b c → w z = 0)
    (hsum : ∑ z ∈ cube X a b c, w z = 0)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    {x : Sq p q r} (hx : x ∈ cube X a b c) :
    applyVec X (absP Y cP) w x =
      ((p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
        (X.card : ℂ)) * w x := by
  classical
  obtain ⟨hxX, -, -, -⟩ := lows_of_mem_cube hx
  unfold applyVec
  rw [← Finset.sum_subset (Finset.filter_subset _ _)
    (fun z hzX hzC => by rw [hsupp z hzX hzC, mul_zero])]
  rw [Finset.sum_congr rfl (g := fun z =>
    ((if x = z then
        (p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          (X.card : ℂ) else 0) +
      ((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) /
        (X.card : ℂ)) * w z)
    (fun z hz => by
      rw [entry_absP_cube_form hp hq hr hpq hpr hqr hs hY hcP
        huni harm hx hz hinj])]
  rw [Finset.sum_congr rfl (g := fun z =>
    (if x = z then
        (p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          (X.card : ℂ) else 0) * w z +
      (((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) /
        (X.card : ℂ)) * w z)
    (fun z _ => add_mul _ _ _), Finset.sum_add_distrib,
    ← Finset.mul_sum,
    (show ∑ z ∈ X.filter (fun z => lowP z = a ∧ lowQ z = b ∧
        lowR z = c), w z = 0 from hsum), mul_zero, add_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx
    rw [if_neg (fun e => hzx e.symm), zero_mul]
  · intro h
    exact absurd hx h

/-- **tetra 对比特征值**（§1 三对型）：`w` 支在立方内、
零和、在顶 P 纤维上恒定且每纤维恰 2 点时，
`(Q_P w)(x) = 2α_P·w(x)`（`x` 在立方内），
`α_P = p·a₀/N`。mask `2p·a₀ = N` 时特征值 1，
外质量公式给 `Q_P w` 在立方外逐点消失。 -/
theorem applyVec_absP_of_tetra_contrast {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harm : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    {a b c : ℕ} {w : Sq p q r → ℂ}
    (hsupp : ∀ z ∈ X, z ∉ cube X a b c → w z = 0)
    (hsum : ∑ z ∈ cube X a b c, w z = 0)
    (hfiber_const : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → w u = w v)
    (hfiber_card : ∀ x ∈ cube X a b c,
      ((cube X a b c).filter (fun z => topP z = topP x)).card = 2)
    {x : Sq p q r} (hx : x ∈ cube X a b c) :
    applyVec X (absP Y cP) w x =
      (2 * ((p : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 /
        (X.card : ℂ))) * w x := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  have hN : (X.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have hdisj : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm
  have harmC : ((armP Y).card : ℂ) =
      ((p : ℂ) - 1) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [harm, Nat.cast_mul, Nat.cast_sub hp.pos]
    simp
  -- 入口形：β + α·[topP 同]
  have hform : ∀ z ∈ cube X a b c,
      entry X (absP Y cP) x z =
        ((cP.card : ℂ) -
            SquareStar.aCount (Y.image SquareStar.ePt) 0) /
            (X.card : ℂ) +
          ((p : ℂ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            (X.card : ℂ)) *
            (if topP z = topP x then 1 else 0) := by
    intro z hz
    obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
    have harm_entry := SquareBatch61B4.entry_armP_cube hp hq hr
      hpq hpr hqr hs hY huni hzX (hxP.trans hzP.symm)
      (hxQ.trans hzQ.symm) (hxR.trans hzR.symm)
    have hc_entry : entry X cP x z = (cP.card : ℂ) / X.card := by
      rw [entry_center_subset_const hcP (hxP.trans hzP.symm)
        (hxQ.trans hzQ.symm) (hxR.trans hzR.symm)]
      exact SquareBatch58B2.entry_diag hzX
    show entry X (armP Y ∪ cP) x z = _
    rw [entry_union_disjoint hdisj, harm_entry, hc_entry, harmC]
    by_cases htop : topP x = topP z
    · rw [if_pos htop, if_pos htop.symm]
      field_simp
      ring
    · rw [if_neg htop, if_neg (fun e => htop e.symm)]
      field_simp
      ring
  unfold applyVec
  rw [← Finset.sum_subset (Finset.filter_subset _ _)
    (fun z hzX hzC => by rw [hsupp z hzX hzC, mul_zero])]
  rw [Finset.sum_congr rfl (g := fun z =>
    (((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) /
        (X.card : ℂ) +
      ((p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
        (X.card : ℂ)) *
        (if topP z = topP x then 1 else 0)) * w z)
    (fun z hz => by rw [hform z hz])]
  rw [Finset.sum_congr rfl (g := fun z =>
    (((cP.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 0) /
        (X.card : ℂ)) * w z +
      (((p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
        (X.card : ℂ)) *
        (if topP z = topP x then 1 else 0)) * w z)
    (fun z _ => add_mul _ _ _), Finset.sum_add_distrib,
    ← Finset.mul_sum,
    (show ∑ z ∈ X.filter (fun z => lowP z = a ∧ lowQ z = b ∧
        lowR z = c), w z = 0 from hsum), mul_zero, zero_add]
  have hfiber_sum : ∑ z ∈ cube X a b c,
      (((p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          (X.card : ℂ)) *
        (if topP z = topP x then 1 else 0)) * w z =
      (2 * ((p : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 /
        (X.card : ℂ))) * w x := by
    rw [Finset.sum_congr rfl (g := fun z =>
      if topP z = topP x then
        ((p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          (X.card : ℂ)) * w z else 0)
      (fun z _ => by
        by_cases htop : topP z = topP x <;>
          simp [htop]), ← Finset.sum_filter]
    rw [Finset.sum_congr rfl (g := fun _ =>
      ((p : ℂ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
        (X.card : ℂ)) * w x)
      (fun z hz => by
        obtain ⟨hzC, htop⟩ := Finset.mem_filter.mp hz
        rw [hfiber_const z hzC x hx htop]),
      Finset.sum_const, hfiber_card x hx, nsmul_eq_mul]
    push_cast
    ring
  exact hfiber_sum

/-- 三吸收块基数和 = `N`（分拆 `Y` + 谱对等基数）：
singleton 对角数组 `|absP|/N + |absQ|/N + |absR|/N = 1`
的分子形。 -/
theorem card_abs_add {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) :
    (absP Y cP).card + (absQ Y cQ).card + (absR Y cR).card =
      X.card := by
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY habs
  have h1 : (absP Y cP ∪ absQ Y cQ ∪ absR Y cR).card = Y.card := by
    rw [hblocks.hunion]
  rw [Finset.card_union_of_disjoint
    (by rw [Finset.disjoint_union_left]
        exact ⟨hblocks.hdisjAC, hblocks.hdisjBC⟩),
    Finset.card_union_of_disjoint hblocks.hdisjAB] at h1
  rw [← hs.card_eq] at h1
  omega


/-! ## 7. 真调用例（含 2）与验收 -/

/-- 例（含 `(2,3,5)`）：中心质量二选一真调用。 -/
theorem example_center_mass_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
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
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    (hX : X.Nonempty) :
    cP.card = 0 ∨ cQ.card = 0 :=
  center_mass_P_or_Q_eq_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hY
    habs huni0 huni1 huni2 harmP harmQ ha0 ha1 habsR hplanar hX

/-- 例（含 `(2,3,5)`）：最大立方强制真调用
（大小恰 2 的立方 + 中心 P 线质量零）。 -/
theorem example_max_cube_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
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
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    (hX : X.Nonempty) :
    ∃ a b c : ℕ, (cube X a b c).Nonempty ∧
      (cube X a b c).card = 2 ∧ cP.card = 0 :=
  exists_max_cube_eq_p_and_centerP_eq_zero (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hY habs huni0 huni1 huni2
    harmP harmQ ha0 ha1 habsR hplanar hX

/-- 例（含 `(2,3,5)`）：三块基数和真调用。 -/
theorem example_card_abs_add_235 {X Y cP cQ cR : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) :
    (absP Y cP).card + (absQ Y cQ).card + (absR Y cR).card =
      X.card :=
  card_abs_add (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hY habs

#check @eq_zero_of_annihilated_local
#check @star_entry
#check @sum_star_cubeVec_mul
#check @entry_absP_cube_form
#check @entry_absQ_cube_form
#check @entry_absR_cube_const
#check @incoming_annihilation_Q_R
#check @incoming_annihilation_R_Q
#check @incoming_P_eq_zero_of_lambdaQ_ne
#check @incoming_Q_eq_zero_of_lambdaP_ne
#check @incoming_R_eq_zero_of_lambdaP_ne
#check @incoming_R_eq_zero_of_lambdaQ_ne
#check @entry_A_eq_zero_of_gh_ne
#check @entry_C_eq_zero_of_fg_ne
#check @cubeVec_add_add
#check @cubeVec_absP_of_mem_cube
#check @cubeVec_absQ_of_mem_cube
#check @cubeVec_absR_of_mem_cube
#check @card_cube_le_of_topP_inj
#check @card_cube_le_of_topQ_inj
#check @cubeVec_eq_zero_outside_planar
#check @cubeVec_Dreg
#check @planar_lambda_contradiction
#check @center_mass_P_or_Q_eq_zero
#check @exists_max_cube_eq_p_and_centerP_eq_zero
#check @sum_star_applyVec_mul
#check @outside_mass_of_local_eigen
#check @eq_zero_of_sum_star_mul_self_eq_zero
#check @applyVec_eq_zero_outside_of_local_eigen_one
#check @applyVec_absP_of_zero_sum_cube
#check @applyVec_absP_of_tetra_contrast
#check @card_abs_add
#check @example_center_mass_235
#check @example_max_cube_235
#check @example_card_abs_add_235

#print axioms eq_zero_of_annihilated_local
#print axioms star_entry
#print axioms sum_star_cubeVec_mul
#print axioms entry_absP_cube_form
#print axioms entry_absQ_cube_form
#print axioms entry_absR_cube_const
#print axioms incoming_annihilation_Q_R
#print axioms incoming_annihilation_R_Q
#print axioms incoming_P_eq_zero_of_lambdaQ_ne
#print axioms incoming_Q_eq_zero_of_lambdaP_ne
#print axioms incoming_R_eq_zero_of_lambdaP_ne
#print axioms incoming_R_eq_zero_of_lambdaQ_ne
#print axioms entry_A_eq_zero_of_gh_ne
#print axioms entry_C_eq_zero_of_fg_ne
#print axioms cubeVec_add_add
#print axioms cubeVec_absP_of_mem_cube
#print axioms cubeVec_absQ_of_mem_cube
#print axioms cubeVec_absR_of_mem_cube
#print axioms card_cube_le_of_topP_inj
#print axioms card_cube_le_of_topQ_inj
#print axioms cubeVec_eq_zero_outside_planar
#print axioms cubeVec_Dreg
#print axioms planar_lambda_contradiction
#print axioms center_mass_P_or_Q_eq_zero
#print axioms exists_max_cube_eq_p_and_centerP_eq_zero
#print axioms sum_star_applyVec_mul
#print axioms outside_mass_of_local_eigen
#print axioms eq_zero_of_sum_star_mul_self_eq_zero
#print axioms applyVec_eq_zero_outside_of_local_eigen_one
#print axioms applyVec_absP_of_zero_sum_cube
#print axioms applyVec_absP_of_tetra_contrast
#print axioms card_abs_add
#print axioms example_center_mass_235
#print axioms example_max_cube_235
#print axioms example_card_abs_add_235


end PaqBRC.SquareBatch63B4
