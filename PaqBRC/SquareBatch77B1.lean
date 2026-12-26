module

public import PaqBRC.SquareBatch76B1
public import PaqBRC.SquareBatch76B2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# 三平方 batch77 线 B1：note-221 §2 One 前半（mode 矩阵本体）

76B1 残余三条的核销目标：
1. mode 子空间压缩矩阵 `C` 与实际投影的等同：归一化
   字面 `s`-mode 向量、满 `topP` 立方求和、offblock
   消失（不同 mode 互消 + 源几何），实际幂等
   ⇒ `trace = rank`；
2. `|armP_s| = a_E` 逐标签均匀 + `d_s` 实际枚举；
3. 公共线长 + `d_s ≥ 2 ⇒ m = r` selector 输入。

路线（纸稿 §2 本体）：固定非中心源标签 `s`，
`P_s = proj X (armP_s)`。异 mode 源块消灭 `s`-mode
向量（满 `topP` 立方求和），故 `Q_P^abs u = P_s u`
（`cP = 0`）；`Q_P` 入口 offblock 消失（本轴 /
≥2 轴 / incoming λ_Q 逐点消失，63B4）给 `P_s u`
支在真 `D` 线上且为 mode 形，即线 mode 空间不变。
压缩矩阵 `C` 在正交 mode 基下 Hermitian 幂等，
`trace C = rank C`；`C` 逐项等于 76B1 mode 矩阵
（`c = p/N`、源标签分组权重），Chebotarev 加权秩
给 `rank C = min(m_λ, d_s)`，迹 `= m_λ·α`，
`α = p·a_E/N ∈ (0,1)`，故 `m_λ·α = d_s < m_λ`。
`C = BBᴴ` 因子 + 幂等给 `BᴴB = I`（列正交归一），
`d_s ≥ 2` 时两源标签差给出 `Δ` 上素数根和为零，
故 `m_λ = r`（76B2 真子集和非零）。

无 sorry/admit/自定义公理/新 supply Prop；不改旧签名、
不改根。PQ 支 `p<q` 本体 + `swap12` 搬运 `q<p`；
PR/QR 向由 B2 用 76B1 置换几何包对齐后消费本文件
PQ 接口（接口登记见文末）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch77B1

open Finset Matrix
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §0 谱夹逼核（抽象线代） -/

/-- Hermitian 矩阵二次型界 ⇒ 特征值界（单位特征向量
代入）。`hquad : ∀ v, (star v ⬝ᵥ C *ᵥ v).re ≤ ∑ i, ‖v i‖^2`
给 `eig ≤ 1`；下界同理。 -/
theorem eigenvalues_mem_Icc_of_quad {n : Type*} [Fintype n]
    [DecidableEq n] {C : Matrix n n ℂ} (hC : C.IsHermitian)
    (hlo : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ C *ᵥ v).re)
    (hhi : ∀ v : n → ℂ,
      (star v ⬝ᵥ C *ᵥ v).re ≤ ∑ i, ‖v i‖ ^ 2) :
    ∀ i, hC.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  set e : n → ℂ := ⇑(hC.eigenvectorBasis i) with he
  have hnorm : ∑ j, ‖e j‖ ^ 2 = 1 := by
    have h1 : ‖hC.eigenvectorBasis i‖ = 1 :=
      hC.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h1
    have h2 : (∑ j, ‖e j‖ ^ 2) = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) h1
      simp only [one_pow] at this
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ =>
        sq_nonneg _)] at this
    exact h2
  have heig : hC.eigenvalues i =
      (star e ⬝ᵥ C *ᵥ e).re := by
    rw [hC.eigenvalues_eq i]
    rfl
  constructor
  · rw [heig]; exact hlo e
  · rw [heig]
    calc (star e ⬝ᵥ C *ᵥ e).re ≤ ∑ j, ‖e j‖ ^ 2 := hhi e
      _ = 1 := hnorm

/-- `0 ≤ C ≤ I`（二次型形）Hermitian ⇒ `trace.re ≤ rank`。 -/
theorem trace_re_le_rank_of_quad {n : Type*} [Fintype n]
    [DecidableEq n] {C : Matrix n n ℂ} (hC : C.IsHermitian)
    (hlo : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ C *ᵥ v).re)
    (hhi : ∀ v : n → ℂ,
      (star v ⬝ᵥ C *ᵥ v).re ≤ ∑ i, ‖v i‖ ^ 2) :
    C.trace.re ≤ C.rank := by
  have heig := eigenvalues_mem_Icc_of_quad hC hlo hhi
  rw [hC.trace_eq_sum_eigenvalues]
  rw [← RCLike.ofReal_sum]; simp
  rw [hC.rank_eq_card_non_zero_eigs]
  calc ∑ i, hC.eigenvalues i
      = ∑ i ∈ Finset.univ.filter
          (fun i => hC.eigenvalues i ≠ 0), hC.eigenvalues i := by
        rw [Finset.sum_filter_of_ne]
        intro i _ hi
        simp [hi]
    _ ≤ ∑ _i ∈ Finset.univ.filter
          (fun i => hC.eigenvalues i ≠ 0), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (heig i).2
    _ = Fintype.card {i // hC.eigenvalues i ≠ 0} := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Fintype.card_subtype]

/-- Hermitian 幂等 ⇒ 特征值 ∈ {0,1} 且 `trace.re = rank`。 -/
theorem trace_re_eq_rank_of_idempotent {n : Type*} [Fintype n]
    [DecidableEq n] {C : Matrix n n ℂ} (hC : C.IsHermitian)
    (hidem : C * C = C) :
    C.trace.re = C.rank ∧
      ∀ i, hC.eigenvalues i = 0 ∨ hC.eigenvalues i = 1 := by
  have heig01 : ∀ i, hC.eigenvalues i = 0 ∨
      hC.eigenvalues i = 1 := by
    intro i
    set e : n → ℂ := ⇑(hC.eigenvectorBasis i) with he
    have hne : e ≠ 0 := by
      intro h0
      have h1 : ‖hC.eigenvectorBasis i‖ = 1 :=
        hC.eigenvectorBasis.orthonormal.1 i
      have h2 : hC.eigenvectorBasis i = 0 := by
        apply WithLp.ofLp_injective
        rw [← he, h0]
        rfl
      rw [h2] at h1
      simp at h1
    have hmul := hC.mulVec_eigenvectorBasis i
    have h2 : (hC.eigenvalues i) ^ 2 • e =
        hC.eigenvalues i • e := by
      have happ : C *ᵥ (C *ᵥ e) = C *ᵥ e := by
        rw [Matrix.mulVec_mulVec, hidem]
      rw [hmul, Matrix.mulVec_smul, hmul, smul_smul] at happ
      have h3 : (hC.eigenvalues i * hC.eigenvalues i) • e =
          hC.eigenvalues i • e := happ
      rwa [pow_two] 
    have hreal : (hC.eigenvalues i) ^ 2 = hC.eigenvalues i := by
      by_contra hne2
      apply hne
      have h4 : ((hC.eigenvalues i) ^ 2 -
          hC.eigenvalues i) • e = 0 := by
        rw [sub_smul, h2, sub_self]
      exact (smul_eq_zero.mp h4).resolve_left
        (sub_ne_zero.mpr hne2)
    have : hC.eigenvalues i * (hC.eigenvalues i - 1) = 0 := by
      nlinarith [hreal]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨?_, heig01⟩
  rw [hC.trace_eq_sum_eigenvalues]
  rw [← RCLike.ofReal_sum]; simp
  rw [hC.rank_eq_card_non_zero_eigs]
  calc ∑ i, hC.eigenvalues i
      = ∑ i ∈ Finset.univ.filter
          (fun i => hC.eigenvalues i ≠ 0), (1 : ℝ) := by
        classical
        rw [← Finset.sum_subset (Finset.filter_subset _ _)
          (fun i _ hi => by
            simp only [Finset.mem_filter, Finset.mem_univ,
              true_and] at hi
            exact not_not.mp hi)]
        apply Finset.sum_congr rfl
        intro i hi
        rcases heig01 i with h | h
        · exact absurd h (Finset.mem_filter.mp hi).2
        · rw [h]
    _ = Fintype.card {i // hC.eigenvalues i ≠ 0} := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Fintype.card_subtype]

/-! ## §1 `BᴴB` 二次型、一般秩、块夹逼 -/

/-- 复数和的实部。 -/
theorem re_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

/-- `∑ ‖w i‖² = (star w ⬝ᵥ w).re`。 -/
theorem normSq_sum_eq {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    ∑ i, ‖w i‖ ^ 2 = (star w ⬝ᵥ w).re := by
  unfold dotProduct
  simp only [Pi.star_apply, Complex.star_def]
  rw [re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `star v ⬝ᵥ (BᴴB) *ᵥ v` 的实部 `= ∑ ‖(B *ᵥ v) i‖²`。 -/
theorem quad_conjTranspose_mul_self {κ ι : Type*} [Fintype κ]
    [Fintype ι] (B : Matrix κ ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ (B.conjTranspose * B) *ᵥ v).re =
      ∑ i, ‖(B *ᵥ v) i‖ ^ 2 := by
  have h : star v ⬝ᵥ (B.conjTranspose * B) *ᵥ v =
      star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
  rw [h, normSq_sum_eq]

/-- Hermitian 幂等 `M = BᴴB` 二次型界 `‖Bv‖² ≤ ‖v‖²`
（`‖v‖² - ‖Bv‖² = ‖v - Mv‖² ≥ 0`，实际投影性）。 -/
theorem quad_le_of_idempotent {κ ι : Type*} [Fintype κ]
    [Fintype ι] (B : Matrix κ ι ℂ)
    (hidem : (B.conjTranspose * B) * (B.conjTranspose * B) =
      B.conjTranspose * B) (v : ι → ℂ) :
    ∑ i, ‖(B *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  set M := B.conjTranspose * B with hM
  have hMherm : M.conjTranspose = M := by
    rw [hM, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hquad : (star v ⬝ᵥ M *ᵥ v).re =
      ∑ i, ‖(B *ᵥ v) i‖ ^ 2 := quad_conjTranspose_mul_self B v
  have hMv : ∑ i, ‖(M *ᵥ v) i‖ ^ 2 =
      ∑ i, ‖(B *ᵥ v) i‖ ^ 2 := by
    rw [normSq_sum_eq]
    have h1 : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) =
        star v ⬝ᵥ M *ᵥ v := by
      rw [Matrix.star_mulVec, hMherm,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hidem]
    rw [h1, hquad]
  have hcross : (star (M *ᵥ v) ⬝ᵥ v).re =
      ∑ i, ‖(B *ᵥ v) i‖ ^ 2 := by
    rw [Matrix.star_dotProduct]
    simp only [Complex.star_def, Complex.conj_re]
    exact hquad
  have hnonneg : 0 ≤ ∑ i, ‖v i - (M *ᵥ v) i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexpand : ∑ i, ‖v i - (M *ᵥ v) i‖ ^ 2 =
      (∑ i, ‖v i‖ ^ 2) - 2 * ∑ i, ‖(B *ᵥ v) i‖ ^ 2 +
        ∑ i, ‖(B *ᵥ v) i‖ ^ 2 := by
    change ∑ i, ‖(v - M *ᵥ v) i‖ ^ 2 = _
    rw [normSq_sum_eq]
    simp only [star_sub, sub_dotProduct, dotProduct_sub]
    simp only [Complex.sub_re, Complex.add_re]
    rw [← normSq_sum_eq v, hquad, hcross, ← normSq_sum_eq (M *ᵥ v),
      hMv]
    ring
  rw [hexpand] at hnonneg
  linarith

/-- 一般指标版 `rank (AᴴA) = rank A`（76B1 Fin 版推广，
同核证明）。 -/
theorem rank_conjTranspose_mul_self_gen {κ ι : Type*}
    [Fintype κ] [Fintype ι] (A : Matrix κ ι ℂ) :
    (A.conjTranspose * A).rank = A.rank := by
  classical
  unfold Matrix.rank
  have hker : LinearMap.ker (A.conjTranspose * A).mulVecLin =
      LinearMap.ker A.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      have hdot : (star x ⬝ᵥ
            A.conjTranspose.mulVec (A.mulVec x)).re =
          ∑ i, ‖(A *ᵥ x) i‖ ^ 2 := by
        have := quad_conjTranspose_mul_self A x
        rwa [← Matrix.mulVec_mulVec] at this
      rw [h] at hdot
      simp only [dotProduct_zero, Complex.zero_re] at hdot
      have hsum : ∑ i, ‖(A *ᵥ x) i‖ ^ 2 = 0 := hdot.symm
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
      have : ‖(A *ᵥ x) i‖ = 0 := by
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hi
      exact norm_eq_zero.mp this
    · intro h
      rw [h, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (A.conjTranspose * A).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker] at h1
  omega

/-! ## §2 mode 向量、源标签块、均匀质量 -/

open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption)
open PaqBRC.SquareBatch2B (proj)

/-- 源 `P` 臂的非中心低位标签 `s` 块。 -/
def armPs (Y : Finset (Sq p q r)) (s : ℕ) : Finset (Sq p q r) :=
  (armP Y).filter fun y => lowP y = s

/-- 源 `Q` 臂的非中心低位标签 `s` 块（`q<p` 支）。 -/
def armQs (Y : Finset (Sq p q r)) (s : ℕ) : Finset (Sq p q r) :=
  (armQ Y).filter fun y => lowQ y = s

/-- 字面 `s`-mode 向量：支在立方 `cube X a b c` 上，
值 `ζ_p^{s·topP x}`（范数² `= p`，未归一化；
压缩时除以 `p`）。 -/
noncomputable def modeVec (X : Finset (Sq p q r)) (a b c s : ℕ) :
    Sq p q r → ℂ :=
  fun x => if x ∈ cube X a b c then
    (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) else 0

/-- 真 `D` 线标签集：固定 `(a,b)` 时非空立方的 `lowR`。 -/
def lineLabels (X : Finset (Sq p q r)) (a b : ℕ) : Finset ℕ :=
  (Finset.range r).filter fun c => (cube X a b c).Nonempty

/-- mode 压缩系数（线内）：
`C_{c'c} = (p/N)·∑_{y∈armP_s} (ζ_r^{c'}·conj ζ_r^c)^{topR y}`。 -/
noncomputable def modeCoeff (X Y : Finset (Sq p q r)) (s c' c : ℕ) :
    ℂ :=
  ((p : ℂ) / (X.card : ℂ)) *
    ∑ y ∈ armPs Y s,
      ((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
        star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^ topR y

/-- `cellCount` 轴 0 桥：`= |armP_s|`（`0 < s < p`）。 -/
theorem cellCount_zero_eq_armPs_card {Y : Finset (Sq p q r)}
    {s : ℕ} (hs0 : 0 < s) (hs : s < p) :
    SquareStar.cellCount (Y.image SquareStar.ePt) 0
        ((s : ℕ) : ZMod p) = (armPs Y s).card := by
  classical
  unfold SquareStar.cellCount armPs
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨hzY, hz0, hzother⟩ := SquareStar.mem_cell.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzY
    have hlow : lowP y = s := by
      have h := congrArg ZMod.val hz0
      rw [SquareBatch2B.lowZ_ePt_val'] at h
      simp only [Matrix.cons_val_zero] at h
      have h2 : ((s : ℕ) : ZMod p).val = s :=
        ZMod.val_natCast_of_lt hs
      rw [h2] at h
      exact h
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩, hlow⟩)
    · have h := hzother 1 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · have h := hzother 2 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · omega
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    simp only [armP, Finset.mem_filter] at hy
    obtain ⟨⟨hyY, hQ, hR, hP⟩, hlow⟩ := hy
    refine SquareStar.mem_cell.mpr
      ⟨Finset.mem_image_of_mem _ hyY, ?_, ?_⟩
    · apply ZMod.val_injective
      rw [SquareBatch2B.lowZ_ePt_val']
      simp only [Matrix.cons_val_zero]
      rw [hlow]
      exact (ZMod.val_natCast_of_lt hs).symm
    · intro j hj
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      fin_cases j
      · exact absurd rfl hj
      · simpa using hQ
      · simpa using hR

/-- **均匀源标签质量**：`0 < s < p` 时
`|armP_s| = a₀`（Uniform 0 逐标签形）。 -/
theorem armPs_card_eq_aCount {Y : Finset (Sq p q r)}
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {s : ℕ} (hs0 : 0 < s) (hsp : s < p) :
    (armPs Y s).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  rw [← cellCount_zero_eq_armPs_card hs0 hsp]
  exact huni ((s : ℕ) : ZMod p) (by
    intro h
    change ((s : ℕ) : ZMod p) = 0 at h
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hsp, ZMod.val_zero] at h2
    omega)

/-- `cellCount` 轴 1 桥：`= |armQ_s|`（`0 < s < q`）。 -/
theorem cellCount_one_eq_armQs_card {Y : Finset (Sq p q r)}
    {s : ℕ} (hs0 : 0 < s) (hs : s < q) :
    SquareStar.cellCount (Y.image SquareStar.ePt) 1
        ((s : ℕ) : ZMod q) = (armQs Y s).card := by
  classical
  unfold SquareStar.cellCount armQs
  rw [← Finset.card_image_of_injective _
    SquareStar.ePt_injective]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨hzY, hz1, hzother⟩ := SquareStar.mem_cell.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzY
    have hlow : lowQ y = s := by
      have h := congrArg ZMod.val hz1
      rw [SquareBatch2B.lowZ_ePt_val'] at h
      simp only [Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero] at h
      have h2 : ((s : ℕ) : ZMod q).val = s :=
        ZMod.val_natCast_of_lt hs
      rw [h2] at h
      exact h
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hy, ?_, ?_, ?_⟩, hlow⟩)
    · have h := hzother 0 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · have h := hzother 2 (by decide)
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff] at h
      simpa using h
    · omega
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    simp only [armQ, Finset.mem_filter] at hy
    obtain ⟨⟨hyY, hP, hR, hQ⟩, hlow⟩ := hy
    refine SquareStar.mem_cell.mpr
      ⟨Finset.mem_image_of_mem _ hyY, ?_, ?_⟩
    · apply ZMod.val_injective
      rw [SquareBatch2B.lowZ_ePt_val']
      simp only [Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      rw [hlow]
      exact (ZMod.val_natCast_of_lt hs).symm
    · intro j hj
      rw [SquareBatch2B.lowZ_ePt_eq_zero_iff]
      fin_cases j
      · simpa using hP
      · exact absurd rfl hj
      · simpa using hR

/-- **均匀源标签质量（Q 支）**：`0 < s < q` 时
`|armQ_s| = a₁`。 -/
theorem armQs_card_eq_aCount {Y : Finset (Sq p q r)}
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    {s : ℕ} (hs0 : 0 < s) (hsq : s < q) :
    (armQs Y s).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  rw [← cellCount_one_eq_armQs_card hs0 hsq]
  exact huni ((s : ℕ) : ZMod q) (by
    intro h
    change ((s : ℕ) : ZMod q) = 0 at h
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hsq, ZMod.val_zero] at h2
    omega)

/-! ## §3 异 mode 消灭与线内压缩公式 -/

/-- 平方环境单轴相位 digit 分解：
`stdAddChar (u·v) = stdAddChar (low u · low v) ·
ζ_D^{low u·top v + top u·low v}`。 -/
theorem stdAddChar_mul_digits {D : ℕ} [NeZero D]
    (u v : ZMod (D ^ 2)) :
    ZMod.stdAddChar (u * v) =
      ZMod.stdAddChar (((u.val % D) * (v.val % D) : ℕ) :
        ZMod (D ^ 2)) *
      (ZMod.stdAddChar (1 : ZMod D)) ^
        ((u.val % D) * (v.val / D) + (u.val / D) * (v.val % D)) := by
  have hu : u = ((u.val % D : ℕ) : ZMod (D ^ 2)) +
      ((D * (u.val / D) : ℕ) : ZMod (D ^ 2)) := by
    rw [← Nat.cast_add, Nat.mod_add_div]
    exact (ZMod.natCast_zmod_val u).symm
  have hv : v = ((v.val % D : ℕ) : ZMod (D ^ 2)) +
      ((D * (v.val / D) : ℕ) : ZMod (D ^ 2)) := by
    rw [← Nat.cast_add, Nat.mod_add_div]
    exact (ZMod.natCast_zmod_val v).symm
  have hprod : u * v =
      (((u.val % D) * (v.val % D) : ℕ) : ZMod (D ^ 2)) +
      ((D * ((u.val % D) * (v.val / D) +
        (u.val / D) * (v.val % D)) : ℕ) : ZMod (D ^ 2)) := by
    conv_lhs => rw [hu, hv]
    push_cast
    have hD2 : ((D : ℕ) : ZMod (D ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self _
    ring_nf
    rw [hD2]
    ring
  have htop : ZMod.stdAddChar
        ((D * ((u.val % D) * (v.val / D) +
          (u.val / D) * (v.val % D)) : ℕ) : ZMod (D ^ 2)) =
      (ZMod.stdAddChar (1 : ZMod D)) ^
        ((u.val % D) * (v.val / D) + (u.val / D) * (v.val % D)) := by
    rw [stdAddChar_natCast_pow, pow_mul, zeta_sq_pow]
  rw [hprod, AddChar.map_add_eq_mul, htop]

/-- 满 `topP` 立方上 mode 字符和：
`∑_{z∈cube} ζ_p^{s·topP z}·conj(ζ_p^{s'·topP z})
= if s = s' then p else 0`（`s s' < p`）。 -/
theorem sum_cube_mode_char {X : Finset (Sq p q r)}
    (hp : p.Prime) {a b c s s' : ℕ} (hs : s < p) (hs' : s' < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p) :
    ∑ z ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP z) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^ (s' * topP z)) =
      if s = s' then (p : ℂ) else 0 := by
  classical
  have hinj : Set.InjOn topP ((cube X a b c : Finset (Sq p q r)) : Set (Sq p q r)) :=
    Finset.injOn_of_card_image_eq (by
      rw [himg, Finset.card_range, hcard])
  have hsum_image : ∑ z ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP z) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^ (s' * topP z)) =
      ∑ t ∈ Finset.range p,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * t) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^ (s' * t)) := by
    rw [← himg]
    exact (Finset.sum_image (g := topP)
      (f := fun t => (ZMod.stdAddChar (1 : ZMod p)) ^ (s * t) *
        star ((ZMod.stdAddChar (1 : ZMod p)) ^ (s' * t)))
      hinj).symm
  refine hsum_image.trans ?_
  by_cases hss : s = s'
  · subst hss
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun t _ => by
        rw [mul_comm]
        have h := star_stdAddChar_mul_self
          (((s * t : ℕ)) : ZMod p)
        rwa [stdAddChar_natCast_pow] at h),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hss]
    -- 化为 ZMod p 上 AddChar 和
    have hterm : ∀ t : ℕ,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * t) *
            star ((ZMod.stdAddChar (1 : ZMod p)) ^ (s' * t)) =
          ZMod.stdAddChar (((s : ZMod p) - ((s' : ℕ) : ZMod p)) * ((t : ℕ) : ZMod p)) := by
      intro t
      rw [← stdAddChar_natCast_pow, ← stdAddChar_natCast_pow]
      simp only [Complex.star_def, ← AddChar.map_neg_eq_conj,
        ← AddChar.map_add_eq_mul]
      congr 1
      rw [Nat.cast_mul, Nat.cast_mul]
      ring
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    have hbij : ∑ t ∈ Finset.range p,
          ZMod.stdAddChar (((s : ZMod p) - ((s' : ℕ) : ZMod p)) * ((t : ℕ) : ZMod p)) =
        ∑ t : ZMod p, ZMod.stdAddChar (((s : ZMod p) - ((s' : ℕ) : ZMod p)) * t) := by
      apply Finset.sum_bij (fun t _ => ((t : ℕ) : ZMod p))
      · intro t _
        exact Finset.mem_univ _
      · intro t ht t' ht' h
        rw [Finset.mem_range] at ht ht'
        have h2 := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ht,
          ZMod.val_natCast_of_lt ht'] at h2
      · intro t _
        exact ⟨t.val, Finset.mem_range.mpr (ZMod.val_lt t),
          ZMod.natCast_zmod_val t⟩
      · intro t _
        rfl
    rw [hbij]
    have hc : ((s : ZMod p) - ((s' : ℕ) : ZMod p)) ≠ 0 := by
      intro h
      apply hss
      have h2 : (s : ZMod p) = ((s' : ℕ) : ZMod p) := sub_eq_zero.mp h
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hs,
        ZMod.val_natCast_of_lt hs'] at h3
    have hsum := AddChar.sum_mulShift ((s : ZMod p) - ((s' : ℕ) : ZMod p))
      (ZMod.isPrimitive_stdAddChar p)
    rw [Finset.sum_congr rfl (g := fun t : ZMod p =>
      ZMod.stdAddChar (t * ((s : ZMod p) - ((s' : ℕ) : ZMod p))))
      (fun t _ => by rw [mul_comm])]
    simpa [hc] using hsum

/-- **异 mode 消灭**：`s' ≠ s` 时源块 `armP_{s'}` 投影
消灭 `s`-mode 向量（满 `topP` 求和，逐点）。 -/
theorem proj_armPs_modeVec_eq_zero {X Y : Finset (Sq p q r)}
    (hp : p.Prime) {a b c s s' : ℕ} (hs : s < p) (hs' : s' < p)
    (hne : s' ≠ s)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p) (x : Sq p q r) :
    proj X (armPs Y s') (modeVec X a b c s) x = 0 := by
  classical
  unfold proj
  rw [Finset.sum_eq_zero]
  · simp
  · intro y hy
    simp only [armPs, armP, Finset.mem_filter] at hy
    obtain ⟨⟨hyY, hyQ, hyR, hyP⟩, hys'⟩ := hy
    -- 内层和只在立方上非零
    have hinner : ∑ z ∈ X, star (productChar z y) *
          modeVec X a b c s z = 0 := by
      rw [← Finset.sum_subset (Finset.filter_subset _ _)
        (s₁ := cube X a b c)
        (fun z hzX hzC => by
          unfold modeVec
          simp [hzC])]
      -- 相位分解：conj χ_z(y)·u(z) = K(y)·mode 字符
      have hphase : ∀ z ∈ cube X a b c,
          star (productChar z y) * modeVec X a b c s z =
            star (ZMod.stdAddChar (((a * s' : ℕ)) : ZMod (p ^ 2)) *
              (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) *
              (ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ (c * topR y)) *
            ((ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP z) *
              star ((ZMod.stdAddChar (1 : ZMod p)) ^
                (s' * topP z))) := by
        intro z hz
        obtain ⟨hzX, hzP, hzQ, hzR⟩ := SquareBatch62B4.lows_of_mem_cube hz
        have hp_axis : ZMod.stdAddChar (z.1 * y.1) =
            ZMod.stdAddChar (((a * s' : ℕ)) : ZMod (p ^ 2)) *
              (ZMod.stdAddChar (1 : ZMod p)) ^
                (a * topP y + topP z * s') := by
          rw [stdAddChar_mul_digits]
          simp only [lowP, topP] at hzP hys'
          rw [hzP, hys', mul_comm a s']
          rfl
        have hq_axis : ZMod.stdAddChar (z.2.1 * y.2.1) =
            (ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) := by
          rw [stdAddChar_mul_digits]
          simp only [lowQ, topQ] at hzQ hyQ ⊢
          rw [hzQ, hyQ]
          simp
        have hr_axis : ZMod.stdAddChar (z.2.2 * y.2.2) =
            (ZMod.stdAddChar (1 : ZMod r)) ^ (c * topR y) := by
          rw [stdAddChar_mul_digits]
          simp only [lowR, topR] at hzR hyR ⊢
          rw [hzR, hyR]
          simp
        unfold productChar modeVec
        rw [if_pos hz, hp_axis, hq_axis, hr_axis]
        simp only [star_mul, star_pow]
        rw [pow_add, mul_comm s' (topP z)]
        ring
      rw [Finset.sum_congr rfl hphase, ← Finset.mul_sum,
        sum_cube_mode_char hp hs hs' himg hcard,
        if_neg (Ne.symm hne), mul_zero]
    rw [hinner, mul_zero]

/-- **线内压缩公式**：`x` 在线立方 `(a,b,c')` 内时
`(P_s u_{abc})(x) = C_{c'c}·u_{abc'}(x)`。 -/
theorem proj_armPs_modeVec_line {X Y : Finset (Sq p q r)}
    (hp : p.Prime) {a b c c' s : ℕ}
    (hcard : (cube X a b c).card = p)
    {x : Sq p q r} (hx : x ∈ cube X a b c') :
    proj X (armPs Y s) (modeVec X a b c s) x =
      modeCoeff X Y s c' c * modeVec X a b c' s x := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := SquareBatch62B4.lows_of_mem_cube hx
  have hN : (X.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hxX⟩).ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  rw [SquareBatch58B2.proj_expanded]
  rw [← Finset.sum_subset (Finset.filter_subset _ _)
    (s₁ := cube X a b c)
    (fun z hzX hzC => by
      unfold modeVec
      simp [hzC])]
  have hterm : ∀ z ∈ cube X a b c,
      entry X (armPs Y s) x z * modeVec X a b c s z =
        modeCoeff X Y s c' c *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) / p := by
    intro z hz
    obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hz
    have hentry := SquareBatch76B1.entry_armP_filter_lowP76
      (X := X) (Y := Y) hzX s (hxP.trans hzP.symm)
      (hxQ.trans hzQ.symm)
    rw [hxR, hzR] at hentry
    have hcancel : star ((ZMod.stdAddChar (1 : ZMod p)) ^
          (topP z * s)) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (topP z * s) = 1 := by
      have h := star_stdAddChar_mul_self
        (((topP z * s : ℕ)) : ZMod p)
      rwa [stdAddChar_natCast_pow] at h
    unfold modeVec modeCoeff armPs
    rw [if_pos hz, hentry, mul_comm s (topP z), mul_comm s (topP x)]
    have hsum : (∑ y ∈ (armP Y).filter (fun y => lowP y = s),
        ((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^ topR y) =
        ∑ y ∈ (armP Y).filter (fun y => lowP y = s),
          ((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^ topR y :=
      rfl
    field_simp
    linear_combination
      ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) *
        (∑ y ∈ (armP Y).filter (fun y => lowP y = s),
          ((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^
            topR y)) * hcancel
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard,
    nsmul_eq_mul]
  unfold modeVec
  rw [if_pos hx]
  field_simp

/-! ## §4 off-line 消失：`Q_P^abs u = P_s u` 且支在线上 -/


/-- 入口 over 不交族并 = 各块入口和（62B4
`entry_biUnion` 的指标族版）。 -/
theorem entry_biUnion_gen {X : Finset (Sq p q r)}
    {ι : Type*} {t : Finset ι} {f : ι → Finset (Sq p q r)}
    (hdisj : (t : Set ι).PairwiseDisjoint f)
    {x z : Sq p q r} (hz : z ∈ X) :
    entry X (t.biUnion f) x z =
      ∑ i ∈ t, entry X (f i) x z := by
  rw [SquareBatch58B2.entry_formula hz, Finset.sum_biUnion hdisj,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [SquareBatch58B2.entry_formula hz]

/-- `cP = 0` 时吸收块投影 = 本 mode 源块投影：异 mode
源块逐点消灭 `s`-mode 向量（§3），`armP` 按 `lowP`
标签分拆。 -/
theorem proj_absP_modeVec_eq {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hcP0 : cP.card = 0)
    {a b c s : ℕ} (hs0 : 0 < s) (hs : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p) (x : Sq p q r) :
    proj X (absP Y cP) (modeVec X a b c s) x =
      proj X (armPs Y s) (modeVec X a b c s) x := by
  classical
  have hcP : cP = ∅ := Finset.card_eq_zero.mp hcP0
  have habsP : absP Y cP = armP Y := by
    unfold absP
    rw [hcP, Finset.union_empty]
  have hsplit : armP Y =
      ((Finset.range p).erase 0).biUnion (armPs Y) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_range, armPs, Finset.mem_filter]
    constructor
    · intro hy
      refine ⟨lowP y, ⟨?_, ?_⟩, hy, rfl⟩
      · simp only [armP, Finset.mem_filter] at hy
        exact hy.2.2.2
      · unfold lowP
        exact Nat.mod_lt _ hp.pos
    · rintro ⟨s', -, hy, -⟩
      exact hy
  have hdisj : (((Finset.range p).erase 0 : Finset ℕ) : Set ℕ).PairwiseDisjoint (armPs Y) := by
    intro s' _ t' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    simp only [armPs, Finset.mem_filter] at hy1 hy2
    exact hne (hy1.2.symm.trans hy2.2)
  rw [habsP, hsplit, SquareBatch58B2.proj_expanded]
  rw [Finset.sum_congr rfl (g := fun z =>
      (∑ s' ∈ (Finset.range p).erase 0,
        entry X (armPs Y s') x z) * modeVec X a b c s z)
    (fun z hzX => by
      rw [entry_biUnion_gen hdisj hzX])]
  rw [Finset.sum_congr rfl (g := fun z =>
      ∑ s' ∈ (Finset.range p).erase 0,
        entry X (armPs Y s') x z * modeVec X a b c s z)
    (fun z _ => Finset.sum_mul _ _ _), Finset.sum_comm]
  rw [Finset.sum_eq_single s]
  · rw [← SquareBatch58B2.proj_expanded]
  · intro s' hs' hne
    rw [← SquareBatch58B2.proj_expanded]
    simp only [Finset.mem_erase, Finset.mem_range] at hs'
    exact proj_armPs_modeVec_eq_zero hp hs hs'.2 hne himg hcard x
  · intro h
    simp only [Finset.mem_erase, Finset.mem_range] at h
    exact absurd ⟨hs0.ne', hs⟩ h

/-- **off-line 消失**（PQ 支 `p < q`）：`x ∈ X` 不在线
`(a,b)` 上时 `(P_s u_{abc})(x) = 0`。三情形：`lowP`
不同用吸收块本轴保留；`lowQ/lowR` 双异用 ≥2 轴
offblock；同 `lowP/lowR` 异 `lowQ` 用 incoming
`λ_Q` 逐点消失（分子 `(q-p)a₁ + p·|cQ| > 0`，
目标立方 card `= p < q`、`a₁ > 0`）。 -/
theorem proj_armPs_modeVec_off_line {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hplanar : ∀ a b c : ℕ, ∀ u ∈ cube X a b c,
      ∀ v ∈ cube X a b c, u ≠ v → topQ u ≠ topQ v)
    (hcube_card : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = p)
    (hpq_lt : p < q)
    {a b c s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    {x : Sq p q r} (hxX : x ∈ X)
    (hline : ¬ (lowP x = a ∧ lowQ x = b)) :
    proj X (armPs Y s) (modeVec X a b c s) x = 0 := by
  classical
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  rw [← proj_absP_modeVec_eq hp hcP0 hs0 hs_lt himg hcard x,
    SquareBatch58B2.proj_expanded]
  rw [← Finset.sum_subset (Finset.filter_subset _ _)
    (s₁ := cube X a b c)
    (fun z _ hzC => by unfold modeVec; simp [hzC])]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hz
  have hentry : entry X (absP Y cP) x z = 0 := by
    by_cases hPx : lowP x = a
    · have hQx : lowQ x ≠ b := fun h => hline ⟨hPx, h⟩
      by_cases hRx : lowR x = c
      · -- incoming λ_Q 逐点消失，目标立方 (a, lowQ x, c)
        have hx_cube : x ∈ cube X a (lowQ x) c := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hPx, trivial, hRx⟩
        have hcard' : (cube X a (lowQ x) c).card = p :=
          hcube_card _ _ _ ⟨x, hx_cube⟩
        have hlam : ((q : ℂ) - (cube X a (lowQ x) c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 1 +
            (cube X a (lowQ x) c).card * cQ.card ≠ 0 := by
          rw [hcard']
          have hpos : 0 < (q - p) *
                SquareStar.aCount (Y.image SquareStar.ePt) 1 +
              p * cQ.card :=
            Nat.add_pos_left
              (Nat.mul_pos (Nat.sub_pos_of_lt hpq_lt) ha1) _
          have hcast : ((q : ℂ) - p) *
                SquareStar.aCount (Y.image SquareStar.ePt) 1 +
              p * cQ.card =
              (((q - p) *
                  SquareStar.aCount (Y.image SquareStar.ePt) 1 +
                p * cQ.card : ℕ) : ℂ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub hpq_lt.le]
          rw [hcast]
          exact_mod_cast hpos.ne'
        exact SquareBatch63B4.incoming_P_eq_zero_of_lambdaQ_ne
          hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1
          hzX hzP hzR (by rw [hzQ]; exact Ne.symm hQx)
          (fun u hu v hv huv => by
            by_contra hne
            exact hplanar _ _ _ u hu v hv hne huv)
          hlam x hx_cube
      · exact SquareBatch63B4.entry_A_eq_zero_of_gh_ne
          hs hblocks hxX hzX
          (by rw [hzQ]; exact fun h => hline ⟨hPx, h⟩)
          (by rw [hzR]; exact hRx)
    · exact hblocks.hoffA x hxX z hzX (by rw [hzP]; exact hPx)
  rw [hentry, zero_mul]


/-! ## §5 线压缩矩阵：枚举、rank/trace、Hermitian -/

/-- 源标签数 `d_s = |(armP_s).image topR|`（实际枚举）。 -/
def dOf (Y : Finset (Sq p q r)) (s : ℕ) : ℕ :=
  ((armPs Y s).image topR).card

/-- 线标签枚举 `δ : Fin m → ℕ`（`orderEmbOfFin`）。 -/
def lineEnum (X : Finset (Sq p q r)) (a b : ℕ) :
    Fin (lineLabels X a b).card → ℕ :=
  (lineLabels X a b).orderEmbOfFin rfl

/-- 源标签枚举 `τ : Fin d_s → ℕ`。 -/
def srcEnum (Y : Finset (Sq p q r)) (s : ℕ) :
    Fin (dOf Y s) → ℕ :=
  ((armPs Y s).image topR).orderEmbOfFin rfl

/-- 源权重：每 `topR` 标签的源列数（实数，正）。 -/
noncomputable def srcWeight (Y : Finset (Sq p q r)) (s : ℕ) :
    Fin (dOf Y s) → ℝ :=
  fun j => (((armPs Y s).filter
    fun y => topR y = srcEnum Y s j).card : ℝ)

/-- 线 mode 压缩矩阵 `C_{ij} = modeCoeff s (δ_i) (δ_j)`。 -/
noncomputable def lineMatrix (X Y : Finset (Sq p q r))
    (a b s : ℕ) :
    Matrix (Fin (lineLabels X a b).card)
      (Fin (lineLabels X a b).card) ℂ :=
  Matrix.of fun i j =>
    modeCoeff X Y s (lineEnum X a b i) (lineEnum X a b j)

theorem lineEnum_mem {X : Finset (Sq p q r)} {a b : ℕ}
    (i : Fin (lineLabels X a b).card) :
    lineEnum X a b i ∈ lineLabels X a b :=
  Finset.orderEmbOfFin_mem _ _ _

theorem lineEnum_lt {X : Finset (Sq p q r)} {a b : ℕ}
    (i : Fin (lineLabels X a b).card) :
    lineEnum X a b i < r := by
  have h := lineEnum_mem i
  simp only [lineLabels, Finset.mem_filter, Finset.mem_range] at h
  exact h.1

theorem lineEnum_injective {X : Finset (Sq p q r)} {a b : ℕ} :
    Function.Injective (lineEnum X a b) :=
  ((lineLabels X a b).orderEmbOfFin rfl).injective

theorem lineEnum_cube_nonempty {X : Finset (Sq p q r)} {a b : ℕ}
    (i : Fin (lineLabels X a b).card) :
    (cube X a b (lineEnum X a b i)).Nonempty := by
  have h := lineEnum_mem i
  simp only [lineLabels, Finset.mem_filter] at h
  exact h.2

theorem srcEnum_mem {Y : Finset (Sq p q r)} {s : ℕ}
    (j : Fin (dOf Y s)) :
    srcEnum Y s j ∈ (armPs Y s).image topR :=
  Finset.orderEmbOfFin_mem _ _ _

theorem topR_lt (y : Sq p q r) : topR y < r := by
  unfold topR
  apply Nat.div_lt_of_lt_mul
  have h : y.2.2.val < r ^ 2 := ZMod.val_lt _
  nlinarith [h]

theorem srcEnum_lt {Y : Finset (Sq p q r)} {s : ℕ}
    (j : Fin (dOf Y s)) : srcEnum Y s j < r := by
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (srcEnum_mem j)
  rw [← hy]
  exact topR_lt y

theorem srcEnum_injective {Y : Finset (Sq p q r)} {s : ℕ} :
    Function.Injective (srcEnum Y s) :=
  (((armPs Y s).image topR).orderEmbOfFin rfl).injective

theorem srcWeight_pos {Y : Finset (Sq p q r)} {s : ℕ}
    (j : Fin (dOf Y s)) : 0 < srcWeight Y s j := by
  obtain ⟨y, hy, hyτ⟩ := Finset.mem_image.mp (srcEnum_mem j)
  unfold srcWeight
  rw [Nat.cast_pos, Finset.card_pos]
  exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyτ⟩⟩


/-- `orderEmbOfFin` 枚举求和 = 原集求和。 -/
theorem sum_orderEmbOfFin {s : Finset ℕ} {M : Type*}
    [AddCommMonoid M] (f : ℕ → M) :
    (∑ j : Fin s.card, f (s.orderEmbOfFin rfl j)) =
      ∑ τ ∈ s, f τ := by
  classical
  refine (Finset.sum_image (s := Finset.univ)
    (g := s.orderEmbOfFin rfl) (f := f)
    (fun i _ j _ h => (s.orderEmbOfFin rfl).injective h)).symm.trans ?_
  rw [Finset.image_orderEmbOfFin_univ]

/-- 权重总和 = 源块基数 `|armP_s|`。 -/
theorem sum_srcWeight {Y : Finset (Sq p q r)} {s : ℕ} :
    (∑ j, srcWeight Y s j) = (armPs Y s).card := by
  classical
  unfold srcWeight srcEnum dOf
  refine (sum_orderEmbOfFin
    (s := (armPs Y s).image topR)
    (f := fun τ => (((armPs Y s).filter
      fun y => topR y = τ).card : ℝ))).trans ?_
  rw [← Nat.cast_sum]
  congr 1
  exact (Finset.card_eq_sum_card_fiberwise
    (s := armPs Y s) (t := (armPs Y s).image topR) (f := topR)
    (fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩)).symm

/-- `modeCoeff` 共轭对称。 -/
theorem modeCoeff_star {X Y : Finset (Sq p q r)} {s c' c : ℕ} :
    star (modeCoeff X Y s c' c) = modeCoeff X Y s c c' := by
  unfold modeCoeff
  rw [star_mul, star_sum]
  have hcoef : star ((p : ℂ) / (X.card : ℂ)) =
      (p : ℂ) / (X.card : ℂ) := by simp
  rw [hcoef, mul_comm]
  congr 1
  exact Finset.sum_congr rfl (fun y _ => by
    rw [star_pow, star_mul, star_star, mul_comm])

theorem lineMatrix_isHermitian {X Y : Finset (Sq p q r)}
    {a b s : ℕ} : (lineMatrix X Y a b s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose, Matrix.transpose_apply,
    Matrix.map_apply, lineMatrix, Matrix.of_apply]
  exact modeCoeff_star

/-- **线矩阵 rank/trace**（76B1 mode 矩阵识别）：
`rank C = min m d_s`，`trace C = (p/N)·m·a₀`。 -/
theorem lineMatrix_rank_trace {X Y : Finset (Sq p q r)}
    (hr : r.Prime) (hp : p.Prime)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {a b s : ℕ} (hs0 : 0 < s) (hs : s < p)
    (hX : X.Nonempty) :
    (lineMatrix X Y a b s).rank =
        min (lineLabels X a b).card (dOf Y s) ∧
      (lineMatrix X Y a b s).trace =
        ((p : ℂ) / (X.card : ℂ)) * (lineLabels X a b).card *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  classical
  have hc : ((p : ℂ) / (X.card : ℂ)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hp.pos.ne')
      (by exact_mod_cast (Finset.card_pos.mpr hX).ne')
  have hmat : lineMatrix X Y a b s =
      Matrix.of fun i j => ((p : ℂ) / (X.card : ℂ)) *
        ∑ l, (srcWeight Y s l : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^
              (⟨lineEnum X a b i, lineEnum_lt i⟩ : Fin r).val *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              (⟨lineEnum X a b j, lineEnum_lt j⟩ : Fin r).val)) ^
            (⟨srcEnum Y s l, srcEnum_lt l⟩ : Fin r).val := by
    ext i j
    simp only [lineMatrix, Matrix.of_apply, modeCoeff]
    congr 1
    rw [SquareBatch76B1.armP_source_sum_grouped76 (armPs Y s)
      (lineEnum X a b i) (lineEnum X a b j)]
    have hreindex : (∑ l, (srcWeight Y s l : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              lineEnum X a b j)) ^ srcEnum Y s l) =
        ∑ τ ∈ (armPs Y s).image topR,
          (((armPs Y s).filter fun y => topR y = τ).card : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^
                lineEnum X a b j)) ^ τ := by
      unfold srcWeight srcEnum dOf
      refine (sum_orderEmbOfFin
        (s := (armPs Y s).image topR)
        (f := fun τ =>
          ((((armPs Y s).filter fun y => topR y = τ).card : ℝ) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^
                lineEnum X a b j)) ^ τ)).trans ?_
      apply Finset.sum_congr rfl
      intro τ _
      push_cast
      ring
    rw [hreindex]
  have h := SquareBatch76B1.mode_matrix_rank_trace76 hr
    (δ := fun i => (⟨lineEnum X a b i, lineEnum_lt i⟩ : Fin r))
    (τ := fun j => (⟨srcEnum Y s j, srcEnum_lt j⟩ : Fin r))
    (fun i j hij => lineEnum_injective
      (by exact Fin.mk.injEq .. |>.mp hij))
    (fun i j hij => srcEnum_injective
      (by exact Fin.mk.injEq .. |>.mp hij))
    (fun j => srcWeight_pos j) hc
  rw [hmat]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hsum : (∑ l, (srcWeight Y s l : ℂ)) =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [← Complex.ofReal_sum, sum_srcWeight,
      armPs_card_eq_aCount huni0 hs0 hs]
    simp
  rw [hsum]


/-! ## §5b mode 空间不变与压缩幂等 -/

/-- 投影对有限线性组合线性（逐点）。 -/
theorem proj_sum_vec {X A : Finset (Sq p q r)}
    {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (v : ι → Sq p q r → ℂ) (x : Sq p q r) :
    proj X A (fun z => ∑ i ∈ t, c i * v i z) x =
      ∑ i ∈ t, c i * proj X A (v i) x := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [SquareBatch58B2.proj_expanded]
    simp
  | insert i t hi ih =>
    have hfun : (fun z => ∑ i' ∈ insert i t, c i' * v i' z) =
        fun z => c i * v i z + ∑ j ∈ t, c j * v j z :=
      funext fun z => Finset.sum_insert hi
    rw [hfun, SquareBatch58B2.proj_add_vec,
      SquareBatch58B2.proj_smul_vec, ih, Finset.sum_insert hi]

/-- **mode 空间不变展开**：`P_s u_{δ_j}` 逐点等于
线 mode 向量的 `C` 列组合（线内压缩 + off-line 消失）。 -/
theorem proj_modeVec_expand {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hplanar : ∀ a b c : ℕ, ∀ u ∈ cube X a b c,
      ∀ v ∈ cube X a b c, u ≠ v → topQ u ≠ topQ v)
    (hcube_card : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = p)
    (hcube_img : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).image topP = Finset.range p)
    (hpq_lt : p < q)
    {a b s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (j : Fin (lineLabels X a b).card)
    {x : Sq p q r} (hxX : x ∈ X) :
    proj X (armPs Y s) (modeVec X a b (lineEnum X a b j) s) x =
      ∑ i, lineMatrix X Y a b s i j *
        modeVec X a b (lineEnum X a b i) s x := by
  classical
  have hcube_j := lineEnum_cube_nonempty j
  by_cases hline : (lowP x = a ∧ lowQ x = b)
  ·
    have hmem : lowR x ∈ lineLabels X a b := by
      simp only [lineLabels, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (NeZero.pos r), x, ?_⟩
      simp only [cube, Finset.mem_filter]
      exact ⟨hxX, hline.1, hline.2, trivial⟩
    obtain ⟨i, hi⟩ : ∃ i, lineEnum X a b i = lowR x := by
      have h := Finset.range_orderEmbOfFin
        (lineLabels X a b) rfl
      have : lowR x ∈ Set.range
          ((lineLabels X a b).orderEmbOfFin rfl) := by
        rw [h]
        exact hmem
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
    have hx_cube : x ∈ cube X a b (lineEnum X a b i) := by
      simp only [cube, Finset.mem_filter]
      exact ⟨hxX, hline.1, hline.2, hi.symm⟩
    rw [proj_armPs_modeVec_line hp
      (hcube_card _ _ _ hcube_j) hx_cube]
    rw [Finset.sum_eq_single i]
    · rfl
    · intro i' _ hne
      have hnot : x ∉ cube X a b (lineEnum X a b i') := by
        intro hx'
        obtain ⟨-, -, -, hR⟩ :=
          SquareBatch62B4.lows_of_mem_cube hx'
        apply hne
        apply lineEnum_injective
        rw [hi, hR]
      unfold modeVec
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [proj_armPs_modeVec_off_line hp hq hr hpq hpr hqr
      hs hY habs hcP0 huni1 harmQ ha1 hplanar hcube_card
      hpq_lt hs0 hs_lt (hcube_img _ _ _ hcube_j)
      (hcube_card _ _ _ hcube_j) hxX hline]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hnot : x ∉ cube X a b (lineEnum X a b i) := by
      intro hx'
      obtain ⟨-, hP, hQ, -⟩ :=
        SquareBatch62B4.lows_of_mem_cube hx'
      exact hline ⟨hP, hQ⟩
    unfold modeVec
    simp [hnot]
/-- 投影只依赖向量在 `X` 上的值。 -/
theorem proj_congr_on_X {X A : Finset (Sq p q r)}
    {v w : Sq p q r → ℂ} (h : ∀ z ∈ X, v z = w z)
    (x : Sq p q r) :
    proj X A v x = proj X A w x := by
  rw [SquareBatch58B2.proj_expanded,
    SquareBatch58B2.proj_expanded]
  exact Finset.sum_congr rfl (fun z hz => by rw [h z hz])

/-- **压缩矩阵幂等**：`C * C = C`（实际投影幂等
`P_s² = P_s` + mode 空间不变展开 + 立方点抽系数）。 -/
theorem lineMatrix_mul_self {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hplanar : ∀ a b c : ℕ, ∀ u ∈ cube X a b c,
      ∀ v ∈ cube X a b c, u ≠ v → topQ u ≠ topQ v)
    (hcube_card : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = p)
    (hcube_img : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).image topP = Finset.range p)
    (hpq_lt : p < q)
    {a b s : ℕ} (hs0 : 0 < s) (hs_lt : s < p) :
    lineMatrix X Y a b s * lineMatrix X Y a b s =
      lineMatrix X Y a b s := by
  classical
  ext k j
  obtain ⟨x, hx_cube⟩ := lineEnum_cube_nonempty k
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx_cube
  have hX : X.Nonempty := ⟨x, hxX⟩
  have hexpand : ∀ (j' : Fin (lineLabels X a b).card)
      (z : Sq p q r), z ∈ X →
      proj X (armPs Y s) (modeVec X a b (lineEnum X a b j') s) z =
        ∑ i, lineMatrix X Y a b s i j' *
          modeVec X a b (lineEnum X a b i) s z :=
    fun j' z hz => proj_modeVec_expand hp hq hr hpq hpr hqr
      hs hY habs hcP0 huni1 harmQ ha1 hplanar hcube_card
      hcube_img hpq_lt hs0 hs_lt j' hz
  have harmPs_sub : armPs Y s ⊆ Y :=
    Finset.Subset.trans (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have hidem : proj X (armPs Y s)
        (proj X (armPs Y s)
          (modeVec X a b (lineEnum X a b j) s)) x =
      proj X (armPs Y s) (modeVec X a b (lineEnum X a b j) s) x := by
    rw [SquareBatch2B.proj_proj_inter hs hX harmPs_sub
      harmPs_sub, Finset.inter_self]
  rw [proj_congr_on_X (fun z hz => hexpand j z hz) x,
    proj_sum_vec] at hidem
  rw [Finset.sum_congr rfl (g := fun i =>
      lineMatrix X Y a b s i j *
        ∑ i', lineMatrix X Y a b s i' i *
          modeVec X a b (lineEnum X a b i') s x)
    (fun i _ => by rw [hexpand i x hxX])] at hidem
  rw [hexpand j x hxX] at hidem
  -- 在 x 处 modeVec 只有 i'=k 项非零
  have hmode : ∀ i' : Fin (lineLabels X a b).card,
      modeVec X a b (lineEnum X a b i') s x =
        if i' = k then
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) else 0 := by
    intro i'
    by_cases hik : i' = k
    · subst hik
      unfold modeVec
      simp [hx_cube]
    · have hnot : x ∉ cube X a b (lineEnum X a b i') := by
        intro hx'
        obtain ⟨-, -, -, hR⟩ :=
          SquareBatch62B4.lows_of_mem_cube hx'
        apply hik
        apply lineEnum_injective
        rw [← hR, ← hxR]
      unfold modeVec
      simp [hnot, hik]
  rw [Finset.sum_congr rfl (g := fun i =>
      lineMatrix X Y a b s i j *
        (lineMatrix X Y a b s k i *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x)))
    (fun i _ => by
      congr 1
      rw [Finset.sum_eq_single k]
      · rw [hmode k]
        simp
      · intro i' _ hik
        rw [hmode i']
        simp [hik]
      · intro h
        exact absurd (Finset.mem_univ k) h)] at hidem
  have hRHS : (∑ i, lineMatrix X Y a b s i j *
        modeVec X a b (lineEnum X a b i) s x) =
      lineMatrix X Y a b s k j *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) := by
    rw [Finset.sum_eq_single k]
    · rw [hmode k]
      simp
    · intro i _ hik
      rw [hmode i]
      simp [hik]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [hRHS] at hidem
  have hζ : ((ZMod.stdAddChar (1 : ZMod p)) ^
      (s * topP x)) ≠ 0 := by
    intro h
    have h1 := star_stdAddChar_mul_self
      (((s * topP x : ℕ)) : ZMod p)
    rw [stdAddChar_natCast_pow, h, mul_zero] at h1
    exact one_ne_zero h1.symm
  have hfactor : (∑ i, lineMatrix X Y a b s i j *
        (lineMatrix X Y a b s k i *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x))) =
      (∑ i, lineMatrix X Y a b s k i *
        lineMatrix X Y a b s i j) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hfactor] at hidem
  have hcancel := mul_right_cancel₀ hζ hidem
  rw [Matrix.mul_apply]
  exact hcancel


/-! ## §6 selector：`C = BBᴴ` 幂等 + rank/trace `= d`
⇒ `BᴴB = I` -/

/-- **selector 抽象核**：Hermitian 幂等 `C = B·Bᴴ`、
`rank C = d`、`trace C = d`（`B` 为 `m×d`）⇒
`BᴴB = I`（列正交归一）。range 等同给 `C·B = B`，
故 `BᴴB` 幂等；迹 `= d` + 特征值 `∈ {0,1}` 给全 1。 -/
theorem conjTranspose_mul_self_eq_one_of_factor
    {m d : ℕ} {C : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin m) (Fin d) ℂ}
    (hC : C.IsHermitian) (hidem : C * C = C)
    (hCB : C = B * B.conjTranspose)
    (hrank : C.rank = d) (htrace : C.trace = d) :
    B.conjTranspose * B = 1 := by
  classical
  -- rank B = d
  have hrankB_le : B.rank ≤ d := by
    unfold Matrix.rank
    calc Module.finrank ℂ (LinearMap.range B.mulVecLin)
        ≤ Module.finrank ℂ (Fin d → ℂ) :=
          LinearMap.finrank_range_le _
      _ = d := by simp
  have hrankB : B.rank = d := by
    apply le_antisymm hrankB_le
    calc d = C.rank := hrank.symm
      _ ≤ B.rank := by
        rw [hCB]
        exact Matrix.rank_mul_le_left _ _
  -- range C = range B
  have hrange_le : LinearMap.range C.mulVecLin ≤
      LinearMap.range B.mulVecLin := by
    rw [hCB, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrange : LinearMap.range C.mulVecLin =
      LinearMap.range B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    unfold Matrix.rank at hrank hrankB
    rw [hrank, hrankB]
  -- C * B = B（列在 range C 中，幂等固定）
  have hCB' : C * B = B := by
    ext i j
    have hcol : (fun i' => B i' j) ∈
        LinearMap.range C.mulVecLin := by
      rw [hrange]
      refine ⟨Pi.single j 1, ?_⟩
      funext i'
      simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct,
        Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]
    obtain ⟨u, hu⟩ := hcol
    have hfix : C *ᵥ (fun i' => B i' j) = fun i' => B i' j := by
      have hu' : C *ᵥ u = fun i' => B i' j := hu
      rw [← hu', Matrix.mulVec_mulVec, hidem]
    have hthis := congrFun hfix i
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using hthis
  -- D = BᴴB 幂等 Hermitian，trace = d
  set D := B.conjTranspose * B with hD
  have hD_idem : D * D = D := by
    rw [hD, Matrix.mul_assoc B.conjTranspose B
      (B.conjTranspose * B),
      ← Matrix.mul_assoc B B.conjTranspose B,
      ← hCB, hCB']
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, hD, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hD_trace : D.trace = d := by
    rw [hD, Matrix.trace_mul_comm, ← hCB, htrace]
  obtain ⟨-, heig01⟩ :=
    trace_re_eq_rank_of_idempotent hD_herm hD_idem
  have heig_sum : ∑ i, hD_herm.eigenvalues i = d := by
    have h := congrArg Complex.re
      hD_herm.trace_eq_sum_eigenvalues
    rw [hD_trace, re_sum] at h
    simp only [Complex.natCast_re, Complex.ofReal_re] at h
    exact h.symm
  have heig1 : ∀ i, hD_herm.eigenvalues i = 1 := by
    intro i
    rcases heig01 i with h0 | h1
    · exfalso
      have hlt : ∑ j, hD_herm.eigenvalues j <
          ∑ _j : Fin d, (1 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro j _
          rcases heig01 j with h | h <;> rw [h] <;> norm_num
        · exact ⟨i, Finset.mem_univ i, by rw [h0]; norm_num⟩
      rw [heig_sum] at hlt
      simp at hlt
    · exact h1
  -- 谱定理给 D = 1
  have hspec := hD_herm.spectral_theorem
  have hdiag : Matrix.diagonal
      (RCLike.ofReal ∘ hD_herm.eigenvalues) =
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, heig1 i]
    · simp [Matrix.diagonal, hij, Matrix.one_apply_ne hij]
  rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, hdiag,
    Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp
    hD_herm.eigenvectorUnitary.2


/-- mode 因子矩阵 `B_{ij} = √(p·w_j/N)·ζ_r^{δ_i·τ_j}`，
`C = B·Bᴴ`。 -/
noncomputable def modeFactor (X Y : Finset (Sq p q r))
    (a b s : ℕ) :
    Matrix (Fin (lineLabels X a b).card) (Fin (dOf Y s)) ℂ :=
  Matrix.of fun i j =>
    (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
      (ZMod.stdAddChar (1 : ZMod r)) ^
        (lineEnum X a b i * srcEnum Y s j)

/-- **`C = B·Bᴴ`**（逐项：源标签分组权重）。 -/
theorem lineMatrix_eq_modeFactor_mul {X Y : Finset (Sq p q r)}
    {a b s : ℕ} :
    lineMatrix X Y a b s =
      modeFactor X Y a b s * (modeFactor X Y a b s).conjTranspose := by
  classical
  ext i i'
  rw [Matrix.mul_apply]
  simp only [lineMatrix, modeFactor, Matrix.of_apply,
    Matrix.conjTranspose, Matrix.transpose_apply,
    Matrix.map_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  unfold modeCoeff
  rw [SquareBatch76B1.armP_source_sum_grouped76 (armPs Y s)
    (lineEnum X a b i) (lineEnum X a b i')]
  have hreindex : (∑ τ ∈ (armPs Y s).image topR,
        (((armPs Y s).filter fun y => topR y = τ).card : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              lineEnum X a b i')) ^ τ) =
      ∑ j, (srcWeight Y s j : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            lineEnum X a b i')) ^ srcEnum Y s j := by
    unfold srcWeight srcEnum dOf
    refine (sum_orderEmbOfFin
      (s := (armPs Y s).image topR)
      (f := fun τ =>
        ((((armPs Y s).filter fun y => topR y = τ).card : ℝ) : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              lineEnum X a b i')) ^ τ)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro τ _
    push_cast
    ring
  rw [hreindex, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hw : (0 : ℝ) ≤ (p : ℝ) * srcWeight Y s j / X.card := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by positivity) (srcWeight_pos j).le
  have hsqrt : (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
        (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) =
      ((p : ℂ) / (X.card : ℂ)) * (srcWeight Y s j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]
    push_cast
    ring
  have hphase : star ((ZMod.stdAddChar (1 : ZMod r)) ^
        (lineEnum X a b i' * srcEnum Y s j)) =
      (star ((ZMod.stdAddChar (1 : ZMod r)) ^
        lineEnum X a b i')) ^ srcEnum Y s j := by
    simp only [star_pow]
    rw [← pow_mul, mul_comm]
  rw [Complex.star_def] at hphase
  calc ((p : ℂ) / (X.card : ℂ)) * ((srcWeight Y s j : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            lineEnum X a b i')) ^ srcEnum Y s j)
      = ((Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
          (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ)) *
        (((ZMod.stdAddChar (1 : ZMod r)) ^ lineEnum X a b i) ^
            srcEnum Y s j *
          (star ((ZMod.stdAddChar (1 : ZMod r)) ^
            lineEnum X a b i')) ^ srcEnum Y s j) := by
        rw [hsqrt, mul_pow]
        ring
    _ = (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (lineEnum X a b i * srcEnum Y s j) *
        starRingEnd ℂ
          ((Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (lineEnum X a b i' * srcEnum Y s j)) := by
        simp only [Complex.star_def, map_mul,
          Complex.conj_ofReal]
        rw [← hphase, ← pow_mul, mul_comm (lineEnum X a b i)
          (srcEnum Y s j)]
        ring


/-! ## §7 PQ 支主定理：公共线方程 + selector -/

/-- **PQ 支 mode 线主定理**（`p < q`，固定非中心源标签
`s` 与真线 `(a,b)`）：`m·α = d_s`、`d_s < m`
（`α = p·a₀/N ∈ (0,1)`，mask `N = p·a₀ + q·a₁`），
且 `d_s ≥ 2 ⇒ m = r`（selector）。输出形与 76B2
`common_line_length_of_trace` / `selector_d_eq_one_of_lt`
输入对齐。 -/
theorem oneType_pq_mode_line {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hmask : X.card =
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hplanar : ∀ a b c : ℕ, ∀ u ∈ cube X a b c,
      ∀ v ∈ cube X a b c, u ≠ v → topQ u ≠ topQ v)
    (hcube_card : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = p)
    (hcube_img : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).image topP = Finset.range p)
    (hpq_lt : p < q)
    {a b s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hline : (lineLabels X a b).Nonempty) :
    ((lineLabels X a b).card : ℚ) *
        ((p : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          X.card) = dOf Y s ∧
      dOf Y s < (lineLabels X a b).card ∧
      (2 ≤ dOf Y s → (lineLabels X a b).card = r) := by
  classical
  set m := (lineLabels X a b).card with hm
  set d := dOf Y s with hd
  set α : ℚ := (p : ℚ) *
    SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card with hα
  have hmpos : 0 < m := Finset.card_pos.mpr hline
  obtain ⟨c0, hc0⟩ := hline
  have hc0' : c0 ∈ lineLabels X a b := hc0
  simp only [lineLabels, Finset.mem_filter] at hc0'
  obtain ⟨x0, hx0⟩ := hc0'.2
  have hx0X : x0 ∈ X :=
    (SquareBatch62B4.lows_of_mem_cube hx0).1
  have hX : X.Nonempty := ⟨x0, hx0X⟩
  have hNpos : 0 < X.card := Finset.card_pos.mpr hX
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos (mul_pos (by exact_mod_cast hp.pos)
      (by exact_mod_cast ha0)) (by exact_mod_cast hNpos)
  have hα1 : α < 1 := by
    rw [hα, div_lt_one (by exact_mod_cast hNpos)]
    have hlt : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
        X.card := by
      rw [hmask]
      exact Nat.lt_add_of_pos_right
        (Nat.mul_pos hq.pos ha1)
    exact_mod_cast hlt
  obtain ⟨hrank, htrace⟩ := lineMatrix_rank_trace (a := a)
    (b := b) hr hp huni0 hs0 hs_lt hX
  have hidem := lineMatrix_mul_self (a := a) (b := b)
    hp hq hr hpq hpr hqr
    hs hY habs hcP0 huni1 harmQ ha1 hplanar hcube_card
    hcube_img hpq_lt hs0 hs_lt
  have htr_rank := (trace_re_eq_rank_of_idempotent
    lineMatrix_isHermitian hidem).1
  have hmin_eq : ((min m d : ℕ) : ℚ) = (m : ℚ) * α := by
    have htrace_re : (lineMatrix X Y a b s).trace.re =
        (m : ℝ) * (α : ℝ) := by
      have hcast : (lineMatrix X Y a b s).trace =
          (((m : ℚ) * α : ℚ) : ℂ) := by
        rw [htrace, hα]
        push_cast
        field_simp
        ring
      rw [hcast]
      simp [Complex.ofReal_re]
    rw [htr_rank, hrank] at htrace_re
    have h2 : ((min m d : ℕ) : ℝ) = (m : ℝ) * (α : ℝ) := by
      exact_mod_cast htrace_re
    exact_mod_cast h2
  have hmain := SquareBatch76B1.common_line_of_rank_trace76
    (m := fun _ : Unit => m) (d := d) (α := α)
    hα0 hα1 (fun _ => hmpos) (fun _ => hmin_eq) ()
  refine ⟨hmain.1, hmain.2, fun hd2 => ?_⟩
  -- selector: BᴴB = I
  have hrank_d : (lineMatrix X Y a b s).rank = d := by
    rw [hrank, min_eq_right hmain.2.le]
  have htrace_d : (lineMatrix X Y a b s).trace = d := by
    rw [htrace]
    have hq_eq : ((p : ℚ) / X.card) * m *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = d := by
      have heq : ((p : ℚ) / X.card) * m *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 =
          (m : ℚ) * α := by
        rw [hα]
        ring
      rw [heq]
      exact hmain.1
    have hcast : (((p : ℚ) / X.card) * m *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℚ) =
        ((d : ℕ) : ℚ) := by exact_mod_cast hq_eq
    have h2 := congrArg (fun t : ℚ => (t : ℂ)) hcast
    push_cast at h2
    convert h2 using 1
  have hBB := conjTranspose_mul_self_eq_one_of_factor
    lineMatrix_isHermitian hidem
    lineMatrix_eq_modeFactor_mul hrank_d htrace_d
  -- 两源标签正交 ⇒ Δ 上素数根和为零 ⇒ m = r
  set j0 : Fin d := ⟨0, by omega⟩ with hj0
  set j1 : Fin d := ⟨1, by omega⟩ with hj1
  have hj01 : j0 ≠ j1 := by
    intro h
    have h2 := congrArg Fin.val h
    change (0 : ℕ) = 1 at h2
    omega
  have hentry : ((modeFactor X Y a b s).conjTranspose *
      modeFactor X Y a b s) j0 j1 = 0 := by
    rw [hBB]
    exact Matrix.one_apply_ne hj01
  rw [Matrix.mul_apply] at hentry
  have hτ01 : srcEnum Y s j0 ≠ srcEnum Y s j1 :=
    fun h => hj01 (srcEnum_injective h)
  set ω : ℂ := star ((ZMod.stdAddChar (1 : ZMod r)) ^
      srcEnum Y s j0) *
    (ZMod.stdAddChar (1 : ZMod r)) ^ srcEnum Y s j1 with hω
  have hK : (0 : ℝ) < Real.sqrt
        ((p : ℝ) * srcWeight Y s j0 / X.card) *
      Real.sqrt ((p : ℝ) * srcWeight Y s j1 / X.card) := by
    apply mul_pos <;> apply Real.sqrt_pos.mpr
    · exact div_pos (mul_pos (by exact_mod_cast hp.pos)
        (srcWeight_pos j0)) (by exact_mod_cast hNpos)
    · exact div_pos (mul_pos (by exact_mod_cast hp.pos)
        (srcWeight_pos j1)) (by exact_mod_cast hNpos)
  have hsum_ω : ∑ i, ω ^ lineEnum X a b i = 0 := by
    have hterm : ∀ i : Fin m,
        (modeFactor X Y a b s).conjTranspose j0 i *
            modeFactor X Y a b s i j1 =
          ((Real.sqrt ((p : ℝ) * srcWeight Y s j0 / X.card) *
            Real.sqrt ((p : ℝ) * srcWeight Y s j1 / X.card) :
            ℝ) : ℂ) * ω ^ lineEnum X a b i := by
      intro i
      simp only [modeFactor, Matrix.of_apply,
        Matrix.conjTranspose, Matrix.transpose_apply,
        Matrix.map_apply, Complex.star_def, map_mul,
        Complex.conj_ofReal]
      rw [hω, mul_pow]
      have h1 : starRingEnd ℂ
            ((ZMod.stdAddChar (1 : ZMod r)) ^
              (lineEnum X a b i * srcEnum Y s j0)) =
          (star ((ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j0)) ^ lineEnum X a b i := by
        simp only [Complex.star_def, map_pow]
        rw [← pow_mul, mul_comm (srcEnum Y s j0)
          (lineEnum X a b i), pow_mul]
      have h2 : (ZMod.stdAddChar (1 : ZMod r)) ^
            (lineEnum X a b i * srcEnum Y s j1) =
          ((ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j1) ^ lineEnum X a b i := by
        rw [← pow_mul, mul_comm]
      rw [h1, h2]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      ← Finset.mul_sum] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left
      (by exact_mod_cast hK.ne')
  -- ω 本原
  have hωprim : IsPrimitiveRoot ω r := by
    have hc_ne : ((srcEnum Y s j1 : ℕ) : ZMod r) -
        ((srcEnum Y s j0 : ℕ) : ZMod r) ≠ 0 := by
      intro h
      apply hτ01
      have h2 : ((srcEnum Y s j1 : ℕ) : ZMod r) =
          ((srcEnum Y s j0 : ℕ) : ZMod r) := sub_eq_zero.mp h
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (srcEnum_lt j1),
        ZMod.val_natCast_of_lt (srcEnum_lt j0)] at h3
      exact h3.symm
    have hω_eq : ω = ZMod.stdAddChar
        (((srcEnum Y s j1 : ℕ) : ZMod r) -
          ((srcEnum Y s j0 : ℕ) : ZMod r)) := by
      have hstar : star ((ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j0) =
          ZMod.stdAddChar (-((srcEnum Y s j0 : ℕ) : ZMod r)) := by
        rw [← stdAddChar_natCast_pow, Complex.star_def,
          ← AddChar.map_neg_eq_conj]
      have hζ1 : (ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j1 =
          ZMod.stdAddChar ((srcEnum Y s j1 : ℕ) : ZMod r) := by
        rw [← stdAddChar_natCast_pow]
      rw [hω, hstar, hζ1, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hω_eq]
    set c := ((srcEnum Y s j1 : ℕ) : ZMod r) -
      ((srcEnum Y s j0 : ℕ) : ZMod r) with hc
    have hval : ZMod.stdAddChar c =
        (ZMod.stdAddChar (1 : ZMod r)) ^ c.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      rw [stdAddChar_natCast_pow]
    rw [hval]
    apply IsPrimitiveRoot.pow_of_coprime (CoarseChar.prim r)
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hr).mpr
    intro hdvd
    have hlt : c.val < r := ZMod.val_lt c
    have hpos : 0 < c.val := ZMod.val_pos.mpr hc_ne
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  -- Δfin = univ
  set Δfin : Finset (Fin r) := Finset.univ.image
    (fun i : Fin m => (⟨lineEnum X a b i, lineEnum_lt i⟩ :
      Fin r)) with hΔ
  have hsum_Δ : ∑ c ∈ Δfin, ω ^ c.val = 0 := by
    rw [hΔ, Finset.sum_image]
    · exact hsum_ω
    · intro i _ i' _ h
      apply lineEnum_injective
      exact Fin.mk.injEq .. |>.mp h
  have hΔ_univ : Δfin = Finset.univ := by
    by_contra hproper
    have hne : Δfin.Nonempty := by
      refine ⟨⟨lineEnum X a b ⟨0, hmpos⟩,
        lineEnum_lt ⟨0, hmpos⟩⟩, ?_⟩
      rw [hΔ]
      exact Finset.mem_image.mpr
        ⟨⟨0, hmpos⟩, Finset.mem_univ _, rfl⟩
    exact SquareBatch76B2.prime_root_subset_sum_ne_zero
      hr hωprim hne hproper hsum_Δ
  have hcard : Δfin.card = r := by
    rw [hΔ_univ, Finset.card_univ, Fintype.card_fin]
  have hcard_m : Δfin.card = m := by
    rw [hΔ, Finset.card_image_of_injective]
    · simp
    · intro i i' h
      apply lineEnum_injective
      exact Fin.mk.injEq .. |>.mp h
  rw [hcard_m] at hcard
  exact hcard


/-- **PQ 支 `p<q` 全标签版**（hhyps 形，供 77B2 直接
消费）：每非中心源标签 `s`、每真线 `(a,b)`，
`m·α = d_s ∧ d_s < m ∧ (2≤d_s → m=r)`。 -/
theorem oneType_pq_mode_all {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ s, 0 < s → s < p → ∀ a b,
      (lineLabels X a b).Nonempty →
      ((lineLabels X a b).card : ℚ) *
          ((p : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            X.card) = dOf Y s ∧
        dOf Y s < (lineLabels X a b).card ∧
        (2 ≤ dOf Y s → (lineLabels X a b).card = r) := by
  obtain ⟨cP, cQ, cR, habs, hmask, hbranch⟩ :=
    SquareBatch75B6.oneType_pq_geometry75 hhyps h01 hstruct
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -,
    -⟩ := hhyps
  obtain ⟨huni0, huni1, -, harmQ, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  rcases hbranch with ⟨-, hcP0, hcube, -⟩ | ⟨hqp, -, -, -⟩
  · intro s hs0 hs_lt a b hline
    exact oneType_pq_mode_line hp hq hr hpq hpr hqr hs hY
      habs hcP0 huni0 huni1 harmQ ha0 ha1 hmask
      (fun a b c u hu v hv hne =>
        ((hstruct a b c).1 u hu v hv hne).2.1)
      (fun a b c hne => (hcube a b c hne).1)
      (fun a b c hne => (hcube a b c hne).2)
      hpq_lt hs0 hs_lt hline
  · omega

/-- 公共线长：同 `s` 两真线长相等（76B2
`common_line_length_of_trace` 消费形）。 -/
theorem line_card_eq_of_mode_all {X Y : Finset (Sq p q r)}
    (hα : 0 < (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
    (hmain : ∀ s, 0 < s → s < p → ∀ a b,
      (lineLabels X a b).Nonempty →
      ((lineLabels X a b).card : ℚ) *
          ((p : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            X.card) = dOf Y s ∧
        dOf Y s < (lineLabels X a b).card ∧
        (2 ≤ dOf Y s → (lineLabels X a b).card = r))
    {s a b a' b' : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hline : (lineLabels X a b).Nonempty)
    (hline' : (lineLabels X a' b').Nonempty) :
    (lineLabels X a b).card = (lineLabels X a' b').card :=
  SquareBatch76B2.common_line_length_of_trace
    (m := fun lam : Bool =>
      if lam then (lineLabels X a b).card
      else (lineLabels X a' b').card)
    hα
    (fun lam => by
      cases lam
      · simpa using (hmain s hs0 hs_lt a' b' hline').1
      · simpa using (hmain s hs0 hs_lt a b hline).1)
    true false

/-- `d_s` 与源标签 `s` 无关（同线两标签方程）。 -/
theorem dOf_eq_of_mode_all {X Y : Finset (Sq p q r)}
    (hmain : ∀ s, 0 < s → s < p → ∀ a b,
      (lineLabels X a b).Nonempty →
      ((lineLabels X a b).card : ℚ) *
          ((p : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            X.card) = dOf Y s ∧
        dOf Y s < (lineLabels X a b).card ∧
        (2 ≤ dOf Y s → (lineLabels X a b).card = r))
    {s s' a b : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hs0' : 0 < s') (hs_lt' : s' < p)
    (hline : (lineLabels X a b).Nonempty) :
    dOf Y s = dOf Y s' := by
  have h1 := (hmain s hs0 hs_lt a b hline).1
  have h2 := (hmain s' hs0' hs_lt' a b hline).1
  have h3 : (dOf Y s : ℚ) = dOf Y s' := by rw [← h1, h2]
  exact_mod_cast h3


/-! ## §8 `swap12` 搬运（`q<p` 支） -/

/-- 交换前两轴。 -/
def swap12 (x : Sq p q r) : Sq q p r := (x.2.1, x.1, x.2.2)

theorem swap12_injective :
    Function.Injective (swap12 (p := p) (q := q) (r := r)) := by
  intro x y h
  unfold swap12 at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext h2 (Prod.ext h1 h3)

theorem lowP_swap12 (x : Sq p q r) : lowP (swap12 x) = lowQ x :=
  rfl

theorem lowQ_swap12 (x : Sq p q r) : lowQ (swap12 x) = lowP x :=
  rfl

theorem lowR_swap12 (x : Sq p q r) : lowR (swap12 x) = lowR x :=
  rfl

theorem topP_swap12 (x : Sq p q r) : topP (swap12 x) = topQ x :=
  rfl

theorem topQ_swap12 (x : Sq p q r) : topQ (swap12 x) = topP x :=
  rfl

theorem topR_swap12 (x : Sq p q r) : topR (swap12 x) = topR x :=
  rfl

theorem productChar_swap12 (x y : Sq p q r) :
    productChar (swap12 x) (swap12 y) = productChar x y := by
  unfold productChar swap12
  ring

theorem spectralPair_swap12 {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image swap12) (Y.image swap12) :=
  hs.image _ _ swap12_injective.injOn swap12_injective.injOn
    fun x _ y _ => productChar_swap12 x y

theorem cube_image_swap12 (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image swap12) b a c = (cube X a b c).image swap12 := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyX, hyP, hyQ, hyR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyX
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    simp only [cube, Finset.mem_filter]
    exact ⟨hx, hyQ, hyP, hyR⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    simp only [cube, Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨x, hxX, rfl⟩, hxQ, hxP, hxR⟩

theorem centerCube_image_swap12 (Y : Finset (Sq p q r)) :
    centerCube (Y.image swap12) =
      (centerCube Y).image swap12 := by
  unfold centerCube
  rw [← cube_image_swap12]

theorem fullPrimPair_image_swap12 {X : Finset (Sq p q r)}
    (h : FullPrimPair X) : FullPrimPair (X.image swap12) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := h
  exact ⟨swap12 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    swap12 x', Finset.mem_image.mpr ⟨x', hx', rfl⟩, h2, h1, h3⟩

theorem fullLowStar_image_swap12 {Y : Finset (Sq p q r)}
    (h : FullLowStar Y) : FullLowStar (Y.image swap12) := by
  obtain ⟨hstar, hP, hQ, hR⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rcases hstar x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := hQ b hb hb0
    exact ⟨swap12 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h2, h1, h3⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := hP a ha ha0
    exact ⟨swap12 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h2, h1, h3⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := hR c hc hc0
    exact ⟨swap12 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h2, h1, h3⟩

theorem pureTopP_of_image_swap12 {X : Finset (Sq p q r)}
    (h : PureTopP (X.image swap12)) : PureTopQ X := by
  obtain ⟨y, hy, y', hy', h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  simp only [swap12, Prod.mk.injEq] at h2
  exact ⟨x, hx, x', hx', h2.1, h2.2, hlow, htop⟩

theorem pureTopQ_of_image_swap12 {X : Finset (Sq p q r)}
    (h : PureTopQ (X.image swap12)) : PureTopP X := by
  obtain ⟨y, hy, y', hy', h1, h22, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨x, hx, x', hx', Prod.ext h1 h22, hlow, htop⟩

theorem pureTopR_of_image_swap12 {X : Finset (Sq p q r)}
    (h : PureTopR (X.image swap12)) : PureTopR X := by
  obtain ⟨y, hy, y', hy', h1, h21, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨x, hx, x', hx', h21, h1, hlow, htop⟩

theorem lineP_image_swap12 (x : Sq p q r) :
    (lineP x).image swap12 = lineQ (swap12 x) := by
  unfold lineP lineQ
  rw [Finset.image_image]
  rfl

theorem lineQ_image_swap12 (x : Sq p q r) :
    (lineQ x).image swap12 = lineP (swap12 x) := by
  unfold lineQ lineP
  rw [Finset.image_image]
  rfl

theorem lineR_image_swap12 (x : Sq p q r) :
    (lineR x).image swap12 = lineR (swap12 x) := by
  unfold lineR
  rw [Finset.image_image]
  rfl

theorem lineUnion_image_swap12 {S : Finset (Sq p q r)}
    (h : LineUnion S) : LineUnion (S.image swap12) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := h
  refine ⟨lines.image (Finset.image swap12), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp hℓ
    rcases hline ℓ₀ hℓ₀ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inr (Or.inl ⟨swap12 x, lineP_image_swap12 x⟩)
    · exact Or.inl ⟨swap12 x, lineQ_image_swap12 x⟩
    · exact Or.inr (Or.inr ⟨swap12 x, lineR_image_swap12 x⟩)
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hℓ)
    obtain ⟨ℓ₀', hℓ₀', rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hℓ')
    have hne₀ : ℓ₀ ≠ ℓ₀' := fun he => hne (by rw [he])
    have hd := hdisj (Finset.mem_coe.mpr hℓ₀)
      (Finset.mem_coe.mpr hℓ₀') hne₀
    simp only [Function.onFun, id] at hd ⊢
    rw [Finset.disjoint_iff_ne] at hd ⊢
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x', hx', hxx'⟩ := Finset.mem_image.mp hb
    exact hd x hx x' hx' (swap12_injective (hab.trans hxx'.symm))
  · rw [Finset.image_biUnion, Finset.biUnion_image]
    rfl

theorem peeled221Hyps_image_swap12 {X Y : Finset (Sq p q r)}
    (h : SquareBatch6C.Peeled221Hyps p q r X Y) :
    SquareBatch6C.Peeled221Hyps q p r (X.image swap12)
      (Y.image swap12) := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hline, hcenter⟩ := h
  refine ⟨hq, hp, hr, fun he => hpq he.symm, hqr, hpr,
    spectralPair_swap12 hs, fullPrimPair_image_swap12 hX,
    fullLowStar_image_swap12 hY,
    fun hh => hnoQ (pureTopP_of_image_swap12 hh),
    fun hh => hnoP (pureTopQ_of_image_swap12 hh),
    fun hh => hnoR (pureTopR_of_image_swap12 hh), ?_, ?_⟩
  · rw [centerCube_image_swap12]
    exact lineUnion_image_swap12 hline
  · rw [centerCube_image_swap12,
      Finset.card_image_of_injective _ swap12_injective]
    exact hcenter


theorem pairType01_image_swap12 {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    SquareBatch4C.PairType01 (X.image swap12) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hP : topP x ≠ topP x' := by
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hQ : topQ x ≠ topQ x' := by
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x = topR x' := by
    by_contra hne
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  refine ⟨swap12 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    swap12 x', Finset.mem_image.mpr ⟨x', hx', rfl⟩,
    h2, h1, h3, ?_⟩
  ext i
  fin_cases i <;>
    simp [SquareBatch2B.mem_topDiffSet, topP_swap12, topQ_swap12,
      topR_swap12, hP, hQ, hR]

theorem hstruct_image_swap12 {X : Finset (Sq p q r)}
    (h : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q) :
    ∀ a b c : ℕ,
      (∀ x ∈ cube (X.image swap12) a b c,
        ∀ x' ∈ cube (X.image swap12) a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube (X.image swap12) a b c).card ≤ min q p := by
  intro a b c
  rw [show cube (X.image swap12) a b c =
      (cube X b a c).image swap12 from cube_image_swap12 X b a c]
  constructor
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    have hne₀ : x ≠ x' := fun he => hne (by rw [he])
    have hh := (h b a c).1 x hx x' hx' hne₀
    exact ⟨hh.2.1, hh.1, hh.2.2⟩
  · rw [Finset.card_image_of_injective _ swap12_injective,
      min_comm]
    exact (h b a c).2

/-- `Q` 支源标签数 `d_s^Q = |(armQ_s).image topR|`。 -/
def dOfQ (Y : Finset (Sq p q r)) (s : ℕ) : ℕ :=
  ((armQs Y s).image topR).card

theorem lineLabels_image_swap12 (X : Finset (Sq p q r))
    (a b : ℕ) :
    lineLabels (X.image swap12) b a = lineLabels X a b := by
  ext c
  simp only [lineLabels, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hc, hne⟩
    refine ⟨hc, ?_⟩
    rw [cube_image_swap12] at hne
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  · rintro ⟨hc, hne⟩
    refine ⟨hc, ?_⟩
    rw [cube_image_swap12]
    obtain ⟨x, hx⟩ := hne
    exact ⟨swap12 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

theorem armPs_image_swap12 (Y : Finset (Sq p q r)) (s : ℕ) :
    armPs (Y.image swap12) s = (armQs Y s).image swap12 := by
  ext y
  constructor
  · intro hy
    simp only [armPs, armP, Finset.mem_filter] at hy
    obtain ⟨⟨hyY, hyQ, hyR, hyP⟩, hys⟩ := hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyY
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    simp only [armQs, armQ, Finset.mem_filter]
    exact ⟨⟨hx, hyQ, hyR, hyP⟩, hys⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [armQs, armQ, Finset.mem_filter] at hx
    obtain ⟨⟨hxY, hxP, hxR, hxQ⟩, hxs⟩ := hx
    simp only [armPs, armP, Finset.mem_filter]
    exact ⟨⟨Finset.mem_image.mpr ⟨x, hxY, rfl⟩, hxP, hxR,
      hxQ⟩, hxs⟩

theorem dOf_image_swap12 (Y : Finset (Sq p q r)) (s : ℕ) :
    dOf (Y.image swap12) s = dOfQ Y s := by
  unfold dOf dOfQ
  rw [armPs_image_swap12, Finset.image_image]
  congr 2

/-- **PQ 支 `q<p` 全标签版**（`swap12` 搬运 `p<q` 版）：
`m·α_Q = d_s^Q ∧ d_s^Q < m ∧ (2≤d_s^Q → m=r)`，
`α_Q = q·a₁/N`，线 `(a,b)` 长不变。 -/
theorem oneType_qp_mode_all {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hqp_lt : q < p) :
    ∀ s, 0 < s → s < q → ∀ a b,
      (lineLabels X a b).Nonempty →
      ((lineLabels X a b).card : ℚ) *
          ((q : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 /
            X.card) = dOfQ Y s ∧
        dOfQ Y s < (lineLabels X a b).card ∧
        (2 ≤ dOfQ Y s → (lineLabels X a b).card = r) := by
  have hmain := oneType_pq_mode_all
    (peeled221Hyps_image_swap12 hhyps)
    (pairType01_image_swap12 h01)
    (hstruct_image_swap12 hstruct) hqp_lt
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, -,
    -⟩ := hhyps
  -- aCount 交换：a₀(swap) = a₁
  have huni_sw := (SquareBatch65C2.pair01_mask_package
    hq hp hr (fun he => hpq he.symm) hqr hpr
    (spectralPair_swap12 hs) (fullLowStar_image_swap12 hY)
    (pairType01_image_swap12 h01)).1
  have huni := (SquareBatch65C2.pair01_mask_package
    hp hq hr hpq hpr hqr hs hY h01).2.1
  intro s hs0 hs_lt a b hline
  have hline' : (lineLabels (X.image swap12) b a).Nonempty := by
    rw [lineLabels_image_swap12]
    exact hline
  have h := hmain s hs0 hs_lt b a hline'
  rw [lineLabels_image_swap12, dOf_image_swap12,
    Finset.card_image_of_injective _ swap12_injective] at h
  have haCount : SquareStar.aCount
        ((Y.image swap12).image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    rw [← armPs_card_eq_aCount huni_sw hs0 hs_lt,
      ← armQs_card_eq_aCount huni hs0 hs_lt,
      armPs_image_swap12,
      Finset.card_image_of_injective _ swap12_injective]
  rw [haCount] at h
  exact h


/-! ## §9 接口登记（供 77B2 消费）与回归

**PQ 支输出**（`oneType_pq_mode_all`，`p<q`）：
输入 `Peeled221Hyps p q r X Y`、`PairType01 X`、
`hstruct`（75B6 `oneType_pq_geometry75` 同形）、`p<q`；
输出 `∀ s, 0<s → s<p → ∀ a b, (lineLabels X a b).Nonempty
→ (m:ℚ)·α = dOf Y s ∧ dOf Y s < m ∧ (2≤dOf Y s → m=r)`，
`m=(lineLabels X a b).card`、`α=p·a₀/N`、
`a₀=aCount (Y.image ePt) 0`、`dOf Y s=
((armPs Y s).image topR).card`。与 76B2
`common_line_length_of_trace`（`∀lam,(m lam:ℚ)*α=d`）
及 `selector_d_eq_one_of_lt` 的 `hfull : 2≤d → m=D`
逐字对齐；公共线长/`d_s` 无关见
`line_card_eq_of_mode_all` / `dOf_eq_of_mode_all`。

**`q<p` 支输出**（`oneType_qp_mode_all`，`swap12` 搬运）：
同输入换 `q<p`；输出 `∀ s, 0<s → s<q → ∀ a b, 非空
→ (m:ℚ)·α_Q = dOfQ Y s ∧ dOfQ Y s < m ∧
(2≤dOfQ Y s → m=r)`，`α_Q=q·a₁/N`、
`dOfQ Y s=((armQs Y s).image topR).card`，线长 `m` 不变。

**PR/QR 向**：B2 用 76B1 `peeled221Hyps_image_swap23/
rotate` + `pairType01_image_swap23_of_pair02/
rotate_of_pair12` + `planarPQ_image_swap23_of_planarPR/
rotate_of_planarQR` 把 PR/QR 对齐到 PQ 坐标后消费
上面两接口（inactive 轴到第三轴，`d_s` 即该坐标
`armPs` 的 `topR` 标签数），勿在本文件重复造搬运。

**残余（不在本线）**：One 后半组装（QMQ 入口、S 图形
tile、spectator 删除、shear，76B2 已备件）与
`OneType221Core11` 本体归 77B2/集成；本线不标
One 闭合。76B1 三条残余中 (1)(2) 已核销：
mode 压缩=实际投影（§3 异 mode 消灭+线内公式、
§4 offblock、§5 展开+实际幂等、Hermitian）、
均匀质量 `|armP_s|=a₀`（§2）+ `d_s` 实际枚举
（`srcEnum/srcWeight`，§5）+ selector（§6）。
-/

/-- 回归：selector 抽象核在 `C=B=I₂` 真调用。 -/
example : (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  conjTranspose_mul_self_eq_one_of_factor
    Matrix.isHermitian_one (Matrix.mul_one 1)
    (by simp) (by simp [Matrix.rank_one])
    (by simp [Matrix.trace_one])

/-- 回归：PQ 主接口签名真调用（型 ascription）。 -/
example {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ s, 0 < s → s < p → ∀ a b,
      (lineLabels X a b).Nonempty →
      ((lineLabels X a b).card : ℚ) *
          ((p : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            X.card) = dOf Y s ∧
        dOf Y s < (lineLabels X a b).card ∧
        (2 ≤ dOf Y s → (lineLabels X a b).card = r) :=
  oneType_pq_mode_all hhyps h01 hstruct hpq_lt

/-- 回归：`q<p` 主接口签名真调用。 -/
example {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hqp_lt : q < p) :
    ∀ s, 0 < s → s < q → ∀ a b,
      (lineLabels X a b).Nonempty →
      ((lineLabels X a b).card : ℚ) *
          ((q : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 /
            X.card) = dOfQ Y s ∧
        dOfQ Y s < (lineLabels X a b).card ∧
        (2 ≤ dOfQ Y s → (lineLabels X a b).card = r) :=
  oneType_qp_mode_all hhyps h01 hstruct hqp_lt


#print axioms oneType_pq_mode_line
#print axioms oneType_pq_mode_all
#print axioms oneType_qp_mode_all
#print axioms lineMatrix_mul_self
#print axioms lineMatrix_rank_trace
#print axioms conjTranspose_mul_self_eq_one_of_factor
#print axioms proj_armPs_modeVec_off_line
#print axioms proj_modeVec_expand

#print axioms trace_re_le_rank_of_quad
#print axioms trace_re_eq_rank_of_idempotent

end PaqBRC.SquareBatch77B1
