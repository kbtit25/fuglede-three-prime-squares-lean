module

public import PaqBRC.SquareBatch77B1
public import PaqBRC.SquareBatch77B3
public import PaqBRC.SquareBatch78B1

@[expose] public section

/-!
# 三平方 batch78 线 C1：hB3P actual geometry

派单 batch78 C1：consume B1 local full size/type/
center-zero（78B1 并行，未落盘时以与 root B/C 结论
逐字对应的显式参数写接口，不打包 supply Prop），
note221 §4-5 cross-type vanishing + pointwise same-type
palette invariance（含 binary unordered swap），root C
aggregate→individual actual low-tag mode invariance
（left projection at just ONE full endpoint，不假设
对端 full），actual mode rank=trace（77B1/77B3），
actual `d_s` labels，common-middle/smallest/largest
exact hB3P package（不重做 76B4 final arithmetic）。

本文件增量（边写边编）：
§1 full-endpoint modeVec 零和 + root C 聚合→单模式
   （P 轴，`cP = 0`，对端无任何 full 假设）；
§2 跨型两向单模式消失（76B3 cross_Qedge/Redge +
   §1；源端 full、对端仅 ≥2 + 单射/常数形状）；
§3 广义 P-mode 线展开/压缩幂等/rank=trace 模式
   方程（显式 `hoff` 换 77B1 全局 planar/incoming）；
§4 Q-mode 线（swap12）与 P-mode 变 Q 线（swap23）
   模式方程，`dOfQ/dOfPQ` 实际标签；
§5 off-line 已闭情形（entry/incoming λ_Q）+
   Q-mode root C + 跨型 R 边 Q 单模式消失；
§6 Q-mode off-line 全闭（incoming λ_P）+
   common-middle branch4 组装（78B1
   `commonP_cubes_full78` 真消费）；
§7 hB3P 精确归约组装（结论逐字同 77B3）。

无 sorry/admit/自定义公理/新 supply Prop；不改旧签名、
不改根。残余登记见文末。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch78C1

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption)
open PaqBRC.SquareBatch63B4 (applyVec)
open PaqBRC.SquareBatch77B1 (armPs armQs modeVec dOf dOfQ
  lineLabels lineMatrix lineEnum srcEnum srcWeight
  modeFactor modeCoeff)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 root C：一个 full 端点的左投影

full `topP` 立方 `C = cube X a b c`（card `p`、topP 像
`= range p`）上 `s`-mode 向量零和；聚合块 `absP`
（`cP = 0` 时即 `armP`）作用于 modeVec 与单模式源块
`armPs Y s` 作用逐点相等（77B1 异 mode 消灭）。
故聚合消失（跨型/off-line，note221 §4-5）⇒ 单模式
消失，对端立方不需 full/同型/任何形状假设。 -/

/-- full 立方上非中心 mode 向量零和。 -/
theorem modeVec_sum_eq_zero {X : Finset (Sq p q r)}
    (hp : p.Prime) {a b c s : ℕ} (hs0 : 0 < s) (hs : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p) :
    ∑ z ∈ cube X a b c, modeVec X a b c s z = 0 := by
  classical
  have h := SquareBatch77B1.sum_cube_mode_char hp hs
    (s' := 0) hp.pos himg hcard
  rw [if_neg (by omega : s ≠ 0)] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro z hz
  unfold modeVec
  rw [if_pos hz]
  simp

/-- modeVec 支在立方内（cross 定理 `hsupp` 形）。 -/
theorem modeVec_supp {X : Finset (Sq p q r)} {a b c s : ℕ}
    {t : Sq p q r} (ht : t ∈ X) (htC : t ∉ cube X a b c) :
    modeVec X a b c s t = 0 := by
  unfold modeVec
  simp [htC]

/-- **root C 左投影等同**：`cP = 0`、源立方 full `p`
时单模式投影 = 聚合 `absP` 投影逐点相等；对端点
`x` 无任何假设（不需对端 full/同型）。 -/
theorem proj_armPs_modeVec_eq_applyVec_absP
    {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hcP0 : cP.card = 0)
    {a b c s : ℕ} (hs0 : 0 < s) (hs : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p) (x : Sq p q r) :
    SquareBatch2B.proj X (armPs Y s) (modeVec X a b c s) x =
      applyVec X (absP Y cP) (modeVec X a b c s) x := by
  rw [← SquareBatch77B1.proj_absP_modeVec_eq hp hcP0 hs0 hs
    himg hcard x, SquareBatch58B2.proj_expanded]
  rfl

/-- **root C aggregate→individual**：聚合 `absP` 对
full 端点 modeVec 在 `x` 处消失 ⇒ 单模式 `armPs`
在 `x` 处消失。只用一个 full 端点。 -/
theorem proj_armPs_modeVec_eq_zero_of_aggregate
    {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hcP0 : cP.card = 0)
    {a b c s : ℕ} (hs0 : 0 < s) (hs : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p) {x : Sq p q r}
    (hagg : applyVec X (absP Y cP) (modeVec X a b c s) x =
      0) :
    SquareBatch2B.proj X (armPs Y s) (modeVec X a b c s) x =
      0 := by
  rw [proj_armPs_modeVec_eq_applyVec_absP hp hcP0 hs0 hs
    himg hcard x]
  exact hagg

/-! ## §2 跨型单模式消失（note221 §4-5 + root C）

两向皆源端 full `p`、对端仅 B1 形状（≥2、单射/
常数），不假设对端 full：
- R 边：源 PQ 立方（constR、full p）modeVec，
  对端 PR 立方（injP/injR、≥2）同 `(a,b)` 异 `c`，
  76B3 `cross_Redge_applyVec_eq_zero` 给聚合消失；
- Q 边：源 PR 立方（constQ、full p）modeVec，
  对端 PQ 立方（injP/injQ、≥2）同 `(a,c)` 异 `b`，
  76B3 `cross_Qedge_applyVec_eq_zero` 给聚合消失。
`cP = 0` 为 B1 smaller-axis center-zero 在 P 轴的
实际结论（common smallest 两型 / common middle
PR 型 full p 时）。 -/

/-- **跨型 R 边单模式消失**：PQ full-p 立方 modeVec
在 PR 邻立方（同 `a,b`、异 `c`，不假设 full）处
单模式投影为零。 -/
theorem proj_armPs_modeVec_eq_zero_cross_Redge
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c c' s : ℕ} (hc' : c' ≠ c) (hs0 : 0 < s) (hs_lt : s < p)
    (hsrc_img : (cube X a b c').image topP = Finset.range p)
    (hsrc_card : (cube X a b c').card = p)
    (hsrc_constR : ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
      topR u = topR v)
    (hsrc_injP : ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
      topP u = topP v → u = v)
    (hdst_injP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hdst_injR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hdst_card : 2 ≤ (cube X a b c).card)
    {x : Sq p q r} (hx : x ∈ cube X a b c) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c' s) x = 0 := by
  have hagg := (SquareBatch76B3.cross_Redge_applyVec_eq_zero
    hp hq hr hpq hpr hqr hs hY habs huni2 harmR ha2 hc'
    hdst_injP hdst_injR hdst_card hsrc_injP
    (by rw [hsrc_card]; exact hp.two_le) hsrc_constR
    (fun t ht htC => modeVec_supp ht htC)
    (modeVec_sum_eq_zero hp hs0 hs_lt hsrc_img hsrc_card)
    hx).1
  exact proj_armPs_modeVec_eq_zero_of_aggregate hp hcP0
    hs0 hs_lt hsrc_img hsrc_card hagg

/-- **跨型 Q 边单模式消失**：PR full-p 立方 modeVec
在 PQ 邻立方（同 `a,c`、异 `b`，不假设 full）处
单模式投影为零。 -/
theorem proj_armPs_modeVec_eq_zero_cross_Qedge
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b b' c s : ℕ} (hb' : b' ≠ b) (hs0 : 0 < s) (hs_lt : s < p)
    (hsrc_img : (cube X a b' c).image topP = Finset.range p)
    (hsrc_card : (cube X a b' c).card = p)
    (hsrc_constQ : ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
      topQ u = topQ v)
    (hsrc_injP : ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
      topP u = topP v → u = v)
    (hdst_injP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hdst_injQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hdst_card : 2 ≤ (cube X a b c).card)
    {x : Sq p q r} (hx : x ∈ cube X a b c) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b' c s) x = 0 := by
  have hagg := (SquareBatch76B3.cross_Qedge_applyVec_eq_zero
    hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1 hb'
    hdst_injP hdst_injQ hdst_card hsrc_injP
    (by rw [hsrc_card]; exact hp.two_le) hsrc_constQ
    (fun t ht htC => modeVec_supp ht htC)
    (modeVec_sum_eq_zero hp hs0 hs_lt hsrc_img hsrc_card)
    hx).1
  exact proj_armPs_modeVec_eq_zero_of_aggregate hp hcP0
    hs0 hs_lt hsrc_img hsrc_card hagg

/-! ## §3 广义 P-mode 线：显式 off-line 消失 ⇒
rank=trace 模式方程

77B1 `oneType_pq_mode_line` 的全局假设（全立方
planar/card p、incoming λ_Q）在此换成二型实际
输入：线立方（固定 `(a,b)`、变 `c`）逐个 full `p`
（B1 smaller-axis full 在线上的结论），且单模式
off-line 逐点消失 `hoff`（§1-2 跨型 + 同型 palette
聚合消失经 root C 左投影的实际结论，逐字显式，
不打包）。线内压缩公式（77B1
`proj_armPs_modeVec_line`）只用源立方 card `p`，
对端线立方不需同型。由此展开、压缩幂等、
rank=trace、`d_s` 实际标签与 selector 全同 77B1，
`α = p·a₀/N ∈ (0,1)` 以显式数值假设输入
（mask 两支任一给）。 -/

/-- **mode 空间不变展开（广义）**：线立方 full `p`
+ 单模式 off-line 消失 ⇒ `P_s u_{δ_j}` 为线 mode
向量的 `C` 列组合。 -/
theorem proj_modeVec_expand_of_offline
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) {a b s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hcube_card_line : ∀ c ∈ lineLabels X a b,
      (cube X a b c).card = p)
    (hoff : ∀ c ∈ lineLabels X a b, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    (j : Fin (lineLabels X a b).card)
    {x : Sq p q r} (hxX : x ∈ X) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b (lineEnum X a b j) s) x =
      ∑ i, lineMatrix X Y a b s i j *
        modeVec X a b (lineEnum X a b i) s x := by
  classical
  have hcube_j := SquareBatch77B1.lineEnum_cube_nonempty j
  have hj_mem := SquareBatch77B1.lineEnum_mem j
  by_cases hline : (lowP x = a ∧ lowQ x = b)
  · have hmem : lowR x ∈ lineLabels X a b := by
      simp only [lineLabels, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (NeZero.pos r), x, ?_⟩
      simp only [cube, Finset.mem_filter]
      exact ⟨hxX, hline.1, hline.2, trivial⟩
    obtain ⟨i, hi⟩ : ∃ i, lineEnum X a b i = lowR x := by
      have h := Finset.range_orderEmbOfFin
        (lineLabels X a b) rfl
      have h2 : lowR x ∈ Set.range
          ((lineLabels X a b).orderEmbOfFin rfl) := by
        rw [h]
        exact hmem
      obtain ⟨i, hi⟩ := h2
      exact ⟨i, hi⟩
    have hx_cube : x ∈ cube X a b (lineEnum X a b i) := by
      simp only [cube, Finset.mem_filter]
      exact ⟨hxX, hline.1, hline.2, hi.symm⟩
    rw [SquareBatch77B1.proj_armPs_modeVec_line hp
      (hcube_card_line _ hj_mem) hx_cube]
    rw [Finset.sum_eq_single i]
    · rfl
    · intro i' _ hne
      have hnot : x ∉ cube X a b (lineEnum X a b i') := by
        intro hx'
        obtain ⟨-, -, -, hR⟩ :=
          SquareBatch62B4.lows_of_mem_cube hx'
        apply hne
        apply SquareBatch77B1.lineEnum_injective
        rw [hi, hR]
      unfold modeVec
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [hoff _ hj_mem x hxX hline]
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

/-- **压缩矩阵幂等（广义）**：实际投影幂等
`P_s² = P_s` + §3 展开 + 立方点抽系数。 -/
theorem lineMatrix_mul_self_of_offline
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y)
    {a b s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hcube_card_line : ∀ c ∈ lineLabels X a b,
      (cube X a b c).card = p)
    (hoff : ∀ c ∈ lineLabels X a b, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0) :
    lineMatrix X Y a b s * lineMatrix X Y a b s =
      lineMatrix X Y a b s := by
  classical
  ext k j
  obtain ⟨x, hx_cube⟩ :=
    SquareBatch77B1.lineEnum_cube_nonempty k
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx_cube
  have hX : X.Nonempty := ⟨x, hxX⟩
  have hexpand : ∀ (j' : Fin (lineLabels X a b).card)
      (z : Sq p q r), z ∈ X →
      SquareBatch2B.proj X (armPs Y s)
          (modeVec X a b (lineEnum X a b j') s) z =
        ∑ i, lineMatrix X Y a b s i j' *
          modeVec X a b (lineEnum X a b i) s z :=
    fun j' z hz => proj_modeVec_expand_of_offline hp hs0
      hs_lt hcube_card_line hoff j' hz
  have harmPs_sub : armPs Y s ⊆ Y :=
    Finset.Subset.trans (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have hidem : SquareBatch2B.proj X (armPs Y s)
        (SquareBatch2B.proj X (armPs Y s)
          (modeVec X a b (lineEnum X a b j) s)) x =
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b (lineEnum X a b j) s) x := by
    rw [SquareBatch2B.proj_proj_inter hs hX harmPs_sub
      harmPs_sub, Finset.inter_self]
  rw [SquareBatch77B1.proj_congr_on_X
      (fun z hz => hexpand j z hz) x,
    SquareBatch77B1.proj_sum_vec] at hidem
  rw [Finset.sum_congr rfl (g := fun i =>
      lineMatrix X Y a b s i j *
        ∑ i', lineMatrix X Y a b s i' i *
          modeVec X a b (lineEnum X a b i') s x)
    (fun i _ => by rw [hexpand i x hxX])] at hidem
  rw [hexpand j x hxX] at hidem
  have hmode : ∀ i' : Fin (lineLabels X a b).card,
      modeVec X a b (lineEnum X a b i') s x =
        if i' = k then
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x)
        else 0 := by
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
        apply SquareBatch77B1.lineEnum_injective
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
    rw [stdAddChar_natCast_pow, h,
      mul_zero] at h1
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


/-- **P-mode 线模式方程（广义 rank=trace）**：
`m·α = d_s`、`d_s < m`、`2 ≤ d_s → m = r`
（selector），`α = p·a₀/N ∈ (0,1)` 显式输入，
`d_s = dOf Y s` 实际 `topR` 标签数。77B1
`oneType_pq_mode_line` 的二型版：全局 planar/
incoming 换 §3 `hoff` + 线立方 full。 -/
theorem p_mode_line_of_offline {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (hα0 : 0 < (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
    (hα1 : (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card < 1)
    {a b s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hcube_card_line : ∀ c ∈ lineLabels X a b,
      (cube X a b c).card = p)
    (hoff : ∀ c ∈ lineLabels X a b, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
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
  obtain ⟨hrank, htrace⟩ := SquareBatch77B1.lineMatrix_rank_trace (a := a)
    (b := b) hr hp huni0 hs0 hs_lt hX
  have hidem := lineMatrix_mul_self_of_offline (a := a)
    (b := b) hp hs hs0 hs_lt hcube_card_line hoff
  have htr_rank := (SquareBatch77B1.trace_re_eq_rank_of_idempotent
    SquareBatch77B1.lineMatrix_isHermitian hidem).1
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
  have hBB := SquareBatch77B1.conjTranspose_mul_self_eq_one_of_factor
    SquareBatch77B1.lineMatrix_isHermitian hidem
    SquareBatch77B1.lineMatrix_eq_modeFactor_mul hrank_d htrace_d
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
    fun h => hj01 (SquareBatch77B1.srcEnum_injective h)
  set ω : ℂ := star ((ZMod.stdAddChar (1 : ZMod r)) ^
      srcEnum Y s j0) *
    (ZMod.stdAddChar (1 : ZMod r)) ^ srcEnum Y s j1 with hω
  have hK : (0 : ℝ) < Real.sqrt
        ((p : ℝ) * srcWeight Y s j0 / X.card) *
      Real.sqrt ((p : ℝ) * srcWeight Y s j1 / X.card) := by
    apply mul_pos <;> apply Real.sqrt_pos.mpr
    · exact div_pos (mul_pos (by exact_mod_cast hp.pos)
        (SquareBatch77B1.srcWeight_pos j0)) (by exact_mod_cast hNpos)
    · exact div_pos (mul_pos (by exact_mod_cast hp.pos)
        (SquareBatch77B1.srcWeight_pos j1)) (by exact_mod_cast hNpos)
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
      rw [ZMod.val_natCast_of_lt (SquareBatch77B1.srcEnum_lt j1),
        ZMod.val_natCast_of_lt (SquareBatch77B1.srcEnum_lt j0)] at h3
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
    (fun i : Fin m => (⟨lineEnum X a b i, SquareBatch77B1.lineEnum_lt i⟩ :
      Fin r)) with hΔ
  have hsum_Δ : ∑ c ∈ Δfin, ω ^ c.val = 0 := by
    rw [hΔ, Finset.sum_image]
    · exact hsum_ω
    · intro i _ i' _ h
      apply SquareBatch77B1.lineEnum_injective
      exact Fin.mk.injEq .. |>.mp h
  have hΔ_univ : Δfin = Finset.univ := by
    by_contra hproper
    have hne : Δfin.Nonempty := by
      refine ⟨⟨lineEnum X a b ⟨0, hmpos⟩,
        SquareBatch77B1.lineEnum_lt ⟨0, hmpos⟩⟩, ?_⟩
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
      apply SquareBatch77B1.lineEnum_injective
      exact Fin.mk.injEq .. |>.mp h
  rw [hcard_m] at hcard
  exact hcard


/-! ## §4 轴置换搬运：Q-mode 线与 P-mode 变 Q 线

§3 只写 P 轴一次。Q-mode（PQ 立方 full `q`、变
`c`）经 `swap12`、P-mode 变 Q 线（PR 立方 full
`p`、固定 `(a,c)` 变 `b`，common-middle 的
`mB/dB` 支）经 `swap23` 消费 §3；`hoff` 与结论
皆以原坐标实际量陈述。 -/

/-- Q 轴 mode 向量：支在立方上，值 `ζ_q^{s·topQ x}`。 -/
noncomputable def modeVecQ (X : Finset (Sq p q r))
    (a b c s : ℕ) : Sq p q r → ℂ :=
  fun x => if x ∈ cube X a b c then
    (ZMod.stdAddChar (1 : ZMod q)) ^ (s * topQ x) else 0

/-- P-mode 变 Q 线标签集：固定 `(a,c)` 时非空立方的
`lowQ`。 -/
def lineLabelsQ (X : Finset (Sq p q r)) (a c : ℕ) :
    Finset ℕ :=
  (Finset.range q).filter fun b => (cube X a b c).Nonempty

/-- P-mode 变 Q 线的源标签数 `d = |(armP_s).image
topQ|`（实际枚举，common-middle `dB`）。 -/
def dOfPQ (Y : Finset (Sq p q r)) (s : ℕ) : ℕ :=
  ((armPs Y s).image topQ).card

/-- 投影沿 `swap12` 搬运。 -/
theorem proj_image_swap12 {X A : Finset (Sq p q r)}
    (v : Sq p q r → ℂ) (x : Sq p q r) :
    SquareBatch2B.proj (X.image SquareBatch77B1.swap12)
        (A.image SquareBatch77B1.swap12)
        (fun y => v (SquareBatch77B1.swap12 y))
        (SquareBatch77B1.swap12 x) =
      SquareBatch2B.proj X A v x := by
  classical
  unfold SquareBatch2B.proj
  rw [Finset.card_image_of_injective _
    SquareBatch77B1.swap12_injective,
    Finset.sum_image (fun y _ y' _ h =>
      SquareBatch77B1.swap12_injective h)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [SquareBatch77B1.productChar_swap12,
    Finset.sum_image (fun z _ z' _ h =>
      SquareBatch77B1.swap12_injective h)]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [SquareBatch77B1.productChar_swap12]
  rfl

/-- 投影沿 `swap23` 搬运。 -/
theorem proj_image_swap23 {X A : Finset (Sq p q r)}
    (v : Sq p q r → ℂ) (x : Sq p q r) :
    SquareBatch2B.proj (X.image swap23) (A.image swap23)
        (fun y => v (swap23 y)) (swap23 x) =
      SquareBatch2B.proj X A v x := by
  classical
  have hchar : ∀ x y : Sq p q r,
      productChar (swap23 x) (swap23 y) = productChar x y := by
    intro x y
    unfold productChar swap23
    ring
  unfold SquareBatch2B.proj
  rw [Finset.card_image_of_injective _ swap23_injective,
    Finset.sum_image (fun y _ y' _ h =>
      swap23_injective h)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [hchar, Finset.sum_image (fun z _ z' _ h =>
      swap23_injective h)]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [hchar]
  rfl

/-- **Q-mode 线模式方程**（§3 经 `swap12`）：
`m·(q·a₁/N) = dOfQ Y s`、`d < m`、
`2 ≤ d → m = r`。线立方 full `q`（B1：PQ 型
smaller 轴 `q` 时），`hoff` 为 Q 单模式 off-line
实际消失。 -/
theorem q_mode_line_of_offline {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (hα0 : 0 < (q : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card)
    (hα1 : (q : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card < 1)
    {a b s : ℕ} (hs0 : 0 < s) (hs_lt : s < q)
    (hcube_card_line : ∀ c ∈ lineLabels X a b,
      (cube X a b c).card = q)
    (hoff : ∀ c ∈ lineLabels X a b, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b) →
      SquareBatch2B.proj X (armQs Y s)
        (modeVecQ X a b c s) x = 0)
    (hline : (lineLabels X a b).Nonempty) :
    ((lineLabels X a b).card : ℚ) *
        ((q : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 1 /
          X.card) = dOfQ Y s ∧
      dOfQ Y s < (lineLabels X a b).card ∧
      (2 ≤ dOfQ Y s → (lineLabels X a b).card = r) := by
  classical
  -- aCount 沿 swap12：新 a₀ = 旧 a₁
  have haCount : SquareStar.aCount
        ((Y.image SquareBatch77B1.swap12).image
          SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    have h1 : (armPs (Y.image SquareBatch77B1.swap12) 1).card =
        (armQs Y 1).card := by
      rw [SquareBatch77B1.armPs_image_swap12,
        Finset.card_image_of_injective _
          SquareBatch77B1.swap12_injective]
    calc SquareStar.aCount
          ((Y.image SquareBatch77B1.swap12).image
            SquareStar.ePt) 0
        = (armPs (Y.image SquareBatch77B1.swap12) 1).card := by
          unfold SquareStar.aCount
          have hcell :=
            SquareBatch77B1.cellCount_zero_eq_armPs_card
              (p := q) (q := p) (r := r)
              (Y := Y.image SquareBatch77B1.swap12) (s := 1)
              (by norm_num) hq.one_lt
          rw [show ((1 : ℕ) : ZMod q) = 1 by simp] at hcell
          exact hcell
      _ = (armQs Y 1).card := h1
      _ = SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
          SquareBatch77B1.armQs_card_eq_aCount huni1
            (by norm_num) hq.one_lt
  have huni_sw : SquareStar.Uniform
      ((Y.image SquareBatch77B1.swap12).image
        SquareStar.ePt) 0 := by
    intro t ht
    have htval : 0 < t.val := ZMod.val_pos.mpr ht
    have htlt : t.val < q := ZMod.val_lt t
    have hcell : SquareStar.cellCount
        ((Y.image SquareBatch77B1.swap12).image
          SquareStar.ePt) 0 t =
        (armQs Y t.val).card := by
      have h := SquareBatch77B1.cellCount_zero_eq_armPs_card
        (Y := Y.image SquareBatch77B1.swap12) htval htlt
      rw [SquareBatch77B1.armPs_image_swap12,
        Finset.card_image_of_injective _
          SquareBatch77B1.swap12_injective] at h
      rw [← h]
      congr 2
      exact (ZMod.natCast_zmod_val t).symm
    rw [hcell, SquareBatch77B1.armQs_card_eq_aCount huni1
      htval htlt, haCount]
  have hcardX : (X.image SquareBatch77B1.swap12).card =
      X.card :=
    Finset.card_image_of_injective _
      SquareBatch77B1.swap12_injective
  have h := p_mode_line_of_offline (p := q) (q := p) (r := r)
    (X := X.image SquareBatch77B1.swap12)
    (Y := Y.image SquareBatch77B1.swap12)
    (a := b) (b := a) (s := s)
    hq hr (SquareBatch77B1.spectralPair_swap12 hs) huni_sw
    (by rw [haCount, hcardX]; exact hα0)
    (by rw [haCount, hcardX]; exact hα1)
    hs0 hs_lt
    (by
      intro c hc
      rw [SquareBatch77B1.lineLabels_image_swap12] at hc
      rw [SquareBatch77B1.cube_image_swap12,
        Finset.card_image_of_injective _
          SquareBatch77B1.swap12_injective]
      exact hcube_card_line c hc)
    (by
      intro c hc x' hx' hline'
      rw [SquareBatch77B1.lineLabels_image_swap12] at hc
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hx'
      have hmode : modeVec (X.image SquareBatch77B1.swap12)
            b a c s =
          fun y => modeVecQ X a b c s
            (SquareBatch77B1.swap12 y) := by
        funext y
        obtain ⟨x0, rfl⟩ : ∃ x0, y =
            SquareBatch77B1.swap12 x0 :=
          ⟨SquareBatch77B1.swap12 y, rfl⟩
        unfold modeVec modeVecQ
        show (if SquareBatch77B1.swap12 x0 ∈
              cube (X.image SquareBatch77B1.swap12) b a c then
            (ZMod.stdAddChar (1 : ZMod q)) ^
              (s * topP (SquareBatch77B1.swap12 x0)) else 0) =
          if x0 ∈ cube X a b c then
            (ZMod.stdAddChar (1 : ZMod q)) ^ (s * topQ x0)
          else 0
        rw [SquareBatch77B1.cube_image_swap12]
        by_cases hx0 : x0 ∈ cube X a b c
        · rw [if_pos (Finset.mem_image.mpr ⟨x0, hx0, rfl⟩),
            if_pos hx0, SquareBatch77B1.topP_swap12]
        · have hnot : SquareBatch77B1.swap12 x0 ∉
              (cube X a b c).image SquareBatch77B1.swap12 := by
            intro hmem
            obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
            exact hx0
              (SquareBatch77B1.swap12_injective hEq ▸ hx1)
          rw [if_neg hnot, if_neg hx0]
      rw [hmode, SquareBatch77B1.armPs_image_swap12,
        proj_image_swap12]
      apply hoff c hc x hxX
      intro hcon
      apply hline'
      rw [SquareBatch77B1.lowP_swap12,
        SquareBatch77B1.lowQ_swap12]
      exact ⟨hcon.2, hcon.1⟩)
    (by
      rw [SquareBatch77B1.lineLabels_image_swap12]
      exact hline)
  rw [SquareBatch77B1.lineLabels_image_swap12,
    SquareBatch77B1.dOf_image_swap12, haCount, hcardX] at h
  exact h

/-- **P-mode 变 Q 线模式方程**（§3 经 `swap23`，
common-middle `mB/dB` 支）：`mB·(p·a₀/N) = dOfPQ
Y s`、`dB < mB`、`2 ≤ dB → mB = q`。线立方
（固定 `(a,c)` 变 `b`）full `p`（B1：PR 型
smaller 轴 `p` 时），`hoff` 为 P 单模式 off-line
（`¬(lowP = a ∧ lowR = c)`）实际消失。 -/
theorem p_mode_qline_of_offline {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime)
    (hs : IsSpectralPair X Y)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (hα0 : 0 < (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
    (hα1 : (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card < 1)
    {a c s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hcube_card_line : ∀ b ∈ lineLabelsQ X a c,
      (cube X a b c).card = p)
    (hoff : ∀ b ∈ lineLabelsQ X a c, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowR x = c) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    (hline : (lineLabelsQ X a c).Nonempty) :
    ((lineLabelsQ X a c).card : ℚ) *
        ((p : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          X.card) = dOfPQ Y s ∧
      dOfPQ Y s < (lineLabelsQ X a c).card ∧
      (2 ≤ dOfPQ Y s → (lineLabelsQ X a c).card = q) := by
  classical
  have hlabels : lineLabels (X.image swap23) a c =
      lineLabelsQ X a c := by
    ext b
    simp only [lineLabels, lineLabelsQ, Finset.mem_filter,
      Finset.mem_range, SquareBatch76B1.cube_image_swap23]
    constructor
    · rintro ⟨hb, ⟨y, hy⟩⟩
      obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hy
      exact ⟨hb, x, hx⟩
    · rintro ⟨hb, ⟨x, hx⟩⟩
      exact ⟨hb, swap23 x,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have harmPs_sw : armPs (Y.image swap23) s =
      (armPs Y s).image swap23 := by
    ext y
    constructor
    · intro hy
      simp only [armPs, armP, Finset.mem_filter] at hy
      obtain ⟨⟨hyY, hyQ, hyR, hyP⟩, hys⟩ := hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyY
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      simp only [armPs, armP, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23] at hyQ hyR hyP hys ⊢
      exact ⟨⟨hx, hyR, hyQ, hyP⟩, hys⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simp only [armPs, armP, Finset.mem_filter] at hx
      obtain ⟨⟨hxY, hxQ, hxR, hxP⟩, hxs⟩ := hx
      simp only [armPs, armP, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23]
      exact ⟨⟨Finset.mem_image.mpr ⟨x, hxY, rfl⟩,
        hxR, hxQ, hxP⟩, hxs⟩
  have hdOf : dOf (Y.image swap23) s = dOfPQ Y s := by
    unfold dOf dOfPQ
    have hcomp : (topR : Sq p r q → ℕ) ∘
          (swap23 : Sq p q r → Sq p r q) = topQ :=
      funext fun x => SquareBatch76B1.topR_swap23 x
    rw [harmPs_sw, Finset.image_image, hcomp]
  have hcardX : (X.image swap23).card = X.card :=
    Finset.card_image_of_injective _ swap23_injective
  have haCount : SquareStar.aCount
        ((Y.image swap23).image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch77B3.aCount_image_swap23_zero hp.one_lt Y
  have h := p_mode_line_of_offline (p := p) (q := r) (r := q)
    (X := X.image swap23) (Y := Y.image swap23)
    (a := a) (b := c) (s := s)
    hp hq (spectralPair_swap23 hs)
    (SquareBatch77B3.uniform_image_swap23_zero hp.one_lt
      huni0)
    (by rw [haCount, hcardX]; exact hα0)
    (by rw [haCount, hcardX]; exact hα1)
    hs0 hs_lt
    (by
      intro b hb
      rw [hlabels] at hb
      rw [SquareBatch76B1.cube_image_swap23,
        Finset.card_image_of_injective _ swap23_injective]
      exact hcube_card_line b hb)
    (by
      intro b hb x' hx' hline'
      rw [hlabels] at hb
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hx'
      have hmode : modeVec (X.image swap23) a c b s =
          fun y => modeVec X a b c s (swap23 y) := by
        funext y
        obtain ⟨x0, rfl⟩ : ∃ x0, y = swap23 x0 :=
          ⟨swap23 y, rfl⟩
        unfold modeVec
        show (if swap23 x0 ∈ cube (X.image swap23) a c b then
            (ZMod.stdAddChar (1 : ZMod p)) ^
              (s * topP (swap23 x0)) else 0) =
          if x0 ∈ cube X a b c then
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x0)
          else 0
        rw [SquareBatch76B1.cube_image_swap23]
        by_cases hx0 : x0 ∈ cube X a b c
        · rw [if_pos (Finset.mem_image.mpr ⟨x0, hx0, rfl⟩),
            if_pos hx0, SquareBatch76B1.topP_swap23]
        · have hnot : swap23 x0 ∉
              (cube X a b c).image swap23 := by
            intro hmem
            obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
            exact hx0 (swap23_injective hEq ▸ hx1)
          rw [if_neg hnot, if_neg hx0]
      rw [hmode, harmPs_sw, proj_image_swap23]
      apply hoff b hb x hxX
      intro hcon
      apply hline'
      rw [SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23]
      exact hcon)
    (by rw [hlabels]; exact hline)
  rw [hlabels, hdOf, haCount, hcardX] at h
  exact h


/-! ## §5 off-line 逐点消失的已闭情形 + Q-mode root C

P-mode 线 off-line 点 `x`（源立方 `(a,b,c)` full
`p`）：`lowP x ≠ a`（本轴保留）与 `lowQ/lowR` 双异
（≥2 轴 offblock）entry 级消失；同 `(a,c)` 异 `b`
且对端立方 PQ 型（topQ 单射、card `p < q`）时
incoming `λ_Q` 逐点消失（63B4）。余下同 `(a,c)`
异 `b` 对端 PR 型为跨型聚合块的反向（§2 只闭
PR→PQ 向），登记为精确残余（文末），不硬上。
Q-mode root C 与跨型 R 边 Q 单模式消失经
`swap12` 搬运 §1/§2。 -/

/-- entry 在源立方上逐点零 ⇒ 聚合 applyVec 零。 -/
theorem applyVec_eq_zero_of_entry_cube
    {X A : Finset (Sq p q r)} {a b c s : ℕ} {x : Sq p q r}
    (hentry : ∀ z ∈ cube X a b c,
      SquareBatch58B2.entry X A x z = 0) :
    applyVec X A (modeVec X a b c s) x = 0 := by
  classical
  unfold applyVec
  apply Finset.sum_eq_zero
  intro z hzX
  by_cases hzC : z ∈ cube X a b c
  · rw [hentry z hzC, zero_mul]
  · rw [modeVec_supp hzX hzC, mul_zero]

/-- **P-mode off-line 已闭情形**：源立方 full `p`、
`cP = 0`，`x ∈ X` 满足 `lowP x ≠ a` 或
`lowQ x ≠ b ∧ lowR x ≠ c` ⇒ 单模式投影零。 -/
theorem proj_armPs_modeVec_eq_zero_offline_entry
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    {a b c s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    {x : Sq p q r} (hxX : x ∈ X)
    (hoff : lowP x ≠ a ∨ (lowQ x ≠ b ∧ lowR x ≠ c)) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  apply proj_armPs_modeVec_eq_zero_of_aggregate hp hcP0
    hs0 hs_lt himg hcard
  apply applyVec_eq_zero_of_entry_cube
  intro z hz
  obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hz
  rcases hoff with hP | ⟨hQ, hR⟩
  · exact hblocks.hoffA x hxX z hzX (by rw [hzP]; exact hP)
  · exact SquareBatch63B4.entry_A_eq_zero_of_gh_ne hs hblocks
      hxX hzX (by rw [hzQ]; exact hQ) (by rw [hzR]; exact hR)

/-- **P-mode 同型 Q 边邻立方消失（incoming）**：
源立方 full `p`，对端立方 `(a,b',c)`（`b' ≠ b`）
topQ 单射且 card `p < q`（B1：PQ 型 smaller 轴
`p` 时）⇒ 单模式投影在对端任一点零。`λ_Q` 分子
`(q-p)a₁ + p·|cQ| > 0`。 -/
theorem proj_armPs_modeVec_eq_zero_incoming_Qedge
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hpq_lt : p < q)
    {a b b' c s : ℕ} (hb' : b' ≠ b) (hs0 : 0 < s)
    (hs_lt : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    (hsrc_injQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    {x : Sq p q r} (hx : x ∈ cube X a b' c) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx
  have hlam : ((q : ℂ) - (cube X a b c).card) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      (cube X a b c).card * cQ.card ≠ 0 := by
    rw [hcard]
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
  have hentry := SquareBatch63B4.incoming_P_eq_zero_of_lambdaQ_ne
    hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1
    hxX hxP hxR (by rw [hxQ]; exact hb')
    hsrc_injQ hlam
  apply proj_armPs_modeVec_eq_zero_of_aggregate hp hcP0
    hs0 hs_lt himg hcard
  classical
  unfold applyVec
  rw [← Finset.sum_subset (Finset.filter_subset _ _)
    (s₁ := cube X a b c)
    (fun z hzX hzC => by rw [modeVec_supp hzX hzC, mul_zero])]
  apply Finset.sum_eq_zero
  intro z hz
  have hzX : z ∈ X := (SquareBatch62B4.lows_of_mem_cube hz).1
  have hxz : SquareBatch58B2.entry X (absP Y cP) x z = 0 := by
    have h := SquareBatch58B2.entry_hermitian
      (A := absP Y cP) hxX hzX
    rw [hentry z hz] at h
    simpa using h
  rw [hxz, zero_mul]

/-- **Q-mode root C**：`cQ = 0`、源立方 full `q`
（topQ 像 `= range q`、card `q`）时 Q 单模式投影
= 聚合 `absQ` 投影逐点相等，对端无假设。
经 `swap12` 搬运 §1。 -/
theorem proj_armQs_modeVecQ_eq_applyVec_absQ
    {X Y cQ : Finset (Sq p q r)}
    (hq : q.Prime) (hcQ0 : cQ.card = 0)
    {a b c s : ℕ} (hs0 : 0 < s) (hs : s < q)
    (himg : (cube X a b c).image topQ = Finset.range q)
    (hcard : (cube X a b c).card = q) (x : Sq p q r) :
    SquareBatch2B.proj X (armQs Y s) (modeVecQ X a b c s) x =
      applyVec X (absQ Y cQ) (modeVecQ X a b c s) x := by
  classical
  -- 在 swap12 坐标用 §1，再搬回
  have himg' : (cube (X.image SquareBatch77B1.swap12) b a c).image
        topP = Finset.range q := by
    rw [SquareBatch77B1.cube_image_swap12, Finset.image_image]
    have hcomp : (topP : Sq q p r → ℕ) ∘
          (SquareBatch77B1.swap12 : Sq p q r → Sq q p r) = topQ :=
      funext fun y => SquareBatch77B1.topP_swap12 y
    rw [hcomp]
    exact himg
  have hcard' : (cube (X.image SquareBatch77B1.swap12) b a c).card =
      q := by
    rw [SquareBatch77B1.cube_image_swap12,
      Finset.card_image_of_injective _
        SquareBatch77B1.swap12_injective]
    exact hcard
  have hmode : modeVec (X.image SquareBatch77B1.swap12) b a c s =
      fun y => modeVecQ X a b c s (SquareBatch77B1.swap12 y) := by
    funext y
    obtain ⟨x0, rfl⟩ : ∃ x0, y = SquareBatch77B1.swap12 x0 :=
      ⟨SquareBatch77B1.swap12 y, rfl⟩
    unfold modeVec modeVecQ
    show (if SquareBatch77B1.swap12 x0 ∈
          cube (X.image SquareBatch77B1.swap12) b a c then
        (ZMod.stdAddChar (1 : ZMod q)) ^
          (s * topP (SquareBatch77B1.swap12 x0)) else 0) =
      if x0 ∈ cube X a b c then
        (ZMod.stdAddChar (1 : ZMod q)) ^ (s * topQ x0) else 0
    rw [SquareBatch77B1.cube_image_swap12]
    by_cases hx0 : x0 ∈ cube X a b c
    · rw [if_pos (Finset.mem_image.mpr ⟨x0, hx0, rfl⟩),
        if_pos hx0, SquareBatch77B1.topP_swap12]
    · have hnot : SquareBatch77B1.swap12 x0 ∉
          (cube X a b c).image SquareBatch77B1.swap12 := by
        intro hmem
        obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
        exact hx0 (SquareBatch77B1.swap12_injective hEq ▸ hx1)
      rw [if_neg hnot, if_neg hx0]
  have habsQ : absQ Y cQ = (absP (Y.image SquareBatch77B1.swap12)
      (cQ.image SquareBatch77B1.swap12)).image
        SquareBatch77B1.swap12 := by
    unfold absP absQ
    rw [Finset.image_union]
    congr 1
    · ext y
      constructor
      · intro hy
        simp only [armQ, Finset.mem_filter] at hy
        obtain ⟨hyY, hyP, hyR, hyQ⟩ := hy
        refine Finset.mem_image.mpr
          ⟨SquareBatch77B1.swap12 y, ?_, rfl⟩
        simp only [armP, Finset.mem_filter,
          SquareBatch77B1.lowP_swap12, SquareBatch77B1.lowQ_swap12,
          SquareBatch77B1.lowR_swap12]
        exact ⟨Finset.mem_image.mpr ⟨y, hyY, rfl⟩, hyP, hyR, hyQ⟩
      · intro hy
        obtain ⟨y', hy', hEq⟩ := Finset.mem_image.mp hy
        simp only [armP, Finset.mem_filter] at hy'
        obtain ⟨hy'Y, hy'Q, hy'R, hy'P⟩ := hy'
        obtain ⟨x1, hx1, hEq1⟩ := Finset.mem_image.mp hy'Y
        have hy_eq : y = x1 := by
          rw [← hEq, ← hEq1]
          obtain ⟨u, v, w⟩ := x1
          rfl
        rw [hy_eq]
        rw [← hEq1] at hy'Q hy'R hy'P
        simp only [SquareBatch77B1.lowP_swap12,
          SquareBatch77B1.lowQ_swap12,
          SquareBatch77B1.lowR_swap12] at hy'Q hy'R hy'P
        simp only [armQ, Finset.mem_filter]
        exact ⟨hx1, hy'Q, hy'R, hy'P⟩
    · rw [Finset.image_image]
      have hid : (SquareBatch77B1.swap12 :
            Sq q p r → Sq p q r) ∘
          (SquareBatch77B1.swap12 : Sq p q r → Sq q p r) =
          id := funext fun y => by
        obtain ⟨u, v, w⟩ := y
        rfl
      rw [hid, Finset.image_id]
  have hcQ0' : (cQ.image SquareBatch77B1.swap12).card = 0 := by
    rw [Finset.card_image_of_injective _
      SquareBatch77B1.swap12_injective]
    exact hcQ0
  have h := proj_armPs_modeVec_eq_applyVec_absP
    (X := X.image SquareBatch77B1.swap12)
    (Y := Y.image SquareBatch77B1.swap12)
    (cP := cQ.image SquareBatch77B1.swap12)
    hq hcQ0' hs0 hs himg' hcard' (SquareBatch77B1.swap12 x)
  rw [hmode, SquareBatch77B1.armPs_image_swap12,
    proj_image_swap12] at h
  rw [h]
  have habsP' : absP (Y.image SquareBatch77B1.swap12)
        (cQ.image SquareBatch77B1.swap12) =
      (absQ Y cQ).image SquareBatch77B1.swap12 := by
    rw [habsQ, Finset.image_image]
    have hid : (SquareBatch77B1.swap12 :
          Sq p q r → Sq q p r) ∘
        (SquareBatch77B1.swap12 : Sq q p r → Sq p q r) =
        id := funext fun y => by
      obtain ⟨u, v, w⟩ := y
      rfl
    rw [hid, Finset.image_id]
  unfold applyVec
  rw [Finset.sum_image (fun z _ z' _ hEq =>
    SquareBatch77B1.swap12_injective hEq)]
  apply Finset.sum_congr rfl
  intro z _
  have hentry : SquareBatch58B2.entry
        (X.image SquareBatch77B1.swap12)
        (absP (Y.image SquareBatch77B1.swap12)
          (cQ.image SquareBatch77B1.swap12))
        (SquareBatch77B1.swap12 x) (SquareBatch77B1.swap12 z) =
      SquareBatch58B2.entry X (absQ Y cQ) x z := by
    by_cases hzX : z ∈ X
    · rw [SquareBatch58B2.entry_formula
          (Finset.mem_image.mpr ⟨z, hzX, rfl⟩),
        SquareBatch58B2.entry_formula hzX, habsP',
        Finset.sum_image (fun y _ y' _ hEq =>
          SquareBatch77B1.swap12_injective hEq),
        Finset.card_image_of_injective _
          SquareBatch77B1.swap12_injective]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [SquareBatch77B1.productChar_swap12,
        SquareBatch77B1.productChar_swap12]
    · have hzX' : SquareBatch77B1.swap12 z ∉
          X.image SquareBatch77B1.swap12 := by
        intro hmem
        obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
        exact hzX (SquareBatch77B1.swap12_injective hEq ▸ hx1)
      unfold SquareBatch58B2.entry SquareBatch2B.proj
        SquareBatch2B.ind
      simp [hzX, hzX']
  rw [hentry]
  rfl

/-- **跨型 R 边 Q 单模式消失**：PQ full-q 立方
modeVecQ 在 PR 邻立方（同 `a,b`、异 `c`，不假设
full）处 Q 单模式投影零（76B3 cross_Redge 的
`absQ` 分量 + Q root C，`cQ = 0`）。 -/
theorem proj_armQs_modeVecQ_eq_zero_cross_Redge
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcQ0 : cQ.card = 0)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c c' s : ℕ} (hc' : c' ≠ c) (hs0 : 0 < s)
    (hs_lt : s < q)
    (hsrc_img : (cube X a b c').image topQ = Finset.range q)
    (hsrc_card : (cube X a b c').card = q)
    (hsrc_constR : ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
      topR u = topR v)
    (hsrc_injP : ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
      topP u = topP v → u = v)
    (hdst_injP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hdst_injR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hdst_card : 2 ≤ (cube X a b c).card)
    {x : Sq p q r} (hx : x ∈ cube X a b c) :
    SquareBatch2B.proj X (armQs Y s)
        (modeVecQ X a b c' s) x = 0 := by
  classical
  have hsum : ∑ z ∈ cube X a b c', modeVecQ X a b c' s z = 0 := by
    -- 经 swap12 化为 modeVec 零和
    have h := modeVec_sum_eq_zero (p := q) (q := p) (r := r)
      (X := X.image SquareBatch77B1.swap12) hq hs0 hs_lt
      (by
        rw [SquareBatch77B1.cube_image_swap12, Finset.image_image]
        have hcomp : (topP : Sq q p r → ℕ) ∘
              (SquareBatch77B1.swap12 : Sq p q r → Sq q p r) =
            topQ :=
          funext fun y => SquareBatch77B1.topP_swap12 y
        rw [hcomp]; exact hsrc_img)
      (by
        rw [SquareBatch77B1.cube_image_swap12,
          Finset.card_image_of_injective _
            SquareBatch77B1.swap12_injective]
        exact hsrc_card)
    rw [SquareBatch77B1.cube_image_swap12,
      Finset.sum_image (fun z _ z' _ hEq =>
        SquareBatch77B1.swap12_injective hEq)] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro z hz
    unfold modeVec modeVecQ
    rw [if_pos hz, if_pos (by
      rw [SquareBatch77B1.cube_image_swap12]
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩),
      SquareBatch77B1.topP_swap12]
  have hagg := (SquareBatch76B3.cross_Redge_applyVec_eq_zero
    hp hq hr hpq hpr hqr hs hY habs huni2 harmR ha2 hc'
    hdst_injP hdst_injR hdst_card hsrc_injP
    (by rw [hsrc_card]; exact hq.two_le) hsrc_constR
    (fun t _ htC => by unfold modeVecQ; simp [htC])
    hsum hx).2
  rw [proj_armQs_modeVecQ_eq_applyVec_absQ hq hcQ0 hs0 hs_lt
    hsrc_img hsrc_card x]
  exact hagg


/-! ## §6 common-middle 组装（B1 真消费）

Q-mode off-line 全闭：源 PQ 立方 full `q`
（`q < p`），off-line 点或 `lowQ` 异（本轴保留）、
或 `lowP/lowR` 双异（≥2 轴）、或同 `(b,c)` 异
`a`（incoming `λ_P`，分子 `(p-q)a₀+q|cP|>0`，
源立方 topP 单射由 B1）。P-mode 变 Q 线 off-line
余同 `(a,b)` 异 `c` 对端 PQ 型一情形（incoming
`λ_R` 镜像未备 + 跨型反向），以显式 `hoffP`
输入登记。线立方 card（palette 线型不变）亦
显式输入。 -/

/-- **Q-mode off-line 全闭**（common-middle
`q < p`）：源立方 card `q`、topP/topQ 单射、
`cQ = 0` ⇒ Q 单模式在一切 off-line 点消失。 -/
theorem proj_armQs_modeVecQ_eq_zero_offline
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcQ0 : cQ.card = 0)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (hqp_lt : q < p)
    {a b c s : ℕ} (hs0 : 0 < s) (hs_lt : s < q)
    (hcard : (cube X a b c).card = q)
    (hinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hinjQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    {x : Sq p q r} (hxX : x ∈ X)
    (hoff : ¬ (lowP x = a ∧ lowQ x = b)) :
    SquareBatch2B.proj X (armQs Y s)
        (modeVecQ X a b c s) x = 0 := by
  classical
  have himg : (cube X a b c).image topQ = Finset.range q := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp ht
      simp only [Finset.mem_range]
      unfold topQ
      apply Nat.div_lt_of_lt_mul
      have h : z.2.1.val < q ^ 2 := ZMod.val_lt _
      nlinarith [h]
    · rw [Finset.card_range, Finset.card_image_of_injOn
        (fun u hu v hv h => hinjQ u hu v hv h), hcard]
  rw [proj_armQs_modeVecQ_eq_applyVec_absQ hq hcQ0 hs0 hs_lt
    himg hcard x]
  have hblocks := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habs
  unfold applyVec
  rw [← Finset.sum_subset (Finset.filter_subset _ _)
    (s₁ := cube X a b c)
    (fun z hzX hzC => by
      unfold modeVecQ; simp [hzC])]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hz
  have hentry : SquareBatch58B2.entry X (absQ Y cQ) x z = 0 := by
    by_cases hQ : lowQ x = b
    · have hP : lowP x ≠ a := fun h => hoff ⟨h, hQ⟩
      by_cases hR : lowR x = c
      · -- incoming λ_P：entry absQ w x = 0（w ∈ 源立方）
        have hlam : ((p : ℂ) - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            (cube X a b c).card * cP.card ≠ 0 := by
          rw [hcard]
          have hpos : 0 < (p - q) *
                SquareStar.aCount (Y.image SquareStar.ePt) 0 +
              q * cP.card :=
            Nat.add_pos_left
              (Nat.mul_pos (Nat.sub_pos_of_lt hqp_lt) ha0) _
          have hcast : ((p : ℂ) - q) *
                SquareStar.aCount (Y.image SquareStar.ePt) 0 +
              q * cP.card =
              (((p - q) *
                  SquareStar.aCount (Y.image SquareStar.ePt) 0 +
                q * cP.card : ℕ) : ℂ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub hqp_lt.le]
          rw [hcast]
          exact_mod_cast hpos.ne'
        have hentry' :=
          SquareBatch63B4.incoming_Q_eq_zero_of_lambdaP_ne
            hp hq hr hpq hpr hqr hs hY habs huni0 harmP ha0
            hxX hQ hR hP hinjP hlam z hz
        have h := SquareBatch58B2.entry_hermitian
          (A := absQ Y cQ) hxX hzX
        rw [hentry'] at h
        simpa using h
      · exact hblocks.entry_B_eq_zero_of_fh_ne hs
          hxX hzX (by rw [hzP]; exact hP) (by rw [hzR]; exact hR)
    · exact hblocks.hoffB x hxX z hzX (by rw [hzQ]; exact hQ)
  rw [hentry, zero_mul]


/-- **common-middle branch4 组装**（`q < p < r`）：
B1 `commonP_cubes_full78` 真消费（形状/full/中心零）
+ mask01 + Q-mode 线方程（hoff 全闭 §6.1）+
P-mode 变 Q 线方程（`hoffP` 显式输入）⇒ hB3P
branch4 数值包逐字。线立方 card 为 palette 线型
不变的实际结论，显式输入。 -/
theorem middle_branch78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    (hqp : q < p) (hpr : p < r)
    {a b a' c' : ℕ}
    (hlineQ : (lineLabels X a b).Nonempty)
    (hlineQ_card : ∀ c ∈ lineLabels X a b,
      (cube X a b c).card = q)
    (hlineP : (lineLabelsQ X a' c').Nonempty)
    (hlineP_card : ∀ b' ∈ lineLabelsQ X a' c',
      (cube X a' b' c').card = p)
    (hoffP : ∀ b' ∈ lineLabelsQ X a' c', ∀ x ∈ X,
      ¬ (lowP x = a' ∧ lowR x = c') →
      SquareBatch2B.proj X (armPs Y 1)
        (modeVec X a' b' c' 1) x = 0) :
    ∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
      0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
      0 < dB ∧ 0 < dC ∧
      X.card * dC = mC *
        (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
      X.card * dB = mB *
        (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
      (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
      r ≤ (centerCube Y).card := by
  classical
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr_ne, hqr, hs, -, hY, -, -, -,
    -, hcenter⟩ := hhyps'
  obtain ⟨cP, cQ, cR, habs, hcube⟩ :=
    SquareBatch78B1.commonP_cubes_full78 hhyps h01 h02 hnot12
  obtain ⟨huni0, huni1, harmP, harmQ, hmask⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr_ne
      hqr hs hY h01
  have ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have hNpos : 0 < X.card := by
    rw [hmask]
    exact Nat.add_pos_left (Nat.mul_pos hp.pos ha0) _
  -- α 界（mask01）
  have hαP0 : 0 < (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card :=
    div_pos (mul_pos (by exact_mod_cast hp.pos)
      (by exact_mod_cast ha0)) (by exact_mod_cast hNpos)
  have hαP1 : (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card < 1 := by
    rw [div_lt_one (by exact_mod_cast hNpos)]
    have hlt : p * SquareStar.aCount (Y.image SquareStar.ePt) 0 <
        X.card := by
      rw [hmask]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hq.pos ha1)
    exact_mod_cast hlt
  have hαQ0 : 0 < (q : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card :=
    div_pos (mul_pos (by exact_mod_cast hq.pos)
      (by exact_mod_cast ha1)) (by exact_mod_cast hNpos)
  have hαQ1 : (q : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card < 1 := by
    rw [div_lt_one (by exact_mod_cast hNpos)]
    have hlt : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 <
        X.card := by
      rw [hmask, Nat.add_comm]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hp.pos ha0)
    exact_mod_cast hlt
  -- 线立方形状：Q 线立方 PQ 型、cQ = 0；P 线立方 PR 型、cP = 0
  have hshapeQ : ∀ c ∈ lineLabels X a b,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧ cQ.card = 0 := by
    intro c hc
    have hne : (cube X a b c).Nonempty := by
      simp only [lineLabels, Finset.mem_filter] at hc
      exact hc.2
    obtain ⟨-, htype⟩ := hcube a b c hne
    rcases htype with ⟨hinjP, hinjQ, -, -, -, hcQ⟩ |
      ⟨-, -, -, hcardPR, -, -⟩
    · exact ⟨hinjP, hinjQ, hcQ hqp⟩
    · rw [hlineQ_card c hc, min_eq_left hpr.le] at hcardPR
      omega
  have hcQ0 : cQ.card = 0 := by
    obtain ⟨c, hc⟩ := hlineQ
    exact (hshapeQ c hc).2.2
  have hcP0 : cP.card = 0 := by
    obtain ⟨b', hb'⟩ := hlineP
    have hne : (cube X a' b' c').Nonempty := by
      simp only [lineLabelsQ, Finset.mem_filter] at hb'
      exact hb'.2
    obtain ⟨-, htype⟩ := hcube a' b' c' hne
    rcases htype with ⟨-, -, -, hcardPQ, -, -⟩ |
      ⟨-, -, -, -, hcP, -⟩
    · rw [hlineP_card b' hb', min_eq_right hqp.le] at hcardPQ
      omega
    · exact hcP hpr
  -- Q-mode 线方程（hoff 全闭）
  obtain ⟨heqC, -, hselC⟩ := q_mode_line_of_offline hp hq hr hs
    huni1 hαQ0 hαQ1 (by norm_num) hq.one_lt hlineQ_card
    (fun c hc x hxX hoff =>
      proj_armQs_modeVecQ_eq_zero_offline hp hq hr hpq hpr_ne
        hqr hs hY habs hcQ0 huni0 harmP ha0 hqp
        (by norm_num) hq.one_lt (hlineQ_card c hc)
        (hshapeQ c hc).1 (hshapeQ c hc).2.1 hxX hoff)
    hlineQ
  -- P-mode 变 Q 线方程
  obtain ⟨heqB, -, hselB⟩ := p_mode_qline_of_offline hp hq hs
    huni0 hαP0 hαP1 (by norm_num) hp.one_lt hlineP_card hoffP
    hlineP
  refine ⟨(lineLabelsQ X a' c').card, (lineLabels X a b).card,
    dOfPQ Y 1, dOfQ Y 1, hqp, hpr,
    Finset.card_pos.mpr hlineP, Finset.card_pos.mpr hlineQ,
    ?_, ?_, ?_, ?_, ?_, ?_, hselC, hselB, ?_⟩
  · -- mB ≤ q
    calc (lineLabelsQ X a' c').card
        ≤ (Finset.range q).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = q := Finset.card_range q
  · calc (lineLabels X a b).card
        ≤ (Finset.range r).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := Finset.card_range r
  · -- dB > 0
    have hpos : (0 : ℚ) < dOfPQ Y 1 := by
      rw [← heqB]
      exact mul_pos (by exact_mod_cast Finset.card_pos.mpr hlineP)
        hαP0
    exact_mod_cast hpos
  · have hpos : (0 : ℚ) < dOfQ Y 1 := by
      rw [← heqC]
      exact mul_pos (by exact_mod_cast Finset.card_pos.mpr hlineQ)
        hαQ0
    exact_mod_cast hpos
  · -- 迹方程 C（ℚ → ℕ）
    have hq_eq : ((X.card * dOfQ Y 1 : ℕ) : ℚ) =
        (((lineLabels X a b).card *
          (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) :
          ℕ) : ℚ) := by
      push_cast
      field_simp at heqC ⊢
      linarith [heqC]
    exact_mod_cast hq_eq
  · have hq_eq : ((X.card * dOfPQ Y 1 : ℕ) : ℚ) =
        (((lineLabelsQ X a' c').card *
          (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) :
          ℕ) : ℚ) := by
      push_cast
      field_simp at heqB ⊢
      linarith [heqB]
    exact_mod_cast hq_eq
  · exact SquareBatch76B4.le_center_card_of_absR_only hr habs
      (Finset.card_eq_zero.mp hcP0) (Finset.card_eq_zero.mp hcQ0)
      hcenter


/-! ## §7 hB3P 精确归约组装

五支排序分案：common-middle 两支由
`middle_branch78`（branch5 经 `swap23` 镜像）真
导出，输入仅线立方 card（palette 线型）+
`hoffP`（P-mode 变 Q 线 off-line 余情形）；
common-smallest / common-largest 两支以逐字
数值包为显式输入（残余登记见文末，不冒充闭合）。
结论与 77B3 `hB3P` 签名逐字一致。 -/

/-- 对型沿 `swap23`：PQ 型（01）成 PR 型（02）。 -/
theorem pairType02_image_swap23_of_pair01
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType01 X) :
    SquareBatch4C.PairType02 (X.image swap23) := by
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
  refine ⟨swap23 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    swap23 x', Finset.mem_image.mpr ⟨x', hx', rfl⟩,
    h1, h3, h2, ?_⟩
  ext i
  fin_cases i <;>
    simp [SquareBatch2B.mem_topDiffSet,
      SquareBatch76B1.topP_swap23, SquareBatch76B1.topQ_swap23,
      SquareBatch76B1.topR_swap23, hP, hQ, hR]

/-- 对型沿 `swap23`：QR 型（12）保持。 -/
theorem pairType12_image_swap23_of_pair12
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType12 X) :
    SquareBatch4C.PairType12 (X.image swap23) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hQ : topQ x ≠ topQ x' := by
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x ≠ topR x' := by
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hP : topP x = topP x' := by
    by_contra hne
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  refine ⟨swap23 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    swap23 x', Finset.mem_image.mpr ⟨x', hx', rfl⟩,
    h1, h3, h2, ?_⟩
  ext i
  fin_cases i <;>
    simp [SquareBatch2B.mem_topDiffSet,
      SquareBatch76B1.topP_swap23, SquareBatch76B1.topQ_swap23,
      SquareBatch76B1.topR_swap23, hP, hQ, hR]

/-- **hB3P 精确归约**：结论逐字同 77B3 `hB3P`
五支。middle 两支真导出（线输入显式），
smallest/largest 三包显式输入。 -/
theorem hB3P_of_inputs78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    (hsmall : p < q → p < r →
      ∃ m : ℕ, p < q ∧ p < r ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
        X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r)
    (hlargeQ : q < r → r < p →
      q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q)
    (hlargeR : r < q → q < p →
      r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r)
    (hmid1 : q < p → p < r → ∃ a b a' c' : ℕ,
      (lineLabels X a b).Nonempty ∧
      (∀ c ∈ lineLabels X a b, (cube X a b c).card = q) ∧
      (lineLabelsQ X a' c').Nonempty ∧
      (∀ b' ∈ lineLabelsQ X a' c', (cube X a' b' c').card = p) ∧
      (∀ b' ∈ lineLabelsQ X a' c', ∀ x ∈ X,
        ¬ (lowP x = a' ∧ lowR x = c') →
        SquareBatch2B.proj X (armPs Y 1)
          (modeVec X a' b' c' 1) x = 0))
    (hmid2 : r < p → p < q → ∃ a b a' c' : ℕ,
      (lineLabels (X.image swap23) a b).Nonempty ∧
      (∀ c ∈ lineLabels (X.image swap23) a b,
        (cube (X.image swap23) a b c).card = r) ∧
      (lineLabelsQ (X.image swap23) a' c').Nonempty ∧
      (∀ b' ∈ lineLabelsQ (X.image swap23) a' c',
        (cube (X.image swap23) a' b' c').card = p) ∧
      (∀ b' ∈ lineLabelsQ (X.image swap23) a' c',
        ∀ x ∈ X.image swap23,
        ¬ (lowP x = a' ∧ lowR x = c') →
        SquareBatch2B.proj (X.image swap23)
          (armPs (Y.image swap23) 1)
          (modeVec (X.image swap23) a' b' c' 1) x = 0)) :
    (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card) := by
  have hpq : p ≠ q := hhyps.2.2.2.1
  have hpr : p ≠ r := hhyps.2.2.2.2.1
  have hqr : q ≠ r := hhyps.2.2.2.2.2.1
  by_cases h1 : p < q
  · by_cases h2 : p < r
    · exact Or.inl (hsmall h1 h2)
    · -- r < p < q：middle branch5（swap23 镜像）
      have hrp : r < p := by omega
      obtain ⟨a, b, a', c', hlQ, hlQcard, hlP, hlPcard,
        hoffP⟩ := hmid2 hrp h1
      have hnot12' : ¬ SquareBatch4C.PairType12
          (X.image swap23) := by
        intro hbad
        apply hnot12
        have h := pairType12_image_swap23_of_pair12
          (X := X.image swap23) hbad
        rw [Finset.image_image] at h
        have hid : (swap23 : Sq p r q → Sq p q r) ∘
            (swap23 : Sq p q r → Sq p r q) = id :=
          funext fun y => by
            obtain ⟨u, v, w⟩ := y
            rfl
        rwa [hid, Finset.image_id] at h
      have h := middle_branch78 (p := p) (q := r) (r := q)
        (X := X.image swap23) (Y := Y.image swap23)
        (SquareBatch76B1.peeled221Hyps_image_swap23 hhyps)
        (SquareBatch76B1.pairType01_image_swap23_of_pair02 h02)
        (pairType02_image_swap23_of_pair01 h01)
        hnot12' hrp h1 hlQ hlQcard hlP hlPcard hoffP
      rw [Finset.card_image_of_injective _ swap23_injective,
        SquareBatch77B3.aCount_image_swap23_one
          hhyps.2.2.1.one_lt,
        SquareBatch77B3.aCount_image_swap23_zero
          hhyps.1.one_lt,
        SquareBatch76B1.centerCube_image_swap23,
        Finset.card_image_of_injective _ swap23_injective] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · by_cases h2 : q < p
    · by_cases h3 : p < r
      · -- q < p < r：middle branch4
        obtain ⟨a, b, a', c', hlQ, hlQcard, hlP, hlPcard,
          hoffP⟩ := hmid1 h2 h3
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (middle_branch78 hhyps h01 h02 hnot12 h2 h3
            hlQ hlQcard hlP hlPcard hoffP))))
      · -- p 最大：q<r 时 branch2，r<q 时 branch3
        have hrp : r < p :=
          lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm hpr)
        by_cases hqr' : q < r
        · exact Or.inr (Or.inl (hlargeQ hqr' hrp))
        · have hrq : r < q :=
            lt_of_le_of_ne (le_of_not_gt hqr') (Ne.symm hqr)
          exact Or.inr (Or.inr (Or.inl (hlargeR hrq h2)))
    · -- r < q < p：largest branch3
      have hqp : q < p := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hpq)
      by_cases h3 : r < q
      · exact Or.inr (Or.inr (Or.inl (hlargeR h3 hqp)))
      · have hqr' : q < r := by omega
        have hrp : r < p := by omega
        exact Or.inr (Or.inl (hlargeQ hqr' hrp))


/-! ## 回归（真调用）与残余登记 -/

/-- 回归：middle branch4 在 `(p,q,r) = (3,2,5)`
真调用（型 ascription）。 -/
example {X Y : Finset (Sq 3 2 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 3 2 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    {a b a' c' : ℕ}
    (hlineQ : (lineLabels X a b).Nonempty)
    (hlineQ_card : ∀ c ∈ lineLabels X a b,
      (cube X a b c).card = 2)
    (hlineP : (lineLabelsQ X a' c').Nonempty)
    (hlineP_card : ∀ b' ∈ lineLabelsQ X a' c',
      (cube X a' b' c').card = 3)
    (hoffP : ∀ b' ∈ lineLabelsQ X a' c', ∀ x ∈ X,
      ¬ (lowP x = a' ∧ lowR x = c') →
      SquareBatch2B.proj X (armPs Y 1)
        (modeVec X a' b' c' 1) x = 0) :
    ∃ mB mC dB dC : ℕ, 2 < 3 ∧ 3 < 5 ∧
      0 < mB ∧ 0 < mC ∧ mB ≤ 2 ∧ mC ≤ 5 ∧
      0 < dB ∧ 0 < dC ∧
      X.card * dC = mC *
        (2 * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
      X.card * dB = mB *
        (3 * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
      (2 ≤ dC → mC = 5) ∧ (2 ≤ dB → mB = 2) ∧
      5 ≤ (centerCube Y).card :=
  middle_branch78 hhyps h01 h02 hnot12 (by norm_num)
    (by norm_num) hlineQ hlineQ_card hlineP hlineP_card hoffP

/-- 回归：P-mode 线方程签名真调用。 -/
example {X Y : Finset (Sq 2 3 5)}
    (hs : IsSpectralPair X Y)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (hα0 : 0 < (2 : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
    (hα1 : (2 : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card < 1)
    {a b : ℕ}
    (hcube_card_line : ∀ c ∈ lineLabels X a b,
      (cube X a b c).card = 2)
    (hoff : ∀ c ∈ lineLabels X a b, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b) →
      SquareBatch2B.proj X (armPs Y 1)
        (modeVec X a b c 1) x = 0)
    (hline : (lineLabels X a b).Nonempty) :
    ((lineLabels X a b).card : ℚ) *
        ((2 : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          X.card) = dOf Y 1 ∧
      dOf Y 1 < (lineLabels X a b).card ∧
      (2 ≤ dOf Y 1 → (lineLabels X a b).card = 5) :=
  p_mode_line_of_offline (by norm_num) (by norm_num) hs huni0
    hα0 hα1 (by norm_num) (by norm_num) hcube_card_line hoff
    hline

/-!
### 残余登记（精确，不冒充闭合）

* hB3P **未无条件闭合**。`hB3P_of_inputs78` 把它
  精确归约到以下显式输入（结论逐字同 77B3）：
  (i) common-smallest 包 `hsmall`
  （`a₀ = p ∧ N = p²m ∧ 2 ≤ m ≤ min q r`）；
  (ii) common-largest 两包 `hlargeQ/hlargeR`
  （整除 + 纤维界）；
  (iii) common-middle 两向的线数据：线立方 card
  （palette 线型不变的实际结论：Q 线立方全 PQ
  型 card `q`、P 变 Q 线立方全 PR 型 card `p`，
  及 swap23 镜像）与 `hoffP`。
* `hoffP` 的已闭部分：off-line 点 `lowP ≠ a'`
  （本轴保留）、`lowQ/lowR` 双异（≥2 轴）由 §5
  entry 级消失闭；同 `(a',b')` 异 `c'` 对端 PR
  型由 incoming `λ_R` 形（源立方 injR、分子
  `(r-p)a₂ + p|cR| > 0`）应闭，但 63B4 无
  `incoming_P_of_lambdaR` 镜像（只有 P/Q、Q/P、
  R/P、R/Q 四向）；对端 PQ 型为跨型聚合块反向
  （PR 源 → PQ 对端沿 R 边，§2 只闭 PQ→PR 的
  cross_Redge 与 PR→PQ 的 cross_Qedge）。
  此二情形即 `hoffP` 的最小卡点，纸稿 §4-5
  palette 点态不变 + binary 无序交换
  （76B3 `same_PQ_palette_grouping` /
  `same_PQ_binary_swap`、77B3 PR 镜像）是其
  实际源，未在此组装，不硬上。
* 线立方 card 输入的最小卡点同 palette 线型
  不变：B1 只给逐立方 PQ/PR 二分与 card
  `min`，线内型一致性（同型 palette 分组/
  binary swap 排除异型线立方或其耦合零）未组装；
  Q-mode 线若含 PR 立方，其 mode 耦合已由 §5
  跨型消失闭，但线矩阵标签集须改子集版
  （§3 现用全 `lineLabels`）。
* 已真闭：root C 聚合→单模式（P/Q 两轴，一个
  full 端点、对端无 full 假设）、跨型单模式消失
  三向、广义 mode 线 rank=trace 方程 + selector
  （P/Q/P-变-Q 三线，`d_s` 实际标签）、Q-mode
  off-line 全闭、common-middle branch4/5 数值包
  （线输入下，78B1 真消费）。
-/

#check @modeVec_sum_eq_zero
#check @proj_armPs_modeVec_eq_applyVec_absP
#check @proj_armPs_modeVec_eq_zero_cross_Redge
#check @proj_armPs_modeVec_eq_zero_cross_Qedge
#check @proj_modeVec_expand_of_offline
#check @lineMatrix_mul_self_of_offline
#check @p_mode_line_of_offline
#check @q_mode_line_of_offline
#check @p_mode_qline_of_offline
#check @proj_armQs_modeVecQ_eq_applyVec_absQ
#check @proj_armQs_modeVecQ_eq_zero_cross_Redge
#check @proj_armQs_modeVecQ_eq_zero_offline
#check @middle_branch78
#check @hB3P_of_inputs78

#print axioms modeVec_sum_eq_zero
#print axioms proj_armPs_modeVec_eq_applyVec_absP
#print axioms proj_armPs_modeVec_eq_zero_of_aggregate
#print axioms proj_armPs_modeVec_eq_zero_cross_Redge
#print axioms proj_armPs_modeVec_eq_zero_cross_Qedge
#print axioms proj_modeVec_expand_of_offline
#print axioms lineMatrix_mul_self_of_offline
#print axioms p_mode_line_of_offline
#print axioms q_mode_line_of_offline
#print axioms p_mode_qline_of_offline
#print axioms proj_armPs_modeVec_eq_zero_offline_entry
#print axioms proj_armPs_modeVec_eq_zero_incoming_Qedge
#print axioms proj_armQs_modeVecQ_eq_applyVec_absQ
#print axioms proj_armQs_modeVecQ_eq_zero_cross_Redge
#print axioms proj_armQs_modeVecQ_eq_zero_offline
#print axioms middle_branch78
#print axioms hB3P_of_inputs78

end PaqBRC.SquareBatch78C1
