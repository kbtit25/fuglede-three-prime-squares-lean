module

public import PaqBRC.SquareBatch11C
public import PaqBRC.SquareBatch64C2
public import PaqBRC.SquareBatch65C2
public import PaqBRC.SquareBatch75B5

@[expose] public section

/-!
# 三平方 batch75 线 B6：note-221 OneType221Core11 本体

目标原签名 `SquareBatch11C.OneType221Core11`（§2 一型，
结论 `TilesG X ∧ TilesG Y`）。75B5 残余四子步：几何步
（每立方大小 `=E`、中心 `E` 质量零）、`S` 二素数铺砌
Fourier minor 秩步、nonfull 支 `QMQ=-Q/(m-1)` 整数性与
`E=2,m∈{2,3},L=2F` 导出、full 支四情形 `z(f,d)` 图形
识别 + shear 谱避零组装。

## 本文件真证（无条件，不冒充核心闭合）

1. **inactive 块常数性不需 Uniform**（§1）：顶常数立方内
   `entry absD = |absD|/N` 只用 ProjData 行常数 + 对角，
   63B4 版多吃的 inactive 轴 `Uniform`（mask 只给活跃
   两轴，一型数据里没有）由此核销。
2. **平面 λ 矛盾强化形**（§2）：只需 `λ_P(C)≠0` 与
   Q 邻立方 `λ_Q≠0`（P 邻立方 `λ_P` 可为零——`u_P`
   在 P 邻区由本轴 offblock 本就为零，范数/交叉只用
   `u_P`）；镜像形对称。由此 **几何步在 PQ 向完整真证**
   （§3）：`p<q ⇒ cP.card=0 ∧` 每非空立方大小恰 `p`；
   `q<p ⇒ cQ.card=0 ∧` 每非空立方大小恰 `q`；且
   `cP.card=0 ∨ cQ.card=0`。接核心数据（PairType01 +
   hstruct 第一支）得 §4 包：mask、吸收、每立方满
   `topP` 像 / 大小 `=E`、中心 `E` 质量零、`N=E·T`
   （`T` 非空立方数）。
3. **nonfull 整数性本体**（§5）：`QMQ=-Q/(m-1)` 入口形
   ⇒ `E≥3∧m≥3` 不可能（四角差分给整数 `=-1/(m-1)`，
   接 64C2）；`E=2∧m≥2 ⇒ m∈{2,3}`。`L` 算术：
   `F·a_F=2(m-1)L ∧ L∈{1,2,F,2F} ⇒ L∈{F,2F}`，
   连 64C2/65C2 得 `¬F∣a_F` 与奇旁观者删除输入包。
4. **full 支 `L` 四情形算术接线**（§6）：`L∣E·F ⇒
   L∈{1,E,F,EF}`（64C2）+ `L∈{1,E}` 奇旁观者
   `¬F∣N`（65C2）合成为一引理。

未闭合：`OneType221Core11` 本体。最小卡点见文末登记
（PR/QR 向循环搬运、`S` Fourier minor 秩步、nonfull
真实 `M` 导出与删除坐标桥、full 支 `z(f,d)` 识别与
shear 谱避零）。无新 supply Prop、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B6

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks entry_union_disjoint entry_empty lows_of_mem_cube)
open PaqBRC.SquareBatch63B4 (cubeVec)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 inactive 块常数性：不需 Uniform -/

/-- **R 块立方内常数（无 Uniform 版）**：同低位、顶 R
相等时 `entry absR x w = |absR|/N`。臂部走 ProjData
行常数（`proj_armR_eq_of_topR_eq` 经 `projData11_of_hyps`）
化到对角 `entry_diag`，中心部走
`entry_center_subset_const` 化到对角；全程不需
`Uniform _ 2`（63B4 `entry_absR_cube_const` 的
`huni` 只在顶 R 不等支被消费，平面立方顶 R 恒定
不用那支）。 -/
theorem entry_absR_cube_const75 {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcR : cR ⊆ centerCube Y)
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
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq
    hpr hqr hs hY.1
  have harm_entry : entry X (armR Y) x w =
      ((armR Y).card : ℂ) / (X.card : ℂ) := by
    have hrow := hproj.2.2.2.2.2.2.1 (SquareBatch2B.ind {w}) x w
      (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
      (hxR.trans hwR.symm) hconst
    show SquareBatch2B.proj X (armR Y) (SquareBatch2B.ind {w}) x = _
    rw [hrow]
    exact SquareBatch58B2.entry_diag hwX
  have hc_entry : entry X cR x w = (cR.card : ℂ) / X.card := by
    rw [SquareBatch62B4.entry_center_subset_const hcR
      (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
      (hxR.trans hwR.symm)]
    exact SquareBatch58B2.entry_diag hwX
  show entry X (armR Y ∪ cR) x w = _
  rw [entry_union_disjoint hdisj, harm_entry, hc_entry,
    SquareBatch63B4.card_absR hcR]
  push_cast
  ring

/-- **P 块立方内常数（无 Uniform 版）**：同低位、顶 P
相等时 `entry absP x w = |absP|/N`（PR 向 inactive
轴用）。 -/
theorem entry_absP_cube_const75 {X Y cP : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcP : cP ⊆ centerCube Y)
    {a b c : ℕ} {x w : Sq p q r}
    (hx : x ∈ cube X a b c) (hw : w ∈ cube X a b c)
    (hconst : topP x = topP w) :
    entry X (absP Y cP) x w =
      ((absP Y cP).card : ℂ) / (X.card : ℂ) := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
  have hdisj : Disjoint (armP Y) cP :=
    Disjoint.mono (le_refl _) hcP
      SquareBatch11C.disjoint_center_armP.symm
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq
    hpr hqr hs hY.1
  have harm_entry : entry X (armP Y) x w =
      ((armP Y).card : ℂ) / (X.card : ℂ) := by
    have hrow := hproj.2.2.2.2.1 (SquareBatch2B.ind {w}) x w
      (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
      (hxR.trans hwR.symm) hconst
    show SquareBatch2B.proj X (armP Y) (SquareBatch2B.ind {w}) x = _
    rw [hrow]
    exact SquareBatch58B2.entry_diag hwX
  have hc_entry : entry X cP x w = (cP.card : ℂ) / X.card := by
    rw [SquareBatch62B4.entry_center_subset_const hcP
      (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
      (hxR.trans hwR.symm)]
    exact SquareBatch58B2.entry_diag hwX
  show entry X (armP Y ∪ cP) x w = _
  rw [entry_union_disjoint hdisj, harm_entry, hc_entry,
    SquareBatch63B4.card_absP hcP]
  push_cast
  ring

/-- **Q 块立方内常数（无 Uniform 版）**：同低位、顶 Q
相等时 `entry absQ x w = |absQ|/N`（QR 向 inactive
轴用）。 -/
theorem entry_absQ_cube_const75 {X Y cQ : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcQ : cQ ⊆ centerCube Y)
    {a b c : ℕ} {x w : Sq p q r}
    (hx : x ∈ cube X a b c) (hw : w ∈ cube X a b c)
    (hconst : topQ x = topQ w) :
    entry X (absQ Y cQ) x w =
      ((absQ Y cQ).card : ℂ) / (X.card : ℂ) := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := lows_of_mem_cube hx
  obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
  have hdisj : Disjoint (armQ Y) cQ :=
    Disjoint.mono (le_refl _) hcQ
      SquareBatch11C.disjoint_center_armQ.symm
  have hproj := SquareBatch11C.projData11_of_hyps hp hq hr hpq
    hpr hqr hs hY.1
  have harm_entry : entry X (armQ Y) x w =
      ((armQ Y).card : ℂ) / (X.card : ℂ) := by
    have hrow := hproj.2.2.2.2.2.1 (SquareBatch2B.ind {w}) x w
      (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
      (hxR.trans hwR.symm) hconst
    show SquareBatch2B.proj X (armQ Y) (SquareBatch2B.ind {w}) x = _
    rw [hrow]
    exact SquareBatch58B2.entry_diag hwX
  have hc_entry : entry X cQ x w = (cQ.card : ℂ) / X.card := by
    rw [SquareBatch62B4.entry_center_subset_const hcQ
      (hxP.trans hwP.symm) (hxQ.trans hwQ.symm)
      (hxR.trans hwR.symm)]
    exact SquareBatch58B2.entry_diag hwX
  show entry X (armQ Y ∪ cQ) x w = _
  rw [entry_union_disjoint hdisj, harm_entry, hc_entry,
    SquareBatch63B4.card_absQ hcQ]
  push_cast
  ring

/-- `cubeVec absR` 在顶 R 常数立方内 `= k·|absR|/N`
（无 Uniform 版，63B4 `cubeVec_absR_of_mem_cube` 去
`huni2`）。 -/
theorem cubeVec_absR_of_mem_cube75 {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (hcR : cR ⊆ centerCube Y)
    {a b c : ℕ} {x : Sq p q r} (hx : x ∈ cube X a b c)
    (hconst : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v) :
    cubeVec X (absR Y cR) (cube X a b c) x =
      (cube X a b c).card * ((absR Y cR).card : ℂ) /
        (X.card : ℂ) := by
  unfold cubeVec
  rw [Finset.sum_congr rfl (g := fun _ =>
    ((absR Y cR).card : ℂ) / (X.card : ℂ))
    (fun w hw => entry_absR_cube_const75 hp hq hr hpq hpr hqr hs
      hY hcR hx hw (hconst x hx w hw)),
    Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## §2 平面 λ 矛盾强化形（无 inactive Uniform、
P 邻立方 λ_P 可为零） -/

/-- **inactive 邻区（无 Uniform 版）**：63B4
`cubeVec_Dreg` 去 `huni2`——湮灭和因子
`entry_absR_cube_const75` 不需均匀。`x` 在 R 邻立方
时 `u_R(x)=0 ∧ u_Q(x)=-u_P(x)`。 -/
theorem cubeVec_Dreg75 {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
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
      rw [entry_absR_cube_const75 hp hq hr hpq hpr hqr hs hY
        habs.hsubR hx_cube hw (hconst x hx_cube w hw)]
    exact (mul_eq_zero.mp hfactor).resolve_left hbeta
  have havgQ : ∑ w ∈ cube X a b (lowR x),
      cubeVec X (absQ Y cQ) (cube X a b c) w = 0 := by
    unfold cubeVec
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
    have hann := SquareBatch63B4.incoming_annihilation_R_Q hp hq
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
      rw [entry_absR_cube_const75 hp hq hr hpq hpr hqr hs hY
        habs.hsubR hx_cube hw (hconst x hx_cube w hw)]
    exact (mul_eq_zero.mp hfactor).resolve_left hbeta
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
  have hsum_total : ∑ w ∈ cube X a b (lowR x),
      (cubeVec X (absP Y cP) (cube X a b c) w +
        cubeVec X (absQ Y cQ) (cube X a b c) w +
        cubeVec X (absR Y cR) (cube X a b c) w) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hwX, hwP, hwQ, hwR⟩ := lows_of_mem_cube hw
    have h := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hwX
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
  have h := SquareBatch63B4.cubeVec_add_add hs hblocks
    (C := cube X a b c) hx
  have hxC : x ∉ cube X a b c := by
    intro hmem
    obtain ⟨-, -, -, hR'⟩ := lows_of_mem_cube hmem
    exact hxR hR'
  rw [if_neg hxC, huR0] at h
  linear_combination h

/-- **平面常数对角矛盾（强化形）**：同向平面（顶 P/Q
单射、顶 R 常数）、`absR` 非空、非空立方 `C` 满足
`λ_P(C)≠0` 且全部 Q 邻立方 `λ_Q≠0` 时矛盾。63B4
`planar_lambda_contradiction` 另吃 P 邻立方 `λ_P≠0`
与 `Uniform _ 2`；此处范数/交叉只用 `u_P`：`u_P` 在
P 邻区由本轴 offblock 为零、在 Q 邻区由 incoming
（`λ_Q` 邻非零）为零、双异区由 ≥2 轴为零，故支撑
`C ∪ Dreg`，正交恒等式给 `λ_P+λ_Q=1`，与行和
`λ_P+λ_Q+k|absR|/N=1` 冲突。 -/
theorem planar_lambda_contradiction75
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
    (habsR : 0 < (absR Y cR).card)
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    {a b c : ℕ} (hCne : (cube X a b c).Nonempty)
    (hlamP : ((p : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a b c).card * cP.card ≠ 0)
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
  set lamP : ℂ := (((p : ℂ) - (cube X a b c).card) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
    (cube X a b c).card * cP.card) / (X.card : ℂ) with hlamPdef
  set lamQ : ℂ := (((q : ℂ) - (cube X a b c).card) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
    (cube X a b c).card * cQ.card) / (X.card : ℂ) with hlamQdef
  have hlamP_ne : lamP ≠ 0 := div_ne_zero hlamP hN
  have hstar_lamP : star lamP = lamP := by
    rw [hlamPdef, SquareBatch63B4.lambdaP_num_eq_natCast
      (SquareBatch63B4.card_cube_le_of_topP_inj hp
        (hplanar a b c).1)]
    simp
  have huP_C : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x = lamP :=
    fun x hx => SquareBatch63B4.cubeVec_absP_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubP huni0 harmP hx (hplanar a b c).1
  have huQ_C : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x = lamQ :=
    fun x hx => SquareBatch63B4.cubeVec_absQ_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubQ huni1 harmQ hx
      (hplanar a b c).2.1
  have huR_C : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        (cube X a b c).card * ((absR Y cR).card : ℂ) /
          (X.card : ℂ) :=
    fun x hx => cubeVec_absR_of_mem_cube75 hp hq hr hpq hpr hqr hs
      hY habs.hsubR hx (hplanar a b c).2.2
  have hrowsum : lamP + lamQ +
      (cube X a b c).card * ((absR Y cR).card : ℂ) /
        (X.card : ℂ) = 1 := by
    have h := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hx0X
    rw [if_pos hx0, huP_C x0 hx0, huQ_C x0 hx0,
      huR_C x0 hx0] at h
    exact h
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
  -- u_P 支撑 C ∪ Dreg（不需 P 邻 λ_P）
  have houtsideP : ∀ x ∈ X, x ∉ cube X a b c →
      ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ≠ c) →
      cubeVec X (absP Y cP) (cube X a b c) x = 0 := by
    intro x hx hxC hxD
    by_cases hPeq : lowP x = a
    · by_cases hQeq : lowQ x = b
      · by_cases hReq : lowR x = c
        · exact absurd (by simp [cube, hx, hPeq, hQeq, hReq]) hxC
        · exact absurd ⟨hPeq, hQeq, hReq⟩ hxD
      · by_cases hReq : lowR x = c
        · -- Q 邻区：incoming P 逐点消失（λ_Q 邻非零）
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          have h := SquareBatch63B4.incoming_P_eq_zero_of_lambdaQ_ne
            hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1 hzX hzP
            hzR (by rw [hzQ]; exact Ne.symm hQeq)
            (hplanar a (lowQ x) c).2.1
            (hlamQ (lowQ x) ⟨x, by simp [cube, hx, hPeq, hReq]⟩)
          exact h x (by simp [cube, hx, hPeq, hReq])
        · -- (a, ≠b, ≠c)：≥2 轴
          unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          exact SquareBatch63B4.entry_A_eq_zero_of_gh_ne hs hblocks
            hx hzX (by rw [hzQ]; exact hQeq)
            (by rw [hzR]; exact hReq)
    · -- P 邻区及更远：本轴 offblock
      unfold cubeVec
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
      exact hblocks.hoffA x hx z hzX (by rw [hzP]; exact hPeq)
  have hDreg_val : ∀ x ∈ Dreg,
      cubeVec X (absQ Y cQ) (cube X a b c) x =
        -cubeVec X (absP Y cP) (cube X a b c) x := by
    intro x hx
    obtain ⟨hxX, hxP, hxQ, hxR⟩ := Finset.mem_filter.mp hx
    exact (cubeVec_Dreg75 hp hq hr hpq hpr hqr hs hY habs habsR
      hxX hxP hxQ hxR (hplanar a b (lowR x)).2.2).2
  have hcross : ∑ x ∈ X,
      star (cubeVec X (absP Y cP) (cube X a b c) x) *
        cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
    rw [SquareBatch63B4.sum_star_cubeVec_mul (C := cube X a b c) hs
      ⟨x0, hx0X⟩ hblocks.hA hblocks.hB (Finset.filter_subset _ _)]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro z' _
    have hinter : absP Y cP ∩ absQ Y cQ = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hblocks.hdisjAB
    rw [hinter]
    exact entry_empty X z z'
  have hnorm : ∑ x ∈ X,
      star (cubeVec X (absP Y cP) (cube X a b c) x) *
        cubeVec X (absP Y cP) (cube X a b c) x =
      (cube X a b c).card * lamP := by
    rw [SquareBatch63B4.sum_star_cubeVec_mul (C := cube X a b c) hs
      ⟨x0, hx0X⟩ hblocks.hA hblocks.hA (Finset.filter_subset _ _),
      Finset.inter_self]
    have hinner : (∑ z ∈ cube X a b c, ∑ z' ∈ cube X a b c,
        entry X (absP Y cP) z z') =
        ∑ _z ∈ cube X a b c, lamP :=
      Finset.sum_congr rfl (fun z hz => huP_C z hz)
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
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
        rw [houtsideP x hx hxC hxD]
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
        (fun x hx => by rw [huP_C x hx, hstar_lamP]; ring),
        Finset.sum_const, nsmul_eq_mul]
    have hRpart : ∑ x ∈ X \ (cube X a b c ∪ Dreg),
        star (cubeVec X (absP Y cP) (cube X a b c) x) *
          cubeVec X (absP Y cP) (cube X a b c) x = 0 :=
      hrest _ (fun x hx hxC hxD => by
        rw [houtsideP x hx hxC hxD]
        simp)
    rw [hCpart, hRpart] at h
    linear_combination -h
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

/-- **平面常数对角矛盾（镜像强化形）**：只需
`λ_Q(C)≠0` 与全部 P 邻立方 `λ_P≠0`（Q 邻立方
`λ_Q` 可为零）；范数/交叉只用 `u_Q`，`u_Q` 支撑
`C ∪ Dreg`（Q 邻区本轴 offblock、P 邻区 incoming、
双异区 ≥2 轴）。 -/
theorem planar_lambda_contradiction75_swap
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
    (habsR : 0 < (absR Y cR).card)
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    {a b c : ℕ} (hCne : (cube X a b c).Nonempty)
    (hlamQ : ((q : ℂ) - (cube X a b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        (cube X a b c).card * cQ.card ≠ 0)
    (hlamP : ∀ a' : ℕ, (cube X a' b c).Nonempty →
      ((p : ℂ) - (cube X a' b c).card) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        (cube X a' b c).card * cP.card ≠ 0) :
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
  set lamP : ℂ := (((p : ℂ) - (cube X a b c).card) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 +
    (cube X a b c).card * cP.card) / (X.card : ℂ) with hlamPdef
  set lamQ : ℂ := (((q : ℂ) - (cube X a b c).card) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 +
    (cube X a b c).card * cQ.card) / (X.card : ℂ) with hlamQdef
  have hlamQ_ne : lamQ ≠ 0 := div_ne_zero hlamQ hN
  have hstar_lamQ : star lamQ = lamQ := by
    rw [hlamQdef, SquareBatch63B4.lambdaQ_num_eq_natCast
      (SquareBatch63B4.card_cube_le_of_topQ_inj hq
        (hplanar a b c).2.1)]
    simp
  have huP_C : ∀ x ∈ cube X a b c,
      cubeVec X (absP Y cP) (cube X a b c) x = lamP :=
    fun x hx => SquareBatch63B4.cubeVec_absP_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubP huni0 harmP hx (hplanar a b c).1
  have huQ_C : ∀ x ∈ cube X a b c,
      cubeVec X (absQ Y cQ) (cube X a b c) x = lamQ :=
    fun x hx => SquareBatch63B4.cubeVec_absQ_of_mem_cube hp hq hr
      hpq hpr hqr hs hY habs.hsubQ huni1 harmQ hx
      (hplanar a b c).2.1
  have huR_C : ∀ x ∈ cube X a b c,
      cubeVec X (absR Y cR) (cube X a b c) x =
        (cube X a b c).card * ((absR Y cR).card : ℂ) /
          (X.card : ℂ) :=
    fun x hx => cubeVec_absR_of_mem_cube75 hp hq hr hpq hpr hqr hs
      hY habs.hsubR hx (hplanar a b c).2.2
  have hrowsum : lamP + lamQ +
      (cube X a b c).card * ((absR Y cR).card : ℂ) /
        (X.card : ℂ) = 1 := by
    have h := SquareBatch63B4.cubeVec_add_add hs hblocks
      (C := cube X a b c) hx0X
    rw [if_pos hx0, huP_C x0 hx0, huQ_C x0 hx0,
      huR_C x0 hx0] at h
    exact h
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
  have houtsideQ : ∀ x ∈ X, x ∉ cube X a b c →
      ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ≠ c) →
      cubeVec X (absQ Y cQ) (cube X a b c) x = 0 := by
    intro x hx hxC hxD
    by_cases hQeq : lowQ x = b
    · by_cases hPeq : lowP x = a
      · by_cases hReq : lowR x = c
        · exact absurd (by simp [cube, hx, hPeq, hQeq, hReq]) hxC
        · exact absurd ⟨hPeq, hQeq, hReq⟩ hxD
      · by_cases hReq : lowR x = c
        · unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          have h := SquareBatch63B4.incoming_Q_eq_zero_of_lambdaP_ne
            hp hq hr hpq hpr hqr hs hY habs huni0 harmP ha0 hzX hzQ
            hzR (by rw [hzP]; exact Ne.symm hPeq)
            (hplanar (lowP x) b c).1
            (hlamP (lowP x) ⟨x, by simp [cube, hx, hQeq, hReq]⟩)
          exact h x (by simp [cube, hx, hQeq, hReq])
        · unfold cubeVec
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
          exact hblocks.entry_B_eq_zero_of_fh_ne hs hx hzX
            (by rw [hzP]; exact hPeq) (by rw [hzR]; exact hReq)
    · unfold cubeVec
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨hzX, hzP, hzQ, hzR⟩ := lows_of_mem_cube hz
      exact hblocks.hoffB x hx z hzX (by rw [hzQ]; exact hQeq)
  have hDreg_val : ∀ x ∈ Dreg,
      cubeVec X (absP Y cP) (cube X a b c) x =
        -cubeVec X (absQ Y cQ) (cube X a b c) x := by
    intro x hx
    obtain ⟨hxX, hxP, hxQ, hxR⟩ := Finset.mem_filter.mp hx
    have h := (cubeVec_Dreg75 hp hq hr hpq hpr hqr hs hY habs
      habsR hxX hxP hxQ hxR (hplanar a b (lowR x)).2.2).2
    linear_combination h
  have hcross : ∑ x ∈ X,
      star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
        cubeVec X (absP Y cP) (cube X a b c) x = 0 := by
    rw [SquareBatch63B4.sum_star_cubeVec_mul (C := cube X a b c) hs
      ⟨x0, hx0X⟩ hblocks.hB hblocks.hA (Finset.filter_subset _ _)]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro z' _
    have hinter : absQ Y cQ ∩ absP Y cP = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hblocks.hdisjAB.symm
    rw [hinter]
    exact entry_empty X z z'
  have hnorm : ∑ x ∈ X,
      star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
        cubeVec X (absQ Y cQ) (cube X a b c) x =
      (cube X a b c).card * lamQ := by
    rw [SquareBatch63B4.sum_star_cubeVec_mul (C := cube X a b c) hs
      ⟨x0, hx0X⟩ hblocks.hB hblocks.hB (Finset.filter_subset _ _),
      Finset.inter_self]
    have hinner : (∑ z ∈ cube X a b c, ∑ z' ∈ cube X a b c,
        entry X (absQ Y cQ) z z') =
        ∑ _z ∈ cube X a b c, lamQ :=
      Finset.sum_congr rfl (fun z hz => huQ_C z hz)
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
  set S : ℂ := ∑ x ∈ Dreg,
    star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
      cubeVec X (absQ Y cQ) (cube X a b c) x with hSdef
  have hcross' : (cube X a b c).card * lamQ * lamP - S = 0 := by
    have h := hdecomp (fun x =>
      star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
        cubeVec X (absP Y cP) (cube X a b c) x)
    rw [hcross] at h
    have hCpart : ∑ x ∈ cube X a b c,
        star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
          cubeVec X (absP Y cP) (cube X a b c) x =
        (cube X a b c).card * lamQ * lamP := by
      rw [Finset.sum_congr rfl (g := fun _ => lamQ * lamP)
        (fun x hx => by rw [huQ_C x hx, huP_C x hx, hstar_lamQ]),
        Finset.sum_const, nsmul_eq_mul]
      ring
    have hDpart : ∑ x ∈ Dreg,
        star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
          cubeVec X (absP Y cP) (cube X a b c) x = -S := by
      rw [hSdef, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [hDreg_val x hx]
      ring
    have hRpart : ∑ x ∈ X \ (cube X a b c ∪ Dreg),
        star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
          cubeVec X (absP Y cP) (cube X a b c) x = 0 :=
      hrest _ (fun x hx hxC hxD => by
        rw [houtsideQ x hx hxC hxD]
        simp)
    rw [hCpart, hDpart, hRpart] at h
    linear_combination -h
  have hnorm' : (cube X a b c).card * lamQ ^ 2 + S =
      (cube X a b c).card * lamQ := by
    have h := hdecomp (fun x =>
      star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
        cubeVec X (absQ Y cQ) (cube X a b c) x)
    rw [hnorm] at h
    have hCpart : ∑ x ∈ cube X a b c,
        star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
          cubeVec X (absQ Y cQ) (cube X a b c) x =
        (cube X a b c).card * lamQ ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ => lamQ ^ 2)
        (fun x hx => by rw [huQ_C x hx, hstar_lamQ]; ring),
        Finset.sum_const, nsmul_eq_mul]
    have hRpart : ∑ x ∈ X \ (cube X a b c ∪ Dreg),
        star (cubeVec X (absQ Y cQ) (cube X a b c) x) *
          cubeVec X (absQ Y cQ) (cube X a b c) x = 0 :=
      hrest _ (fun x hx hxC hxD => by
        rw [houtsideQ x hx hxC hxD]
        simp)
    rw [hCpart, hRpart] at h
    linear_combination -h
  have hfactor : (cube X a b c).card * lamQ * (lamQ + lamP - 1) =
      0 := by
    linear_combination hnorm' + hcross'
  have hsum1 : lamQ + lamP = 1 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hk
      · exact absurd h hlamQ_ne
    · linear_combination h
  have hzero : (cube X a b c).card * ((absR Y cR).card : ℂ) /
      (X.card : ℂ) = 0 := by
    linear_combination hrowsum - hsum1
  exact (div_ne_zero (mul_ne_zero hk
    (by exact_mod_cast habsR.ne')) hN) hzero

/-! ## §3 几何步（PQ 向完整）：中心较小轴质量零、
每非空立方大小恰较小活跃素数 -/

/-- `λ_P` 分子正 ⇒ 非零（`k ≤ p` 时分子为自然数）。 -/
theorem lambdaP_num_ne_of_pos {k a0 z : ℕ} (hk : k ≤ p)
    (hpos : 0 < (p - k) * a0 + k * z) :
    ((p : ℂ) - k) * a0 + k * z ≠ 0 := by
  rw [SquareBatch63B4.lambdaP_num_eq_natCast hk]
  exact_mod_cast hpos.ne'

/-- `λ_Q` 分子正 ⇒ 非零。 -/
theorem lambdaQ_num_ne_of_pos {k a1 z : ℕ} (hk : k ≤ q)
    (hpos : 0 < (q - k) * a1 + k * z) :
    ((q : ℂ) - k) * a1 + k * z ≠ 0 := by
  rw [SquareBatch63B4.lambdaQ_num_eq_natCast hk]
  exact_mod_cast hpos.ne'

/-- **中心质量二选一（无 inactive Uniform 版）**：
同向平面、`absR` 非空时 `cP.card = 0 ∨ cQ.card = 0`
（63B4 `center_mass_P_or_Q_eq_zero` 去 `huni2`，经
强化平面矛盾）。 -/
theorem center_mass75 {X Y cP cQ cR : Finset (Sq p q r)}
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
  by_contra hcon
  push_neg at hcon
  obtain ⟨hzP, hzQ⟩ := hcon
  have hzP' : 0 < cP.card := Nat.pos_of_ne_zero hzP
  have hzQ' : 0 < cQ.card := Nat.pos_of_ne_zero hzQ
  obtain ⟨x0, hx0⟩ := hX
  have hCne : (cube X (lowP x0) (lowQ x0) (lowR x0)).Nonempty :=
    ⟨x0, by simp [cube, hx0]⟩
  apply planar_lambda_contradiction75 hp hq hr hpq hpr hqr hs hY
    habs huni0 huni1 harmP harmQ ha0 ha1 habsR hplanar hCne
  · apply lambdaP_num_ne_of_pos
      (SquareBatch63B4.card_cube_le_of_topP_inj hp
        (hplanar _ _ _).1)
    exact Nat.add_pos_right _ (Nat.mul_pos
      (Finset.card_pos.mpr hCne) hzP')
  · intro b' hb'
    apply lambdaQ_num_ne_of_pos
      (SquareBatch63B4.card_cube_le_of_topQ_inj hq
        (hplanar _ _ _).2.1)
    exact Nat.add_pos_right _ (Nat.mul_pos
      (Finset.card_pos.mpr hb') hzQ')

/-- **几何步 PQ 向完整**（note-221 §1 末段 + §2 首句）：
同向平面活跃对 `p,q`（`E = min p q`）时，中心 `E`
线质量为零且**每**非空立方大小恰 `E`（不只最大
立方；强化平面矛盾使小立方无处耦合：`λ_E(C)>0`、
`λ_F` 邻立方恒正）。`z_E = 0` 是导出结论。 -/
theorem geometry_pq75 {X Y cP cQ cR : Finset (Sq p q r)}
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
    (habsR : 0 < (absR Y cR).card)
    (hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v))
    (hX : X.Nonempty) :
    (p < q ∧ cP.card = 0 ∧
      ∀ a b c : ℕ, (cube X a b c).Nonempty →
        (cube X a b c).card = p) ∨
    (q < p ∧ cQ.card = 0 ∧
      ∀ a b c : ℕ, (cube X a b c).Nonempty →
        (cube X a b c).card = q) := by
  have hmass := center_mass75 hp hq hr hpq hpr hqr hs hY habs
    huni0 huni1 harmP harmQ ha0 ha1 habsR hplanar hX
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · left
    -- Q 邻立方 λ_Q 恒正（k' ≤ p < q，cQ ≥ 0）
    have hlamQ : ∀ a b c : ℕ, ∀ b' : ℕ,
        (cube X a b' c).Nonempty →
        ((q : ℂ) - (cube X a b' c).card) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          (cube X a b' c).card * cQ.card ≠ 0 := by
      intro a b c b' hb'
      have hk'le : (cube X a b' c).card ≤ p :=
        SquareBatch63B4.card_cube_le_of_topP_inj hp
          (hplanar a b' c).1
      apply lambdaQ_num_ne_of_pos (le_trans hk'le hlt.le)
      exact Nat.add_pos_left (Nat.mul_pos (by omega) ha1) _
    have hcP : cP.card = 0 := by
      rcases hmass with h | h
      · exact h
      · by_contra hzP
        have hzP' : 0 < cP.card := Nat.pos_of_ne_zero hzP
        obtain ⟨x0, hx0⟩ := hX
        have hCne : (cube X (lowP x0) (lowQ x0)
            (lowR x0)).Nonempty :=
          ⟨x0, by simp [cube, hx0]⟩
        exact planar_lambda_contradiction75 hp hq hr hpq hpr hqr
          hs hY habs huni0 huni1 harmP harmQ ha0 ha1 habsR
          hplanar hCne
          (lambdaP_num_ne_of_pos
            (SquareBatch63B4.card_cube_le_of_topP_inj hp
              (hplanar _ _ _).1)
            (Nat.add_pos_right _ (Nat.mul_pos
              (Finset.card_pos.mpr hCne) hzP')))
          (hlamQ (lowP x0) (lowQ x0) (lowR x0))
    refine ⟨hlt, hcP, fun a b c hCne => ?_⟩
    have hkple : (cube X a b c).card ≤ p :=
      SquareBatch63B4.card_cube_le_of_topP_inj hp
        (hplanar a b c).1
    by_contra hkne
    have hklt : (cube X a b c).card < p :=
      lt_of_le_of_ne hkple hkne
    exact planar_lambda_contradiction75 hp hq hr hpq hpr hqr hs hY
      habs huni0 huni1 harmP harmQ ha0 ha1 habsR hplanar hCne
      (lambdaP_num_ne_of_pos hkple (by
        rw [hcP, mul_zero, add_zero]
        exact Nat.mul_pos (by omega) ha0))
      (hlamQ a b c)
  · right
    have hlamP : ∀ a b c : ℕ, ∀ a' : ℕ,
        (cube X a' b c).Nonempty →
        ((p : ℂ) - (cube X a' b c).card) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          (cube X a' b c).card * cP.card ≠ 0 := by
      intro a b c a' ha'
      have hk'le : (cube X a' b c).card ≤ q :=
        SquareBatch63B4.card_cube_le_of_topQ_inj hq
          (hplanar a' b c).2.1
      apply lambdaP_num_ne_of_pos (le_trans hk'le hlt.le)
      exact Nat.add_pos_left (Nat.mul_pos (by omega) ha0) _
    have hcQ : cQ.card = 0 := by
      rcases hmass with h | h
      · by_contra hzQ
        have hzQ' : 0 < cQ.card := Nat.pos_of_ne_zero hzQ
        obtain ⟨x0, hx0⟩ := hX
        have hCne : (cube X (lowP x0) (lowQ x0)
            (lowR x0)).Nonempty :=
          ⟨x0, by simp [cube, hx0]⟩
        exact planar_lambda_contradiction75_swap hp hq hr hpq hpr
          hqr hs hY habs huni0 huni1 harmP harmQ ha0 ha1 habsR
          hplanar hCne
          (lambdaQ_num_ne_of_pos
            (SquareBatch63B4.card_cube_le_of_topQ_inj hq
              (hplanar _ _ _).2.1)
            (Nat.add_pos_right _ (Nat.mul_pos
              (Finset.card_pos.mpr hCne) hzQ')))
          (hlamP (lowP x0) (lowQ x0) (lowR x0))
      · exact h
    refine ⟨hlt, hcQ, fun a b c hCne => ?_⟩
    have hkqle : (cube X a b c).card ≤ q :=
      SquareBatch63B4.card_cube_le_of_topQ_inj hq
        (hplanar a b c).2.1
    by_contra hkne
    have hklt : (cube X a b c).card < q :=
      lt_of_le_of_ne hkqle hkne
    exact planar_lambda_contradiction75_swap hp hq hr hpq hpr hqr
      hs hY habs huni0 huni1 harmP harmQ ha0 ha1 habsR hplanar
      hCne
      (lambdaQ_num_ne_of_pos hkqle (by
        rw [hcQ, mul_zero, add_zero]
        exact Nat.mul_pos (by omega) ha1))
      (hlamP a b c)

/-! ## §4 接核心数据：PairType01 支几何包 -/

/-- 大小恰 `p` 且顶 P 单射的立方顶 P 像为全 `range p`
（§2「contains every Etop」）。 -/
theorem topP_image_eq_range_of_card_eq {X : Finset (Sq p q r)}
    (hp : p.Prime) {a b c : ℕ}
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hcard : (cube X a b c).card = p) :
    (cube X a b c).image topP = Finset.range p := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (topP_lt hp.pos u)
  · rw [Finset.card_range,
      Finset.card_image_of_injOn
        (fun u hu v hv h => hinj u hu v hv h), hcard]

/-- 大小恰 `q` 且顶 Q 单射的立方顶 Q 像为全 `range q`。 -/
theorem topQ_image_eq_range_of_card_eq {X : Finset (Sq p q r)}
    (hq : q.Prime) {a b c : ℕ}
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hcard : (cube X a b c).card = q) :
    (cube X a b c).image topQ = Finset.range q := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (topQ_lt hq.pos u)
  · rw [Finset.card_range,
      Finset.card_image_of_injOn
        (fun u hu v hv h => hinj u hu v hv h), hcard]

/-- **一型 PQ 支几何包**：核心数据中 PairType01 +
hstruct 第一支（顶 P/Q 异、顶 R 同）⇒ 吸收分拆、
mask `N = p·a₀+q·a₁`、较小轴中心质量零、每非空
立方大小恰 `E=min p q`、`N = E·T`（`T` = 非空立方
数）。hcase/hstruct 两析取的对齐与 PR/QR 向搬运
登记为残余，不在此冒充。 -/
theorem oneType_pq_geometry75 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q) :
    ∃ cP cQ cR : Finset (Sq p q r),
      CenterAbsorption Y cP cQ cR ∧
      X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      ((p < q ∧ cP.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = p ∧
          (cube X a b c).image topP = Finset.range p) ∧
        X.card = p * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card) ∨
       (q < p ∧ cQ.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = q ∧
          (cube X a b c).image topQ = Finset.range q) ∧
        X.card = q * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card)) := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -, hline,
    hcenterpos⟩ := hhyps
  obtain ⟨cP, cQ, cR, habs⟩ :=
    SquareBatch62B4.exists_centerAbsorption hp hq hr hpq hpr hqr
      hline
  obtain ⟨huni0, huni1, harmP, harmQ, hmask⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr hs
      hY h01
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have habsR : 0 < (absR Y cR).card :=
    (SquareBatch75B5.abs_pos75 (cP := cP) (cQ := cQ) (cR := cR)
      hp hq hr hY).2.2
  have hplanar : ∀ a b c : ℕ,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) := by
    intro a b c
    refine ⟨fun u hu v hv h => ?_, fun u hu v hv h => ?_,
      fun u hu v hv => ?_⟩
    · by_contra hne
      exact ((hstruct a b c).1 u hu v hv hne).1 h
    · by_contra hne
      exact ((hstruct a b c).1 u hu v hv hne).2.1 h
    · by_cases hne : u = v
      · rw [hne]
      · exact ((hstruct a b c).1 u hu v hv hne).2.2
  have hX : X.Nonempty := by
    have hYpos : 0 < Y.card :=
      lt_of_lt_of_le hcenterpos
        (Finset.card_le_card (Finset.filter_subset _ _))
    exact Finset.card_pos.mp (by rw [hs.card_eq]; exact hYpos)
  have hgeo := geometry_pq75 hp hq hr hpq hpr hqr hs hY habs
    huni0 huni1 harmP harmQ ha0 ha1 habsR hplanar hX
  -- N = E·T 纤维计数
  have hcount : ∀ E : ℕ,
      (∀ a b c : ℕ, (cube X a b c).Nonempty →
        (cube X a b c).card = E) →
      X.card = E * (X.image
        (fun x => (lowP x, lowQ x, lowR x))).card := by
    intro E hE
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => (lowP x, lowQ x, lowR x))
      (t := X.image (fun x => (lowP x, lowQ x, lowR x)))
      (fun x hx => Finset.mem_image_of_mem _ hx),
      Finset.sum_congr rfl (g := fun _ => E) (fun t ht => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        have hfilter : X.filter
            (fun w => (lowP w, lowQ w, lowR w) =
              (lowP x, lowQ x, lowR x)) =
            cube X (lowP x) (lowQ x) (lowR x) := by
          ext w
          simp only [Finset.mem_filter, cube, Prod.mk.injEq, and_assoc]
        rw [hfilter]
        exact hE _ _ _ ⟨x, by simp [cube, hx]⟩),
      Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨cP, cQ, cR, habs, hmask, ?_⟩
  rcases hgeo with ⟨hlt, hcP, hcard⟩ | ⟨hlt, hcQ, hcard⟩
  · exact Or.inl ⟨hlt, hcP,
      fun a b c hne => ⟨hcard a b c hne,
        topP_image_eq_range_of_card_eq hp (hplanar a b c).1
          (hcard a b c hne)⟩,
      hcount p hcard⟩
  · exact Or.inr ⟨hlt, hcQ,
      fun a b c hne => ⟨hcard a b c hne,
        topQ_image_eq_range_of_card_eq hq (hplanar a b c).2.1
          (hcard a b c hne)⟩,
      hcount q hcard⟩

/-! ## §5 nonfull 支：`QMQ = -Q/(m-1)` 整数性本体
与 `L` 算术 -/

/-- **nonfull 整数性排除 `E ≥ 3`**（§2）：整数矩阵
`M`（两立方 F 顶匹配的部分置换）满足入口形
`(m-1)(QMQ)_{ij} = -(δ_{ij} - 1/E)`、`Q = I - J/E`
展开形时，`E ≥ 3 ∧ m ≥ 3` 不可能。四角差分
`(0,0)-(1,0)-(0,2)+(1,2)` 消去行/列/总平均，给整数
`=-1/(m-1)`，接 64C2 `nonfull_proj_diff_not_int`。
真实 `M` 与该式的导出登记为残余。 -/
theorem nonfull_qmq_E_ge_three_impossible {E m : ℕ}
    (hE : 3 ≤ E) (hm : 3 ≤ m) {M : Fin E → Fin E → ℤ}
    (h : ∀ i j : Fin E, ((m : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / E -
          (∑ k, (M k j : ℚ)) / E +
          (∑ k, ∑ l, (M k l : ℚ)) / (E : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (E : ℚ))) :
    False := by
  have hcomb : ((m : ℚ) - 1) *
      ((M ⟨0, by omega⟩ ⟨0, by omega⟩ -
        M ⟨1, by omega⟩ ⟨0, by omega⟩ -
        M ⟨0, by omega⟩ ⟨2, by omega⟩ +
        M ⟨1, by omega⟩ ⟨2, by omega⟩ : ℤ) : ℚ) = -1 := by
    have h00 := h ⟨0, by omega⟩ ⟨0, by omega⟩
    have h10 := h ⟨1, by omega⟩ ⟨0, by omega⟩
    have h02 := h ⟨0, by omega⟩ ⟨2, by omega⟩
    have h12 := h ⟨1, by omega⟩ ⟨2, by omega⟩
    have e10 : ¬ ((1 : ℕ) = 0) := by norm_num
    have e02 : ¬ ((0 : ℕ) = 2) := by norm_num
    have e12 : ¬ ((1 : ℕ) = 2) := by norm_num
    simp only [Fin.mk.injEq, e10, e02, e12, if_true, if_false]
      at h00 h10 h02 h12
    push_cast
    linear_combination h00 - h10 - h02 + h12
  have hm1 : ((m : ℚ) - 1) ≠ 0 := by
    have h3 : (3 : ℚ) ≤ m := by exact_mod_cast hm
    exact ne_of_gt (by linarith)
  have hk : ((M ⟨0, by omega⟩ ⟨0, by omega⟩ -
        M ⟨1, by omega⟩ ⟨0, by omega⟩ -
        M ⟨0, by omega⟩ ⟨2, by omega⟩ +
        M ⟨1, by omega⟩ ⟨2, by omega⟩ : ℤ) : ℚ) =
      -1 / ((m - 1 : ℕ) : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast (by omega : m - 1 ≠ 0))]
    have hcast : (((m - 1 : ℕ) : ℚ)) = (m : ℚ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
      ring
    rw [hcast]
    linear_combination hcomb
  exact SquareBatch64C2.nonfull_proj_diff_not_int hm hk

/-- **nonfull `E = 2` 线长**（§2）：同入口形、`E = 2`、
`m ≥ 2` ⇒ `m = 2 ∨ m = 3`。四角差分给
`(m-1)·k = -2`（`k` 整数），故 `(m-1) ∣ 2`，接 64C2
`nonfull_line_length`。 -/
theorem nonfull_qmq_E_eq_two {m : ℕ} (hm : 2 ≤ m)
    {M : Fin 2 → Fin 2 → ℤ}
    (h : ∀ i j : Fin 2, ((m : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / 2 -
          (∑ k, (M k j : ℚ)) / 2 +
          (∑ k, ∑ l, (M k l : ℚ)) / (2 : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (2 : ℚ))) :
    m = 2 ∨ m = 3 := by
  have hcomb : ((m : ℚ) - 1) *
      ((M 0 0 - M 1 0 - M 0 1 + M 1 1 : ℤ) : ℚ) = -2 := by
    have h00 := h 0 0
    have h10 := h 1 0
    have h01 := h 0 1
    have h11 := h 1 1
    norm_num at h00 h10 h01 h11
    push_cast
    linear_combination h00 - h10 - h01 + h11
  have hdvdZ : ((m : ℤ) - 1) ∣ 2 := by
    set k : ℤ := M 0 0 - M 1 0 - M 0 1 + M 1 1 with hkdef
    refine ⟨-k, ?_⟩
    have hcast : (((m : ℤ) - 1) * (-k) : ℚ) = 2 := by
      push_cast
      linear_combination -hcomb
    have hZ : ((m : ℤ) - 1) * (-k) = 2 := by exact_mod_cast hcast
    exact hZ.symm
  have hdvd : m - 1 ∣ 2 := by
    have h1 : (((m - 1 : ℕ) : ℤ)) ∣ ((2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
      exact hdvdZ
    exact_mod_cast h1
  exact SquareBatch64C2.nonfull_line_length hm hdvd

/-- **nonfull `L` 算术**（§2）：`E = 2`、`F` 奇素数、
`m ∈ {2,3}`、`L ∈ {1,2,F,2F}`、`F·a_F = 2(m-1)L`
⇒ `L ∈ {F, 2F}` 且 `¬F ∣ a_F`（后者 64C2
`nonfull_aF_not_dvd`，迫真实 full E 线的输入）。 -/
theorem nonfull_L_eq_F_or_twoF {F m L aF : ℕ}
    (hF : F.Prime) (hF2 : F ≠ 2) (hm : m = 2 ∨ m = 3)
    (hL : L = 1 ∨ L = 2 ∨ L = F ∨ L = 2 * F)
    (heq : F * aF = 2 * (m - 1) * L) :
    (L = F ∨ L = 2 * F) ∧ ¬ F ∣ aF := by
  have hFdvd : F ∣ L := by
    have h1 : F ∣ 2 * (m - 1) * L := ⟨aF, heq.symm⟩
    rcases hm with rfl | rfl
    · norm_num at h1
      rcases (Nat.Prime.dvd_mul hF).mp h1 with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
        · have := hF.two_le; omega
        · exact absurd h hF2
      · exact h
    · have h2 : F ∣ 4 * L := by
        have : 2 * (3 - 1) * L = 4 * L := by ring
        rwa [this] at h1
      rcases (Nat.Prime.dvd_mul hF).mp h2 with h | h
      · have h4 : (4 : ℕ) = 2 * 2 := by norm_num
        rw [h4] at h
        rcases (Nat.Prime.dvd_mul hF).mp h with h | h <;>
          rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
        · have := hF.two_le; omega
        · exact absurd h hF2
        · have := hF.two_le; omega
        · exact absurd h hF2
      · exact h
  have hL2 : L = F ∨ L = 2 * F := by
    rcases hL with rfl | rfl | h | h
    · simp at hFdvd
      have := hF.two_le; omega
    · rcases (Nat.dvd_prime Nat.prime_two).mp hFdvd with h | h
      · have := hF.two_le; omega
      · exact absurd h hF2
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨hL2, SquareBatch64C2.nonfull_aF_not_dvd hF hF2 hm hL2
    heq⟩

/-- **nonfull 奇旁观者删除输入**（§2 结尾）：`L = 2F`、
`N = 2·m·L`（即 `N = 4mF`）、`m ∈ {2,3}`、`m < D`、
`D` 奇素数 `≠ F` ⇒ `¬D ∣ N`（65C2
`odd_spectator_package`；删除本体与 `Sq→G` 桥残余）。 -/
theorem nonfull_spectator_input {D F m L N : ℕ}
    (hD : D.Prime) (hF : F.Prime) (hD2 : D ≠ 2) (hDF : D ≠ F)
    (hm : m = 2 ∨ m = 3) (hmD : m < D)
    (hL : L = 2 * F) (hN : N = 2 * m * L) :
    ¬ D ∣ N ∧ D.Prime ∧ D ≠ 2 :=
  SquareBatch65C2.odd_spectator_package hD hF hD2 hDF hm hmD
    (by rw [hN, hL]; ring)

/-! ## §6 full 支：`L` 四情形算术接线 -/

/-- **full 支 `L` 四情形**（§2 `m = D`）：`L ∣ E·F`
⇒ `L ∈ {1,E,F,EF}`（64C2），且 `L ∈ {1,E}` 支
`N = E·D·L` 给奇旁观者 `¬F ∣ N`（65C2）。`L = F`
shear 支与 `L = EF` Fourier 支的真实组装登记残余。 -/
theorem full_L_cases {E F D L N : ℕ}
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime)
    (hEF : E ≠ F) (hFE : F ≠ E) (hFD : F ≠ D)
    (hdvd : L ∣ E * F) (hN : N = E * D * L) :
    (L = 1 ∨ L = E ∨ L = F ∨ L = E * F) ∧
      ((L = 1 ∨ L = E) → ¬ F ∣ N) :=
  ⟨SquareBatch64C2.card_eq_of_dvd_prime_mul hE hF hEF hdvd,
    fun hL => SquareBatch65C2.spectator_not_dvd_of_L_small hE hF
      hD hFE hFD hL hN⟩

/-! ## 回归例与验收 -/

/-- 回归例：PQ 几何包在 `(2,3,5)` 真调用（假设为核心
数据在该素数组的实例，不冒充谱对存在）。 -/
theorem example75b6_geometry_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 2 3) :
    ∃ cP cQ cR : Finset (Sq 2 3 5),
      CenterAbsorption Y cP cQ cR ∧
      X.card = 2 * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        3 * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      ((2 < 3 ∧ cP.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = 2 ∧
          (cube X a b c).image topP = Finset.range 2) ∧
        X.card = 2 * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card) ∨
       (3 < 2 ∧ cQ.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = 3 ∧
          (cube X a b c).image topQ = Finset.range 3) ∧
        X.card = 3 * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card)) :=
  oneType_pq_geometry75 hhyps h01 hstruct

/-- 回归例：nonfull 整数性 `E=3,m=3` 真调用。 -/
theorem example75b6_qmq_33 {M : Fin 3 → Fin 3 → ℤ}
    (h : ∀ i j : Fin 3, ((3 : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / 3 -
          (∑ k, (M k j : ℚ)) / 3 +
          (∑ k, ∑ l, (M k l : ℚ)) / (3 : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (3 : ℚ))) :
    False :=
  nonfull_qmq_E_ge_three_impossible (by norm_num) (by norm_num) h

/-- 回归例：nonfull `E=2` 线长真调用。 -/
theorem example75b6_qmq_E2 {m : ℕ} (hm : 2 ≤ m)
    {M : Fin 2 → Fin 2 → ℤ}
    (h : ∀ i j : Fin 2, ((m : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / 2 -
          (∑ k, (M k j : ℚ)) / 2 +
          (∑ k, ∑ l, (M k l : ℚ)) / (2 : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (2 : ℚ))) :
    m = 2 ∨ m = 3 :=
  nonfull_qmq_E_eq_two hm h

/-- 回归例：nonfull `L` 算术 `(F,m,L)=(3,2,6)` 真调用。 -/
theorem example75b6_L_326 {aF : ℕ}
    (heq : 3 * aF = 2 * (2 - 1) * 6) :
    ((6 : ℕ) = 3 ∨ (6 : ℕ) = 2 * 3) ∧ ¬ (3 : ℕ) ∣ aF :=
  nonfull_L_eq_F_or_twoF (by norm_num) (by norm_num) (Or.inl rfl)
    (Or.inr (Or.inr (Or.inr rfl))) heq

/-- 回归例：full `L` 四情形 `(E,F,D)=(2,3,5)` 真调用。 -/
theorem example75b6_full_235 {L N : ℕ} (hdvd : L ∣ 2 * 3)
    (hN : N = 2 * 5 * L) :
    (L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 2 * 3) ∧
      ((L = 1 ∨ L = 2) → ¬ (3 : ℕ) ∣ N) :=
  full_L_cases (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdvd hN

/-! ## 残余登记（精确，不冒充闭合）

`OneType221Core11` 本体**未闭合**。已真证核销：
PQ 向几何步完整（每非空立方大小 `=E`、中心 `E`
质量零、满 `E` 顶像、`N=E·T`，§§1–4；inactive
Uniform 缺口与 P 邻 `λ_P` 条件双核销）、nonfull
整数性本体与 `L` 算术（§5）、full `L` 四情形算术
（§6）。最小卡点逐项：

1. **PR/QR 向与析取对齐**：平面/incoming 链只有 PQ
   向完整（entry 常数三轴已备 §1，incoming 逐点消失
   与平面矛盾需轴置换搬运；54B/61B4 `rotate` 只有
   selected 搬运，cube/arm/abs/mask 全套搬运未做）。
   另 hcase（对型析取）与 hstruct（平面析取）两支
   对齐未证：错位时立方同时两平面形（大小 `≤1`？）
   的排除未形式化。§4 只消费对齐的 PairType01 支。
2. **`S` 二素数铺砌（Fourier minor 秩步）**：缺每
   非中心 `Y_E` 低源 `s` 投影保真实 D 线、prime
   Fourier minor 秩 `=min(m_λ,d_s)`、迹
   `m_λ·E·a_E/N` 强制公共线长 `m` 与 `d_s` 恒定、
   `d_s≥2⇒m=D`、H 基饱和（`a_E=L·d_s`）⇒ `S`
   真二素数 tile、`L∣E·F`。现有输入只有 §4 的
   `N=E·T` 与满顶像；`T=m·L` 分解正是秩步本身。
3. **nonfull 真实 `M` 导出与删除桥**：缺 `Y_E/Y_F`
   同一 exact Dtop `τ0`（full `E²F²` 比较 + primitive
   `EF` moment 非零 + 缺 D 低槽）、`Q_E=J_m/m` on
   zero-sum 与 `Q_F` raw 形 `(F·a_F/N)M-(a_F/N)J`
   ⇒ `QMQ` 入口式（§5 只证该式 ⇒ `E=2,m∈{2,3}`）、
   `m≥E` 行总和论证、full E 线 ⇒ `PureTopE` ⇒
   `L` 偶 ⇒ `L=2F` 真实接线、`Sq→G m k D B` 删除
   坐标桥与删除后 `TilesG` 回搬（65C2 删除接口在
   `G` 坐标）。
4. **full 支组装**：缺 `m=D` 全支撑 `S×C_D` 与 X
   显式补集的 `TilesG` 组装（canonical low `S`
   complement lift + free F/D 顶）；`L=EF` 的 Y
   打包 Fourier 避零（分圆整数范数步）；`L=F` 的
   `z(f,d)` 图形识别、`e(f)` 变化三情形 shear `φ`
   选择与谱避零验算（65C2 `graph_tilesWith/
   shear_graph_tilesWith` 在乘积群坐标，与 `Sq`
   坐标桥 + Fourier 不交步未做）。
-/

#check @oneType_pq_geometry75
#check @geometry_pq75
#check @center_mass75
#check @planar_lambda_contradiction75
#check @planar_lambda_contradiction75_swap
#check @cubeVec_Dreg75
#check @entry_absR_cube_const75
#check @nonfull_qmq_E_ge_three_impossible
#check @nonfull_qmq_E_eq_two
#check @nonfull_L_eq_F_or_twoF
#check @nonfull_spectator_input
#check @full_L_cases
#check @example75b6_geometry_235
#check @example75b6_qmq_33
#check @example75b6_L_326
#print axioms oneType_pq_geometry75
#print axioms geometry_pq75
#print axioms center_mass75
#print axioms planar_lambda_contradiction75
#print axioms planar_lambda_contradiction75_swap
#print axioms cubeVec_Dreg75
#print axioms entry_absR_cube_const75
#print axioms entry_absP_cube_const75
#print axioms entry_absQ_cube_const75
#print axioms nonfull_qmq_E_ge_three_impossible
#print axioms nonfull_qmq_E_eq_two
#print axioms nonfull_L_eq_F_or_twoF
#print axioms nonfull_spectator_input
#print axioms full_L_cases
#print axioms example75b6_geometry_235
#print axioms example75b6_qmq_33
#print axioms example75b6_qmq_E2
#print axioms example75b6_L_326
#print axioms example75b6_full_235

end PaqBRC.SquareBatch75B6
