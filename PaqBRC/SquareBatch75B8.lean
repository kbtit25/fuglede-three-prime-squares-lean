module

public import PaqBRC.SquareBatch11C
public import PaqBRC.SquareBatch64C2
public import PaqBRC.SquareBatch75B5

@[expose] public section

/-!
# 三平方 batch75 线 B8：note-221 ThreeType221Core11 本体

目标：`SquareBatch11C.ThreeType221Core11` 原签名逐字、无条件
（tetra `{2,3,5}`、`N=120`、中心 2、每立方 4 点）。

## 路线（§1 tetra，外常数耦合精确论证）

取二元轴 `F`（素数 2 的轴），另两轴 `D,E` 为奇素数。
吸收分拆中奇轴中心块是奇长线之并、含于基数 2 的中心，
故为空；二元轴中心质量 `z_F=2`。常数对角
`λ_F=4β_F+1=1/15`（`β_F=(z_F-a_F)/120`，`a_F=30`），
奇轴 `λ_D=4β_D+1>0`（`a_D≤20`）。

`u=Q_F 1_C`（`C` 任一 tetra 立方）：立方内 `u=λ_F`。
立方外：本轴异/双异靠 offblock 消失；沿奇轴 `D` 的邻立方
`C'` 上，`u` 被 `C'` 局部 `Q_D` 块湮灭（incoming 唯一角点
求和），局部形 `β_D J+½H_D` 给 `topD` 纤维和与
`λ_D` 成比例、故 `φ₀+φ₁=0`（`u` 由 mode-axis 只依赖
`topF`，两纤维值 `φ₀,φ₁`）；contrast 向量 `w_F` 在 `C'`
上满足 `Q_F w_F=w_F`（特征值 `2·F·a_F/N=1`，外质量
消失），自伴内积 `⟨w_F,u⟩=⟨Q_F w_F,1_C⟩=0` 给
`φ₀=φ₁`。故 `u` 立方外逐点为零，范数恒等式
`4λ_F²=‖u‖²=⟨1_C,u⟩=4λ_F` 与 `λ_F=1/15` 矛盾。
这正是纸稿 kernel 方程 `1-2/D+4z_D/N=0` 的二元轴
实际导出：常数方向无外耦合迫 `λ_F∈{0,1}`，而
`z_F=2` 给 `λ_F=1/15`。

定义对照：核心/Extra11 沿 11C；吸收块沿 62B4；
局部入口形沿 61B4 臂入口 + 中心常数；incoming 湮灭
沿 62B4 `AbsBlocks.incoming_annihilation` 及轴置换；
外质量/范数沿 63B4。本文件无新 supply Prop、无 sorry。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75B8

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch58B2 (entry)
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption
  AbsBlocks entry_union_disjoint)
open PaqBRC.SquareBatch63B4 (applyVec)
open scoped BigOperators

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 tetra 立方数据（轴抽象） -/

/-- tetra 立方数据：4 点、三轴顶纤维各恰 2 点（像上）、
同 `tg`/`th` 的异点必异 `tf`（hdiff 的两条推论）。 -/
structure TetraCube (C0 : Finset (Sq p q r))
    (tf tg th : Sq p q r → ℕ) : Prop where
  hcard : C0.card = 4
  hfiberF : ∀ t ∈ C0.image tf,
    (C0.filter (fun w => tf w = t)).card = 2
  hfiberG : ∀ t ∈ C0.image tg,
    (C0.filter (fun w => tg w = t)).card = 2
  hfiberH : ∀ t ∈ C0.image th,
    (C0.filter (fun w => th w = t)).card = 2
  hsameG : ∀ x ∈ C0, ∀ x' ∈ C0, x ≠ x' → tg x = tg x' →
    tf x ≠ tf x'
  hsameH : ∀ x ∈ C0, ∀ x' ∈ C0, x ≠ x' → th x = th x' →
    tf x ≠ tf x'

/-- 由 hdiff 三分形 + 纤维数据组装 `TetraCube`。 -/
/- 交换 `tg/th` 两轴的 tetra 数据（C 邻边用）。 -/
theorem TetraCube.swapGH {C0 : Finset (Sq p q r)}
    {tf tg th : Sq p q r → ℕ}
    (h : TetraCube C0 tf tg th) : TetraCube C0 tf th tg where
  hcard := h.hcard
  hfiberF := h.hfiberF
  hfiberG := h.hfiberH
  hfiberH := h.hfiberG
  hsameG := h.hsameH
  hsameH := h.hsameG

theorem tetraCube_of_data {C0 : Finset (Sq p q r)}
    {tf tg th : Sq p q r → ℕ}
    (hcard : C0.card = 4)
    (hfiberF : ∀ t ∈ C0.image tf,
      (C0.filter (fun w => tf w = t)).card = 2)
    (hfiberG : ∀ t ∈ C0.image tg,
      (C0.filter (fun w => tg w = t)).card = 2)
    (hfiberH : ∀ t ∈ C0.image th,
      (C0.filter (fun w => th w = t)).card = 2)
    (hdiff : ∀ x ∈ C0, ∀ x' ∈ C0, x ≠ x' →
      (tf x ≠ tf x' ∧ tg x ≠ tg x' ∧ th x = th x') ∨
      (tf x ≠ tf x' ∧ th x ≠ th x' ∧ tg x = tg x') ∨
      (tg x ≠ tg x' ∧ th x ≠ th x' ∧ tf x = tf x')) :
    TetraCube C0 tf tg th where
  hcard := hcard
  hfiberF := hfiberF
  hfiberG := hfiberG
  hfiberH := hfiberH
  hsameG := by
    intro x hx x' hx' hne htg
    rcases hdiff x hx x' hx' hne with ⟨h, -, -⟩ | ⟨h, -, -⟩ |
      ⟨h, -, -⟩
    · exact h
    · exact h
    · exact absurd htg h
  hsameH := by
    intro x hx x' hx' hne hth
    rcases hdiff x hx x' hx' hne with ⟨h, -, -⟩ | ⟨-, h, -⟩ |
      ⟨-, h, -⟩
    · exact h
    · exact absurd hth h
    · exact absurd hth h

/-! ## §2 通用部件：自伴内积、局部入口形、奇线中心块空 -/

/-- 块投影自伴（入口形）：`⟨s,Q_A v⟩=⟨Q_A s,v⟩`。 -/
theorem sum_star_applyVec_comm {X A : Finset (Sq p q r)}
    (s v : Sq p q r → ℂ) :
    ∑ y ∈ X, star (s y) * applyVec X A v y =
      ∑ y ∈ X, star (applyVec X A s y) * v y := by
  classical
  unfold applyVec
  rw [Finset.sum_congr rfl (g := fun y =>
    ∑ z ∈ X, star (s y) * (entry X A y z * v z))
    (fun y _ => Finset.mul_sum ..),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  rw [star_mul, SquareBatch63B4.star_entry hz hy]
  ring

/-- **局部入口形**（tetra/任意同低位对）：
`entry (arm∪c) x z = β + ½[top z = top x]`，
`β=(|c|-a)/120`，前提 `D·a=60`、`|arm|=(D-1)a`、
`|X|=120` 与臂入口形（61B4 三轴版）。 -/
theorem entry_form_of_arm {X Y arm c : Finset (Sq p q r)}
    {top : Sq p q r → ℕ} {D a : ℕ}
    (hdisj : Disjoint arm c) (hc : c ⊆ centerCube Y)
    (hN : X.card = 120) (hDa : D * a = 60)
    (harm_card : arm.card = (D - 1) * a)
    {x z : Sq p q r} (hz : z ∈ X)
    (harm_entry : entry X arm x z =
      if top x = top z then (arm.card : ℂ) / (X.card : ℂ)
      else (X.card : ℂ)⁻¹ * (-(a : ℂ)))
    (hcenter_entry : entry X c x z = (c.card : ℂ) / 120) :
    entry X (arm ∪ c) x z =
      ((c.card : ℂ) - a) / 120 +
        (1 / 2) * (if top z = top x then 1 else 0) := by
  rw [entry_union_disjoint hdisj, harm_entry, hcenter_entry, hN]
  have harmC : (arm.card : ℂ) = 60 - a := by
    have h1 : arm.card + a = 60 := by
      obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := by
        cases D with
        | zero => simp at hDa
        | succ d => exact ⟨d, rfl⟩
      rw [harm_card]
      simp only [Nat.add_sub_cancel]
      rw [Nat.succ_mul] at hDa
      omega
    have h2 : ((arm.card + a : ℕ) : ℂ) = 60 := by
      exact_mod_cast h1
    push_cast at h2
    linear_combination h2
  by_cases ht : top x = top z
  · rw [if_pos ht, if_pos ht.symm, harmC]
    norm_num
    ring
  · rw [if_neg ht, if_neg (fun e => ht e.symm)]
    norm_num
    ring

/-- 奇长线并的中心块为空：线长 `≥3`、块含于基数 2 中心。 -/
theorem eq_empty_of_lines_card_ge {Y c : Finset (Sq p q r)}
    (hsub : c ⊆ centerCube Y) (hcenter : (centerCube Y).card = 2)
    (hlines : ∃ lines : Finset (Finset (Sq p q r)),
      (∀ ℓ ∈ lines, 3 ≤ ℓ.card) ∧ c = lines.biUnion id) :
    c = ∅ := by
  obtain ⟨lines, hcard, rfl⟩ := hlines
  by_contra hne
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨ℓ, hℓ, hyℓ⟩ := Finset.mem_biUnion.mp hy
  have hℓsub : ℓ ⊆ centerCube Y :=
    (Finset.subset_biUnion_of_mem id hℓ).trans hsub
  have h1 := Finset.card_le_card hℓsub
  have h2 := hcard ℓ hℓ
  omega


/-! ## §3 邻立方外常数耦合消失（tetra 版 incoming 形） -/

/-- **邻立方消失**：`C'` 为 tetra 立方，`u=Q_A 1_{C0}` 在
`C'` 上被局部 `Q_B` 块湮灭（incoming 唯一角点）、由
mode-axis 只依赖 `tf`（两纤维值 `φ₀,φ₁`），且
`lambda_B=4β_B+1≠0`。湮灭给 `φ₀+φ₁=0`；contrast
`w_F`（`tf` 符号）满足 `Q_A w_F=w_F`（局部特征值
`2·½=1` + 外质量消失），自伴内积给 `φ₀=φ₁`。
故 `u` 在 `C'` 上逐点为零。 -/
theorem applyVec_eq_zero_on_neighbor
    {X Y A B C0 C' : Finset (Sq p q r)}
    {tf tg th : Sq p q r → ℕ} {βA βB : ℂ}
    (hs : IsSpectralPair X Y) (hA : A ⊆ Y)
    (hC0X : C0 ⊆ X) (hC'X : C' ⊆ X) (hdisj : Disjoint C' C0)
    (htet : TetraCube C' tf tg th)
    (hformA : ∀ x z, x ∈ C' → z ∈ C' →
      entry X A x z = βA + (1 / 2) *
        (if tf z = tf x then 1 else 0))
    (hformB : ∀ x w, x ∈ C' → w ∈ C' →
      entry X B x w = βB + (1 / 2) *
        (if tg w = tg x then 1 else 0))
    (hlamB : 4 * βB + 1 ≠ 0)
    (hmode : ∀ y y' z, y ∈ C' → y' ∈ C' → tf y = tf y' →
      entry X A y z = entry X A y' z)
    (hann : ∀ x ∈ C', ∀ z ∈ C0,
      ∑ w ∈ C', entry X B x w * entry X A w z = 0) :
    ∀ y ∈ C', applyVec X A
      (fun z => if z ∈ C0 then 1 else 0) y = 0 := by
  classical
  set v : Sq p q r → ℂ := fun z => if z ∈ C0 then 1 else 0
    with hv
  set u : Sq p q r → ℂ := applyVec X A v with hu_def
  have hu : ∀ y, u y = ∑ z ∈ C0, entry X A y z := by
    intro y
    show applyVec X A v y = _
    unfold applyVec
    rw [← Finset.sum_subset hC0X (fun z _ hz => by
      simp [hv, hz])]
    exact Finset.sum_congr rfl (fun z hz => by simp [hv, hz])
  -- incoming 湮灭传到 u
  have hann_u : ∀ x ∈ C', ∑ w ∈ C', entry X B x w * u w = 0 := by
    intro x hx
    calc ∑ w ∈ C', entry X B x w * u w
        = ∑ z ∈ C0, ∑ w ∈ C',
            entry X B x w * entry X A w z := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun w _ => by
            rw [hu w, Finset.mul_sum])
      _ = 0 := Finset.sum_eq_zero (fun z hz => hann x hx z hz)
  -- tf 像恰两值
  have himage_card : (C'.image tf).card = 2 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := C') (t := C'.image tf) (f := tf)
      (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    rw [htet.hcard, Finset.sum_congr rfl htet.hfiberF,
      Finset.sum_const, smul_eq_mul] at h
    omega
  obtain ⟨t0, t1, ht01, himage⟩ :=
    Finset.card_eq_two.mp himage_card
  have htf : ∀ w ∈ C', tf w = t0 ∨ tf w = t1 := by
    intro w hw
    have hmem : tf w ∈ C'.image tf :=
      Finset.mem_image.mpr ⟨w, hw, rfl⟩
    rw [himage] at hmem
    simpa using hmem
  obtain ⟨x0, hx0, htfx0⟩ : ∃ x ∈ C', tf x = t0 := by
    have hmem : t0 ∈ C'.image tf := by
      rw [himage]; simp
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx, hfx⟩
  obtain ⟨x1, hx1, htfx1⟩ : ∃ x ∈ C', tf x = t1 := by
    have hmem : t1 ∈ C'.image tf := by
      rw [himage]; simp
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx, hfx⟩
  set φ0 : ℂ := u x0 with hφ0
  set φ1 : ℂ := u x1 with hφ1
  have hu_form : ∀ w ∈ C',
      u w = if tf w = t0 then φ0 else φ1 := by
    intro w hw
    by_cases h : tf w = t0
    · rw [if_pos h, hφ0, hu w, hu x0]
      exact Finset.sum_congr rfl (fun z _ =>
        hmode w x0 z hw hx0 (h.trans htfx0.symm))
    · rw [if_neg h, hφ1, hu w, hu x1]
      have h1 : tf w = t1 := (htf w hw).resolve_left h
      exact Finset.sum_congr rfl (fun z _ =>
        hmode w x1 z hw hx1 (h1.trans htfx1.symm))
  -- u 在 C' 上总和与 tg 纤维和
  have hfiber0 : (C'.filter (fun w => tf w = t0)).card = 2 :=
    htet.hfiberF t0 (by rw [himage]; simp)
  have hsum_u : ∑ w ∈ C', u w = 2 * φ0 + 2 * φ1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not C'
      (fun w => tf w = t0) u
    have h1 : ∑ w ∈ C'.filter (fun w => tf w = t0), u w =
        2 * φ0 := by
      rw [Finset.sum_congr rfl (g := fun _ => φ0)
        (fun w hw => by
          rw [hu_form w (Finset.mem_filter.mp hw).1,
            if_pos (Finset.mem_filter.mp hw).2]),
        Finset.sum_const, hfiber0, nsmul_eq_mul]
      norm_num
    have h2 : ∑ w ∈ C'.filter (fun w => ¬ tf w = t0), u w =
        2 * φ1 := by
      have hcard : (C'.filter (fun w => ¬ tf w = t0)).card =
          2 := by
        have h := Finset.card_filter_add_card_filter_not
          (s := C') (p := fun w => tf w = t0)
        have hcard' := htet.hcard
        omega
      rw [Finset.sum_congr rfl (g := fun _ => φ1)
        (fun w hw => by
          rw [hu_form w (Finset.mem_filter.mp hw).1,
            if_neg (Finset.mem_filter.mp hw).2]),
        Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    rw [← hsplit, h1, h2]
  have hfiber_sum : ∀ x ∈ C',
      ∑ w ∈ C'.filter (fun w => tg w = tg x), u w =
        φ0 + φ1 := by
    intro x hx
    have hcard2 : (C'.filter (fun w => tg w = tg x)).card =
        2 := htet.hfiberG (tg x)
        (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    obtain ⟨w0, w1, hw01, hfilter⟩ :=
      Finset.card_eq_two.mp hcard2
    have hw0 : w0 ∈ C' ∧ tg w0 = tg x := by
      have : w0 ∈ C'.filter (fun w => tg w = tg x) := by
        rw [hfilter]; simp
      exact Finset.mem_filter.mp this
    have hw1 : w1 ∈ C' ∧ tg w1 = tg x := by
      have : w1 ∈ C'.filter (fun w => tg w = tg x) := by
        rw [hfilter]; simp
      exact Finset.mem_filter.mp this
    have htfne : tf w0 ≠ tf w1 :=
      htet.hsameG w0 hw0.1 w1 hw1.1 hw01
        (hw0.2.trans hw1.2.symm)
    rw [hfilter, Finset.sum_pair hw01,
      hu_form w0 hw0.1, hu_form w1 hw1.1]
    rcases htf w0 hw0.1 with h0 | h0 <;>
      rcases htf w1 hw1.1 with h1 | h1
    · exact absurd (h0.trans h1.symm) htfne
    · rw [if_pos h0, if_neg (by rw [h1]; exact fun e => ht01 e.symm)]
    · rw [if_neg (by rw [h0]; exact fun e => ht01 e.symm), if_pos h1]
      ring
    · exact absurd (h0.trans h1.symm) htfne
  -- 湮灭 ⇒ φ0+φ1=0
  have hφsum : φ0 + φ1 = 0 := by
    have h := hann_u x0 hx0
    have hexpand : ∑ w ∈ C', entry X B x0 w * u w =
        βB * (2 * φ0 + 2 * φ1) + (1 / 2) * (φ0 + φ1) := by
      rw [Finset.sum_congr rfl (g := fun w =>
        βB * u w + (1 / 2) *
          ((if tg w = tg x0 then 1 else 0) * u w))
        (fun w hw => by rw [hformB x0 w hx0 hw]; ring),
        Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u,
        ← Finset.mul_sum]
      congr 1
      congr 1
      calc ∑ w ∈ C', (if tg w = tg x0 then (1 : ℂ) else 0) *
            u w
          = ∑ w ∈ C', if tg w = tg x0 then u w else 0 :=
            Finset.sum_congr rfl (fun w _ => by
              by_cases h : tg w = tg x0 <;> simp [h])
        _ = ∑ w ∈ C'.filter (fun w => tg w = tg x0), u w :=
            (Finset.sum_filter _ _).symm
        _ = φ0 + φ1 := hfiber_sum x0 hx0
    rw [hexpand] at h
    have h2 : (4 * βB + 1) * (φ0 + φ1) = 0 := by
      linear_combination 2 * h
    exact (mul_eq_zero.mp h2).resolve_left hlamB
  -- contrast 向量 w_F
  set s : Sq p q r → ℂ := fun w =>
    if w ∈ C' then (if tf w = t0 then 1 else -1) else 0 with hs_def
  have hs_eig : ∀ x ∈ C', applyVec X A s x = s x := by
    intro x hx
    have happly : applyVec X A s x =
        ∑ z ∈ C', entry X A x z * s z := by
      unfold applyVec
      rw [← Finset.sum_subset hC'X (fun z _ hz => by
        simp [hs_def, hz])]
    have hs_sum : ∑ z ∈ C', s z = 0 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not C'
        (fun w => tf w = t0) s
      have h1 : ∑ z ∈ C'.filter (fun w => tf w = t0), s z =
          2 := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
          (fun z hz => by
            obtain ⟨hzC, hzt⟩ := Finset.mem_filter.mp hz
            simp [hs_def, hzC, hzt]),
          Finset.sum_const, hfiber0, nsmul_eq_mul]
        norm_num
      have h2 : ∑ z ∈ C'.filter (fun w => ¬ tf w = t0), s z =
          -2 := by
        have hcard : (C'.filter (fun w => ¬ tf w = t0)).card =
            2 := by
          have h := Finset.card_filter_add_card_filter_not
            (s := C') (p := fun w => tf w = t0)
          have hcard' := htet.hcard
          omega
        rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℂ))
          (fun z hz => by
            obtain ⟨hzC, hzt⟩ := Finset.mem_filter.mp hz
            simp [hs_def, hzC, hzt]),
          Finset.sum_const, hcard, nsmul_eq_mul]
        norm_num
      rw [← hsplit, h1, h2]; norm_num
    have hfiber_s : ∑ z ∈ C'.filter (fun z => tf z = tf x),
        s z = 2 * s x := by
      have hcard2 : (C'.filter (fun z => tf z = tf x)).card =
          2 := htet.hfiberF (tf x)
          (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rw [Finset.sum_congr rfl (g := fun _ => s x)
        (fun z hz => by
          obtain ⟨hzC, hzt⟩ := Finset.mem_filter.mp hz
          by_cases h : tf x = t0
          · simp [hs_def, hzC, hx, h, hzt.trans h]
          · have hz1 : ¬ tf z = t0 := fun e => h (hzt.symm.trans e)
            simp [hs_def, hzC, hx, h, hz1]),
        Finset.sum_const, hcard2, nsmul_eq_mul]
      norm_num
    rw [happly, Finset.sum_congr rfl (g := fun z =>
      βA * s z + (1 / 2) *
        ((if tf z = tf x then 1 else 0) * s z))
      (fun z hz => by rw [hformA x z hx hz]; ring),
      Finset.sum_add_distrib, ← Finset.mul_sum, hs_sum,
      ← Finset.mul_sum]
    have hite : ∑ z ∈ C',
        (if tf z = tf x then (1 : ℂ) else 0) * s z =
        2 * s x := by
      calc ∑ z ∈ C', (if tf z = tf x then (1 : ℂ) else 0) *
            s z
          = ∑ z ∈ C', if tf z = tf x then s z else 0 :=
            Finset.sum_congr rfl (fun z _ => by
              by_cases h : tf z = tf x <;> simp [h])
        _ = ∑ z ∈ C'.filter (fun z => tf z = tf x), s z :=
            (Finset.sum_filter _ _).symm
        _ = 2 * s x := hfiber_s
    rw [hite]
    ring
  have hs_out : ∀ y ∈ X, y ∉ C' → applyVec X A s y = 0 :=
    SquareBatch63B4.applyVec_eq_zero_outside_of_local_eigen_one
      hs ⟨x0, hC'X hx0⟩ hA hC'X
      (fun z _ hz => by simp [hs_def, hz]) hs_eig
  -- 自伴内积 ⇒ φ0=φ1
  have hinner : 2 * φ0 - 2 * φ1 = 0 := by
    have hleft : ∑ y ∈ X, star (s y) * u y =
        2 * φ0 - 2 * φ1 := by
      rw [← Finset.sum_subset hC'X (fun y _ hy => by
        simp [hs_def, hy])]
      have hsplit := Finset.sum_filter_add_sum_filter_not C'
        (fun w => tf w = t0) (fun y => star (s y) * u y)
      have h1 : ∑ y ∈ C'.filter (fun w => tf w = t0),
          star (s y) * u y = 2 * φ0 := by
        rw [Finset.sum_congr rfl (g := fun _ => φ0)
          (fun y hy => by
            obtain ⟨hyC, hyt⟩ := Finset.mem_filter.mp hy
            rw [hu_form y hyC, if_pos hyt]
            simp [hs_def, hyC, hyt]),
          Finset.sum_const, hfiber0, nsmul_eq_mul]
        norm_num
      have h2 : ∑ y ∈ C'.filter (fun w => ¬ tf w = t0),
          star (s y) * u y = -2 * φ1 := by
        have hcard : (C'.filter (fun w => ¬ tf w = t0)).card =
            2 := by
          have h := Finset.card_filter_add_card_filter_not
            (s := C') (p := fun w => tf w = t0)
          have hcard' := htet.hcard
          omega
        rw [Finset.sum_congr rfl (g := fun _ => -φ1)
          (fun y hy => by
            obtain ⟨hyC, hyt⟩ := Finset.mem_filter.mp hy
            rw [hu_form y hyC, if_neg hyt]
            simp [hs_def, hyC, hyt]),
          Finset.sum_const, hcard, nsmul_eq_mul]
        ring
      rw [← hsplit, h1, h2]; ring
    have hright : ∑ y ∈ X, star (applyVec X A s y) * v y = 0 := by
      rw [← Finset.sum_subset hC0X (fun y _ hy => by
        simp [hv, hy])]
      apply Finset.sum_eq_zero
      intro y hy
      have hyX : y ∈ X := hC0X hy
      have hyC' : y ∉ C' := fun h =>
        Finset.disjoint_left.mp hdisj h hy
      rw [hs_out y hyX hyC']
      simp
    have hcomm := sum_star_applyVec_comm (X := X) (A := A) s v
    rw [hleft, hright] at hcomm
    exact hcomm
  have hφ0' : φ0 = 0 := by
    linear_combination hφsum / 2 + hinner / 4
  have hφ1' : φ1 = 0 := by
    linear_combination hφsum / 2 - hinner / 4
  intro y hy
  rw [hu_form y hy, hφ0', hφ1']
  simp

/-! ## §4 通用主引理：二元轴常数方向无外耦合 ⇒ 矛盾 -/

/-- **tetra 二元轴矛盾（轴抽象）**：`A` 为二元轴块
（常数对角 `4βA+1=1/15`），`B/C` 为奇轴块
（`4β+1≠0`），每立方 tetra。`u=Q_A 1_C` 立方内
`=1/15`、立方外逐点零（offblock + 邻立方消失），
范数恒等式 `4·(1/15)²=4·(1/15)` 矛盾。 -/
theorem tetra_binary_contradiction
    {X Y A B C : Finset (Sq p q r)}
    {f g h tf tg th : Sq p q r → ℕ} {βA βB βC : ℂ}
    {a b c : ℕ}
    (hs : IsSpectralPair X Y) (habs : AbsBlocks X Y A B C f g h)
    (hformA : ∀ x z, x ∈ X → z ∈ X →
      f x = f z → g x = g z → h x = h z →
      entry X A x z = βA + (1 / 2) *
        (if tf z = tf x then 1 else 0))
    (hformB : ∀ x z, x ∈ X → z ∈ X →
      f x = f z → g x = g z → h x = h z →
      entry X B x z = βB + (1 / 2) *
        (if tg z = tg x then 1 else 0))
    (hformC : ∀ x z, x ∈ X → z ∈ X →
      f x = f z → g x = g z → h x = h z →
      entry X C x z = βC + (1 / 2) *
        (if th z = th x then 1 else 0))
    (hmodeA : ∀ y y' z, f y = f y' → g y = g y' →
      h y = h y' → tf y = tf y' →
      entry X A y z = entry X A y' z)
    (hlamA : 4 * βA + 1 = 1 / 15)
    (hlamB : 4 * βB + 1 ≠ 0)
    (hlamC : 4 * βC + 1 ≠ 0)
    (htet0 : TetraCube
      (X.filter (fun w => f w = a ∧ g w = b ∧ h w = c))
      tf tg th)
    (hneigG : ∀ y ∈ X, g y ≠ b → TetraCube
      (X.filter (fun w => f w = a ∧ g w = g y ∧ h w = c))
      tf tg th)
    (hneigH : ∀ y ∈ X, h y ≠ c → TetraCube
      (X.filter (fun w => f w = a ∧ g w = b ∧ h w = h y))
      tf tg th) :
    False := by
  classical
  set C0 : Finset (Sq p q r) :=
    X.filter (fun w => f w = a ∧ g w = b ∧ h w = c) with hC0
  set v : Sq p q r → ℂ := fun z => if z ∈ C0 then 1 else 0
    with hv
  set u : Sq p q r → ℂ := applyVec X A v with hu_def
  have hC0X : C0 ⊆ X := Finset.filter_subset _ _
  have hmemC0 : ∀ w, w ∈ C0 ↔
      w ∈ X ∧ f w = a ∧ g w = b ∧ h w = c := by
    intro w
    simp [hC0]
  obtain ⟨x0, hx0⟩ : C0.Nonempty := by
    rw [← Finset.card_pos, htet0.hcard]; norm_num
  have hu : ∀ y, u y = ∑ z ∈ C0, entry X A y z := by
    intro y
    show applyVec X A v y = _
    unfold applyVec
    rw [← Finset.sum_subset hC0X (fun z _ hz => by
      simp [hv, hz])]
    exact Finset.sum_congr rfl (fun z hz => by simp [hv, hz])
  -- 立方内 u = 1/15
  have hinside : ∀ x ∈ C0, u x = 1 / 15 := by
    intro x hx
    obtain ⟨hxX, hfx, hgx, hhx⟩ := (hmemC0 x).mp hx
    rw [hu x, Finset.sum_congr rfl (g := fun z =>
      βA + (1 / 2) * (if tf z = tf x then 1 else 0))
      (fun z hz => by
        obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC0 z).mp hz
        exact hformA x z hxX hzX (hfx.trans hfz.symm)
          (hgx.trans hgz.symm) (hhx.trans hhz.symm)),
      Finset.sum_add_distrib, Finset.sum_const, htet0.hcard,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hite : ∑ z ∈ C0,
        (if tf z = tf x then (1 : ℂ) else 0) = 2 := by
      calc ∑ z ∈ C0, (if tf z = tf x then (1 : ℂ) else 0)
          = ∑ z ∈ C0.filter (fun z => tf z = tf x), 1 :=
            (Finset.sum_filter _ _).symm
        _ = 2 := by
            rw [Finset.sum_const,
              htet0.hfiberF (tf x)
                (Finset.mem_image.mpr ⟨x, hx, rfl⟩),
              nsmul_eq_mul]
            norm_num
    rw [hite]
    have := hlamA
    push_cast
    linear_combination this
  -- 立方外 u = 0
  have houtside : ∀ y ∈ X, y ∉ C0 → u y = 0 := by
    intro y hy hyC0
    by_cases hf : f y = a
    · by_cases hg : g y = b
      · by_cases hh : h y = c
        · exact absurd ((hmemC0 y).mpr ⟨hy, hf, hg, hh⟩) hyC0
        · -- h 邻立方：C 块湮灭
          set C' : Finset (Sq p q r) :=
            X.filter (fun w => f w = a ∧ g w = b ∧ h w = h y)
            with hC'
          have hyC' : y ∈ C' := by
            simp [hC', hy, hf, hg]
          have hmemC' : ∀ w, w ∈ C' ↔
              w ∈ X ∧ f w = a ∧ g w = b ∧ h w = h y := by
            intro w; simp [hC']
          have hvanish := applyVec_eq_zero_on_neighbor
            (B := C) (tg := th) (th := tg) (βB := βC)
            hs habs.hA hC0X (Finset.filter_subset _ _)
            (by
              rw [Finset.disjoint_left]
              intro w hwC' hwC0
              obtain ⟨-, -, -, hw3⟩ := (hmemC' w).mp hwC'
              obtain ⟨-, -, -, hw3'⟩ := (hmemC0 w).mp hwC0
              exact hh (hw3.symm.trans hw3'))
            (hneigH y hy hh).swapGH
            (fun x z hx hz => by
              obtain ⟨hxX, hfx, hgx, hhx⟩ := (hmemC' x).mp hx
              obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC' z).mp hz
              exact hformA x z hxX hzX (hfx.trans hfz.symm)
                (hgx.trans hgz.symm) (hhx.trans hhz.symm))
            (fun x z hx hz => by
              obtain ⟨hxX, hfx, hgx, hhx⟩ := (hmemC' x).mp hx
              obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC' z).mp hz
              exact hformC x z hxX hzX (hfx.trans hfz.symm)
                (hgx.trans hgz.symm) (hhx.trans hhz.symm))
            hlamC
            (fun w w' z hw hw' htf => by
              obtain ⟨-, hfw, hgw, hhw⟩ := (hmemC' w).mp hw
              obtain ⟨-, hfw', hgw', hhw'⟩ := (hmemC' w').mp hw'
              exact hmodeA w w' z (hfw.trans hfw'.symm)
                (hgw.trans hgw'.symm) (hhw.trans hhw'.symm) htf)
            (fun x hx z hz => by
              obtain ⟨hxX, hfx, hgx, hhx⟩ := (hmemC' x).mp hx
              obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC0 z).mp hz
              have hann := habs.rotate.rotate.incoming_annihilation
                hs hxX hzX (by rw [hhx, hhz]; exact hh)
                (hfx.trans hfz.symm) (hgx.trans hgz.symm)
              have hset : X.filter (fun w =>
                  h w = h x ∧ f w = f x ∧ g w = g x) = C' := by
                ext w
                simp only [hC', Finset.mem_filter]
                rw [hfx, hgx, hhx]
                tauto
              rwa [hset] at hann)
          exact hvanish y hyC'
      · by_cases hh : h y = c
        · -- g 邻立方：B 块湮灭
          set C' : Finset (Sq p q r) :=
            X.filter (fun w => f w = a ∧ g w = g y ∧ h w = c)
            with hC'
          have hyC' : y ∈ C' := by
            simp [hC', hy, hf, hh]
          have hmemC' : ∀ w, w ∈ C' ↔
              w ∈ X ∧ f w = a ∧ g w = g y ∧ h w = c := by
            intro w; simp [hC']
          have hvanish := applyVec_eq_zero_on_neighbor
            (B := B) (tg := tg) (βB := βB)
            hs habs.hA hC0X (Finset.filter_subset _ _)
            (by
              rw [Finset.disjoint_left]
              intro w hwC' hwC0
              obtain ⟨-, -, hw2, -⟩ := (hmemC' w).mp hwC'
              obtain ⟨-, -, hw2', -⟩ := (hmemC0 w).mp hwC0
              exact hg (hw2.symm.trans hw2'))
            (hneigG y hy hg)
            (fun x z hx hz => by
              obtain ⟨hxX, hfx, hgx, hhx⟩ := (hmemC' x).mp hx
              obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC' z).mp hz
              exact hformA x z hxX hzX (hfx.trans hfz.symm)
                (hgx.trans hgz.symm) (hhx.trans hhz.symm))
            (fun x z hx hz => by
              obtain ⟨hxX, hfx, hgx, hhx⟩ := (hmemC' x).mp hx
              obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC' z).mp hz
              exact hformB x z hxX hzX (hfx.trans hfz.symm)
                (hgx.trans hgz.symm) (hhx.trans hhz.symm))
            hlamB
            (fun w w' z hw hw' htf => by
              obtain ⟨-, hfw, hgw, hhw⟩ := (hmemC' w).mp hw
              obtain ⟨-, hfw', hgw', hhw'⟩ := (hmemC' w').mp hw'
              exact hmodeA w w' z (hfw.trans hfw'.symm)
                (hgw.trans hgw'.symm) (hhw.trans hhw'.symm) htf)
            (fun x hx z hz => by
              obtain ⟨hxX, hfx, hgx, hhx⟩ := (hmemC' x).mp hx
              obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC0 z).mp hz
              have hann := habs.swapAB.incoming_annihilation
                hs hxX hzX (by rw [hgx, hgz]; exact hg)
                (hfx.trans hfz.symm) (hhx.trans hhz.symm)
              have hset : X.filter (fun w =>
                  g w = g x ∧ f w = f x ∧ h w = h x) = C' := by
                ext w
                simp only [hC', Finset.mem_filter]
                rw [hfx, hgx, hhx]
                tauto
              rwa [hset] at hann)
          exact hvanish y hyC'
        · -- g/h 双异：≥2 轴 offblock
          rw [hu y]
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzX, hfz, hgz, hhz⟩ := (hmemC0 z).mp hz
          exact habs.rotate.rotate.entry_B_eq_zero_of_fh_ne
            hs hy hzX (by rw [hhz]; exact hh)
            (by rw [hgz]; exact hg)
    · -- 本轴异：offblock
      rw [hu y]
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨hzX, hfz, -, -⟩ := (hmemC0 z).mp hz
      exact habs.hoffA y hy z hzX (by rw [hfz]; exact hf)
  -- 范数恒等式矛盾
  have hnorm := SquareBatch63B4.sum_star_applyVec_mul
    hs ⟨x0, hC0X hx0⟩ habs.hA v
  have hleft : ∑ x ∈ X, star (u x) * u x = 4 * (1 / 225) := by
    rw [← Finset.sum_subset hC0X (fun x hxX hxC0 => by
      rw [houtside x hxX hxC0]; simp)]
    rw [Finset.sum_congr rfl (g := fun _ =>
      star (1 / 15 : ℂ) * (1 / 15))
      (fun x hx => by rw [hinside x hx]),
      Finset.sum_const, htet0.hcard, nsmul_eq_mul]
    norm_num [Complex.star_def]
  have hright : ∑ z ∈ X, star (v z) * u z = 4 * (1 / 15) := by
    rw [← Finset.sum_subset hC0X (fun z _ hz => by
      simp [hv, hz])]
    rw [Finset.sum_congr rfl (g := fun _ => (1 / 15 : ℂ))
      (fun z hz => by
        rw [hinside z hz]; simp [hv, hz]),
      Finset.sum_const, htet0.hcard, nsmul_eq_mul]
    norm_num
  rw [hleft, hright] at hnorm
  norm_num at hnorm

/-! ## §5 实例化：ThreeType221Core11 无条件 -/

set_option maxHeartbeats 1600000 in
/-- **`ThreeType221Core11` 无条件**（note-221 §1 三对型）：
二元轴常数对角 `λ_F=1/15`（奇轴中心块为空、`z_F=2`），
§4 通用引理给矛盾。六置换按二元轴位置分组。 -/
theorem threeType221Core11_75 :
    SquareBatch11C.ThreeType221Core11 := by
  intro p q r _ _ _ X Y hhyps _ _ _ _ hperm hN hcenter2 hcube4
    _ _ ha0 ha1 ha2 hdiff hdata9 hextra
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    hline, -⟩ := hhyps
  obtain ⟨-, huni0, huni1, huni2, -, -⟩ := hdata9
  obtain ⟨cP, cQ, cR, habsC⟩ :=
    SquareBatch62B4.exists_centerAbsorption hp hq hr hpq hpr hqr
      hline
  have habs := SquareBatch62B4.absBlocks_of_centerAbsorption
    hp hq hr hpq hpr hqr hs hY.1 habsC
  have harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [← SquareBatch2B.armTot_image_ePt_zero,
      SquareStar.armTot_uniform huni0]
    simp
  have harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    rw [← SquareBatch2B.armTot_image_ePt_one,
      SquareStar.armTot_uniform huni1]
    simp
  have harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    rw [← SquareBatch2B.armTot_image_ePt_two,
      SquareStar.armTot_uniform huni2]
    simp
  have hformP : ∀ x z, x ∈ X → z ∈ X →
      lowP x = lowP z → lowQ x = lowQ z → lowR x = lowR z →
      entry X (absP Y cP) x z =
        ((cP.card : ℂ) -
          SquareStar.aCount (Y.image SquareStar.ePt) 0) / 120 +
          (1 / 2) * (if topP z = topP x then 1 else 0) := by
    intro x z hx hz hP hQ hR
    show entry X (armP Y ∪ cP) x z = _
    exact entry_form_of_arm
      (Disjoint.mono (le_refl _) habsC.hsubP
        SquareBatch11C.disjoint_center_armP.symm)
      habsC.hsubP hN ha0 harmP hz
      (SquareBatch61B4.entry_armP_cube hp hq hr hpq hpr hqr
        hs hY huni0 hz hP hQ hR)
      (by rw [SquareBatch62B4.entry_center_subset_const
          habsC.hsubP hP hQ hR,
        SquareBatch58B2.entry_diag hz, hN]; norm_num)
  have hformQ : ∀ x z, x ∈ X → z ∈ X →
      lowP x = lowP z → lowQ x = lowQ z → lowR x = lowR z →
      entry X (absQ Y cQ) x z =
        ((cQ.card : ℂ) -
          SquareStar.aCount (Y.image SquareStar.ePt) 1) / 120 +
          (1 / 2) * (if topQ z = topQ x then 1 else 0) := by
    intro x z hx hz hP hQ hR
    show entry X (armQ Y ∪ cQ) x z = _
    exact entry_form_of_arm
      (Disjoint.mono (le_refl _) habsC.hsubQ
        SquareBatch11C.disjoint_center_armQ.symm)
      habsC.hsubQ hN ha1 harmQ hz
      (SquareBatch61B4.entry_armQ_cube hp hq hr hpq hpr hqr
        hs hY huni1 hz hP hQ hR)
      (by rw [SquareBatch62B4.entry_center_subset_const
          habsC.hsubQ hP hQ hR,
        SquareBatch58B2.entry_diag hz, hN]; norm_num)
  have hformR : ∀ x z, x ∈ X → z ∈ X →
      lowP x = lowP z → lowQ x = lowQ z → lowR x = lowR z →
      entry X (absR Y cR) x z =
        ((cR.card : ℂ) -
          SquareStar.aCount (Y.image SquareStar.ePt) 2) / 120 +
          (1 / 2) * (if topR z = topR x then 1 else 0) := by
    intro x z hx hz hP hQ hR
    show entry X (armR Y ∪ cR) x z = _
    exact entry_form_of_arm
      (Disjoint.mono (le_refl _) habsC.hsubR
        SquareBatch11C.disjoint_center_armR.symm)
      habsC.hsubR hN ha2 harmR hz
      (SquareBatch61B4.entry_armR_cube hp hq hr hpq hpr hqr
        hs hY huni2 hz hP hQ hR)
      (by rw [SquareBatch62B4.entry_center_subset_const
          habsC.hsubR hP hQ hR,
        SquareBatch58B2.entry_diag hz, hN]; norm_num)
  have hmodeP : ∀ y y' z, lowP y = lowP y' → lowQ y = lowQ y' →
      lowR y = lowR y' → topP y = topP y' →
      entry X (absP Y cP) y z = entry X (absP Y cP) y' z :=
    fun y y' z hP hQ hR ht =>
      SquareBatch62B4.entry_absP_eq_of_cube_topP_eq
        hp hq hr hpq hpr hqr hs hY.1 habsC.hsubP hP hQ hR ht
  have hmodeQ : ∀ y y' z, lowP y = lowP y' → lowQ y = lowQ y' →
      lowR y = lowR y' → topQ y = topQ y' →
      entry X (absQ Y cQ) y z = entry X (absQ Y cQ) y' z :=
    fun y y' z hP hQ hR ht =>
      SquareBatch62B4.entry_absQ_eq_of_cube_topQ_eq
        hp hq hr hpq hpr hqr hs hY.1 habsC.hsubQ hP hQ hR ht
  have hmodeR : ∀ y y' z, lowP y = lowP y' → lowQ y = lowQ y' →
      lowR y = lowR y' → topR y = topR y' →
      entry X (absR Y cR) y z = entry X (absR Y cR) y' z :=
    fun y y' z hP hQ hR ht =>
      SquareBatch62B4.entry_absR_eq_of_cube_topR_eq
        hp hq hr hpq hpr hqr hs hY.1 habsC.hsubR hP hQ hR ht
  -- 三种轴序的 tetra 立方数据
  have htetraP : ∀ a b c, a < p → b < q → c < r →
      TetraCube (X.filter (fun w =>
        lowP w = a ∧ lowQ w = b ∧ lowR w = c))
        topP topQ topR := by
    intro a b c ha hb hc
    exact tetraCube_of_data (hcube4 a ha b hb c hc)
      (hextra.2.2.2 a ha b hb c hc).1
      (hextra.2.2.2 a ha b hb c hc).2.1
      (hextra.2.2.2 a ha b hb c hc).2.2
      (fun x hx x' hx' hne => hdiff a b c x hx x' hx' hne)
  have htetraQ : ∀ a b c, a < p → b < q → c < r →
      TetraCube (X.filter (fun w =>
        lowQ w = b ∧ lowP w = a ∧ lowR w = c))
        topQ topP topR := by
    intro a b c ha hb hc
    have hset : X.filter (fun w =>
        lowQ w = b ∧ lowP w = a ∧ lowR w = c) =
        cube X a b c := by
      ext w
      simp only [cube, Finset.mem_filter]
      tauto
    rw [hset]
    exact tetraCube_of_data (hcube4 a ha b hb c hc)
      (hextra.2.2.2 a ha b hb c hc).2.1
      (hextra.2.2.2 a ha b hb c hc).1
      (hextra.2.2.2 a ha b hb c hc).2.2
      (fun x hx x' hx' hne => by
        rcases hdiff a b c x hx x' hx' hne with
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h2, h1, h3⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩))
  have htetraR : ∀ a b c, a < p → b < q → c < r →
      TetraCube (X.filter (fun w =>
        lowR w = c ∧ lowP w = a ∧ lowQ w = b))
        topR topP topQ := by
    intro a b c ha hb hc
    have hset : X.filter (fun w =>
        lowR w = c ∧ lowP w = a ∧ lowQ w = b) =
        cube X a b c := by
      ext w
      simp only [cube, Finset.mem_filter]
      tauto
    rw [hset]
    exact tetraCube_of_data (hcube4 a ha b hb c hc)
      (hextra.2.2.2 a ha b hb c hc).2.2
      (hextra.2.2.2 a ha b hb c hc).1
      (hextra.2.2.2 a ha b hb c hc).2.1
      (fun x hx x' hx' hne => by
        rcases hdiff a b c x hx x' hx' hne with
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inl ⟨h2, h1, h3⟩
        · exact Or.inr (Or.inl ⟨h2, h1, h3⟩))
  -- 奇轴中心块为空
  have hcPempty : 3 ≤ p → cP = ∅ := fun hp3 =>
    eq_empty_of_lines_card_ge habsC.hsubP hcenter2 (by
      obtain ⟨lines, hlines, -, hbi⟩ := habsC.hlinesP
      exact ⟨lines, fun ℓ hℓ => by
        obtain ⟨w, rfl⟩ := hlines ℓ hℓ
        rw [card_lineP hp.pos]; exact hp3, hbi⟩)
  have hcQempty : 3 ≤ q → cQ = ∅ := fun hq3 =>
    eq_empty_of_lines_card_ge habsC.hsubQ hcenter2 (by
      obtain ⟨lines, hlines, -, hbi⟩ := habsC.hlinesQ
      exact ⟨lines, fun ℓ hℓ => by
        obtain ⟨w, rfl⟩ := hlines ℓ hℓ
        rw [card_lineQ hq.pos]; exact hq3, hbi⟩)
  have hcRempty : 3 ≤ r → cR = ∅ := fun hr3 =>
    eq_empty_of_lines_card_ge habsC.hsubR hcenter2 (by
      obtain ⟨lines, hlines, -, hbi⟩ := habsC.hlinesR
      exact ⟨lines, fun ℓ hℓ => by
        obtain ⟨w, rfl⟩ := hlines ℓ hℓ
        rw [card_lineR hr.pos]; exact hr3, hbi⟩)
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · -- (2,3,5)：二元轴 P
    have ha0' : SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        30 := by omega
    have ha1' : SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        20 := by omega
    have ha2' : SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        12 := by omega
    have hcQ : cQ = ∅ := hcQempty (by norm_num)
    have hcR : cR = ∅ := hcRempty (by norm_num)
    have hcPcard : cP.card = 2 := by
      have h := habsC.hunion
      rw [hcQ, hcR] at h
      simp only [Finset.union_empty] at h
      rw [h]; exact hcenter2
    exact tetra_binary_contradiction hs habs hformP hformQ hformR
      hmodeP
      (by rw [hcPcard, ha0']; norm_num)
      (by rw [hcQ, ha1']; norm_num)
      (by rw [hcR, ha2']; norm_num)
      (htetraP 0 0 0 (by norm_num) (by norm_num) (by norm_num))
      (fun y hy _ => htetraP 0 (lowQ y) 0 (by norm_num)
        (lowQ_lt hq.pos y) (by norm_num))
      (fun y hy _ => htetraP 0 0 (lowR y) (by norm_num)
        (by norm_num) (lowR_lt hr.pos y))
  · -- (2,5,3)：二元轴 P
    have ha0' : SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        30 := by omega
    have ha1' : SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        12 := by omega
    have ha2' : SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        20 := by omega
    have hcQ : cQ = ∅ := hcQempty (by norm_num)
    have hcR : cR = ∅ := hcRempty (by norm_num)
    have hcPcard : cP.card = 2 := by
      have h := habsC.hunion
      rw [hcQ, hcR] at h
      simp only [Finset.union_empty] at h
      rw [h]; exact hcenter2
    exact tetra_binary_contradiction hs habs hformP hformQ hformR
      hmodeP
      (by rw [hcPcard, ha0']; norm_num)
      (by rw [hcQ, ha1']; norm_num)
      (by rw [hcR, ha2']; norm_num)
      (htetraP 0 0 0 (by norm_num) (by norm_num) (by norm_num))
      (fun y hy _ => htetraP 0 (lowQ y) 0 (by norm_num)
        (lowQ_lt hq.pos y) (by norm_num))
      (fun y hy _ => htetraP 0 0 (lowR y) (by norm_num)
        (by norm_num) (lowR_lt hr.pos y))
  · -- (3,2,5)：二元轴 Q
    have ha0' : SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        20 := by omega
    have ha1' : SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        30 := by omega
    have ha2' : SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        12 := by omega
    have hcP : cP = ∅ := hcPempty (by norm_num)
    have hcR : cR = ∅ := hcRempty (by norm_num)
    have hcQcard : cQ.card = 2 := by
      have h := habsC.hunion
      rw [hcP, hcR] at h
      simp only [Finset.empty_union, Finset.union_empty] at h
      rw [h]; exact hcenter2
    exact tetra_binary_contradiction hs habs.swapAB
      (fun x z hx hz hQ hP hR => hformQ x z hx hz hP hQ hR)
      (fun x z hx hz hQ hP hR => hformP x z hx hz hP hQ hR)
      (fun x z hx hz hQ hP hR => hformR x z hx hz hP hQ hR)
      (fun y y' z hQ hP hR ht => hmodeQ y y' z hP hQ hR ht)
      (by rw [hcQcard, ha1']; norm_num)
      (by rw [hcP, ha0']; norm_num)
      (by rw [hcR, ha2']; norm_num)
      (htetraQ 0 0 0 (by norm_num) (by norm_num) (by norm_num))
      (fun y hy _ => htetraQ (lowP y) 0 0 (lowP_lt hp.pos y)
        (by norm_num) (by norm_num))
      (fun y hy _ => htetraQ 0 0 (lowR y) (by norm_num)
        (by norm_num) (lowR_lt hr.pos y))
  · -- (3,5,2)：二元轴 R
    have ha0' : SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        20 := by omega
    have ha1' : SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        12 := by omega
    have ha2' : SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        30 := by omega
    have hcP : cP = ∅ := hcPempty (by norm_num)
    have hcQ : cQ = ∅ := hcQempty (by norm_num)
    have hcRcard : cR.card = 2 := by
      have h := habsC.hunion
      rw [hcP, hcQ] at h
      simp only [Finset.empty_union] at h
      rw [h]; exact hcenter2
    exact tetra_binary_contradiction hs habs.rotate.rotate
      (fun x z hx hz hR hP hQ => hformR x z hx hz hP hQ hR)
      (fun x z hx hz hR hP hQ => hformP x z hx hz hP hQ hR)
      (fun x z hx hz hR hP hQ => hformQ x z hx hz hP hQ hR)
      (fun y y' z hR hP hQ ht => hmodeR y y' z hP hQ hR ht)
      (by rw [hcRcard, ha2']; norm_num)
      (by rw [hcP, ha0']; norm_num)
      (by rw [hcQ, ha1']; norm_num)
      (htetraR 0 0 0 (by norm_num) (by norm_num) (by norm_num))
      (fun y hy _ => htetraR (lowP y) 0 0 (lowP_lt hp.pos y)
        (by norm_num) (by norm_num))
      (fun y hy _ => htetraR 0 (lowQ y) 0 (by norm_num)
        (lowQ_lt hq.pos y) (by norm_num))
  · -- (5,2,3)：二元轴 Q
    have ha0' : SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        12 := by omega
    have ha1' : SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        30 := by omega
    have ha2' : SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        20 := by omega
    have hcP : cP = ∅ := hcPempty (by norm_num)
    have hcR : cR = ∅ := hcRempty (by norm_num)
    have hcQcard : cQ.card = 2 := by
      have h := habsC.hunion
      rw [hcP, hcR] at h
      simp only [Finset.empty_union, Finset.union_empty] at h
      rw [h]; exact hcenter2
    exact tetra_binary_contradiction hs habs.swapAB
      (fun x z hx hz hQ hP hR => hformQ x z hx hz hP hQ hR)
      (fun x z hx hz hQ hP hR => hformP x z hx hz hP hQ hR)
      (fun x z hx hz hQ hP hR => hformR x z hx hz hP hQ hR)
      (fun y y' z hQ hP hR ht => hmodeQ y y' z hP hQ hR ht)
      (by rw [hcQcard, ha1']; norm_num)
      (by rw [hcP, ha0']; norm_num)
      (by rw [hcR, ha2']; norm_num)
      (htetraQ 0 0 0 (by norm_num) (by norm_num) (by norm_num))
      (fun y hy _ => htetraQ (lowP y) 0 0 (lowP_lt hp.pos y)
        (by norm_num) (by norm_num))
      (fun y hy _ => htetraQ 0 0 (lowR y) (by norm_num)
        (by norm_num) (lowR_lt hr.pos y))
  · -- (5,3,2)：二元轴 R
    have ha0' : SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        12 := by omega
    have ha1' : SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        20 := by omega
    have ha2' : SquareStar.aCount (Y.image SquareStar.ePt) 2 =
        30 := by omega
    have hcP : cP = ∅ := hcPempty (by norm_num)
    have hcQ : cQ = ∅ := hcQempty (by norm_num)
    have hcRcard : cR.card = 2 := by
      have h := habsC.hunion
      rw [hcP, hcQ] at h
      simp only [Finset.empty_union] at h
      rw [h]; exact hcenter2
    exact tetra_binary_contradiction hs habs.rotate.rotate
      (fun x z hx hz hR hP hQ => hformR x z hx hz hP hQ hR)
      (fun x z hx hz hR hP hQ => hformP x z hx hz hP hQ hR)
      (fun x z hx hz hR hP hQ => hformQ x z hx hz hP hQ hR)
      (fun y y' z hR hP hQ ht => hmodeR y y' z hP hQ hR ht)
      (by rw [hcRcard, ha2']; norm_num)
      (by rw [hcP, ha0']; norm_num)
      (by rw [hcQ, ha1']; norm_num)
      (htetraR 0 0 0 (by norm_num) (by norm_num) (by norm_num))
      (fun y hy _ => htetraR (lowP y) 0 0 (lowP_lt hp.pos y)
        (by norm_num) (by norm_num))
      (fun y hy _ => htetraR 0 (lowQ y) 0 (by norm_num)
        (lowQ_lt hq.pos y) (by norm_num))

/-- **221 供给归二核心**：Triple/None（75B5）+ Three
（本文件）无条件，残余恰 One/Two 两核心原签名。 -/
theorem pureFreePeeled_of_two_cores75
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11) :
    SquareBatch2B.PureFreePeeledSupply :=
  SquareBatch75B5.pureFreePeeled_of_three_cores75
    hone htwo threeType221Core11_75

/-! ## 回归例与验收 -/

/-- 回归例：Three 核心在 `(2,3,5)` 真调用（假设为核心
原形在该素数组的实例，不冒充谱对存在）。 -/
theorem example75b8_three_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (hnotriple : ¬ SquareBatch4C.TripleType X)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (h12 : SquareBatch4C.PairType12 X)
    (hN : X.card = 120)
    (hcenter2 : (centerCube Y).card = 2)
    (hcube4 : ∀ a < 2, ∀ b < 3, ∀ c < 5,
      (cube X a b c).card = 4)
    (hline : ∃ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ ∧
      ℓ = centerCube Y ∧ (2 = 2 ∨ 3 = 2 ∨ 5 = 2))
    (hconst : ∀ a < 2, ∀ b < 3, ∀ c < 5,
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topP x = topP x') ∧
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topQ x = topQ x') ∧
      (¬ ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topR x = topR x'))
    (ha0 : 2 * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
      60)
    (ha1 : 3 * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      60)
    (ha2 : 5 * SquareStar.aCount (Y.image SquareStar.ePt) 2 =
      60)
    (hdiff : ∀ a b c : ℕ, ∀ x ∈ cube X a b c,
      ∀ x' ∈ cube X a b c, x ≠ x' →
      (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
        topR x = topR x') ∨
      (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
        topQ x = topQ x') ∨
      (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
        topP x = topP x'))
    (hdata9 : SquareBatch9C.CenterLineData 2 3 5 X Y ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
      ((2 = 2 ∧ 3 = 3 ∧ 5 = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
       (2 = 2 ∧ 3 = 5 ∧ 5 = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
       (2 = 3 ∧ 3 = 2 ∧ 5 = 5 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 12) ∨
       (2 = 3 ∧ 3 = 5 ∧ 5 = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30) ∨
       (2 = 5 ∧ 3 = 2 ∧ 5 = 3 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 30 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 20) ∨
       (2 = 5 ∧ 3 = 3 ∧ 5 = 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = 12 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 1 = 20 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 = 30)) ∧
      ∃ ℓ : Finset (Sq 2 3 5), ℓ ⊆ centerCube Y ∧
        IsTopLine ℓ ∧ ℓ.card = 2)
    (hextra : SquareBatch11C.ThreeType221Extra11 2 3 5 X Y) :
    False :=
  threeType221Core11_75 hhyps hnotriple h01 h02 h12
    (Or.inl ⟨rfl, rfl, rfl⟩) hN hcenter2 hcube4 hline hconst
    ha0 ha1 ha2 hdiff hdata9 hextra

/-- 回归例：221 供给归二核心真调用。 -/
theorem example75b8_peeled
    (hone : SquareBatch11C.OneType221Core11)
    (htwo : SquareBatch11C.TwoType221Core11) :
    SquareBatch2B.PureFreePeeledSupply :=
  pureFreePeeled_of_two_cores75 hone htwo

/-! ## 残余登记（精确）

`ThreeType221Core11` 原签名无条件闭合
（`threeType221Core11_75`，六置换全覆盖）。
221 五案中 Triple/None（75B5）+ Three（本文件）
已无条件；`PureFreePeeledSupply` 残余恰
One/Two 两核心原签名（`pureFreePeeled_of_two_cores75`
假设逐项），本体不在本线范围。
-/

#check @threeType221Core11_75
#check @pureFreePeeled_of_two_cores75
#check @tetra_binary_contradiction
#check @applyVec_eq_zero_on_neighbor
#check @example75b8_three_235
#check @example75b8_peeled
#print axioms threeType221Core11_75
#print axioms pureFreePeeled_of_two_cores75
#print axioms tetra_binary_contradiction
#print axioms applyVec_eq_zero_on_neighbor
#print axioms example75b8_three_235
#print axioms example75b8_peeled

end PaqBRC.SquareBatch75B8
