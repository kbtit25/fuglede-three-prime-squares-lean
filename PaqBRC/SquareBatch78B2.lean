module

public import PaqBRC.SquareBatch77B1
public import PaqBRC.SquareBatch77B2
public import PaqBRC.SquareBatch78B1

@[expose] public section

/-!
# 三平方 batch78 线 B2：hPQ actual nonfull/full

派单：root clarification C（one-full-endpoint mode
isolation）+ D（raw QMQ derivation，`QMQ = -Q/(m-1)`
explicit raw compression），77B1 mode projection/rank
supply、77B2 hPQ 精确签名与 nonfull/full back-half
assembly、76B1/76B2 备件。B1 线（78B1 local source）
已真闭合，本文件 import 并真消费
`oneTypePQ_cubes_full78`（actual cube fullness /
较小轴 center-zero）；其余未接线处以显式 actual
参数标注，不打包新 supply Prop。

内容（边写边编，骨架先行）：
1. root D 系数代数：mask + 整数迹 `m*(E*aE)=N` ⇒
   `F*aF/N = (m-1)/m`，raw 形与 77B2 `hraw` 逐字
   对齐，`QMQ` 压缩入口显式 `-（δ-1/E)/(m-1)`。
2. `dOf = 1` ⇒ actual E-arm 共同 exact D-top `τ0`
   （单点像），`dOfQ` 镜像。
3. selector 实际二分：77B1 `oneType_pq_mode_all` /
   `oneType_qp_mode_all` 真消费 ⇒ 公共线长 `m`、
   `d < m`、`m = r ∨ d = 1`、nonfull 整数迹与
   QMQ 系数关系（actual `p q r X Y`，非抽象 ι）。
4. root C mode 隔离（抽象左右 + actual cube DFT 形，
   77B1 `sum_cube_mode_char` 供给正交性）。
5. full shear Fourier 相位核（相位常数 ⇒ `e` 常数）。
6. B1 立方满像 + nonfull/full 实际组装包（77B2
   back-half 真消费）。`hPQ` 本体未闭合，确切剩余
   见文末登记（F-arm 同 τ0 相对本原方程等）。

无 sorry/admit/自定义公理/新 supply Prop；不改旧签名、
不改根、不改仓库。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78B2

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 root D 系数代数（explicit raw compression） -/

/-- **root D 系数**：mask `N = E*aE + F*aF` + nonfull
整数迹 `m*(E*aE) = N`（`d = 1` 支，77B2 §1 供给形）
⇒ raw F-arm 系数 `F*aF/N = (m-1)/m`。纸稿 D：
`E a_E/N = 1/m`、`N = E a_E + F a_F` 的直接推论。 -/
theorem coeff_FaF_div_N {E F aE aF N m : ℕ}
    (hm : 0 < m) (hN : 0 < N)
    (hmask : N = E * aE + F * aF)
    (htrace : m * (E * aE) = N) :
    ((F * aF : ℕ) : ℚ) / N = ((m : ℚ) - 1) / m := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (m : ℚ) * (E * aE : ℕ) = N := by
    exact_mod_cast htrace
  have h2 : (N : ℚ) = (E * aE : ℕ) + (F * aF : ℕ) := by
    exact_mod_cast hmask
  rw [div_eq_div_iff hNQ hmQ]
  push_cast at h1 h2 ⊢
  nlinarith [h1, h2]

/-- **raw 形对齐 77B2 `hraw`**：actual raw F-arm 块
`((F*aF)/N)·M_ij - aF/N = -(1/m)(δ_ij - 1/E)`
（root D：raw term `(F a_F/N)M - (a_F/N)J` 逐项）
+ §1 系数 ⇒ 77B2 `nonfull_back77` 的 `hraw` 逐字形
`((m-1)/m)·M_ij - aF/N = -(1/m)(δ_ij - 1/E)`。 -/
theorem raw_entry_of_actual {E F aE aF N m : ℕ}
    (hm : 0 < m) (hN : 0 < N)
    (hmask : N = E * aE + F * aF)
    (htrace : m * (E * aE) = N)
    {M : Fin E → Fin E → ℤ}
    (hraw : ∀ i j : Fin E,
      ((F * aF : ℕ) : ℚ) / N * (M i j : ℚ) -
          (aF : ℚ) / N =
        -(1 / m) * ((if i = j then 1 else 0) - 1 / E)) :
    ∀ i j : Fin E, ((m : ℚ) - 1) / m * (M i j : ℚ) -
        (aF : ℚ) / N =
      -(1 / m) * ((if i = j then 1 else 0) - 1 / E) := by
  intro i j
  rw [← coeff_FaF_div_N hm hN hmask htrace]
  exact hraw i j

/-- **root D 压缩恒等式显式形**：raw 块（77B2 `hraw`
形）⇒ `QMQ` 逐项 `= -(δ_ij - 1/E)/(m-1)`，即纸稿
`Q M Q = -Q/(m-1)` 的入口展开（`Q = I - J/E`，
76B2 `qmq_entry_of_raw` 真消费后除以 `m-1`）。 -/
theorem qmq_entry_explicit {E m : ℕ} (hE : 0 < E)
    (hm : 2 ≤ m)
    {M : Fin E → Fin E → ℤ} {c' : ℚ}
    (hraw : ∀ i j : Fin E, ((m : ℚ) - 1) / m * (M i j : ℚ) -
        c' = -(1 / m) * ((if i = j then 1 else 0) - 1 / E)) :
    ∀ i j : Fin E,
      (M i j : ℚ) - (∑ k, (M i k : ℚ)) / E -
          (∑ k, (M k j : ℚ)) / E +
          (∑ k, ∑ l, (M k l : ℚ)) / (E : ℚ) ^ 2 =
        -((if i = j then 1 else 0) - 1 / (E : ℚ)) /
          ((m : ℚ) - 1) := by
  intro i j
  have h := SquareBatch76B2.qmq_entry_of_raw hE hm rfl hraw i j
  have hm1 : ((m : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  rw [eq_div_iff hm1]
  linarith [h]

/-- **压缩 ⇒ raw 系数形**（root D 逆读）：`QMQ` 入口
`-(δ-1/E)/(m-1)` + mask/迹系数 ⇒
`((F*aF)/N)·(QMQ)_ij = -(1/m)(δ_ij - 1/E)`，即纸稿
`(F a_F/N) Q M Q = -Q/m` 逐项。 -/
theorem compression_entry_of_qmq {E F aE aF N m : ℕ}
    (hm : 2 ≤ m) (hN : 0 < N)
    (hmask : N = E * aE + F * aF)
    (htrace : m * (E * aE) = N)
    {QMQ : Fin E → Fin E → ℚ}
    (hqmq : ∀ i j : Fin E, QMQ i j =
      -((if i = j then 1 else 0) - 1 / (E : ℚ)) /
        ((m : ℚ) - 1)) :
    ∀ i j : Fin E,
      ((F * aF : ℕ) : ℚ) / N * QMQ i j =
        -(1 / m) * ((if i = j then 1 else 0) - 1 / E) := by
  intro i j
  rw [coeff_FaF_div_N (by omega) hN hmask htrace, hqmq i j]
  have hmQ : (m : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hm1 : ((m : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp

/-! ## §2 `d = 1` ⇒ actual 共同 exact D-top `τ0` -/

/-- **E-arm 共同 `τ0`**（root D 前提的 actual 一半）：
`dOf Y s = 1`（nonfull selector 输出）+ `armP_s` 非空
⇒ 存在唯一 exact R-top `τ0 < r`，`armP_s` 全部源点
`topR = τ0`。`dOf` 即 `((armPs Y s).image topR).card`
（77B1 定义），单点像直接给出。F-arm 同 `τ0` 须相对
本原方程（见文末卡点登记），本条不冒充。 -/
theorem common_topR_of_dOf_eq_one {Y : Finset (Sq p q r)}
    {s : ℕ} (hd : SquareBatch77B1.dOf Y s = 1)
    (hne : (SquareBatch77B1.armPs Y s).Nonempty) :
    ∃ τ0 : ℕ, τ0 < r ∧
      ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0 := by
  obtain ⟨y0, hy0⟩ := hne
  refine ⟨topR y0, SquareBatch77B1.topR_lt y0, fun y hy => ?_⟩
  have hcard : ((SquareBatch77B1.armPs Y s).image topR).card
      = 1 := hd
  obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp hcard
  have hy' : topR y ∈ (SquareBatch77B1.armPs Y s).image topR :=
    Finset.mem_image_of_mem topR hy
  have hy0' : topR y0 ∈
      (SquareBatch77B1.armPs Y s).image topR :=
    Finset.mem_image_of_mem topR hy0
  rw [hτ] at hy' hy0'
  simp only [Finset.mem_singleton] at hy' hy0'
  rw [hy', hy0']

/-- **Q-arm 镜像**：`dOfQ Y s = 1` + `armQ_s` 非空 ⇒
共同 exact R-top。 -/
theorem common_topR_of_dOfQ_eq_one {Y : Finset (Sq p q r)}
    {s : ℕ} (hd : SquareBatch77B1.dOfQ Y s = 1)
    (hne : (SquareBatch77B1.armQs Y s).Nonempty) :
    ∃ τ0 : ℕ, τ0 < r ∧
      ∀ y ∈ SquareBatch77B1.armQs Y s, topR y = τ0 := by
  obtain ⟨y0, hy0⟩ := hne
  refine ⟨topR y0, SquareBatch77B1.topR_lt y0, fun y hy => ?_⟩
  have hcard : ((SquareBatch77B1.armQs Y s).image topR).card
      = 1 := hd
  obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp hcard
  have hy' : topR y ∈ (SquareBatch77B1.armQs Y s).image topR :=
    Finset.mem_image_of_mem topR hy
  have hy0' : topR y0 ∈
      (SquareBatch77B1.armQs Y s).image topR :=
    Finset.mem_image_of_mem topR hy0
  rw [hτ] at hy' hy0'
  simp only [Finset.mem_singleton] at hy' hy0'
  rw [hy', hy0']

/-! ## §3 selector 实际二分（77B1 真消费，actual 配置） -/

/-- **PQ 支 selector 实际包**（note-221 §2 前段，`p<q`）：
hPQ 原输入（`Peeled221Hyps + PairType01 + PQ 平面结构`）
+ `p < q` ⇒ 存在真 `D` 线 `(a,b)`、公共线长 `m`、
源标签数 `d = dOf Y 1`：`0 < m`、`d < m`、所有真线
同长、所有非中心 `s` 同 `d`、二分 `m = r ∨ d = 1`，
且 nonfull 支整数迹 `m*(p*a₀) = X.card` 与 QMQ 系数
`(m-1)*X.card = m*(q*a₁)`。77B1
`oneType_pq_mode_all` + 75B6 mask 真消费；`a₀/a₁` 为
actual `aCount`。 -/
theorem selector_pq_actual {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∃ a b m d : ℕ,
      m = (SquareBatch77B1.lineLabels X a b).card ∧
      d = SquareBatch77B1.dOf Y 1 ∧
      0 < m ∧ d < m ∧ (m = r ∨ d = 1) ∧
      (∀ a' b', (SquareBatch77B1.lineLabels X a' b').Nonempty →
        (SquareBatch77B1.lineLabels X a' b').card = m) ∧
      (∀ s, 0 < s → s < p → SquareBatch77B1.dOf Y s = d) ∧
      (d = 1 → m * (p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0) =
        X.card ∧ (m - 1) * X.card = m * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1)) := by
  obtain ⟨cP, cQ, cR, -, hmask, -⟩ :=
    SquareBatch75B6.oneType_pq_geometry75 hhyps h01 hstruct
  have hmain := SquareBatch77B1.oneType_pq_mode_all hhyps
    h01 hstruct hpq_lt
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, hcenterpos⟩ := hhyps
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  -- X 非空 ⇒ 真线存在
  have hYpos : 0 < Y.card :=
    lt_of_lt_of_le hcenterpos
      (Finset.card_le_card (Finset.filter_subset _ _))
  have hXpos : 0 < X.card := by rw [hs.card_eq]; exact hYpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hXpos
  set a := lowP x with ha
  set b := lowQ x with hb
  have hline : (SquareBatch77B1.lineLabels X a b).Nonempty := by
    refine ⟨lowR x, ?_⟩
    simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨lowR_lt hr.pos x, ⟨x, by simp [cube, hx, ha, hb]⟩⟩
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨htrace, hdlt, hfull⟩ := hmain 1 (by norm_num) hp1
    a b hline
  set m := (SquareBatch77B1.lineLabels X a b).card with hm
  set d := SquareBatch77B1.dOf Y 1 with hd
  have hmpos : 0 < m := Finset.card_pos.mpr hline
  have hα : 0 < (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card :=
    div_pos (mul_pos (by exact_mod_cast hp.pos)
      (by exact_mod_cast ha0)) (by exact_mod_cast hXpos)
  refine ⟨a, b, m, d, rfl, rfl, hmpos, hdlt, ?_, ?_, ?_, ?_⟩
  · by_cases h2 : 2 ≤ d
    · exact Or.inl (hfull h2)
    · -- d < m 且迹方程正 ⇒ d ≥ 1
      have hdpos : 0 < d := by
        by_contra h
        push_neg at h
        interval_cases d
        simp only [Nat.cast_zero] at htrace
        have : (0 : ℚ) < (m : ℚ) * ((p : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 /
            X.card) :=
          mul_pos (by exact_mod_cast hmpos) hα
        rw [htrace] at this
        exact lt_irrefl 0 this
      exact Or.inr (by omega)
  · intro a' b' hline'
    exact (SquareBatch77B1.line_card_eq_of_mode_all hα hmain
      (by norm_num) hp1 hline' hline)
  · intro s hs0 hs_lt
    exact SquareBatch77B1.dOf_eq_of_mode_all hmain hs0 hs_lt
      (by norm_num) hp1 hline
  · intro hd1
    have h1 := htrace
    rw [hd1] at h1
    have hNne : (X.card : ℚ) ≠ 0 := by
      exact_mod_cast hXpos.ne'
    have hint : m * (p *
        SquareStar.aCount (Y.image SquareStar.ePt) 0) =
        X.card := by
      have h2 : (m : ℚ) * ((p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℕ) :
          ℚ) = X.card := by
        field_simp at h1
        push_cast at h1 ⊢
        linarith [h1]
      have h3 : ((m * (p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0) : ℕ) :
          ℚ) = (X.card : ℚ) := by
        push_cast
        push_cast at h2
        linarith [h2]
      exact_mod_cast h3
    exact ⟨hint, SquareBatch76B2.coeff_relation hmpos hint
      hmask⟩

/-- **QP 支 selector 实际包**（`q<p`，77B1
`oneType_qp_mode_all` 真消费）：同上换轴，`d = dOfQ Y 1`、
整数迹 `m*(q*a₁) = X.card`、系数
`(m-1)*X.card = m*(p*a₀)`。 -/
theorem selector_qp_actual {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hqp_lt : q < p) :
    ∃ a b m d : ℕ,
      m = (SquareBatch77B1.lineLabels X a b).card ∧
      d = SquareBatch77B1.dOfQ Y 1 ∧
      0 < m ∧ d < m ∧ (m = r ∨ d = 1) ∧
      (d = 1 → m * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1) =
        X.card ∧ (m - 1) * X.card = m * (p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0)) := by
  obtain ⟨cP, cQ, cR, -, hmask, -⟩ :=
    SquareBatch75B6.oneType_pq_geometry75 hhyps h01 hstruct
  have hmain := SquareBatch77B1.oneType_qp_mode_all hhyps
    h01 hstruct hqp_lt
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, hcenterpos⟩ := hhyps
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have hYpos : 0 < Y.card :=
    lt_of_lt_of_le hcenterpos
      (Finset.card_le_card (Finset.filter_subset _ _))
  have hXpos : 0 < X.card := by rw [hs.card_eq]; exact hYpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hXpos
  set a := lowP x with ha
  set b := lowQ x with hb
  have hline : (SquareBatch77B1.lineLabels X a b).Nonempty := by
    refine ⟨lowR x, ?_⟩
    simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨lowR_lt hr.pos x, ⟨x, by simp [cube, hx, ha, hb]⟩⟩
  have hq1 : 1 < q := hq.one_lt
  obtain ⟨htrace, hdlt, hfull⟩ := hmain 1 (by norm_num) hq1
    a b hline
  set m := (SquareBatch77B1.lineLabels X a b).card with hm
  set d := SquareBatch77B1.dOfQ Y 1 with hd
  have hmpos : 0 < m := Finset.card_pos.mpr hline
  have hα : 0 < (q : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card :=
    div_pos (mul_pos (by exact_mod_cast hq.pos)
      (by exact_mod_cast ha1)) (by exact_mod_cast hXpos)
  refine ⟨a, b, m, d, rfl, rfl, hmpos, hdlt, ?_, ?_⟩
  · by_cases h2 : 2 ≤ d
    · exact Or.inl (hfull h2)
    · have hdpos : 0 < d := by
        by_contra h
        push_neg at h
        interval_cases d
        simp only [Nat.cast_zero] at htrace
        have : (0 : ℚ) < (m : ℚ) * ((q : ℚ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 1 /
            X.card) :=
          mul_pos (by exact_mod_cast hmpos) hα
        rw [htrace] at this
        exact lt_irrefl 0 this
      exact Or.inr (by omega)
  · intro hd1
    have h1 := htrace
    rw [hd1] at h1
    have hNne : (X.card : ℚ) ≠ 0 := by
      exact_mod_cast hXpos.ne'
    have hint : m * (q *
        SquareStar.aCount (Y.image SquareStar.ePt) 1) =
        X.card := by
      have h2 : (m : ℚ) * ((q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℕ) :
          ℚ) = X.card := by
        field_simp at h1
        push_cast at h1 ⊢
        linarith [h1]
      have h3 : ((m * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1) : ℕ) :
          ℚ) = (X.card : ℚ) := by
        push_cast
        push_cast at h2
        linarith [h2]
      exact_mod_cast h3
    refine ⟨hint, ?_⟩
    have h := SquareBatch76B2.coeff_relation (E := q)
      (F := p)
      (aE := SquareStar.aCount (Y.image SquareStar.ePt) 1)
      (aF := SquareStar.aCount (Y.image SquareStar.ePt) 0)
      (N := X.card) hmpos hint (by rw [hmask]; ring)
    exact h

/-! ## §4 root C：one-full-endpoint mode isolation -/

/-- **左端点 mode 隔离**（root C 本体，逐项形）：满端点
mode 向量 `w_s`（未归一化正交 `∑_x conj(w_s x) w_t x
= E·δ_{st}`，非中心 mode 与常数正交
`∑_x conj(w_s x) = 0`），聚合块每列是各 mode 列的
标量倍加常数（吸收中心）：
`B x' z = (∑_t w_t x' · g t z) + c z`。左乘 rank-one
mode 投影核 `w_s x · conj(w_s x')` 求和，恰隔离
`s` 分量：`= E · (w_s x · g s z)`。对端 `z` 无任何
满性/同型假设——root C 的要点。 -/
theorem mode_isolation_left {ι κ β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {w : ι → κ → ℂ} {g : ι → β → ℂ}
    {c : β → ℂ} {E : ℂ}
    (horth : ∀ s t, ∑ x, star (w s x) * w t x =
      if s = t then E else 0)
    (s : ι) (hconst : ∑ x, star (w s x) = 0)
    (A : ℂ) (z : β) :
    ∑ x', (A * star (w s x')) *
        ((∑ t, w t x' * g t z) + c z) =
      E * (A * g s z) := by
  have hterm : ∀ x' : κ, (A * star (w s x')) *
        ((∑ t, w t x' * g t z) + c z) =
      A * (star (w s x') *
        ((∑ t, w t x' * g t z) + c z)) := fun x' => by ring
  rw [Finset.sum_congr rfl (fun x' _ => hterm x'),
    ← Finset.mul_sum, show E * (A * g s z) = A * (E * g s z)
      by ring]
  congr 1
  have hexp : ∀ x' : κ, star (w s x') *
        ((∑ t, w t x' * g t z) + c z) =
      (∑ t, (star (w s x') * w t x') * g t z) +
        star (w s x') * c z := by
    intro x'
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [Finset.sum_congr rfl (fun x' _ => hexp x'),
    Finset.sum_add_distrib, Finset.sum_comm]
  have hmode : ∀ t : ι,
      ∑ x', (star (w s x') * w t x') * g t z =
        (if s = t then E else 0) * g t z := by
    intro t
    rw [← Finset.sum_mul, horth s t]
  rw [Finset.sum_congr rfl (fun t _ => hmode t),
    ← Finset.sum_mul, hconst, zero_mul, add_zero]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- **聚合块消失 ⇒ 单 mode 块消失**（root C 推论）：
聚合块逐项为零（paper forbidden cross-type/off-line
block）+ `E ≠ 0` ⇒ 每 mode 分量 `w_s x · g s z = 0`，
对端不完整亦然。 -/
theorem mode_block_eq_zero_of_aggregate_zero {ι κ β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {w : ι → κ → ℂ}
    {g : ι → β → ℂ} {c : β → ℂ} {E : ℂ} (hE : E ≠ 0)
    (horth : ∀ s t, ∑ x, star (w s x) * w t x =
      if s = t then E else 0)
    (hagg : ∀ x' z, (∑ t, w t x' * g t z) + c z = 0)
    (s : ι) (hconst : ∑ x, star (w s x) = 0)
    (A : ℂ) (z : β) :
    A * g s z = 0 := by
  have h : (∑ x', (A * star (w s x')) *
        ((∑ t, w t x' * g t z) + c z)) =
      E * (A * g s z) :=
    mode_isolation_left horth s hconst A z
  rw [Finset.sum_congr rfl (g := fun _ : κ => (0 : ℂ))
    (fun x' _ => by rw [hagg x' z, mul_zero]),
    Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hE

/-- **右端点 mode 隔离**（root C 对偶）：满端点在右，
块行形 `B x z' = (∑_t g t x · w t z') + c x`，右乘
mode 核求和隔离 `s` 分量。由左版交换乘法次序得。 -/
theorem mode_isolation_right {ι κ β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {w : ι → κ → ℂ} {g : ι → β → ℂ}
    {c : β → ℂ} {E : ℂ}
    (horth : ∀ s t, ∑ x, star (w s x) * w t x =
      if s = t then E else 0)
    (s : ι) (hconst : ∑ x, star (w s x) = 0)
    (x : β) (A : ℂ) :
    ∑ z', ((∑ t, g t x * w t z') + c x) *
        (star (w s z') * A) =
      E * (g s x * A) := by
  have h := mode_isolation_left (w := w)
    (g := fun t x => g t x) (c := c) horth s hconst A x
  rw [show E * (g s x * A) = E * (A * g s x) by ring, ← h]
  apply Finset.sum_congr rfl
  intro z' _
  rw [Finset.sum_congr rfl (g := fun t => w t z' * g t x)
    (fun t _ => mul_comm _ _)]
  ring

/-- **actual cube mode 隔离**（root C 落到字面立方）：
满 `topP` 立方 `cube X a b c`（card `p`、topP 像满
`range p`，75B6/B1 actual fullness 形）上，非中心
mode `0 < s < p` 的 DFT 核左乘聚合块
`B x' z = (∑_{t<p} ζ_p^{t·topP x'} g t z) + c z`
（`x'` 在立方内求和），恰得 `p · ζ_p^{s·topP x} g s z`。
正交性由 77B1 `sum_cube_mode_char` 真供给；对端 `z`
任意、无满性假设。 -/
theorem mode_isolation_cube {X : Finset (Sq p q r)}
    (hp : p.Prime) {a b c s : ℕ} (hs0 : 0 < s) (hs : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    {β : Type*} {g : ℕ → β → ℂ} {cc : β → ℂ}
    (x : Sq p q r) (z : β) :
    ∑ x' ∈ cube X a b c,
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^
            (s * topP x'))) *
          ((∑ t ∈ Finset.range p,
              (ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x') *
                g t z) + cc z) =
      (p : ℂ) * ((ZMod.stdAddChar (1 : ZMod p)) ^
        (s * topP x) * g s z) := by
  classical
  have horth : ∀ s' t' : Fin p,
      ∑ x' : {y // y ∈ cube X a b c},
          star ((ZMod.stdAddChar (1 : ZMod p)) ^
            (s'.val * topP x'.val)) *
            (ZMod.stdAddChar (1 : ZMod p)) ^
              (t'.val * topP x'.val) =
        if s' = t' then (p : ℂ) else 0 := by
    intro s' t'
    rw [Finset.sum_coe_sort (cube X a b c) (fun y =>
      star ((ZMod.stdAddChar (1 : ZMod p)) ^
        (s'.val * topP y)) *
        (ZMod.stdAddChar (1 : ZMod p)) ^
          (t'.val * topP y))]
    have h := SquareBatch77B1.sum_cube_mode_char hp
      t'.isLt s'.isLt himg hcard
    calc (∑ y ∈ cube X a b c,
          star ((ZMod.stdAddChar (1 : ZMod p)) ^
            (s'.val * topP y)) *
            (ZMod.stdAddChar (1 : ZMod p)) ^
              (t'.val * topP y))
        = ∑ y ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p)) ^
            (t'.val * topP y) *
            star ((ZMod.stdAddChar (1 : ZMod p)) ^
              (s'.val * topP y)) :=
        Finset.sum_congr rfl (fun y _ => mul_comm _ _)
      _ = if t'.val = s'.val then (p : ℂ) else 0 := h
      _ = if s' = t' then (p : ℂ) else 0 := by
        by_cases hst : s' = t'
        · subst hst; simp
        · have hne : t'.val ≠ s'.val := fun he =>
            hst (Fin.ext he.symm)
          simp [hst, hne]
  have hconst : ∑ x' : {y // y ∈ cube X a b c},
        star ((ZMod.stdAddChar (1 : ZMod p)) ^
          ((⟨s, hs⟩ : Fin p).val * topP x'.val)) = 0 := by
    rw [Finset.sum_coe_sort (cube X a b c) (fun y =>
      star ((ZMod.stdAddChar (1 : ZMod p)) ^
        (s * topP y)))]
    have h := SquareBatch77B1.sum_cube_mode_char (s := s)
      (s' := 0) hp hs hp.pos himg hcard
    simp only [Nat.zero_mul, pow_zero, star_one, mul_one,
      show s ≠ 0 from by omega, if_false] at h
    have hstar := congrArg star h
    rw [star_sum, star_zero] at hstar
    exact hstar
  have habs := mode_isolation_left (ι := Fin p)
    (κ := {y // y ∈ cube X a b c})
    (w := fun t y => (ZMod.stdAddChar (1 : ZMod p)) ^
      (t.val * topP y.val))
    (g := fun t z => g t.val z) (c := cc) (E := (p : ℂ))
    horth ⟨s, hs⟩ hconst
    ((ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x)) z
  rw [Finset.sum_coe_sort (cube X a b c) (fun y =>
    ((ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
      star ((ZMod.stdAddChar (1 : ZMod p)) ^
        (s * topP y))) *
      ((∑ t : Fin p, (ZMod.stdAddChar (1 : ZMod p)) ^
          (t.val * topP y) * g t.val z) + cc z))] at habs
  rw [← habs]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fin.sum_univ_eq_sum_range
    (fun t => (ZMod.stdAddChar (1 : ZMod p)) ^
      (t * topP y) * g t z) p]

/-! ## §5 full 支独立部分：shear Fourier 核 -/

/-- **shear 相位常数 ⇒ `e` 常数**（note-221 §2 full
`L = F`，`φ = t` 支 Fourier 步本体）：`ζ_E, ζ_D` 本原
根、`E` 素、`E ∤ s`、`gcd(E,D) = 1`。若混合相位
`ζ_E^{s·e i} ζ_D^{h·z i}` 对所有 `i` 相等（shear
`F¹` 抵消的必要形），则 `e i ≡ e j [MOD E]`；故
`e` 真变化时该相位非常数、Fourier 和不抵消。证：两边
`D` 次幂杀 `ζ_D` 因子，`E ∣ s·D·Δe` + 互素。 -/
theorem shear_phase_const_imp_e_const {E D : ℕ}
    (hE : E.Prime) (hcop : Nat.Coprime E D)
    {ζE ζD : ℂ} (hζE : IsPrimitiveRoot ζE E)
    (hζD : IsPrimitiveRoot ζD D)
    {s h : ℕ} (hs : ¬ E ∣ s)
    {ι : Type*} {e z : ι → ℕ}
    (hconst : ∀ i j, ζE ^ (s * e i) * ζD ^ (h * z i) =
      ζE ^ (s * e j) * ζD ^ (h * z j))
    (i j : ι) : e i ≡ e j [MOD E] := by
  have hζE0 : ζE ≠ 0 := hζE.ne_zero hE.pos.ne'
  have hDne : D ≠ 0 := by
    rintro rfl
    simp at hcop
    have := hE.two_le
    omega
  have hζD0 : ζD ≠ 0 := hζD.ne_zero hDne
  -- 关键：ζE^(s*e i) 与 ζE^(s*e j) 之比的 D 次幂为 1
  have key : ∀ u v : ι, e v ≤ e u →
      E ∣ s * D * (e u - e v) := by
    intro u v hle
    have h1 := hconst u v
    have h2 : ζE ^ (s * (e u - e v)) =
        ζD ^ (h * z v) / ζD ^ (h * z u) := by
      rw [eq_div_iff (pow_ne_zero _ hζD0)]
      have hsplit : s * e u = s * (e u - e v) + s * e v := by
        rw [Nat.mul_sub,
          Nat.sub_add_cancel (Nat.mul_le_mul_left s hle)]
      rw [hsplit, pow_add] at h1
      -- h1 : ζE^(s*(e u-e v)) * ζE^(s*e v) * ζD^(h*z u)
      --      = ζE^(s*e v) * ζD^(h*z v)
      have hne : ζE ^ (s * e v) ≠ 0 := pow_ne_zero _ hζE0
      apply mul_left_cancel₀ hne
      calc ζE ^ (s * e v) *
            (ζE ^ (s * (e u - e v)) * ζD ^ (h * z u))
          = ζE ^ (s * (e u - e v)) * ζE ^ (s * e v) *
              ζD ^ (h * z u) := by ring
        _ = ζE ^ (s * e v) * ζD ^ (h * z v) := h1
    have hDpow : ∀ k : ℕ, (ζD ^ k) ^ D = 1 := fun k => by
      rw [← pow_mul, mul_comm k D, pow_mul, hζD.pow_eq_one,
        one_pow]
    have h3 : (ζE ^ (s * (e u - e v))) ^ D = 1 := by
      rw [h2, div_pow, hDpow, hDpow, div_one]
    rw [← pow_mul] at h3
    have h4 := (hζE.pow_eq_one_iff_dvd _).mp h3
    exact h4.trans (dvd_of_eq (by ring))
  have hcop_s : Nat.Coprime E s :=
    (hE.coprime_iff_not_dvd).mpr hs
  have hcop_sD : Nat.Coprime E (s * D) :=
    hcop_s.mul_right hcop
  rcases le_total (e j) (e i) with hle | hle
  · exact ((Nat.modEq_iff_dvd' hle).mpr
      (hcop_sD.dvd_of_dvd_mul_left (key i j hle))).symm
  · exact (Nat.modEq_iff_dvd' hle).mpr
      (hcop_sD.dvd_of_dvd_mul_left (key j i hle))


/-! ## §6 B1 真消费 + nonfull/full 实际组装 -/

/-- **PQ 立方满像**（78B1 `oneTypePQ_cubes_full78` 真
消费）：hPQ 原输入 + `p < q` ⇒ 存在吸收分拆 `cP.card
= 0`（较小轴中心零），且每非空立方 card `= p`、
`topP` 像满 `range p`（§4 `mode_isolation_cube` 的
actual fullness 输入形）、`topR` 常数。 -/
theorem pq_cube_full_image78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∃ cP cQ cR : Finset (Sq p q r),
      SquareBatch62B4.CenterAbsorption Y cP cQ cR ∧
      cP.card = 0 ∧
      ∀ a b c : ℕ, (cube X a b c).Nonempty →
        (cube X a b c).card = p ∧
        (cube X a b c).image topP = Finset.range p ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v) := by
  obtain ⟨cP, cQ, cR, habs, hfull⟩ :=
    SquareBatch78B1.oneTypePQ_cubes_full78 hhyps h01 hstruct
  obtain ⟨hp, -, -, -, -, -, hs, -, -, -, -, -, -,
    hcenterpos⟩ := hhyps
  refine ⟨cP, cQ, cR, habs, ?_, fun a b c hne => ?_⟩
  · have hYpos : 0 < Y.card :=
      lt_of_lt_of_le hcenterpos
        (Finset.card_le_card (Finset.filter_subset _ _))
    have hXpos : 0 < X.card := by
      rw [hs.card_eq]; exact hYpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hXpos
    exact (hfull (lowP x) (lowQ x) (lowR x)
      ⟨x, by simp [cube, hx]⟩).2.2.2.2.2.1 hpq_lt
  · obtain ⟨-, hinjP, -, hconstR, hcard, -, -⟩ :=
      hfull a b c hne
    have hcardp : (cube X a b c).card = p := by
      rw [hcard, min_eq_left hpq_lt.le]
    refine ⟨hcardp, ?_, hconstR⟩
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (topP_lt hp.pos y)
    · rw [Finset.card_range, Finset.card_image_of_injOn
        hinjP, hcardp]

/-- **nonfull 实际组装包**（note-221 §2 nonfull 支，
`p < q`）：hPQ 原输入 ⇒ 存在公共线长 `m` 与 selector
事实（§3）；若 `m < r`（nonfull），则 `dOf Y s = 1`
对所有非中心 `s`、每 `armP_s` 有共同 exact R-top
`τ0`（§2），且在显式 actual 参数下——raw F-arm 块
`((q*a₁)/N)M - a₁/N = -(1/m)(δ-1/p)`（root D 形，
`M` 整数匹配矩阵）、`m ≥ p` 计数、additive 顶表、
`L` 四情形/`q*a₁ = 2(m-1)L`/`L` 偶、删除基数
`N = 4mq`——77B2 `nonfull_back77` 全链给出
`p = 2 ∧ m ∈ {2,3} ∧ L = 2q ∧ ¬q ∣ a₁ ∧` full 列
`∧ ¬r ∣ 4mq ∧` 删除后真谱对包（原 Sq 坐标，
`G (p²) (q²) r 1` 定义相等）。参数逐项显式，
不打包 supply Prop；raw/count/additive 的几何导出
与删除后 TilesG 回搬为残余（文末登记）。 -/
theorem pq_nonfull_package78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∃ m : ℕ, 0 < m ∧ (m = r ∨
      SquareBatch77B1.dOf Y 1 = 1) ∧
      (m < r → SquareBatch77B1.dOf Y 1 = 1 ∧
        (∀ s, 0 < s → s < p → ∃ τ0 : ℕ, τ0 < r ∧
          ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
        ∀ {L : ℕ} {M : Fin p → Fin p → ℤ}
          {count : Fin q → ℕ}
          {A : Finset (Fin p × Fin q)} {u : Fin p → ℚ}
          {v : Fin q → ℚ} {dd : ℕ},
          (∀ i j : Fin p,
            ((q * SquareStar.aCount (Y.image
                SquareStar.ePt) 1 : ℕ) : ℚ) / X.card *
                (M i j : ℚ) -
              (SquareStar.aCount (Y.image SquareStar.ePt) 1 :
                ℚ) / X.card =
            -(1 / m) * ((if i = j then 1 else 0) - 1 / p)) →
          (∃ j, 0 < count j) → (∀ j, p ∣ count j) →
          (∀ j, count j ≤ m) →
          (L = 1 ∨ L = 2 ∨ L = q ∨ L = 2 * q) →
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
            2 * (m - 1) * L →
          Even L →
          (∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
            u i + v j) →
          A.Nonempty →
          A.card = SquareStar.aCount (Y.image
            SquareStar.ePt) 1 →
          dd ≤ 1 → X.card = 4 * m * q →
          p = 2 ∧ (m = 2 ∨ m = 3) ∧ L = 2 * q ∧
          ¬ q ∣ SquareStar.aCount (Y.image
            SquareStar.ePt) 1 ∧
          (∃ j, ∀ i, (i, j) ∈ A) ∧ ¬ r ∣ 4 * m * q ∧
          IsSpectralPair
            (X.image (PaqBRC.ReflectDigit.deleteAxis dd))
            (Y.image (PaqBRC.ReflectDigit.deleteAxis
              (1 - dd))) ∧
          (X.image (PaqBRC.ReflectDigit.deleteAxis dd)).card =
            X.card ∧
          Set.InjOn (PaqBRC.ReflectDigit.deleteAxis dd)
            (↑X : Set (Sq p q r))) := by
  obtain ⟨a, b, m, d, -, hd_eq, hmpos, hdlt, hdich, -,
    hd_all, htrace_int⟩ :=
    selector_pq_actual hhyps h01 hstruct hpq_lt
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, hcenterpos⟩ := hhyps
  obtain ⟨huni0, -, -, -, hmask⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have hYpos : 0 < Y.card :=
    lt_of_lt_of_le hcenterpos
      (Finset.card_le_card (Finset.filter_subset _ _))
  have hXpos : 0 < X.card := by rw [hs.card_eq]; exact hYpos
  refine ⟨m, hmpos, ?_, fun hmr => ?_⟩
  · rcases hdich with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [← hd_eq]; exact h)
  · have hd1 : d = 1 := by
      rcases hdich with h | h
      · omega
      · exact h
    have hdOf1 : SquareBatch77B1.dOf Y 1 = 1 := by
      rw [← hd_eq]; exact hd1
    obtain ⟨htrace, -⟩ := htrace_int hd1
    refine ⟨hdOf1, fun s hs0 hsp => ?_, ?_⟩
    · have hne : (SquareBatch77B1.armPs Y s).Nonempty := by
        rw [← Finset.card_pos,
          SquareBatch77B1.armPs_card_eq_aCount huni0 hs0 hsp]
        exact ha0
      exact common_topR_of_dOf_eq_one
        (by rw [hd_all s hs0 hsp, hd1]) hne
    · intro L M count A u v dd hraw hused hdvd hle hLcases
        heq heven hadd hAne hAcard hdd hN
      have hraw' := raw_entry_of_actual hmpos hXpos hmask
        htrace hraw
      have hcop : Nat.Coprime r (p ^ 2 * q ^ 2) :=
        Nat.Coprime.mul_right
          (((Nat.coprime_primes hr hp).mpr
            (Ne.symm hpr)).pow_right 2)
          (((Nat.coprime_primes hr hq).mpr
            (Ne.symm hqr)).pow_right 2)
      have hm2 : 2 ≤ m := by omega
      have hq2 : q ≠ 2 := by
        have := hp.two_le; omega
      have hr2 : r ≠ 2 := by omega
      have hback := SquareBatch77B2.nonfull_back77
        (E := p) (F := q) (D := r) (m := m) (L := L)
        (aF := SquareStar.aCount (Y.image SquareStar.ePt) 1)
        (mm := p ^ 2) (k := q ^ 2) (B := 1) (dd := dd)
        hp hq hr hq2 hr2 (Ne.symm hqr) hm2 hmr hraw'
        hused hdvd hle hLcases heq heven hadd hAne hAcard
        hcop hdd hs hN
      exact ⟨hback.1, hback.2.1, hback.2.2.1, hback.2.2.2.1,
        hback.2.2.2.2.1, hback.2.2.2.2.2.1,
        hback.2.2.2.2.2.2.1, hback.2.2.2.2.2.2.2.1,
        hback.2.2.2.2.2.2.2.2.2.1⟩

/-- **full 实际组装包**（note-221 §2 full 支，`p < q`）：
hPQ 原输入 ⇒ 公共线长 `m`；若 `m = r`（full），在显式
actual 参数下——`L ∣ p*q`、`N = p*r*L`、`S` 图形
（`|S| = q`、第二投影单射）、shear 数据 `φ/e/z`、
`ζ` 本原 `r` 根、根和子集——77B2 `full_back77` 给
`L` 四情形、奇旁观者、S 图形 tile 与乘积 lift、
shear 图形 tile、选择三分、根和非零。`S` 真识别与
Y 打包 Fourier 为残余（文末）。 -/
theorem pq_full_package78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∃ m : ℕ, 0 < m ∧ (m = r ∨
      SquareBatch77B1.dOf Y 1 = 1) ∧
      (m = r → ∀ {L : ℕ}
        {S : Finset (ZMod p × ZMod q)},
        L ∣ p * q → X.card = p * r * L →
        S.card = q →
        Set.InjOn Prod.snd (↑S : Set (ZMod p × ZMod q)) →
        ∀ (φ : ZMod p → ZMod r → ZMod q)
          (e : ZMod q → ZMod p) (z : ZMod q → ZMod r → ZMod p)
          {ζ : ℂ}, IsPrimitiveRoot ζ r →
          ∀ {s : Finset (Fin r)}, s.card = p → p < r →
          (L = 1 ∨ L = p ∨ L = q ∨ L = p * q) ∧
          ((L = 1 ∨ L = p) → ¬ q ∣ X.card) ∧
          (∃ e' : ZMod q → ZMod p,
            S = Finset.univ.image (fun f => (e' f, f))) ∧
          SquareMissing.TilesWith S (Set.univ ×ˢ {0}) ∧
          SquareMissing.TilesWith
            (S ×ˢ (Finset.univ : Finset (ZMod r)))
            ((Set.univ ×ˢ {0}) ×ˢ ({0} : Set (ZMod r))) ∧
          SquareMissing.TilesWith
            (Finset.univ.image
              (fun td : ZMod p × ZMod r =>
                (td.1, φ td.1 td.2, td.2)))
            ({0} ×ˢ Set.univ ×ˢ {0}) ∧
          (((∃ f f', e f ≠ e f') ∨ (∀ f f', e f = e f')) ∧
            ((∃ d₀ f f', z f d₀ ≠ z f' d₀) ∨
              (∀ d₀ f f', z f d₀ = z f' d₀))) ∧
          ∑ j ∈ s, ζ ^ j.val ≠ 0) := by
  obtain ⟨a, b, m, d, -, hd_eq, hmpos, -, hdich, -, -,
    -⟩ := selector_pq_actual hhyps h01 hstruct hpq_lt
  obtain ⟨hp, hq, hr, hpq, -, hqr, -, -, -, -, -, -, -,
    -⟩ := hhyps
  refine ⟨m, hmpos, ?_, fun _ L S hdvd hN hScard hSinj φ e z
    ζ hζ s hscard hpr_lt => ?_⟩
  · rcases hdich with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [← hd_eq]; exact h)
  · exact SquareBatch77B2.full_back77 (E := p) (F := q)
      (D := r) (L := L) (N := X.card) hp hq hr
      hpq (Ne.symm hpq) hqr hdvd hN hScard hSinj
      φ e z hζ hscard hp.pos hpr_lt

/-! ## 回归例（真调用） -/

/-- 回归：root D 系数数值实例 `E=2,F=3,aE=2,aF=2,
N=10,m=... ` 迹 `m*(2*2)=10` 无整数解，改
`aE=1,aF=2,N=8,m=4`：`3*2/8=3/4=(4-1)/4`。 -/
theorem example78b2_coeff :
    ((3 * 2 : ℕ) : ℚ) / 8 = ((4 : ℚ) - 1) / 4 :=
  coeff_FaF_div_N (E := 2) (F := 3) (aE := 1) (aF := 2)
    (N := 8) (m := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- 回归：selector 实际包签名真调用（型 ascription）。 -/
theorem example78b2_selector
    {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∃ m : ℕ, 0 < m ∧ (m = r ∨
      SquareBatch77B1.dOf Y 1 = 1) := by
  obtain ⟨m, hmpos, hdich, -⟩ :=
    pq_nonfull_package78 hhyps h01 hstruct hpq_lt
  exact ⟨m, hmpos, hdich⟩

/-- 回归：B1 立方满像真调用（型 ascription）。 -/
theorem example78b2_cube_full
    {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∃ cP cQ cR : Finset (Sq p q r),
      SquareBatch62B4.CenterAbsorption Y cP cQ cR ∧
      cP.card = 0 ∧
      ∀ a b c : ℕ, (cube X a b c).Nonempty →
        (cube X a b c).card = p ∧
        (cube X a b c).image topP = Finset.range p ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v) :=
  pq_cube_full_image78 hhyps h01 hstruct hpq_lt

/-! ## 残余登记（精确方程，不冒充闭合）

`hPQ` 本体（77B2 `oneType221Core11_of_pq77` 参数逐字：
`∀ {p q r} [NeZero p] [NeZero q] [NeZero r] {X Y},
Peeled221Hyps → PairType01 → PQ 平面结构 →
TilesG X ∧ TilesG Y`）**未闭合**。本文件已真证：
root C mode 隔离（抽象左右 + actual cube DFT 形）、
root D 系数/raw/QMQ 压缩代数、`d=1`⇒E-arm 共同
`τ0`、selector 实际二分（PQ/QP 两向，77B1 真消费）、
B1 立方满像（78B1 真消费）、nonfull/full 实际组装包
（77B2 back-half 真消费，参数显式）、shear 相位核。

**确切剩余（最小卡点方程）**：
1. **F-arm 同 `τ0`（相对本原方程）**：nonfull `m<r`
   时证 `∀ y ∈ armQ Y, topR y = τ0`（τ0 为 §6 E-arm
   共同顶）。纸稿：若某 `y_F` 顶异于 `τ0`，相对
   `E,F` 本原比较隔离每条 D 线，线内 D-low 系数 =
   立方 E×F 顶匹配的本原 EF 矩（非 additive 故非零），
   缺槽 + 本原 D 迫系数全零，矛盾。Lean 缺：该相对
   本原隔离的 entry 公式（`entry` 在异顶源列上的
   相对相位分解）与匹配矩非零的实际接线。
2. **raw 块导出**：`pq_nonfull_package78` 的 raw 参数
   逐字方程（`M` 为两 δ,δ' 立方 F 顶匹配部分置换）
   须由同 `τ0` + rank1 mode（§4 隔离后每非中心
   E-mode 在 m 格上常向量）+ Q_F raw 形导出；缺
   Q_E/Q_F 在 zero-sum 子空间上的实际块公式接线
   （62B4/63B4 entry 形 → 线上压缩）。
3. **count/additive/L 导出**：`count` 行总和 `=m`、
   additive 顶表 `A/u/v`、`L=|S|` 四情形与
   `q*a₁=2(m-1)L`、`Even L`、删除基数 `N=4mq`
   的 S 识别（S actual two-axis ordinary spectral
   from saturated true slots）未接线。
4. **删除后 TilesG 回搬**：删除谱对（§6 已得）⇒
   原 `TilesG X ∧ TilesG Y`（奇旁观者删除的补集
   lift）未证。
5. **full 支**：S 真识别（`|S|=q`、第二投影单射的
   几何来源）、`S×C_r` 支撑与 X 的 Sq 坐标识别、
   Y 打包 shear Fourier 避零完整验算（§5 只证相位
   常数⇒e 常数一核）、`L=pq` 范数论证、
   `L∈{1,p}` 删除回搬。
6. `q<p` 支 nonfull/full 组装（selector QP 已证，
   组装镜像未写）；`p=q` 不可能由素数互异排除
   （集成时 omega）。
-/

#check @coeff_FaF_div_N
#check @raw_entry_of_actual
#check @qmq_entry_explicit
#check @compression_entry_of_qmq
#check @common_topR_of_dOf_eq_one
#check @common_topR_of_dOfQ_eq_one
#check @selector_pq_actual
#check @selector_qp_actual
#check @example78b2_cube_full
#check @example78b2_selector
#check @example78b2_coeff
#check @pq_full_package78
#check @pq_nonfull_package78
#check @pq_cube_full_image78
#check @shear_phase_const_imp_e_const
#check @mode_isolation_cube
#check @mode_isolation_right
#check @mode_block_eq_zero_of_aggregate_zero
#check @mode_isolation_left

#print axioms coeff_FaF_div_N
#print axioms raw_entry_of_actual
#print axioms qmq_entry_explicit
#print axioms compression_entry_of_qmq
#print axioms common_topR_of_dOf_eq_one
#print axioms common_topR_of_dOfQ_eq_one
#print axioms selector_pq_actual
#print axioms selector_qp_actual
#print axioms example78b2_cube_full
#print axioms example78b2_selector
#print axioms example78b2_coeff
#print axioms pq_full_package78
#print axioms pq_nonfull_package78
#print axioms pq_cube_full_image78
#print axioms shear_phase_const_imp_e_const
#print axioms mode_isolation_cube
#print axioms mode_isolation_right
#print axioms mode_block_eq_zero_of_aggregate_zero
#print axioms mode_isolation_left

end PaqBRC.SquareBatch78B2
