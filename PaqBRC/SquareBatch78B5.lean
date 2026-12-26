module

public import PaqBRC.SquareBatch78B4

@[expose] public section

/-!
# 三平方 batch78 线 B5：hPQ 收尾续攻（承接 78B4）

边写边编。已攻方向：
(6) `q<p` 镜像组装：`hPQ`（77B2 参数逐字）归约到
    `p<q` 单支（77B1 `swap12` 运输 + `TilesG` 沿
    加法等价搬运）；
(3′) nonfull `L=a₀` 识别：`a₀≤p·q`（armP₁ 顶对
    单射）、`q·a₁=2(m-1)a₀`（selector 迹/系数）、
    `a₀∈{q,2q}`（`q∣a₀` + 上界），package v3 只剩
    `Even a₀` + armQ additive 表两个显式输入；
    armQ 顶表 `A` 真识别（`|A|=a₁`、非空），additive
    性本身未证（文末卡点）。
无 sorry/自定义公理/新 supply Prop；不改旧签名。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78B5

open Finset
open PaqBRC.SquareBranches

/-! ## §1 `q<p` 镜像：`hPQ` ⇐ `p<q` 单支 -/

/-- 交换前两轴的加法等价（函数即 77B1 `swap12`）。 -/
def swap12Equiv {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] :
    SquareBranches.Sq p q r ≃+ SquareBranches.Sq q p r where
  toFun := SquareBatch77B1.swap12
  invFun := SquareBatch77B1.swap12 (p := q) (q := p) (r := r)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

/-- `TilesG` 沿 `swap12` 双向搬运。 -/
theorem tilesG_swap12_iff {p q r : ℕ} [NeZero p] [NeZero q]
    [NeZero r] {X : Finset (SquareBranches.Sq p q r)} :
    SquareMissing.TilesG
        (X.image SquareBatch77B1.swap12) ↔
      SquareMissing.TilesG X :=
  SquareBatch2D.tilesG_image_addEquiv swap12Equiv

/-- **`hPQ` 归约到 `p<q` 单支**（残余 6 闭合）：
结论即 77B2 `oneType221Core11_of_pq77` 的参数 `hPQ`
逐字形。`q<p` 支经 77B1 `swap12` 运输
（`peeled221Hyps/pairType01/hstruct_image_swap12`）
消费 `p<q` 支，`TilesG` 沿 `swap12` 拉回；
`p=q` 由素数互异排除。 -/
theorem hPQ78_of_pq_lt
    (hlt : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      p < q →
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  intro p q r _ _ _ X Y hhyps h01 hstruct
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, -, -, -, -, -, -, -, -, -, -⟩ :=
    hhyps'
  rcases lt_trichotomy p q with h | h | h
  · exact hlt h hhyps h01 hstruct
  · exact absurd h hpq
  · obtain ⟨hX, hY⟩ := hlt (p := q) (q := p) (r := r) h
      (SquareBatch77B1.peeled221Hyps_image_swap12 hhyps)
      (SquareBatch77B1.pairType01_image_swap12 h01)
      (SquareBatch77B1.hstruct_image_swap12 hstruct)
    exact ⟨tilesG_swap12_iff.mp hX,
      tilesG_swap12_iff.mp hY⟩

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §2 arm 顶对单射与 `a₀/a₁ ≤ p·q` -/

/-- armP₁ 顶对单射：同 `τ0` 时 `(topP, topQ)` 决定
源点（低位 `(1,0,0)` 固定）。 -/
theorem injOn_topPair_armPs78 {Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) {τ0 : ℕ}
    (hτ0 : ∀ y ∈ SquareBatch77B1.armPs Y 1,
      topR y = τ0) :
    Set.InjOn
      (fun y => (⟨topP y, topP_lt hp.pos y⟩,
        ⟨topQ y, topQ_lt hq.pos y⟩) : Sq p q r → Fin p × Fin q)
      (↑(SquareBatch77B1.armPs Y 1) : Set (Sq p q r)) := by
  intro y hy y' hy' heq
  have hyτ : topR y = τ0 := hτ0 y hy
  have hyτ' : topR y' = τ0 := hτ0 y' hy'
  simp only [Finset.mem_coe, SquareBatch77B1.armPs, armP, Finset.mem_filter]
    at hy hy'
  obtain ⟨⟨-, hyQ, hyR, -⟩, hyP⟩ := hy
  obtain ⟨⟨-, hyQ', hyR', -⟩, hyP'⟩ := hy'
  have htopP : topP y = topP y' :=
    congrArg (fun z : Fin p × Fin q => z.1.val) heq
  have htopQ : topQ y = topQ y' :=
    congrArg (fun z : Fin p × Fin q => z.2.val) heq
  exact eq_of_low_top (by rw [hyP, hyP']) htopP
    (by rw [hyQ, hyQ']) htopQ (by rw [hyR, hyR'])
    (by rw [hyτ, hyτ'])

/-- armQ₁ 顶对单射：同 `τ0` 时 `(topP, topQ)` 决定
源点（低位 `(0,1,0)` 固定）。 -/
theorem injOn_topPair_armQs78 {Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) {τ0 : ℕ}
    (hτ0 : ∀ y ∈ SquareBatch77B1.armQs Y 1,
      topR y = τ0) :
    Set.InjOn
      (fun y => (⟨topP y, topP_lt hp.pos y⟩,
        ⟨topQ y, topQ_lt hq.pos y⟩) : Sq p q r → Fin p × Fin q)
      (↑(SquareBatch77B1.armQs Y 1) : Set (Sq p q r)) := by
  intro y hy y' hy' heq
  have hyτ : topR y = τ0 := hτ0 y hy
  have hyτ' : topR y' = τ0 := hτ0 y' hy'
  simp only [Finset.mem_coe, SquareBatch77B1.armQs, armQ, Finset.mem_filter]
    at hy hy'
  obtain ⟨⟨-, hyP, hyR, -⟩, hyQ⟩ := hy
  obtain ⟨⟨-, hyP', hyR', -⟩, hyQ'⟩ := hy'
  have htopP : topP y = topP y' :=
    congrArg (fun z : Fin p × Fin q => z.1.val) heq
  have htopQ : topQ y = topQ y' :=
    congrArg (fun z : Fin p × Fin q => z.2.val) heq
  exact eq_of_low_top (by rw [hyP, hyP']) htopP
    (by rw [hyQ, hyQ']) htopQ (by rw [hyR, hyR'])
    (by rw [hyτ, hyτ'])

/-- **`a₀ ≤ p·q`**（`L=|S|` 上界的 actual 形）：
`|armP₁| = a₀`、顶对单射进 `Fin p × Fin q`。 -/
theorem aCount_zero_le_pq78 {Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {τ0 : ℕ}
    (hτ0 : ∀ y ∈ SquareBatch77B1.armPs Y 1,
      topR y = τ0) :
    SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ p * q := by
  classical
  rw [← SquareBatch77B1.armPs_card_eq_aCount huni0
    (by norm_num) hp.one_lt]
  have hle := Finset.card_le_card_of_injOn
    (f := fun y => (⟨topP y, topP_lt hp.pos y⟩,
      ⟨topQ y, topQ_lt hq.pos y⟩))
    (s := SquareBatch77B1.armPs Y 1)
    (t := (Finset.univ : Finset (Fin p × Fin q)))
    (fun y _ => Finset.mem_univ _)
    (injOn_topPair_armPs78 hp hq hτ0)
  rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hle

/-- **`a₁ ≤ p·q`**：`|armQ₁| = a₁`、顶对单射。 -/
theorem aCount_one_le_pq78 {Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    {τ0 : ℕ}
    (hτ0 : ∀ y ∈ SquareBatch77B1.armQs Y 1,
      topR y = τ0) :
    SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q := by
  classical
  rw [← SquareBatch77B1.armQs_card_eq_aCount huni1
    (by norm_num) hq.one_lt]
  have hle := Finset.card_le_card_of_injOn
    (f := fun y => (⟨topP y, topP_lt hp.pos y⟩,
      ⟨topQ y, topQ_lt hq.pos y⟩))
    (s := SquareBatch77B1.armQs Y 1)
    (t := (Finset.univ : Finset (Fin p × Fin q)))
    (fun y _ => Finset.mem_univ _)
    (injOn_topPair_armQs78 hp hq hτ0)
  rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hle

/-- armQ additive 表的 actual 候选 `A`：armQ₁ 源点的
`(topP, topQ)` 顶表（`Fin p × Fin q`）。 -/
def armQTopTable78 (hp : 0 < p) (hq : 0 < q)
    (Y : Finset (Sq p q r)) : Finset (Fin p × Fin q) :=
  (SquareBatch77B1.armQs Y 1).image
    (fun y => (⟨topP y, topP_lt hp y⟩,
      ⟨topQ y, topQ_lt hq y⟩))

/-- **armQ 顶表真识别**：同 `τ0` 时 `|A| = a₁`
（package v2 的 `hAcard` 输入形），`a₁ > 0` 时非空
（`hAne` 输入形）。additive 性不在此条。 -/
theorem armQTopTable78_card {Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    {τ0 : ℕ}
    (hτ0 : ∀ y ∈ SquareBatch77B1.armQs Y 1,
      topR y = τ0) :
    (armQTopTable78 hp.pos hq.pos Y).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  classical
  unfold armQTopTable78
  rw [Finset.card_image_of_injOn
    (injOn_topPair_armQs78 hp hq hτ0)]
  exact SquareBatch77B1.armQs_card_eq_aCount huni1
    (by norm_num) hq.one_lt

theorem armQTopTable78_nonempty {Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    {τ0 : ℕ}
    (hτ0 : ∀ y ∈ SquareBatch77B1.armQs Y 1,
      topR y = τ0)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1) :
    (armQTopTable78 hp.pos hq.pos Y).Nonempty := by
  rw [← Finset.card_pos, armQTopTable78_card hp hq huni1 hτ0]
  exact ha1

/-! ## §3 nonfull `L=a₀` 算术识别 -/

/-- **`a₀ ∈ {q, 2q}`**（四情形 `L∈{1,2,q,2q}` 的
actual 收紧）：`q·a₁ = 2(m-1)a₀`、`m∈{2,3}`、`q` 奇
素数 ⇒ `q ∣ a₀`；`0 < a₀ ≤ 2q` ⇒ 两情形。 -/
theorem nonfull_a0_cases78 {q m a0 a1 : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : m = 2 ∨ m = 3)
    (ha0pos : 0 < a0) (ha0le : a0 ≤ 2 * q)
    (heq : q * a1 = 2 * (m - 1) * a0) :
    a0 = q ∨ a0 = 2 * q := by
  have hdvd : q ∣ 2 * (m - 1) * a0 := heq ▸ dvd_mul_right q a1
  have hq_dvd_a0 : q ∣ a0 := by
    rcases hm with rfl | rfl
    · have h2 : q ∣ 2 * a0 := by
        have h := hdvd
        norm_num at h
        exact h
      have hcop : Nat.Coprime q 2 :=
        (Nat.coprime_primes hq (by norm_num)).mpr hq2
      exact hcop.dvd_of_dvd_mul_left h2
    · have h4 : q ∣ 4 * a0 := by
        have h := hdvd
        norm_num at h
        have h' : q ∣ 2 * 2 * a0 := h
        rwa [show (2 * 2 : ℕ) = 4 by norm_num] at h'
      have hcop : Nat.Coprime q 4 := by
        have hcop2 : Nat.Coprime q 2 :=
          (Nat.coprime_primes hq (by norm_num)).mpr hq2
        have h := hcop2.mul_right hcop2
        rwa [show (2 * 2 : ℕ) = 4 by norm_num] at h
      exact hcop.dvd_of_dvd_mul_left h4
  obtain ⟨k, hk⟩ := hq_dvd_a0
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    interval_cases k
    simp at hk
    omega
  have hkle : k ≤ 2 := by
    have h : q * k ≤ q * 2 := by
      rw [← hk]
      calc a0 ≤ 2 * q := ha0le
        _ = q * 2 := by ring
    exact Nat.le_of_mul_le_mul_left h hq.pos
  interval_cases k
  · left; rw [hk]; ring
  · right; rw [hk]; ring

/-! ## §4 nonfull package v3（只剩 `Even a₀` + additive） -/

/-- **nonfull package v3**：78B4 package v2 之上真导出
`L := a₀` 识别——`a₀ ∈ {q, 2q}`（⊆ 四情形）、
`q·a₁ = 2(m-1)a₀`、`X.card = 2·m·a₀`；剩余显式
输入仅 `Even a₀` 与 armQ additive 表
（`A/u/v/hadd/hAne/hAcard/dd`），结论含
`a₀ = 2q`、`X.card = 4·m·q` 与删除谱对包。
`Even a₀` 与 `a₀ = 2q` 在此等价（`q` 奇）。 -/
theorem pq_nonfull_package78_v3 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ a b, (SquareBatch77B1.lineLabels X a b).Nonempty →
      (SquareBatch77B1.lineLabels X a b).card < r →
      ∃ τ0 : ℕ, τ0 < r ∧
        (∀ s, 0 < s → s < p →
          ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
        (∀ y ∈ armQ Y, topR y = τ0) ∧
        p = 2 ∧
        ((SquareBatch77B1.lineLabels X a b).card = 2 ∨
          (SquareBatch77B1.lineLabels X a b).card = 3) ∧
        (SquareStar.aCount (Y.image SquareStar.ePt) 0 = q ∨
          SquareStar.aCount (Y.image SquareStar.ePt) 0 =
            2 * q) ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
          2 * ((SquareBatch77B1.lineLabels X a b).card - 1) *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        X.card = 2 * (SquareBatch77B1.lineLabels X a b).card *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
        ∀ {A : Finset (Fin p × Fin q)} {u : Fin p → ℚ}
          {v : Fin q → ℚ} {dd : ℕ},
          Even (SquareStar.aCount (Y.image SquareStar.ePt) 0) →
          (∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
            u i + v j) →
          A.Nonempty →
          A.card = SquareStar.aCount (Y.image
            SquareStar.ePt) 1 →
          dd ≤ 1 →
          SquareStar.aCount (Y.image SquareStar.ePt) 0 =
            2 * q ∧
          ¬ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
          (∃ j, ∀ i, (i, j) ∈ A) ∧
          ¬ r ∣ 4 * (SquareBatch77B1.lineLabels X a b).card *
            q ∧
          IsSpectralPair
            (X.image (PaqBRC.ReflectDigit.deleteAxis dd))
            (Y.image (PaqBRC.ReflectDigit.deleteAxis
              (1 - dd))) ∧
          (X.image (PaqBRC.ReflectDigit.deleteAxis dd)).card =
            X.card ∧
          (Y.image (PaqBRC.ReflectDigit.deleteAxis
              (1 - dd))).card = Y.card ∧
          Set.InjOn (PaqBRC.ReflectDigit.deleteAxis dd)
            (↑X : Set (Sq p q r)) ∧
          Set.InjOn (PaqBRC.ReflectDigit.deleteAxis (1 - dd))
            (↑Y : Set (Sq p q r)) ∧
          X.card = 4 * (SquareBatch77B1.lineLabels X a b).card *
            q := by
  classical
  intro a b hline hcard_lt
  obtain ⟨τ0, hτ0lt, hτ0P, hτ0Q, hp2, hm23, hrest⟩ :=
    SquareBatch78B4.pq_nonfull_package78_v2 hhyps h01
      hstruct hpq_lt a b hline hcard_lt
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps'
  obtain ⟨huni0, -, -, -, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha0pos := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have hq2 : q ≠ 2 := by
    have := hp.two_le
    omega
  -- selector 迹/系数
  obtain ⟨a', b', m0, d, -, -, hm0pos, -, hdich,
    hline_const, -, htrace_int⟩ :=
    SquareBatch78B2.selector_pq_actual hhyps h01 hstruct
      hpq_lt
  have hline_card : (SquareBatch77B1.lineLabels X a b).card
      = m0 := hline_const a b hline
  have hd1 : d = 1 := by
    rcases hdich with h | h
    · omega
    · exact h
  obtain ⟨htrace, hcoeff⟩ := htrace_int hd1
  -- a₀ ≤ 2q
  have ha0le : SquareStar.aCount (Y.image SquareStar.ePt) 0
      ≤ 2 * q := by
    have h := aCount_zero_le_pq78 hp hq huni0
      (hτ0P 1 (by norm_num) hp.one_lt)
    calc SquareStar.aCount (Y.image SquareStar.ePt) 0
        ≤ p * q := h
      _ = 2 * q := by rw [hp2]
  -- q·a₁ = 2(m-1)a₀
  have heq : q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
      2 * ((SquareBatch77B1.lineLabels X a b).card - 1) *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    have key : m0 * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1) =
        m0 * (2 * (m0 - 1) *
          SquareStar.aCount (Y.image SquareStar.ePt) 0) := by
      have hpA : p * SquareStar.aCount (Y.image
            SquareStar.ePt) 0 =
          2 * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
        congrArg (fun n => n * SquareStar.aCount
          (Y.image SquareStar.ePt) 0) hp2
      rw [← htrace] at hcoeff
      have hm0 : m0 = 2 ∨ m0 = 3 := by omega
      rcases hm0 with rfl | rfl <;>
        norm_num at hcoeff ⊢ <;>
        omega
    have h := Nat.mul_left_cancel hm0pos key
    rwa [← hline_card] at h
  -- X.card = 2·m·a₀
  have hXcard : X.card =
      2 * (SquareBatch77B1.lineLabels X a b).card *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    have hpA : p * SquareStar.aCount (Y.image
          SquareStar.ePt) 0 =
        2 * SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
      congrArg (fun n => n * SquareStar.aCount
        (Y.image SquareStar.ePt) 0) hp2
    have h2 : m0 * (p * SquareStar.aCount (Y.image
          SquareStar.ePt) 0) =
        2 * m0 * SquareStar.aCount (Y.image
          SquareStar.ePt) 0 := by rw [hpA]; ring
    rw [hline_card]
    omega
  have hcases := nonfull_a0_cases78 hq hq2 hm23 ha0pos
    ha0le heq
  refine ⟨τ0, hτ0lt, hτ0P, hτ0Q, hp2, hm23, hcases, heq,
    hXcard, ?_⟩
  intro A u v dd heven hadd hAne hAcard hd
  have ha02q : SquareStar.aCount (Y.image SquareStar.ePt) 0
      = 2 * q := by
    rcases hcases with h | h
    · have hevenq : Even q := h ▸ heven
      exact absurd hevenq
        (Nat.not_even_iff_odd.mpr (hq.odd_of_ne_two hq2))
    · exact h
  have hXcard4 : X.card =
      4 * (SquareBatch77B1.lineLabels X a b).card * q := by
    rw [hXcard, ha02q]
    ring
  have hLcases :
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = 1 ∨
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = 2 ∨
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = q ∨
      SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        2 * q :=
    Or.inr (Or.inr (Or.inr ha02q))
  obtain ⟨-, hndvd, hfullcol, hspec, hspecpair, hcard1,
    hcard2, hinj1, hinj2⟩ :=
    hrest hLcases heq heven hadd hAne hAcard hd hXcard4
  exact ⟨ha02q, hndvd, hfullcol, hspec, hspecpair, hcard1,
    hcard2, hinj1, hinj2, hXcard4⟩

/-! ## 回归与公理审计 -/

/-- 回归：`hPQ` 镜像归约真调用（型 ascription，
结论为 77B2 `hPQ` 逐字形）。 -/
theorem example78b5_hPQ_of_pq_lt
    (hlt : ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      p < q →
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) :
    ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
      {X Y : Finset (Sq p q r)},
      SquareBatch6C.Peeled221Hyps p q r X Y →
      SquareBatch4C.PairType01 X →
      (∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
            topR x = topR x') ∧
        (cube X a b c).card ≤ min p q) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  hPQ78_of_pq_lt hlt

/-- 回归：`a₀` 两情形数值实例 `q=3,m=2,a₀=6,a₁=4`。 -/
theorem example78b5_a0_cases :
    (6 : ℕ) = 3 ∨ (6 : ℕ) = 2 * 3 :=
  nonfull_a0_cases78 (q := 3) (m := 2) (a0 := 6) (a1 := 4)
    (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num)
    (by norm_num) (by norm_num)

/-- 回归：package v3 真调用（投影 `p=2 ∧ a₀` 两情形）。 -/
theorem example78b5_package_v3 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) {a b : ℕ}
    (hline : (SquareBatch77B1.lineLabels X a b).Nonempty)
    (hcard_lt : (SquareBatch77B1.lineLabels X a b).card < r) :
    p = 2 ∧
    (SquareStar.aCount (Y.image SquareStar.ePt) 0 = q ∨
      SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        2 * q) := by
  obtain ⟨-, -, -, -, hp2, -, hcases, -, -, -⟩ :=
    pq_nonfull_package78_v3 hhyps h01 hstruct hpq_lt a b
      hline hcard_lt
  exact ⟨hp2, hcases⟩

#check @hPQ78_of_pq_lt
#check @tilesG_swap12_iff
#check @aCount_zero_le_pq78
#check @armQTopTable78_card
#check @nonfull_a0_cases78
#check @pq_nonfull_package78_v3
#print axioms hPQ78_of_pq_lt
#print axioms tilesG_swap12_iff
#print axioms aCount_zero_le_pq78
#print axioms aCount_one_le_pq78
#print axioms armQTopTable78_card
#print axioms nonfull_a0_cases78
#print axioms pq_nonfull_package78_v3
#print axioms example78b5_a0_cases

/-! ## 残余登记（78B5 后）

已闭：残余 6（`q<p` 镜像，`hPQ78_of_pq_lt`：
`hPQ` 逐字形 ⇐ `p<q` 单支）；残余 3′ 的
`L=a₀` 识别、`a₀∈{q,2q}`、`q·a₁=2(m-1)a₀`、
`X.card=2·m·a₀`（package v3），armQ 顶表 `A`
真识别 `|A|=a₁`/非空。

`hPQ` 本体未闭。剩余 exact 卡点：
3″. `Even a₀`（等价 `a₀=2q`，等价
    `X.card=4mq`）与 armQ 顶表 additive 性
    `∃ u v, ∀ i j, (if (i,j)∈A then 1 else 0)
    = u i + v j`（`A=armQTopTable78`）——纸稿：
    additive 表无 full 列 ⇒ `q∣a₁` 矛盾 ⇒ full
    `E` 列 ⇒ 纯 `E` 顶比较 ⇒ `X` 的 `E` 低位
    均匀 ⇒ `L=a₀` 偶。Lean 缺：additive 的
    mixed-moment 导出（`s≠0,t≠0` 时
    `∑_{y∈armQ₁} ζ_p^{s·topP y}ζ_q^{t·topQ y}=0`，
    相对本原比较隔离 armQ₁ 顶表）与
    full 列⇒`a₀` 偶的接线。
4. 删除谱对（package v3 结论内）⇒ 原
   `TilesG X ∧ TilesG Y` 回搬未证（奇旁观者
   删除补集 lift；注意 `m=2` 时 `|X|=8q` 不整除
   群阶 `4q²r²`，该支或须先导出矛盾，
   `m=3,q=3` 时比值 `r²`）。
5. full 支（线长 `=r`）：`S` 真识别、`S×C_r`
   坐标、`Y` shear Fourier 完整避零、`L=pq`
   范数、`L∈{1,p}` 回搬，全未动（78B2 full
   package 参数原样；78B2 shear 相位核可消费）。
   本文件 `a₁≤p·q`/`a₀≤p·q` 上界可供 full 支
   `L` 识别参考。 -/

end PaqBRC.SquareBatch78B5
