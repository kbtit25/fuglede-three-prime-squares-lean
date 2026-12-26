module

public import PaqBRC.SquareBatch78B5

@[expose] public section

/-!
# 三平方 batch79 线 A1：nonfull armQ 顶表 additive + Even a₀

边写边编。纸稿 `coordination/papers/
batch79-root-hpq-final-packing.md` §1–2：
FullPrim X 比较 ⇒ armQ₁ 立方顶矩零 ⇒ 按 topQ 分组、
相对分圆系数全等 ⇒ 行差 `d_j` 常数 ⇒ 顶表
`A = armQTopTable78` additive；`q ∤ a₁` 由算术
（`a₁ ∈ {2,4,8}`、`q` 奇）独立导出（不用 v3 内
`Even ⇒ ¬q∣a₁`，无循环）⇒ full E 列 ⇒ Y 纯 E 顶
比较 ⇒ X 的 E 低位均匀 + 线计数 ⇒ `Even a₀`。
喂 78B5 package v3 实际输入，产出 A2 可直接消费的
nonfull 包（删除谱对等 v3 全部结论）。
无 sorry/自定义公理/新 supply Prop；不改旧签名。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch79A1

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 通用 0/1 表：矩形对比 ⇒ additive（供 B 线复用） -/

/-- 0/1 表指示值（整数形）。 -/
def ind79 {E F : Type*} [DecidableEq E] [DecidableEq F]
    (A : Finset (E × F)) (i : E) (j : F) : ℤ :=
  if (i, j) ∈ A then 1 else 0

/-- **additive 判据（通用）**：0/1 表所有矩形对比
`ind i j - ind i' j = ind i j' - ind i' j'` 为零
⇒ `∃ u v, ind = u i + v j`（有理形，v3 输入形）。
纸稿 §1 Fourier 反演的对比等价形。 -/
theorem additive_of_contrast79 {E F : Type*}
    [DecidableEq E] [DecidableEq F] [Nonempty E]
    [Nonempty F] {A : Finset (E × F)}
    (h : ∀ i i' j j', ind79 A i j - ind79 A i' j =
      ind79 A i j' - ind79 A i' j') :
    ∃ u : E → ℚ, ∃ v : F → ℚ,
      ∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
        u i + v j := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty E›
  obtain ⟨j0⟩ := ‹Nonempty F›
  refine ⟨fun i => (ind79 A i j0 - ind79 A i0 j0 : ℤ),
    fun j => (ind79 A i0 j : ℤ), fun i j => ?_⟩
  have hc := h i i0 j j0
  have hcast : ((ind79 A i j : ℤ) : ℚ) =
      (if (i, j) ∈ A then (1 : ℚ) else 0) := by
    unfold ind79
    by_cases hij : (i, j) ∈ A <;> simp [hij]
  rw [← hcast]
  have hcQ : ((ind79 A i j - ind79 A i0 j : ℤ) : ℚ) =
      ((ind79 A i j0 - ind79 A i0 j0 : ℤ) : ℚ) := by
    exact_mod_cast hc
  push_cast at hcQ ⊢
  linarith [hcQ]

/-- 两行表行差 `d_j = ind 0 j - ind 1 j`。 -/
def rowDiff79 {q : ℕ} (A : Finset (Fin 2 × Fin q))
    (j : Fin q) : ℤ :=
  ind79 A 0 j - ind79 A 1 j

theorem fin2_eq_zero_or_one79 (i : Fin 2) :
    i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

/-- **行差常数 ⇒ additive**（`Fin 2 × Fin q` 形）。 -/
theorem additive_of_rowDiff_const79 {q : ℕ} [NeZero q]
    {A : Finset (Fin 2 × Fin q)}
    (hconst : ∀ j j', rowDiff79 A j = rowDiff79 A j') :
    ∃ u : Fin 2 → ℚ, ∃ v : Fin q → ℚ,
      ∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
        u i + v j := by
  classical
  apply additive_of_contrast79
  intro i i' j j'
  simp only [rowDiff79] at hconst
  rcases fin2_eq_zero_or_one79 i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one79 i' with rfl | rfl
  · simp
  · exact hconst j j'
  · have h := hconst j j'
    linarith
  · simp

/-- **行差常数 + 非空 + `q ∤ |A|` ⇒ full 列**
（纸稿 §1 两行版）：常数 `c ∈ {-1,0,1}`；`c=0`
时非空点所在列两行皆 1；`c=±1` 时每列恰一点、
`|A|=q` 矛盾。 -/
theorem fullCol_of_rowDiff_const79 {q : ℕ} [NeZero q]
    {A : Finset (Fin 2 × Fin q)} (hAne : A.Nonempty)
    (hndvd : ¬ q ∣ A.card)
    (hconst : ∀ j j', rowDiff79 A j = rowDiff79 A j') :
    ∃ j, ∀ i, (i, j) ∈ A := by
  classical
  set j0 : Fin q := ⟨0, NeZero.pos q⟩ with hj0
  set c : ℤ := rowDiff79 A j0 with hc
  have hd : ∀ j, rowDiff79 A j = c := fun j => hconst j j0
  have hc_mem : c = -1 ∨ c = 0 ∨ c = 1 := by
    have h0 : ind79 A 0 j0 = 0 ∨ ind79 A 0 j0 = 1 := by
      unfold ind79; by_cases h : (0, j0) ∈ A <;> simp [h]
    have h1 : ind79 A 1 j0 = 0 ∨ ind79 A 1 j0 = 1 := by
      unfold ind79; by_cases h : (1, j0) ∈ A <;> simp [h]
    unfold rowDiff79 at hc
    omega
  -- 每列指示值由 c 决定
  have hcol : ∀ j, ind79 A 0 j - ind79 A 1 j = c :=
    fun j => hd j
  rcases hc_mem with hcval | hcval | hcval <;> rw [hcval] at hcol
  · -- c = -1：每列恰 (1,j)，|A| = q
    exfalso
    apply hndvd
    have hmem : ∀ j, (1, j) ∈ A ∧ (0, j) ∉ A := by
      intro j
      have h := hcol j
      unfold ind79 at h
      by_cases h0 : (0, j) ∈ A <;> by_cases h1 : (1, j) ∈ A <;>
        simp [h0, h1] at h ⊢
    have hcard : A.card = q := by
      have hbij : A.card = (Finset.univ : Finset (Fin q)).card := by
        apply Finset.card_bij (fun x _ => x.2)
        · intro x _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          have hx1 : x.1 = 1 := by
            by_contra hne
            have hx0 : x.1 = 0 := by
              rcases fin2_eq_zero_or_one79 x.1 with h | h
              · exact h
              · exact absurd h hne
            have : (0, x.2) ∈ A := by
              have h := hx
              rw [← Prod.mk.eta (p := x)] at h
              rwa [hx0] at h
            exact (hmem x.2).2 this
          have hy1 : y.1 = 1 := by
            by_contra hne
            have hy0 : y.1 = 0 := by
              rcases fin2_eq_zero_or_one79 y.1 with h | h
              · exact h
              · exact absurd h hne
            have : (0, y.2) ∈ A := by
              have h := hy
              rw [← Prod.mk.eta (p := y)] at h
              rwa [hy0] at h
            exact (hmem y.2).2 this
          exact Prod.ext (by rw [hx1, hy1]) hxy
        · intro j _
          exact ⟨(1, j), (hmem j).1, rfl⟩
      rw [Finset.card_univ, Fintype.card_fin] at hbij
      exact hbij
    rw [hcard]
  · -- c = 0：非空点列 full
    obtain ⟨⟨i, j⟩, hij⟩ := hAne
    refine ⟨j, fun i' => ?_⟩
    have h := hcol j
    unfold ind79 at h
    rcases fin2_eq_zero_or_one79 i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one79 i' with rfl | rfl <;>
      by_cases h0 : ((0 : Fin 2), j) ∈ A <;>
      by_cases h1 : ((1 : Fin 2), j) ∈ A <;>
      simp [h0, h1] at h hij ⊢
  · -- c = 1：每列恰 (0,j)，|A| = q
    exfalso
    apply hndvd
    have hmem : ∀ j, (0, j) ∈ A ∧ (1, j) ∉ A := by
      intro j
      have h := hcol j
      unfold ind79 at h
      by_cases h0 : (0, j) ∈ A <;> by_cases h1 : (1, j) ∈ A <;>
        simp [h0, h1] at h ⊢
    have hcard : A.card = q := by
      have hbij : A.card = (Finset.univ : Finset (Fin q)).card := by
        apply Finset.card_bij (fun x _ => x.2)
        · intro x _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          have hx0 : x.1 = 0 := by
            by_contra hne
            have hx1 : x.1 = 1 := by
              rcases fin2_eq_zero_or_one79 x.1 with h | h
              · exact absurd h hne
              · exact h
            have : (1, x.2) ∈ A := by
              have h := hx
              rw [← Prod.mk.eta (p := x)] at h
              rwa [hx1] at h
            exact (hmem x.2).2 this
          have hy0 : y.1 = 0 := by
            by_contra hne
            have hy1 : y.1 = 1 := by
              rcases fin2_eq_zero_or_one79 y.1 with h | h
              · exact absurd h hne
              · exact h
            have : (1, y.2) ∈ A := by
              have h := hy
              rw [← Prod.mk.eta (p := y)] at h
              rwa [hy1] at h
            exact (hmem y.2).2 this
          exact Prod.ext (by rw [hx0, hy0]) hxy
        · intro j _
          exact ⟨(0, j), (hmem j).1, rfl⟩
      rw [Finset.card_univ, Fintype.card_fin] at hbij
      exact hbij
    rw [hcard]

/-! ## §2 `q ∤ a₁` 算术（Even 之前独立导出，无循环） -/

/-- **`a₁ ∈ {2,4,8}` 且 `q ∤ a₁`**：`m∈{2,3}`、
`a₀∈{q,2q}`、`q·a₁=2(m-1)a₀`、`q` 奇素数。
纸稿 §2：不用 v3 的 `Even ⇒ ¬q∣a₁`。 -/
theorem a1_cases_not_dvd79 {qq mm aa0 aa1 : ℕ}
    (hq : qq.Prime) (hq2 : qq ≠ 2)
    (hm : mm = 2 ∨ mm = 3) (ha0 : aa0 = qq ∨ aa0 = 2 * qq)
    (heq : qq * aa1 = 2 * (mm - 1) * aa0) :
    (aa1 = 2 ∨ aa1 = 4 ∨ aa1 = 8) ∧ ¬ qq ∣ aa1 := by
  have ha1 : aa1 = 2 ∨ aa1 = 4 ∨ aa1 = 8 := by
    rcases hm with rfl | rfl <;> rcases ha0 with ha0 | ha0 <;>
      rw [ha0] at heq
    · left
      have h : qq * aa1 = qq * 2 := by
        rw [heq]; ring
      exact Nat.mul_left_cancel hq.pos h
    · right; left
      have h : qq * aa1 = qq * 4 := by
        rw [heq]; ring
      exact Nat.mul_left_cancel hq.pos h
    · right; left
      have h : qq * aa1 = qq * 4 := by
        rw [heq]; ring
      exact Nat.mul_left_cancel hq.pos h
    · right; right
      have h : qq * aa1 = qq * 8 := by
        rw [heq]; ring
      exact Nat.mul_left_cancel hq.pos h
  refine ⟨ha1, fun hdvd => ?_⟩
  have hq2' : 2 < qq := by
    have := hq.two_le
    omega
  have hdvd2 : qq ∣ 2 := by
    rcases ha1 with rfl | rfl | rfl
    · exact hdvd
    · have h : qq ∣ 2 ^ 2 := by
        rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact hdvd
      exact hq.dvd_of_dvd_pow h
    · have h : qq ∣ 2 ^ 3 := by
        rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; exact hdvd
      exact hq.dvd_of_dvd_pow h
  have := Nat.le_of_dvd (by norm_num) hdvd2
  omega

/-! ## §3 armQ₁ 真混合矩：相对提取（纸稿 §1–2） -/

/-- `armQs Y 1` 即保留立方 `cube Y 0 1 0`。 -/
theorem armQs_one_eq_cube79 {Y : Finset (Sq p q r)} :
    SquareBatch77B1.armQs Y 1 = cube Y 0 1 0 := by
  ext y
  simp only [SquareBatch77B1.armQs, armQ, cube,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨hy, hP, hR, -⟩, hQ⟩
    exact ⟨hy, hP, hQ, hR⟩
  · rintro ⟨hy, hP, hQ, hR⟩
    exact ⟨⟨hy, hP, hR, by omega⟩, hQ⟩

/-- `armQs Y 1` 点的低位坐标。 -/
theorem mem_armQs_one79 {Y : Finset (Sq p q r)}
    {y : Sq p q r} (hy : y ∈ SquareBatch77B1.armQs Y 1) :
    y ∈ Y ∧ lowP y = 0 ∧ lowQ y = 1 ∧ lowR y = 0 ∧
      y ∈ armQ Y := by
  simp only [SquareBatch77B1.armQs, armQ,
    Finset.mem_filter] at hy
  obtain ⟨⟨hyY, hP, hR, -⟩, hQ⟩ := hy
  exact ⟨hyY, hP, hQ, hR, by
    simp only [armQ, Finset.mem_filter]
    exact ⟨hyY, hP, hR, by omega⟩⟩

/-- 顶表成员的 actual 源点刻画。 -/
theorem mem_armQTopTable78_iff79 {Y : Finset (Sq p q r)}
    (hp : 0 < p) (hq : 0 < q) {i : Fin p} {j : Fin q} :
    (i, j) ∈ SquareBatch78B5.armQTopTable78 hp hq Y ↔
      ∃ y ∈ SquareBatch77B1.armQs Y 1,
        topP y = i.val ∧ topQ y = j.val := by
  classical
  unfold SquareBatch78B5.armQTopTable78
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    refine ⟨y, hy, ?_, ?_⟩
    · have h := congrArg (fun z : Fin p × Fin q => z.1.val)
        heq
      simpa using h
    · have h := congrArg (fun z : Fin p × Fin q => z.2.val)
        heq
      simpa using h
  · rintro ⟨y, hy, h1, h2⟩
    exact ⟨y, hy, Prod.ext (Fin.ext h1) (Fin.ext h2)⟩

/-- **armQ₁ 混合顶系数与 `topQ` 无关**（真混合矩）：
FullPrim X 比较 ⇒ 立方 `cube Y 0 1 0` 顶矩零
（`topMoment_cube_eq_zero_of_fullPrim`，相对基提取）；
按 `topQ` 分组、系数在 `ℚ(ζ_{pr})` 中、相对分圆
系数全等（`coeff_eq_of_prime_sum`）⇒ 每列系数相等；
`topR ≡ τ0` 因子消去。无 Even/q 整除输入。 -/
theorem armQ_mixedCoeff_const79 {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hfull : FullPrimPair X)
    {τ0 : ℕ} (hτ0 : ∀ y ∈ armQ Y, topR y = τ0) :
    ∀ j j' : Fin q,
      (∑ y ∈ (SquareBatch77B1.armQs Y 1).filter
          (fun y => topQ y = j.val),
        (ZMod.stdAddChar (1 : ZMod p)) ^ topP y) =
      ∑ y ∈ (SquareBatch77B1.armQs Y 1).filter
          (fun y => topQ y = j'.val),
        (ZMod.stdAddChar (1 : ZMod p)) ^ topP y := by
  classical
  set C : ℕ → ℂ := fun j =>
    ∑ y ∈ (SquareBatch77B1.armQs Y 1).filter
        (fun y => topQ y = j),
      (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
        (ZMod.stdAddChar (1 : ZMod r)) ^ topR y with hCdef
  have htop : topMoment (cube Y 0 1 0) = 0 :=
    topMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr
      hs hfull hp.pos hq.one_lt hr.pos
  rw [← armQs_one_eq_cube79] at htop
  unfold topMoment at htop
  have hgroup : ∑ j ∈ Finset.range q,
      (ZMod.stdAddChar (1 : ZMod q)) ^ j * C j = 0 := by
    calc ∑ j ∈ Finset.range q,
          (ZMod.stdAddChar (1 : ZMod q)) ^ j * C j
        = ∑ j ∈ Finset.range q,
            ∑ y ∈ (SquareBatch77B1.armQs Y 1).filter
                (fun y => topQ y = j),
              (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
                (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
                (ZMod.stdAddChar (1 : ZMod r)) ^ topR y := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hCdef]
          simp only
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          rw [(Finset.mem_filter.mp hy).2]
          ring
      _ = ∑ y ∈ SquareBatch77B1.armQs Y 1,
            (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
              (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
              (ZMod.stdAddChar (1 : ZMod r)) ^ topR y :=
          Finset.sum_fiberwise_of_maps_to
            (s := SquareBatch77B1.armQs Y 1)
            (t := Finset.range q) (g := topQ)
            (f := fun y =>
              (ZMod.stdAddChar (1 : ZMod p)) ^ topP y *
                (ZMod.stdAddChar (1 : ZMod q)) ^ topQ y *
                (ZMod.stdAddChar (1 : ZMod r)) ^ topR y)
            (fun y _ => Finset.mem_range.mpr
              (topQ_lt hq.pos y))
      _ = 0 := htop
  have hCmem : ∀ j < q, C j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (p * r))} : Set ℂ) := by
    intro j _
    rw [hCdef]
    simp only
    apply sum_mem
    intro y _
    exact mul_mem
      (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
      (zeta_pow_mem_adjoin (dvd_mul_left r p) _)
  have hcop : Nat.Coprime q (p * r) :=
    Nat.Coprime.mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
      ((Nat.coprime_primes hq hr).mpr hqr)
  have hndvd1 : ¬ q ∣ 1 := fun h =>
    absurd (Nat.le_of_dvd (by norm_num) h)
      (not_le.mpr hq.one_lt)
  have hCeq : ∀ j < q, C j = C 0 := fun j hj =>
    coeff_eq_of_prime_sum hq hcop C hCmem 1 hndvd1
      (by simpa using hgroup) hj hq.pos
  have hCfact : ∀ j : ℕ, C j =
      (ZMod.stdAddChar (1 : ZMod r)) ^ τ0 *
        ∑ y ∈ (SquareBatch77B1.armQs Y 1).filter
            (fun y => topQ y = j),
          (ZMod.stdAddChar (1 : ZMod p)) ^ topP y := by
    intro j
    rw [hCdef]
    simp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    have hyarm : y ∈ armQ Y :=
      (mem_armQs_one79 (Finset.mem_filter.mp hy).1).2.2.2.2
    rw [hτ0 y hyarm]
    ring
  intro j j'
  apply mul_left_cancel₀
    (a := (ZMod.stdAddChar (1 : ZMod r)) ^ τ0)
    (pow_ne_zero _ (stdAddChar_ne_zero _))
  rw [← hCfact j.val, ← hCfact j'.val,
    hCeq j.val j.isLt, hCeq j'.val j'.isLt]

/-- `ζ₂ = -1`。 -/
theorem zeta_two_eq_neg_one79 :
    ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hprim := PaqBRC.CoarseChar.prim 2
  have hsq : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 :=
    hprim.pow_eq_one
  have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 :=
    hprim.ne_one (by norm_num)
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

/-! ## §4 `p=2`：行差常数（additive 的 actual 输入） -/

/-- **armQ 顶表行差常数**（`p=2`）：列系数
`∑_{topQ=j} ζ₂^{topP} = ind 0 j - ind 1 j`
（顶对单射）且与 `j` 无关（§3）。 -/
theorem armQTopTable_rowDiff_const79 {q r : ℕ}
    [NeZero q] [NeZero r] {X Y : Finset (Sq 2 q r)}
    (hq : q.Prime) (hr : r.Prime) (h2q : (2 : ℕ) ≠ q)
    (h2r : (2 : ℕ) ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hfull : FullPrimPair X)
    {τ0 : ℕ} (hτ0 : ∀ y ∈ armQ Y, topR y = τ0) :
    ∀ j j' : Fin q,
      rowDiff79 (SquareBatch78B5.armQTopTable78
        (by norm_num) hq.pos Y) j =
      rowDiff79 (SquareBatch78B5.armQTopTable78
        (by norm_num) hq.pos Y) j' := by
  classical
  set A := SquareBatch78B5.armQTopTable78 (by norm_num)
    hq.pos Y with hAdef
  have hSconst := armQ_mixedCoeff_const79 (p := 2)
    (by norm_num) hq hr h2q h2r hqr hs hfull hτ0
  have hSeq : ∀ j : Fin q,
      ((rowDiff79 A j : ℤ) : ℂ) =
        ∑ y ∈ (SquareBatch77B1.armQs Y 1).filter
            (fun y => topQ y = j.val),
          (ZMod.stdAddChar (1 : ZMod 2)) ^ topP y := by
    intro j
    set F := (SquareBatch77B1.armQs Y 1).filter
      (fun y => topQ y = j.val) with hFdef
    have hinj : Set.InjOn topP (↑F : Set (Sq 2 q r)) := by
      intro y hy y' hy' heq
      rw [hFdef] at hy hy'
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
      obtain ⟨hyarm, hyQ⟩ := hy
      obtain ⟨hy'arm, hy'Q⟩ := hy'
      obtain ⟨-, hyP, hyQ1, hyR, hyQarm⟩ :=
        mem_armQs_one79 hyarm
      obtain ⟨-, hy'P, hy'Q1, hy'R, hy'Qarm⟩ :=
        mem_armQs_one79 hy'arm
      exact eq_of_low_top (by rw [hyP, hy'P]) heq
        (by rw [hyQ1, hy'Q1]) (by rw [hyQ, hy'Q])
        (by rw [hyR, hy'R])
        (by rw [hτ0 y hyQarm, hτ0 y' hy'Qarm])
    have h0mem : (0 : ℕ) ∈ F.image topP ↔
        ((0 : Fin 2), j) ∈ A := by
      rw [hAdef, mem_armQTopTable78_iff79]
      simp only [Finset.mem_image, hFdef, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hyQ⟩, hyP⟩
        exact ⟨y, hy, hyP, hyQ⟩
      · rintro ⟨y, hy, hyP, hyQ⟩
        exact ⟨y, ⟨hy, hyQ⟩, hyP⟩
    have h1mem : (1 : ℕ) ∈ F.image topP ↔
        ((1 : Fin 2), j) ∈ A := by
      rw [hAdef, mem_armQTopTable78_iff79]
      simp only [Finset.mem_image, hFdef, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hyQ⟩, hyP⟩
        exact ⟨y, hy, hyP, hyQ⟩
      · rintro ⟨y, hy, hyP, hyQ⟩
        exact ⟨y, ⟨hy, hyQ⟩, hyP⟩
    have hsub : F.image topP ⊆ ({0, 1} : Finset ℕ) := by
      intro i hi
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hi
      have hlt : topP y < 2 := topP_lt (by norm_num) y
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsum : ∑ y ∈ F,
          (ZMod.stdAddChar (1 : ZMod 2)) ^ topP y =
        (if ((0 : Fin 2), j) ∈ A then (1 : ℂ) else 0) -
          (if ((1 : Fin 2), j) ∈ A then (1 : ℂ) else 0) := by
      rw [← Finset.sum_image
        (fun y hy y' hy' heq => hinj hy hy' heq)]
      have h := Finset.sum_subset hsub
        (s₁ := F.image topP) (s₂ := ({0, 1} : Finset ℕ))
        (f := fun i => if i ∈ F.image topP then
          (ZMod.stdAddChar (1 : ZMod 2)) ^ i else 0)
        (fun i _ hi => ite_eq_right hi)
      have h2 : ∑ i ∈ F.image topP,
            (ZMod.stdAddChar (1 : ZMod 2)) ^ i =
          ∑ i ∈ F.image topP,
            (if i ∈ F.image topP then
              (ZMod.stdAddChar (1 : ZMod 2)) ^ i else 0) :=
        Finset.sum_congr rfl (fun i hi => (ite_eq_left hi).symm)
      rw [h2, h]
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      by_cases h0 : ((0 : Fin 2), j) ∈ A <;>
        by_cases h1 : ((1 : Fin 2), j) ∈ A <;>
        simp [h0, h1, h0mem, h1mem, zeta_two_eq_neg_one79]
    rw [hsum]
    unfold rowDiff79 ind79
    by_cases h0 : ((0 : Fin 2), j) ∈ A <;>
      by_cases h1 : ((1 : Fin 2), j) ∈ A <;>
      simp [h0, h1]
  intro j j'
  have h := hSconst j j'
  rw [← hSeq j, ← hSeq j'] at h
  exact_mod_cast h

/-! ## §5 full 列 ⇒ `Even a₀`（纸稿 §2 后半） -/

/-- **full E 列 ⇒ `Even a₀`**：full 列两点只差 E 顶
（纯顶比较）⇒ X 的 E 低位两片等量
（`lowP_card_eq_of_pureTopP_aux` 对偶）；E 低位 0 片
按 `(lowQ,lowR)` 分组、每非空立方 2 点、每非空线
长 `m` ⇒ 片量被 `2m` 整除；总量 `2·m·a₀` ⇒ `a₀` 偶。 -/
theorem even_a0_of_fullCol79 {q r : ℕ} [NeZero q]
    [NeZero r] {X Y : Finset (Sq 2 q r)} {m a0 : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y)
    (hcube : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = 2)
    (hline_const : ∀ a' b' : ℕ,
      (SquareBatch77B1.lineLabels X a' b').Nonempty →
      (SquareBatch77B1.lineLabels X a' b').card = m)
    (hm : 0 < m) (hXcard : X.card = 2 * m * a0)
    {y0 y1 : Sq 2 q r}
    (hy0 : y0 ∈ SquareBatch77B1.armQs Y 1)
    (hy1 : y1 ∈ SquareBatch77B1.armQs Y 1)
    (htop0 : topP y0 = 0) (htop1 : topP y1 = 1)
    (htopQ : topQ y0 = topQ y1)
    (htopR : topR y0 = topR y1) : Even a0 := by
  classical
  obtain ⟨hy0Y, hy0P, hy0Q, hy0R, -⟩ := mem_armQs_one79 hy0
  obtain ⟨hy1Y, hy1P, hy1Q, hy1R, -⟩ := mem_armQs_one79 hy1
  have hother : y0.2 = y1.2 := by
    apply Prod.ext
    · rw [coordQ_eq_cast y0, coordQ_eq_cast y1, hy0Q, hy1Q,
        htopQ]
    · rw [coordR_eq_cast y0, coordR_eq_cast y1, hy0R, hy1R,
        htopR]
  have huniform : (X.filter fun x => lowP x = 0).card =
      (X.filter fun x => lowP x = 1).card :=
    lowP_card_eq_of_pureTopP_aux (p := 2) (by norm_num)
      hs.symm hy0Y hy1Y hother (by rw [hy0P, hy1P])
      (by rw [htop0, htop1]; norm_num) (by norm_num)
      (by norm_num)
  have hpart : X.card = (X.filter fun x => lowP x = 0).card +
      (X.filter fun x => lowP x = 1).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := X) (t := Finset.range 2) (f := lowP)
      (fun x _ => Finset.mem_range.mpr
        (lowP_lt (by norm_num) x))]
    norm_num [Finset.sum_range_succ]
  have hXcard2 : X.card =
      2 * (X.filter fun x => lowP x = 0).card := by omega
  have hcount : (X.filter fun x => lowP x = 0).card =
      ∑ b ∈ Finset.range q,
        2 * (SquareBatch77B1.lineLabels X 0 b).card := by
    calc (X.filter fun x => lowP x = 0).card
        = ∑ b ∈ Finset.range q,
            ((X.filter fun x => lowP x = 0).filter
              fun x => lowQ x = b).card :=
          Finset.card_eq_sum_card_fiberwise
            (fun x _ => Finset.mem_range.mpr
              (lowQ_lt hq.pos x))
      _ = ∑ b ∈ Finset.range q,
            ∑ c ∈ Finset.range r, (cube X 0 b c).card := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.card_eq_sum_card_fiberwise
            (s := (X.filter fun x => lowP x = 0).filter
              fun x => lowQ x = b)
            (t := Finset.range r) (f := lowR)
            (fun x _ => Finset.mem_range.mpr
              (lowR_lt hr.pos x))]
          apply Finset.sum_congr rfl
          intro c _
          congr 1
          ext x
          simp only [cube, Finset.mem_filter]
          tauto
      _ = ∑ b ∈ Finset.range q,
            2 * (SquareBatch77B1.lineLabels X 0 b).card := by
          apply Finset.sum_congr rfl
          intro b _
          calc ∑ c ∈ Finset.range r, (cube X 0 b c).card
              = ∑ c ∈ SquareBatch77B1.lineLabels X 0 b,
                  (cube X 0 b c).card := by
                apply Eq.symm
                apply Finset.sum_subset
                  (Finset.filter_subset _ _)
                intro c hc_range hc_not
                apply Finset.card_eq_zero.mpr
                apply Finset.not_nonempty_iff_eq_empty.mp
                intro hne
                apply hc_not
                simp only [Finset.mem_filter]
                exact ⟨hc_range, hne⟩
            _ = ∑ _c ∈ SquareBatch77B1.lineLabels X 0 b, 2 :=
                Finset.sum_congr rfl (fun c hc =>
                  hcube 0 b c (Finset.mem_filter.mp hc).2)
            _ = 2 * (SquareBatch77B1.lineLabels X 0 b).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdvd : 2 * m ∣ (X.filter fun x => lowP x = 0).card := by
    rw [hcount]
    apply Finset.dvd_sum
    intro b _
    by_cases hne :
        (SquareBatch77B1.lineLabels X 0 b).Nonempty
    · rw [hline_const 0 b hne]
    · have hempty : SquareBatch77B1.lineLabels X 0 b = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty]
      simp
  obtain ⟨K, hK⟩ := hdvd
  have ha0eq : a0 = 2 * K := by
    have h : 2 * m * a0 = 2 * m * (2 * K) := by
      rw [← hXcard, hXcard2, hK]
      ring
    exact Nat.mul_left_cancel (by omega) h
  exact ⟨K, by omega⟩

/-! ## §6 主定理：nonfull 包（A2 接口） -/

/-- **nonfull package 79A1**（`hPQ` 原假设 `p<q` 支、
nonfull 线）：78B5 package v3 的两个显式输入
`Even a₀` 与 armQ 顶表 additive 在此真导出
（§3 混合矩行差常数、§2 `q∤a₁` 算术、§5 full 列
⇒ Even；无循环），喂 v3 得其全部结论。结论即 A2
（奇旁观者删除 lift）可直接消费的接口：共同 `τ0`、
`p=2`、`m∈{2,3}`、`a₀∈{q,2q}`、`q·a₁=2(m-1)a₀`、
`X.card=2·m·a₀`、`Even a₀`、additive `u/v`、full 列、
`¬q∣a₁`，及任意 `dd≤1` 的删除谱对包
（`a₀=2q`、`¬r∣4mq`、删除谱对、基数、单射、
`X.card=4mq`）。不加假设、不新造 supply Prop。 -/
theorem pq_nonfull_package79_a1 {X Y : Finset (Sq p q r)}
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
      Even (SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
      (∃ u : Fin p → ℚ, ∃ v : Fin q → ℚ,
        ∀ i j, (if (i, j) ∈ SquareBatch78B5.armQTopTable78
            (NeZero.pos p) (NeZero.pos q) Y
          then (1 : ℚ) else 0) = u i + v j) ∧
      (∃ j, ∀ i, (i, j) ∈ SquareBatch78B5.armQTopTable78
        (NeZero.pos p) (NeZero.pos q) Y) ∧
      ¬ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      ∀ {dd : ℕ}, dd ≤ 1 →
        SquareStar.aCount (Y.image SquareStar.ePt) 0 =
          2 * q ∧
        ¬ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        (∃ j, ∀ i, (i, j) ∈ SquareBatch78B5.armQTopTable78
          (NeZero.pos p) (NeZero.pos q) Y) ∧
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
  obtain ⟨τ0, hτ0lt, hτ0P, hτ0Q, hp2, hm23, ha0cases, heq,
    hXcard, hconsumer⟩ :=
    SquareBatch78B5.pq_nonfull_package78_v3 hhyps h01
      hstruct hpq_lt a b hline hcard_lt
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hfull, hY, -, -,
    -, -, -⟩ := hhyps'
  obtain ⟨cP, cQ, cR, habs, hmask, hbranch⟩ :=
    SquareBatch75B6.oneType_pq_geometry75 hhyps h01 hstruct
  have hcube : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = p := by
    rcases hbranch with ⟨-, -, hcube, -⟩ | ⟨hqp, -, -, -⟩
    · exact fun a b c hne => (hcube a b c hne).1
    · omega
  obtain ⟨-, -, m0, -, -, -, -, -, -, hline_const', -, -⟩ :=
    SquareBatch78B2.selector_pq_actual hhyps h01 hstruct
      hpq_lt
  have hline_card : (SquareBatch77B1.lineLabels X a b).card
      = m0 := hline_const' a b hline
  obtain ⟨-, huni1, -, -, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha1pos := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  subst hp2
  have hτ0armQs : ∀ y ∈ SquareBatch77B1.armQs Y 1,
      topR y = τ0 :=
    fun y hy => hτ0Q y (mem_armQs_one79 hy).2.2.2.2
  have hrowdiff := armQTopTable_rowDiff_const79 hq hr hpq
    hpr hqr hs hfull hτ0Q
  have hAcard : (SquareBatch78B5.armQTopTable78
        (NeZero.pos 2) (NeZero.pos q) Y).card =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    SquareBatch78B5.armQTopTable78_card hp hq huni1
      hτ0armQs
  have hAne : (SquareBatch78B5.armQTopTable78
        (NeZero.pos 2) (NeZero.pos q) Y).Nonempty :=
    SquareBatch78B5.armQTopTable78_nonempty hp hq huni1
      hτ0armQs ha1pos
  obtain ⟨u, v, hadduv⟩ :=
    additive_of_rowDiff_const79 hrowdiff
  have hq2 : q ≠ 2 := by omega
  have hndvd : ¬ q ∣
      SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
    (a1_cases_not_dvd79 hq hq2 hm23 ha0cases heq).2
  have hfullcol : ∃ j, ∀ i, (i, j) ∈
      SquareBatch78B5.armQTopTable78 (NeZero.pos 2)
        (NeZero.pos q) Y :=
    fullCol_of_rowDiff_const79 hAne
      (by rw [hAcard]; exact hndvd) hrowdiff
  obtain ⟨j0, hj0⟩ := hfullcol
  obtain ⟨y0, hy0, htop0, htopQ0⟩ :=
    (mem_armQTopTable78_iff79 (NeZero.pos 2)
      (NeZero.pos q)).mp (hj0 0)
  obtain ⟨y1, hy1, htop1, htopQ1⟩ :=
    (mem_armQTopTable78_iff79 (NeZero.pos 2)
      (NeZero.pos q)).mp (hj0 1)
  have heven : Even
      (SquareStar.aCount (Y.image SquareStar.ePt) 0) :=
    even_a0_of_fullCol79 hq hr hs hcube
      (fun a' b' hne => by
        rw [hline_const' a' b' hne, ← hline_card])
      (Finset.card_pos.mpr hline) hXcard hy0 hy1
      (by simpa using htop0) (by simpa using htop1)
      (by rw [htopQ0, htopQ1])
      (by rw [hτ0armQs y0 hy0, hτ0armQs y1 hy1])
  refine ⟨τ0, hτ0lt, hτ0P, hτ0Q, rfl, hm23, ha0cases, heq,
    hXcard, heven, ⟨u, v, hadduv⟩, ⟨j0, hj0⟩, hndvd,
    fun {dd} hdd => ?_⟩
  exact hconsumer heven hadduv hAne hAcard hdd

/-! ## 回归与公理审计 -/

/-- 回归：通用 full 列引理数值实例
（`Fin 2 × Fin 3`，行差常数 0）。 -/
theorem example79a1_fullCol :
    ∃ j : Fin 3, ∀ i, (i, j) ∈
      ({(0, 0), (1, 0), (0, 2), (1, 2)} :
        Finset (Fin 2 × Fin 3)) :=
  fullCol_of_rowDiff_const79 ⟨(0, 0), by decide⟩
    (by decide) (by decide)

/-- 回归：`a₁` 算术数值实例 `q=3,m=2,a₀=6,a₁=4`。 -/
theorem example79a1_a1 :
    ((4 : ℕ) = 2 ∨ (4 : ℕ) = 4 ∨ (4 : ℕ) = 8) ∧
      ¬ (3 : ℕ) ∣ 4 :=
  a1_cases_not_dvd79 (qq := 3) (mm := 2) (aa0 := 6)
    (aa1 := 4) (by norm_num) (by norm_num) (Or.inl rfl)
    (Or.inr (by norm_num)) (by norm_num)

/-- 回归：主定理真调用（投影 `p=2 ∧ Even a₀ ∧
full 列 ∧ ¬q∣a₁`）。 -/
theorem example79a1_package {X Y : Finset (Sq p q r)}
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
    Even (SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
    (∃ j, ∀ i, (i, j) ∈ SquareBatch78B5.armQTopTable78
      (NeZero.pos p) (NeZero.pos q) Y) ∧
    ¬ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
  obtain ⟨-, -, -, -, hp2, -, -, -, -, heven, -, hfullcol,
    hndvd, -⟩ :=
    pq_nonfull_package79_a1 hhyps h01 hstruct hpq_lt hline
      hcard_lt
  exact ⟨hp2, heven, hfullcol, hndvd⟩

#check @pq_nonfull_package79_a1
#check @additive_of_contrast79
#check @fullCol_of_rowDiff_const79
#check @armQ_mixedCoeff_const79
#check @armQTopTable_rowDiff_const79
#check @even_a0_of_fullCol79
#print axioms pq_nonfull_package79_a1
#print axioms additive_of_contrast79
#print axioms additive_of_rowDiff_const79
#print axioms fullCol_of_rowDiff_const79
#print axioms a1_cases_not_dvd79
#print axioms armQ_mixedCoeff_const79
#print axioms armQTopTable_rowDiff_const79
#print axioms even_a0_of_fullCol79
#print axioms example79a1_fullCol
#print axioms example79a1_package

/-! ## 残余登记（79A1 后）

nonfull 支 A1 任务闭合：armQ 顶表 additive、full E
列、`Even a₀` 全部真导出（无循环：`q∤a₁` 先于 Even
由算术导出），喂 78B5 v3 得删除谱对包。剩余为 A2
的奇旁观者删除 lift（删除谱对 ⇒ 原 `TilesG X ∧
TilesG Y`，含 `m=2` 不整除支矛盾）与 full 支
（B1/B2/B3），不在本线。 -/

end PaqBRC.SquareBatch79A1
