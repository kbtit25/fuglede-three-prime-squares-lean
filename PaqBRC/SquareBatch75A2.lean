module

public import PaqBRC.SquareBatch72A1

@[expose] public section

/-!
# 三平方 batch75 项 A2：hquota 本体 + even CM 切片共同标记

派单 batch75 A2（基线 batch74 合并后）。纸稿
`coordination/papers/square-even-quota-common-OR-from-smallpack-layers.md`：
`q r` 奇不同素数，`G = C_{q²}×C_{r²}×C₂`，`(S,Y)` actual
谱对、`|S| = 2qr`。已验 smallpack 端点
（`SquareBatch64B1.tilesG_of_mate`，消费
`SquareBatch13A.smallPackV2Ordinary_proved`，不同素数、
squarefree 第三轴）给双岸铺砌，`cm65_of_tiles` 给双岸
actual CM。T1 定 selected 基数：binary pure list 恰含
order 2 标记、q/r pure lists 各恰一标记。每 binary slice
是固定 selected binary digit 的 `slice65` 切片
（65A1 `slice65_card`/`slice65_cm`，74A2 `slice_layer74`
的 binary/qr 泛化）：基数恰 `qr`——`hquota` 原签名以等号
成立，无 full-fibre 假设；且两片经 `embedH70` 是 ordinary
two-primary CM、共享 selected horizontal marks（common
pure lists = 本岸 q/r lists，单点形），供 A4 线消费
（与 70B1 `weightedFamily45_slices70` / 72A1
`horEven_of_cm_source72` 的 `CM65 (·.image embedH70)`
接口对齐）。

边写边编：骨架先上 Modal 迭代。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch75A2

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.ReverseT2
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch13A
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch71A1

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §1 Red 岸搬 CRT、铺砌 ⇒ CM、T1 定 selected 基数 -/

/-- `Red q r 2` 岸搬到 CRT 形（13A `redEquivCrt`）。 -/
noncomputable def toCrt75 (X : Finset (Red q r 2)) :
    Finset (CRTBox.Crt q r 2 2 2 1) :=
  X.image (redEquivCrt q r 2)

theorem toCrt75_card (X : Finset (Red q r 2)) :
    (toCrt75 X).card = X.card :=
  Finset.card_image_of_injective _
    (redEquivCrt q r 2).injective

/-- 铺砌岸是 actual CM（`cm65_of_tiles`，q/r/2 两两不同）。 -/
theorem cm65_toCrt75 {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hX : TilesG X) : CM65 (toCrt75 X) := by
  apply cm65_of_tiles hq hr (by norm_num) hqr hq2 hr2
  exact (tilesG_image_addEquiv (redEquivCrt q r 2)).mpr hX

/-- T1 算术：`q^a r^b 2^c = 2qr`（`a b ≤ 2`、`c ≤ 1`，
q/r 奇不同素数）⇒ `a = b = c = 1`。 -/
theorem sel_cards_arith75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1)
    (h : q ^ a * r ^ b * 2 ^ c = 2 * q * r) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  have hfact := congrArg Nat.factorization h
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : r ≠ 0 := hr.ne_zero
  rw [Nat.factorization_mul
      (mul_ne_zero (pow_ne_zero a hq0) (pow_ne_zero b hr0))
      (pow_ne_zero c (by norm_num)),
    Nat.factorization_mul (pow_ne_zero a hq0)
      (pow_ne_zero b hr0),
    hq.factorization_pow, hr.factorization_pow,
    Nat.prime_two.factorization_pow,
    Nat.factorization_mul (mul_ne_zero (by norm_num) hq0)
      hr0,
    Nat.factorization_mul (by norm_num) hq0,
    hq.factorization, hr.factorization,
    Nat.prime_two.factorization] at hfact
  have hq' := Finsupp.ext_iff.mp hfact q
  have hr' := Finsupp.ext_iff.mp hfact r
  have h2' := Finsupp.ext_iff.mp hfact 2
  simp only [Finsupp.add_apply, Finsupp.single_apply]
    at hq' hr' h2'
  simp [hqr, hq2, hr2, Ne.symm hqr, Ne.symm hq2,
    Ne.symm hr2] at hq' hr' h2'
  omega

/-- T1 算术（切片形）：`q^a r^b 2^c = qr` ⇒
`a = b = 1`、`c = 0`。 -/
theorem sel_cards_arith75_slice (hq : q.Prime)
    (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1)
    (h : q ^ a * r ^ b * 2 ^ c = q * r) :
    a = 1 ∧ b = 1 ∧ c = 0 := by
  have hfact := congrArg Nat.factorization h
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : r ≠ 0 := hr.ne_zero
  rw [Nat.factorization_mul
      (mul_ne_zero (pow_ne_zero a hq0) (pow_ne_zero b hr0))
      (pow_ne_zero c (by norm_num)),
    Nat.factorization_mul (pow_ne_zero a hq0)
      (pow_ne_zero b hr0),
    hq.factorization_pow, hr.factorization_pow,
    Nat.prime_two.factorization_pow,
    Nat.factorization_mul hq0 hr0,
    hq.factorization, hr.factorization] at hfact
  have hq' := Finsupp.ext_iff.mp hfact q
  have hr' := Finsupp.ext_iff.mp hfact r
  have h2' := Finsupp.ext_iff.mp hfact 2
  simp only [Finsupp.add_apply, Finsupp.single_apply]
    at hq' hr' h2'
  simp [hqr, hq2, hr2, Ne.symm hqr, Ne.symm hq2,
    Ne.symm hr2] at hq' hr' h2'
  omega

/-- CM 岸基数 `2qr` ⇒ 三轴 selected 基数各恰 1
（binary pure list 含 order2、q/r 各恰一标记）。 -/
theorem sel_cards75 {X : Finset (CRTBox.Crt q r 2 2 2 1)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 X) (hcard : X.card = 2 * q * r) :
    (sel65 X 0).card = 1 ∧ (sel65 X 1).card = 1
      ∧ (sel65 X 2).card = 1 := by
  have hT1 := card_eq_of_finiteT1_65 hCM.1
  rw [hcard] at hT1
  have ha : (sel65 X 0).card ≤ 2 := by
    have h := sel65_card_le X 0
    simpa [CRTBox.axes] using h
  have hb : (sel65 X 1).card ≤ 2 := by
    have h := sel65_card_le X 1
    simpa [CRTBox.axes] using h
  have hc : (sel65 X 2).card ≤ 1 := by
    have h := sel65_card_le X 2
    simpa [CRTBox.axes] using h
  exact sel_cards_arith75 hq hr hq2 hr2 hqr ha hb hc hT1.symm

/-- selected 单点形：`sel₀ = {α}`、`sel₁ = {β}`
（`α β ∈ {1,2}`）、`sel₂ = {1}`。 -/
theorem sel_singletons75
    {X : Finset (CRTBox.Crt q r 2 2 2 1)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 X) (hcard : X.card = 2 * q * r) :
    ∃ α β : ℕ, (α = 1 ∨ α = 2) ∧ (β = 1 ∨ β = 2)
      ∧ sel65 X 0 = {α} ∧ sel65 X 1 = {β}
      ∧ sel65 X 2 = {1} := by
  obtain ⟨ha, hb, hc⟩ :=
    sel_cards75 hq hr hq2 hr2 hqr hCM hcard
  obtain ⟨α, hα⟩ := Finset.card_eq_one.mp ha
  obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp hb
  obtain ⟨γ, hγ⟩ := Finset.card_eq_one.mp hc
  have hαb := sel65_bounds X 0 α (by rw [hα]; simp)
  have hβb := sel65_bounds X 1 β (by rw [hβ]; simp)
  have hγb := sel65_bounds X 2 γ (by rw [hγ]; simp)
  simp only [CRTBox.axes, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hαb hβb hγb
  exact ⟨α, β, by omega, by omega, hα, hβ, by
    rw [hγ]; congr 1; omega⟩


/-! ## §2 binary slice = selected digit 切片、基数恰 qr -/

theorem val_ringEquivCongr_pow_one75 (t : ZMod 2) :
    (ZMod.ringEquivCongr (pow_one 2).symm t).val = t.val := by
  have h1 : ZMod.ringEquivCongr (pow_one 2).symm t
      = ((t.val : ℕ) : ZMod (2 ^ 1)) := by
    rw [← map_natCast (ZMod.ringEquivCongr (pow_one 2).symm)
      t.val, ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt]
  rw [pow_one]
  exact ZMod.val_lt t

theorem digitAt65_one_redEquiv75 (y : Red q r 2) :
    digitAt65 1 (redEquivCrt q r 2 y).2.2 = y.2.2.val := by
  rw [redEquivCrt_apply]
  simp [digitAt65, val_ringEquivCongr_pow_one75,
    Nat.mod_eq_of_lt (ZMod.val_lt y.2.2)]

/-- `slice65` 固定 selected binary digit 的集合识别：
`slice65 (toCrt75 X) ∅ ∅ {1}`（digit 取 `j.val`）恰是
`{y ∈ X | y.2.2 = j}` 在 CRT 等价下的像。 -/
theorem slice65_eq75 (X : Finset (Red q r 2)) (j : ZMod 2) :
    slice65 (toCrt75 X) ∅ ∅ {1}
        (fun α => (Finset.notMem_empty α.val
          α.property).elim)
        (fun β => (Finset.notMem_empty β.val
          β.property).elim)
        (fun _ => ⟨j.val, ZMod.val_lt j⟩)
      = (X.filter fun y => y.2.2 = j).image
          (redEquivCrt q r 2) := by
  ext x
  constructor
  · intro hx
    rw [slice65, Finset.mem_filter] at hx
    obtain ⟨y, hyX, rfl⟩ := Finset.mem_image.mp hx.1
    apply Finset.mem_image.mpr
    refine ⟨y, Finset.mem_filter.mpr ⟨hyX, ?_⟩, rfl⟩
    have hdig := hx.2.2.2 ⟨1, by simp⟩
    rw [digitAt65_one_redEquiv75] at hdig
    exact ZMod.val_injective (n := 2) hdig
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hyX, hyj⟩ := Finset.mem_filter.mp hy
    rw [slice65, Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨y, hyX, rfl⟩,
      fun α => (Finset.notMem_empty α.val
        α.property).elim,
      fun β => (Finset.notMem_empty β.val
        β.property).elim, fun γ => ?_⟩
    have hγ : γ.val = 1 :=
      Finset.mem_singleton.mp γ.property
    show digitAt65 γ.val (redEquivCrt q r 2 y).2.2
      = j.val
    rw [hγ, digitAt65_one_redEquiv75, hyj]

/-- **binary slice 基数恰 `qr`**（65A1 `slice65_card`
固定 selected binary digit，T1 三轴各一标记）。 -/
theorem sliceH_card75 {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 (toCrt75 X)) (hcard : X.card = 2 * q * r)
    (j : ZMod 2) :
    (sliceH X j).card = q * r := by
  classical
  have hcardCrt : (toCrt75 X).card = 2 * q * r := by
    rwa [toCrt75_card]
  obtain ⟨α, β, -, -, hsel0, hsel1, hsel2⟩ :=
    sel_singletons75 hq hr hq2 hr2 hqr hCM hcardCrt
  have hslice_card := slice65_card hq hr (by norm_num)
    hCM (F0 := (∅ : Finset ℕ))
    (F1 := (∅ : Finset ℕ)) (F2 := ({1} : Finset ℕ))
    (Finset.empty_subset _) (Finset.empty_subset _)
    (by rw [hsel2]) (fun α =>
      (Finset.notMem_empty α.val α.property).elim)
    (fun β => (Finset.notMem_empty β.val β.property).elim)
    (fun _ => ⟨j.val, ZMod.val_lt j⟩)
  rw [slice65_eq75, Finset.card_image_of_injective _
    (redEquivCrt q r 2).injective, ← sliceH_card,
    hsel0, hsel1, hsel2] at hslice_card
  simpa using hslice_card

/-! ## §3 横向 Fourier、binary DFT 分离、纯零下传 -/

/-- 横向 Fourier 和（`C_{q²}×C_{r²}`）。 -/
noncomputable def Hfourier75
    (T : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (δ : ZMod (q ^ 2) × ZMod (r ^ 2)) : ℂ :=
  ∑ t ∈ T, CRTBridge.productChar₂ t δ

theorem Hfourier75_sliceH (X : Finset (Red q r 2))
    (l : ZMod 2) (δ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    Hfourier75 (sliceH X l) δ
      = ∑ x ∈ X.filter (fun x => x.2.2 = l),
          CRTBridge.productChar₂ (x.1, x.2.1) δ := by
  classical
  unfold Hfourier75 sliceH
  rw [Finset.sum_image]
  intro x hx x' hx' he
  simp only [Finset.coe_filter, Finset.mem_coe,
    Set.mem_setOf_eq] at hx hx'
  have he2 : (x.1, x.2.1) = (x'.1, x'.2.1) := he
  apply Prod.ext
  · exact congrArg (Prod.fst :
      ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (q ^ 2)) he2
  · apply Prod.ext
    · exact congrArg (Prod.snd :
      ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (r ^ 2)) he2
    · rw [hx.2, hx'.2]

/-- 全 Fourier 按 binary 切片分解。 -/
theorem fourier_toCrt75 (X : Finset (Red q r 2))
    (δ : ZMod (q ^ 2) × ZMod (r ^ 2)) (j : ZMod 2) :
    ReverseDirection.fourier (toCrt75 X)
        (redEquivCrt q r 2 (δ.1, δ.2, j))
      = ∑ l : ZMod 2, ZMod.stdAddChar (l * j)
          * Hfourier75 (sliceH X l) δ := by
  classical
  have hsum : ReverseDirection.fourier (toCrt75 X)
        (redEquivCrt q r 2 (δ.1, δ.2, j))
      = ∑ x ∈ X, CRTBridge.productChar₂ (x.1, x.2.1) δ
          * ZMod.stdAddChar (x.2.2 * j) := by
    unfold ReverseDirection.fourier toCrt75
    rw [Finset.sum_image
      (fun x _ y _ h =>
        (redEquivCrt q r 2).injective h)]
    apply Finset.sum_congr rfl
    intro x _
    rw [productChar_redEquivCrt]
    unfold productChar CRTBridge.productChar₂
    ring
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to
    (s := X) (t := Finset.univ) (g := fun x => x.2.2)
    (fun x _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Hfourier75_sliceH, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨-, hxl⟩ := Finset.mem_filter.mp hx
  rw [hxl]; ring

/-- DFT 分离：全 Fourier 在两 binary 频率消失
⇒ 每片横向 Fourier 消失（和/差）。 -/
theorem Hfourier75_eq_zero_of_forall75
    {X : Finset (Red q r 2)}
    {δ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (h : ∀ j : ZMod 2,
      ReverseDirection.fourier (toCrt75 X)
        (redEquivCrt q r 2 (δ.1, δ.2, j)) = 0)
    (l : ZMod 2) :
    Hfourier75 (sliceH X l) δ = 0 := by
  classical
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod 2))
      2 := by
    simpa only [ZMod.addOrderOf_one] using
      SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
        (1 : ZMod 2)
  have hC := SquareBatch65A2.eq_zero_of_dft_vanish65
    (K := ℂ) (n := 2)
    (by norm_num) hζ
    (fun i : Fin 2 =>
      Hfourier75 (sliceH X (i.val : ZMod 2)) δ)
    (by
      intro t
      have ht := h (t.val : ZMod 2)
      rw [fourier_toCrt75] at ht
      rw [← ht]
      apply Finset.sum_bij (fun i _ => (i.val : ZMod 2))
      · intro i _
        exact Finset.mem_univ _
      · intro i _ i' _ he
        apply Fin.ext
        have hv := congrArg ZMod.val he
        rwa [ZMod.val_natCast_of_lt i.isLt,
          ZMod.val_natCast_of_lt i'.isLt] at hv
      · intro l _
        exact ⟨⟨l.val, ZMod.val_lt l⟩, Finset.mem_univ _,
          by simp⟩
      · intro i _
        rw [mul_comm]
        congr 1
        have hcast : (i.val : ZMod 2) * (t.val : ZMod 2)
            = ((t.val * i.val : ℕ) : ZMod 2) := by
          push_cast; ring
        rw [hcast, ← AddChar.map_nsmul_eq_pow]
        congr 1
        simp [nsmul_eq_mul])
    ⟨l.val, ZMod.val_lt l⟩
  simpa using hC

/-- 切片上的和 = 过滤集上的和。 -/
theorem sum_sliceH75 (X : Finset (Red q r 2)) (j : ZMod 2)
    (f : ZMod (q ^ 2) × ZMod (r ^ 2) → ℂ) :
    ∑ t ∈ sliceH X j, f t
      = ∑ y ∈ X.filter (fun y => y.2.2 = j),
          f (y.1, y.2.1) := by
  classical
  rw [sliceH, Finset.sum_image]
  intro x hx x' hx' he
  simp only [Finset.coe_filter, Finset.mem_coe,
    Set.mem_setOf_eq] at hx hx'
  have he2 : (x.1, x.2.1) = (x'.1, x'.2.1) := he
  apply Prod.ext
  · exact congrArg (Prod.fst :
      ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (q ^ 2)) he2
  · apply Prod.ext
    · exact congrArg (Prod.snd :
      ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod (r ^ 2)) he2
    · rw [hx.2, hx'.2]

/-- `ZMod 2` 非零元加法阶为 2。 -/
theorem addOrderOf_zmod_two75 {j : ZMod 2} (hj : j ≠ 0) :
    addOrderOf j = 2 := by
  have hdvd : addOrderOf j ∣ 2 := by
    have h := addOrderOf_dvd_card (G := ZMod 2) (x := j)
    rwa [ZMod.card 2] at h
  rcases (Nat.dvd_prime (by norm_num)).mp hdvd with h | h
  · exfalso
    exact hj (AddMonoid.addOrderOf_eq_one_iff.mp h)
  · exact h

/-- 纯零点下传到每片（q 轴）：`α ∈ sel₀(X)` 时每片在
`(ξ₁, 0)`（`addOrderOf ξ₁ = q^α`）Fourier 消失。
经 `FiniteT2'` 在两 binary 频率消失 + DFT 分离。 -/
theorem Hfourier75_slice_pure_fst75
    {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 (toCrt75 X)) (hcard : X.card = 2 * q * r)
    {α : ℕ} (hα : α ∈ sel65 (toCrt75 X) 0)
    {ξ1 : ZMod (q ^ 2)} (hξ : addOrderOf ξ1 = q ^ α)
    (l : ZMod 2) :
    Hfourier75 (sliceH X l) (ξ1, 0) = 0 := by
  have hcardCrt : (toCrt75 X).card = 2 * q * r := by
    rwa [toCrt75_card]
  obtain ⟨α', β', -, -, -, -, hsel2⟩ :=
    sel_singletons75 hq hr hq2 hr2 hqr hCM hcardCrt
  obtain ⟨hα1, hαle, hαpure⟩ := mem_sel65.mp hα
  have hαle2 : α ≤ 2 := by
    have h := hαle
    simp [CRTBox.axes] at h
    exact h
  have h1pure : CRTBox.PureZero (toCrt75 X) 2 1 := by
    have h1 : (1 : ℕ) ∈ sel65 (toCrt75 X) 2 := by
      rw [hsel2]; exact Finset.mem_singleton_self 1
    exact (mem_sel65.mp h1).2.2
  apply Hfourier75_eq_zero_of_forall75
  intro j
  set γ : ℕ := if j = 0 then 0 else 1 with hγdef
  have hγle : γ ≤ 1 := by
    rw [hγdef]; split <;> norm_num
  have hγpure : γ = 0
      ∨ CRTBox.PureZero (toCrt75 X) 2 γ := by
    by_cases hj : j = 0
    · left; rw [hγdef, if_pos hj]
    · right; rw [hγdef, if_neg hj]; exact h1pure
  have hξ3 : addOrderOf
      (redEquivCrt q r 2 (ξ1, (0 : ZMod (r ^ 2)), j)).2.2
      = 2 ^ γ := by
    rw [redEquivCrt_apply]
    have hord : addOrderOf
        (ZMod.ringEquivCongr (pow_one 2).symm j)
        = addOrderOf j := by
      have h := AddEquiv.addOrderOf_eq
        (ZMod.ringEquivCongr (pow_one 2).symm).toAddEquiv j
      simpa using h
    rw [hord, hγdef]
    by_cases hj : j = 0
    · rw [if_pos hj, hj]; simp
    · rw [if_neg hj, addOrderOf_zmod_two75 hj, pow_one]
  exact hCM.2 α 0 γ hαle2 (Nat.zero_le 2) hγle
    (Or.inr hαpure) (Or.inl rfl) hγpure
    (by omega) (redEquivCrt q r 2 (ξ1, (0 : ZMod (r ^ 2)), j))
    (by rw [redEquivCrt_apply]; exact hξ)
    (by rw [redEquivCrt_apply]; simp)
    hξ3

/-- 纯零点下传到每片（r 轴）。 -/
theorem Hfourier75_slice_pure_snd75
    {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 (toCrt75 X)) (hcard : X.card = 2 * q * r)
    {β : ℕ} (hβ : β ∈ sel65 (toCrt75 X) 1)
    {ξ2 : ZMod (r ^ 2)} (hξ : addOrderOf ξ2 = r ^ β)
    (l : ZMod 2) :
    Hfourier75 (sliceH X l) (0, ξ2) = 0 := by
  have hcardCrt : (toCrt75 X).card = 2 * q * r := by
    rwa [toCrt75_card]
  obtain ⟨α', β', -, -, -, -, hsel2⟩ :=
    sel_singletons75 hq hr hq2 hr2 hqr hCM hcardCrt
  obtain ⟨hβ1, hβle, hβpure⟩ := mem_sel65.mp hβ
  have hβle2 : β ≤ 2 := by
    have h := hβle
    simp [CRTBox.axes] at h
    exact h
  have h1pure : CRTBox.PureZero (toCrt75 X) 2 1 := by
    have h1 : (1 : ℕ) ∈ sel65 (toCrt75 X) 2 := by
      rw [hsel2]; exact Finset.mem_singleton_self 1
    exact (mem_sel65.mp h1).2.2
  apply Hfourier75_eq_zero_of_forall75
  intro j
  set γ : ℕ := if j = 0 then 0 else 1 with hγdef
  have hγle : γ ≤ 1 := by
    rw [hγdef]; split <;> norm_num
  have hγpure : γ = 0
      ∨ CRTBox.PureZero (toCrt75 X) 2 γ := by
    by_cases hj : j = 0
    · left; rw [hγdef, if_pos hj]
    · right; rw [hγdef, if_neg hj]; exact h1pure
  have hξ3 : addOrderOf
      (redEquivCrt q r 2 ((0 : ZMod (q ^ 2)), ξ2, j)).2.2
      = 2 ^ γ := by
    rw [redEquivCrt_apply]
    have hord : addOrderOf
        (ZMod.ringEquivCongr (pow_one 2).symm j)
        = addOrderOf j := by
      have h := AddEquiv.addOrderOf_eq
        (ZMod.ringEquivCongr (pow_one 2).symm).toAddEquiv j
      simpa using h
    rw [hord, hγdef]
    by_cases hj : j = 0
    · rw [if_pos hj, hj]; simp
    · rw [if_neg hj, addOrderOf_zmod_two75 hj, pow_one]
  exact hCM.2 0 β γ (Nat.zero_le 2) hβle2 hγle
    (Or.inl rfl) (Or.inr hβpure) hγpure
    (by omega)
    (redEquivCrt q r 2 ((0 : ZMod (q ^ 2)), ξ2, j))
    (by rw [redEquivCrt_apply]; simp)
    (by rw [redEquivCrt_apply]; exact hξ)
    hξ3


/-! ## §4 切片层 CM 包（embedH70 形、共同标记） -/

/-- `embedH70` 像纯零点（q 轴）和式刻画。 -/
theorem pureZero_embedH70_fst75
    (T : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (k : ℕ) :
    CRTBox.PureZero (T.image embedH70) 0 k
      ↔ ∑ t ∈ T, ZMod.stdAddChar
          (((t.1.val : ℕ) : ZMod (q ^ k))) = 0 := by
  classical
  rw [CRTBox.pureZero_iff, Finset.sum_image
    (fun x _ y _ h => embedH70_injective h)]
  refine Iff.of_eq ?_
  congr 1

/-- `embedH70` 像纯零点（r 轴）和式刻画。 -/
theorem pureZero_embedH70_snd75
    (T : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (k : ℕ) :
    CRTBox.PureZero (T.image embedH70) 1 k
      ↔ ∑ t ∈ T, ZMod.stdAddChar
          (((t.2.val : ℕ) : ZMod (r ^ k))) = 0 := by
  classical
  rw [CRTBox.pureZero_iff, Finset.sum_image
    (fun x _ y _ h => embedH70_injective h)]
  refine Iff.of_eq ?_
  congr 1

/-- `slice65` 切片 `Z` 纯零点（q 轴）和式刻画。 -/
theorem pureZero_slice65_fst75 (X : Finset (Red q r 2))
    (l : ZMod 2) (k : ℕ) :
    CRTBox.PureZero
        (slice65 (toCrt75 X) ∅ ∅ {1}
          (fun α => (Finset.notMem_empty α.val
            α.property).elim)
          (fun β => (Finset.notMem_empty β.val
            β.property).elim)
          (fun _ => ⟨l.val, ZMod.val_lt l⟩)) 0 k
      ↔ ∑ t ∈ sliceH X l, ZMod.stdAddChar
          (((t.1.val : ℕ) : ZMod (q ^ k))) = 0 := by
  classical
  rw [slice65_eq75, CRTBox.pureZero_iff, Finset.sum_image
    (fun x _ y _ h => (redEquivCrt q r 2).injective h),
    sum_sliceH75]
  refine Iff.of_eq ?_
  congr 1

/-- `slice65` 切片 `Z` 纯零点（r 轴）和式刻画。 -/
theorem pureZero_slice65_snd75 (X : Finset (Red q r 2))
    (l : ZMod 2) (k : ℕ) :
    CRTBox.PureZero
        (slice65 (toCrt75 X) ∅ ∅ {1}
          (fun α => (Finset.notMem_empty α.val
            α.property).elim)
          (fun β => (Finset.notMem_empty β.val
            β.property).elim)
          (fun _ => ⟨l.val, ZMod.val_lt l⟩)) 1 k
      ↔ ∑ t ∈ sliceH X l, ZMod.stdAddChar
          (((t.2.val : ℕ) : ZMod (r ^ k))) = 0 := by
  classical
  rw [slice65_eq75, CRTBox.pureZero_iff, Finset.sum_image
    (fun x _ y _ h => (redEquivCrt q r 2).injective h),
    sum_sliceH75]
  refine Iff.of_eq ?_
  congr 1

/-- 纯零下传：`α ∈ sel₀(X)` ⇒ 切片 `embedH70` 像在
q 轴 `α` 纯零（纯 Fourier 零 + 字符桥
`stdAddChar_mul_pow_cast`）。 -/
theorem pureZero_embedH70_slice_fst75
    {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 (toCrt75 X)) (hcard : X.card = 2 * q * r)
    {α : ℕ} (hα : α ∈ sel65 (toCrt75 X) 0) (l : ZMod 2) :
    CRTBox.PureZero ((sliceH X l).image embedH70) 0 α := by
  obtain ⟨hα1, hαle, -⟩ := mem_sel65.mp hα
  have hαle2 : α ≤ 2 := by
    have h := hαle
    simp [CRTBox.axes] at h
    exact h
  rw [pureZero_embedH70_fst75]
  have hF := Hfourier75_slice_pure_fst75 hq hr hq2 hr2 hqr
    hCM hcard hα
    (ξ1 := ((q ^ (2 - α) : ℕ) : ZMod (q ^ 2)))
    (addOrderOf_natCast_prime_pow_sub hq hαle2) l
  rw [Hfourier75] at hF
  rw [← hF]
  apply Finset.sum_congr rfl
  intro t _
  rw [CRTBridge.productChar₂]
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
  exact (stdAddChar_mul_pow_cast hαle2 t.1).symm

/-- 纯零下传（r 轴）。 -/
theorem pureZero_embedH70_slice_snd75
    {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 (toCrt75 X)) (hcard : X.card = 2 * q * r)
    {β : ℕ} (hβ : β ∈ sel65 (toCrt75 X) 1) (l : ZMod 2) :
    CRTBox.PureZero ((sliceH X l).image embedH70) 1 β := by
  obtain ⟨hβ1, hβle, -⟩ := mem_sel65.mp hβ
  have hβle2 : β ≤ 2 := by
    have h := hβle
    simp [CRTBox.axes] at h
    exact h
  rw [pureZero_embedH70_snd75]
  have hF := Hfourier75_slice_pure_snd75 hq hr hq2 hr2 hqr
    hCM hcard hβ
    (ξ2 := ((r ^ (2 - β) : ℕ) : ZMod (r ^ 2)))
    (addOrderOf_natCast_prime_pow_sub hr hβle2) l
  rw [Hfourier75] at hF
  rw [← hF]
  apply Finset.sum_congr rfl
  intro t _
  rw [CRTBridge.productChar₂]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
  exact (stdAddChar_mul_pow_cast hβle2 t.2).symm

/-- **切片层 CM 包**：CM 岸 `X`（`|X| = 2qr`）的每
binary slice 经 `embedH70` 是 ordinary two-primary
actual CM，selected q/r 列表与 `X` 相同（故两片共享
common pure lists），第三轴无 selected，基数恰 `qr`。
74A2 `slice_layer74` 的 binary/qr 泛化，接口对齐
70B1/72A1 的 `CM65 (·.image embedH70)` 形。 -/
theorem slice_layer75 {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hCM : CM65 (toCrt75 X)) (hcard : X.card = 2 * q * r)
    (j : ZMod 2) :
    CM65 ((sliceH X j).image embedH70)
      ∧ sel65 ((sliceH X j).image embedH70) 0
          = sel65 (toCrt75 X) 0
      ∧ sel65 ((sliceH X j).image embedH70) 1
          = sel65 (toCrt75 X) 1
      ∧ sel65 ((sliceH X j).image embedH70) 2 = ∅
      ∧ (sliceH X j).card = q * r := by
  classical
  have hcardCrt : (toCrt75 X).card = 2 * q * r := by
    rwa [toCrt75_card]
  obtain ⟨α, β, -, -, hsel0, hsel1, hsel2⟩ :=
    sel_singletons75 hq hr hq2 hr2 hqr hCM hcardCrt
  obtain ⟨hcard0, hcard1, -⟩ :=
    sel_cards75 hq hr hq2 hr2 hqr hCM hcardCrt
  have hslicecard : (sliceH X j).card = q * r :=
    sliceH_card75 hq hr hq2 hr2 hqr hCM hcard j
  -- Z := slice65 切片，CM 由 slice65_cm
  set Z := slice65 (toCrt75 X) ∅ ∅ {1}
      (fun α => (Finset.notMem_empty α.val
        α.property).elim)
      (fun β => (Finset.notMem_empty β.val
        β.property).elim)
      (fun _ => ⟨j.val, ZMod.val_lt j⟩) with hZdef
  have hZcm : CM65 Z :=
    slice65_cm hq hr (by norm_num) hqr hq2 hr2 hCM
      (Finset.empty_subset _) (Finset.empty_subset _)
      (by rw [hsel2]) _ _ _
  have hZcard : Z.card = q * r := by
    rw [hZdef, slice65_eq75,
      Finset.card_image_of_injective _
        (redEquivCrt q r 2).injective, ← sliceH_card]
    exact hslicecard
  have hT1Z := card_eq_of_finiteT1_65 hZcm.1
  rw [hZcard] at hT1Z
  have haZ : (sel65 Z 0).card ≤ 2 := by
    have h := sel65_card_le Z 0
    simpa [CRTBox.axes] using h
  have hbZ : (sel65 Z 1).card ≤ 2 := by
    have h := sel65_card_le Z 1
    simpa [CRTBox.axes] using h
  have hcZ : (sel65 Z 2).card ≤ 1 := by
    have h := sel65_card_le Z 2
    simpa [CRTBox.axes] using h
  obtain ⟨haZ1, hbZ1, -⟩ :=
    sel_cards_arith75_slice hq hr hq2 hr2 hqr
      haZ hbZ hcZ hT1Z.symm
  -- sel X ⊆ sel Z（纯零下传），基数相等故相等
  have hsub0 : sel65 (toCrt75 X) 0 ⊆ sel65 Z 0 := by
    intro α hα
    obtain ⟨hα1, hαle, -⟩ := mem_sel65.mp hα
    refine mem_sel65.mpr ⟨hα1, hαle, ?_⟩
    rw [hZdef, pureZero_slice65_fst75]
    exact (pureZero_embedH70_fst75 _ α).mp
      (pureZero_embedH70_slice_fst75 hq hr hq2 hr2 hqr
        hCM hcard hα j)
  have hsub1 : sel65 (toCrt75 X) 1 ⊆ sel65 Z 1 := by
    intro β hβ
    obtain ⟨hβ1, hβle, -⟩ := mem_sel65.mp hβ
    refine mem_sel65.mpr ⟨hβ1, hβle, ?_⟩
    rw [hZdef, pureZero_slice65_snd75]
    exact (pureZero_embedH70_snd75 _ β).mp
      (pureZero_embedH70_slice_snd75 hq hr hq2 hr2 hqr
        hCM hcard hβ j)
  have hselZ0 : sel65 Z 0 = sel65 (toCrt75 X) 0 :=
    (Finset.eq_of_subset_of_card_le hsub0
      (by rw [haZ1, hcard0])).symm
  have hselZ1 : sel65 Z 1 = sel65 (toCrt75 X) 1 :=
    (Finset.eq_of_subset_of_card_le hsub1
      (by rw [hbZ1, hcard1])).symm
  -- sel embed = sel Z（纯零和式相同）
  have hselE0 : sel65 ((sliceH X j).image embedH70) 0
      = sel65 Z 0 := by
    ext k
    simp only [mem_sel65]
    constructor
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [hZdef, pureZero_slice65_fst75]
      exact (pureZero_embedH70_fst75 _ k).mp hk
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [pureZero_embedH70_fst75]
      exact (pureZero_slice65_fst75 X j k).mp
        (by rwa [hZdef] at hk)
  have hselE1 : sel65 ((sliceH X j).image embedH70) 1
      = sel65 Z 1 := by
    ext k
    simp only [mem_sel65]
    constructor
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [hZdef, pureZero_slice65_snd75]
      exact (pureZero_embedH70_snd75 _ k).mp hk
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [pureZero_embedH70_snd75]
      exact (pureZero_slice65_snd75 X j k).mp
        (by rwa [hZdef] at hk)
  have hselE2 : sel65 ((sliceH X j).image embedH70) 2
      = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨hk1, hkle, -⟩ := mem_sel65.mp hk
    simp [CRTBox.axes] at hkle
    omega
  -- CM embed：T1 基数 + T2' 从 Z 转移
  have hT1 : FiniteT1 ((sliceH X j).image embedH70) := by
    rw [FiniteT1, Fin.prod_univ_three]
    simp only [CRTBox.axes, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [Finset.card_image_of_injective _
        embedH70_injective, hslicecard,
      show pureLevels ((sliceH X j).image embedH70) 0
        = sel65 ((sliceH X j).image embedH70) 0 from rfl,
      show pureLevels ((sliceH X j).image embedH70) 1
        = sel65 ((sliceH X j).image embedH70) 1 from rfl,
      show pureLevels ((sliceH X j).image embedH70) 2
        = sel65 ((sliceH X j).image embedH70) 2 from rfl,
      hselE0, hselZ0, hselE1, hselZ1, hselE2,
      hcard0, hcard1]
    simp
  have hT2 : FiniteT2' ((sliceH X j).image embedH70) := by
    intro α β γ hα hβ hγ hpureα hpureβ hpureγ hpos
      y hy1 hy2 hy3
    have hγ0 : γ = 0 := by
      have h := hγ
      simp [CRTBox.axes] at h
      omega
    subst hγ0
    have hpureZα : α = 0 ∨ CRTBox.PureZero Z 0 α := by
      rcases hpureα with h | h
      · exact Or.inl h
      · right
        rw [hZdef, pureZero_slice65_fst75]
        exact (pureZero_embedH70_fst75 _ α).mp h
    have hpureZβ : β = 0 ∨ CRTBox.PureZero Z 1 β := by
      rcases hpureβ with h | h
      · exact Or.inl h
      · right
        rw [hZdef, pureZero_slice65_snd75]
        exact (pureZero_embedH70_snd75 _ β).mp h
    have hZ := hZcm.2 α β 0 hα hβ (Nat.zero_le 1)
      hpureZα hpureZβ (Or.inl rfl) hpos
      (y.1, y.2.1, (0 : ZMod (2 ^ 1))) hy1 hy2 (by simp)
    have hfour : ReverseDirection.fourier
          ((sliceH X j).image embedH70) y
        = ReverseDirection.fourier Z
          (y.1, y.2.1, (0 : ZMod (2 ^ 1))) := by
      have hemb : (sliceH X j).image embedH70
          = (sliceH X j).image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2)
              2) := rfl
      rw [hemb, fourier_embedS71, hZdef, slice65_eq75]
      unfold ReverseDirection.fourier
      rw [Finset.sum_image
        (fun x _ y' _ h =>
          (redEquivCrt q r 2).injective h),
        sum_sliceH75]
      apply Finset.sum_congr rfl
      intro t _
      simp [productChar, redEquivCrt_apply]
    rw [hfour]
    exact hZ
  exact ⟨⟨hT1, hT2⟩, hselE0.trans hselZ0,
    hselE1.trans hselZ1, hselE2, hslicecard⟩


/-! ## §5 主定理：hquota 本体 + actual CM shore 共同标记包 -/

/-- **actual CM shore 切片包**：铺砌岸 `X`（`|X| = 2qr`，
q/r 奇不同素数）的两 binary slices 是 ordinary
two-primary CM（`embedH70` 形），共享 selected
horizontal marks——common pure lists 恰为 `X` 的 q/r
lists（单点 `{α}`/`{β}`，`α β ∈ {1,2}`），基数恰
`qr`。`α β` 只依赖 `X`，不依赖 slice。A4 线消费形。 -/
theorem shore_slices75 {X : Finset (Red q r 2)}
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hX : TilesG X) (hcard : X.card = 2 * q * r) :
    ∃ α β : ℕ, (α = 1 ∨ α = 2) ∧ (β = 1 ∨ β = 2)
      ∧ sel65 (toCrt75 X) 0 = {α}
      ∧ sel65 (toCrt75 X) 1 = {β}
      ∧ sel65 (toCrt75 X) 2 = {1}
      ∧ ∀ j : ZMod 2,
        CM65 ((sliceH X j).image embedH70)
          ∧ sel65 ((sliceH X j).image embedH70) 0 = {α}
          ∧ sel65 ((sliceH X j).image embedH70) 1 = {β}
          ∧ sel65 ((sliceH X j).image embedH70) 2 = ∅
          ∧ (sliceH X j).card = q * r := by
  have hCM : CM65 (toCrt75 X) :=
    cm65_toCrt75 hq hr hq2 hr2 hqr hX
  have hcardCrt : (toCrt75 X).card = 2 * q * r := by
    rwa [toCrt75_card]
  obtain ⟨α, β, hα, hβ, hsel0, hsel1, hsel2⟩ :=
    sel_singletons75 hq hr hq2 hr2 hqr hCM hcardCrt
  refine ⟨α, β, hα, hβ, hsel0, hsel1, hsel2, fun j => ?_⟩
  obtain ⟨hCMj, hselj0, hselj1, hselj2, hcardj⟩ :=
    slice_layer75 hq hr hq2 hr2 hqr hCM hcard j
  exact ⟨hCMj, hselj0.trans hsel0, hselj1.trans hsel1,
    hselj2, hcardj⟩

/-- **mate 切片包**：actual 谱对 `(S,Y)`、`|S| = 2qr`
⇒ `Y` 铺砌（smallpack `tilesG_of_mate`，消费
`smallPackV2Ordinary_proved`）⇒ `Y` 两片共同标记包；
同理固定岸 `S` 自身切片包（`S₀` 固定、独立于 mate，
供 A4 的 common compD 论证）。 -/
theorem mate_and_shore_slices75
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S Y : Finset (Red q r 2)} (hS : S.Nonempty)
    (hScard : S.card = 2 * q * r)
    (hs : IsSpectralPair S Y) :
    (∃ α β : ℕ, (α = 1 ∨ α = 2) ∧ (β = 1 ∨ β = 2)
      ∧ sel65 (toCrt75 S) 0 = {α}
      ∧ sel65 (toCrt75 S) 1 = {β}
      ∧ sel65 (toCrt75 S) 2 = {1}
      ∧ ∀ j : ZMod 2,
        CM65 ((sliceH S j).image embedH70)
          ∧ sel65 ((sliceH S j).image embedH70) 0 = {α}
          ∧ sel65 ((sliceH S j).image embedH70) 1 = {β}
          ∧ sel65 ((sliceH S j).image embedH70) 2 = ∅
          ∧ (sliceH S j).card = q * r)
    ∧ (∃ α β : ℕ, (α = 1 ∨ α = 2) ∧ (β = 1 ∨ β = 2)
      ∧ sel65 (toCrt75 Y) 0 = {α}
      ∧ sel65 (toCrt75 Y) 1 = {β}
      ∧ sel65 (toCrt75 Y) 2 = {1}
      ∧ ∀ j : ZMod 2,
        CM65 ((sliceH Y j).image embedH70)
          ∧ sel65 ((sliceH Y j).image embedH70) 0 = {α}
          ∧ sel65 ((sliceH Y j).image embedH70) 1 = {β}
          ∧ sel65 ((sliceH Y j).image embedH70) 2 = ∅
          ∧ (sliceH Y j).card = q * r) := by
  obtain ⟨hTilesS, hTilesY⟩ :=
    tilesG_of_mate hq hr (by norm_num) hqr
      (Ne.symm hq2) (Ne.symm hr2) hS hs
  have hYcard : Y.card = 2 * q * r := by
    rw [← hs.card_eq, hScard]
  exact ⟨shore_slices75 hq hr hq2 hr2 hqr hTilesS hScard,
    shore_slices75 hq hr hq2 hr2 hqr hTilesY hYcard⟩

/-- **hquota 等号形**：每 binary slice 恰 `qr` 行，
无 full-fibre 假设。 -/
theorem hquota75_eq
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  intro S hS hScard Y hs j
  obtain ⟨-, α, β, -, -, -, -, -, hY⟩ :=
    mate_and_shore_slices75 hq hr hq2 hr2 hqr hS hScard hs
  exact (hY j).2.2.2.2

/-- **hquota 本体（note222 原签名逐字）**：
`∀ S, S.Nonempty → S.card = 2*q*r → ∀ Y,
IsSpectralPair S Y → ∀ j, (sliceH Y j).card ≤ q*r`，
q/r 奇不同素数。等号形见 `hquota75_eq`；无
full-fibre 假设、无新 supply。 -/
theorem hquota75
    (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r := by
  intro S hS hScard Y hs j
  exact le_of_eq
    (hquota75_eq hq hr hq2 hr2 hqr S hS hScard Y hs j)

/-- 回归例（真调用）：`q = 3, r = 5` actual 谱对经
`hquota75` 原签名槽位 + `mate_and_shore_slices75`
得片基数界与两岸共同标记包。 -/
theorem example75_a2 {S Y : Finset (Red 3 5 2)}
    (hS : S.Nonempty) (hScard : S.card = 2 * 3 * 5)
    (hs : IsSpectralPair S Y) :
    (∀ j : ZMod 2, (sliceH Y j).card ≤ 3 * 5)
      ∧ (sliceH Y 0).card = 3 * 5
      ∧ (sliceH S 0).card = 3 * 5
      ∧ ∃ α β : ℕ,
        CM65 ((sliceH Y 0).image embedH70)
          ∧ CM65 ((sliceH Y 1).image embedH70)
          ∧ sel65 ((sliceH Y 0).image embedH70) 0 = {α}
          ∧ sel65 ((sliceH Y 1).image embedH70) 0 = {α}
          ∧ sel65 ((sliceH Y 0).image embedH70) 1 = {β}
          ∧ sel65 ((sliceH Y 1).image embedH70) 1 = {β} := by
  have hq : Nat.Prime 3 := by norm_num
  have hr : Nat.Prime 5 := by norm_num
  obtain ⟨hSpack, α, β, -, -, -, -, -, hY⟩ :=
    mate_and_shore_slices75 hq hr (by norm_num)
      (by norm_num) (by norm_num) hS hScard hs
  obtain ⟨αS, βS, -, -, -, -, -, hSlices⟩ := hSpack
  exact ⟨fun j => hquota75 hq hr (by norm_num)
      (by norm_num) (by norm_num) S hS hScard Y hs j,
    (hY 0).2.2.2.2, (hSlices 0).2.2.2.2,
    α, β, (hY 0).1, (hY 1).1, (hY 0).2.1, (hY 1).2.1,
    (hY 0).2.2.1, (hY 1).2.2.1⟩

#check @tilesG_of_mate
#check @SquareBatch13A.smallPackV2Ordinary_proved
#check @cm65_of_tiles
#check @sel_cards75
#check @sliceH_card75
#check @slice_layer75
#check @shore_slices75
#check @mate_and_shore_slices75
#check @hquota75_eq
#check @hquota75
#check @example75_a2

#print axioms sel_cards75
#print axioms sliceH_card75
#print axioms slice_layer75
#print axioms shore_slices75
#print axioms mate_and_shore_slices75
#print axioms hquota75_eq
#print axioms hquota75
#print axioms example75_a2

/-! ## 残余登记

* 本线闭合：`hquota` 本体（原签名、等号形）与 actual
  CM shore 两 binary slices 的 ordinary two-primary
  CM + common selected horizontal marks + 基数 `qr`
  包（`shore_slices75`/`mate_and_shore_slices75`），
  无 full-fibre 假设、无新 supply Prop。依赖链：
  smallpack 端点（64B1 `tilesG_of_mate` ← 13A
  `smallPackV2Ordinary_proved`，squarefree 第三轴
  `p²q²r` 先行结果）+ `cm65_of_tiles` + T1 +
  `slice65_card`/`slice65_cm` + binary DFT 纯零下传。
* 未在本线：`horEven` 本体（common compD68 跨 mate
  固定——A4 线消费本包的 `S₀` 切片与 mate 共同标记
  做 reflected profile/common OR）；`h23/h32/horOdd`
  与顶层组装不在本线。不标双向全过。
* 纸稿核对：纸稿路线（CM ⇒ T1 三轴各一标记 ⇒ 每片
  `qr`、两片 CM 共享 q/r lists）与形式化一致；形式化
  以 `slice65` selected-digit 切片 + DFT 和/差实现
  纸稿的 sum/difference Fourier 论证，无实质出入，
  无最小卡点。 -/

end PaqBRC.SquareBatch75A2
