module

public import PaqBRC.SquareBatch73A1

@[expose] public section

/-!
# 三平方 batch74 项 A2：h32 actual fold source

派单 batch74 A2（`h32`）：`p` 素数 `≠2,3`，
`S ⊆ Red 3 2 p = C₉×C₄×C_p`，`TilesG S`，
`|S| = 3p ∨ 6p`，求共同横向岸
`A₀ ⊆ C₉×C₄` 使一切真谱 mate `Y` 的每一
`p` 切片 `sliceH Y j` 与 `A₀` 成两轴谱对
（original `h32` 签名逐字，见文末组装）。

## 路线（actual source，非 postulated fold）

`S` 铺砌 ⇒ actual CM（65A1 `cm65_of_tiles`，经
13A `redEquivCrt` 搬到 `Crt 3 2 p 2 2 1`）；
点数定 selected 基数：`|S|=3p` 时
`#sel₃=1,#sel₂=0,#sel_p=1`，`|S|=6p` 时三轴各 1。
共同 fold 岸取 actual selected 的反射 digitbox
`A₀ = axisBox65 3 2 (refl (sel S 0)) ×ˢ
      axisBox65 2 2 (refl (sel S 1))`，
其 Fourier 零点恰在差阶为 `sel S` 层级处
（65A1 `axisFourier65_eq_zero_iff`），差阶恰在
反射层级处（`axisBox65_sub_addOrderOf`）。
mate `Y` 亦铺砌（smallpack）⇒ CM、selected 基数
同 `S`；`Y` 的每片是 actual CM 横向层。
核心是 selected 反射识别
`sel Y 0 = refl (sel S 0)`、`sel Y 1 = refl (sel S 1)`
（note202/207 的 reciprocal lists 在本小点数情形的
actual 证明：纯差排除 + both-unmarked 差类
同片/跨片命中 + `p` 切片 DFT + 两素数
`no_both_unmarked70` 对 actual 切片层），
则 `A₀` 恰为每片的 canonical spectrum digitbox
`lambda` 横向部（65A1 `isSpectralPair_lambda65`
经 dummy 嵌入），fold 真供给。

边写边编：骨架先上 Modal 迭代。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch74A2

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.ReverseT2
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch65B1
open PaqBRC.SquareBatch70A1
open PaqBRC.SquareBatch71A1
open PaqBRC.SquareBatch13A

variable {p : ℕ} [NeZero p]

/-! ## §1 反射 selected 与 actual fold 岸 `A₀` -/

/-- 指数 2 轴的 selected 反射：`α ↦ 3 - α`。 -/
def reflSel74 (L : Finset ℕ) : Finset ℕ :=
  L.image (fun α => 3 - α)

theorem reflSel74_card (L : Finset ℕ)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ 2) :
    (reflSel74 L).card = L.card := by
  apply Finset.card_image_of_injOn
  intro α hα β hβ h
  have hα' := hL α hα
  have hβ' := hL β hβ
  simp only at h
  omega

theorem reflSel74_bounds {L : Finset ℕ}
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ 2) :
    ∀ α ∈ reflSel74 L, 1 ≤ α ∧ α ≤ 2 := by
  intro α hα
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
  have := hL β hβ
  omega

/-- **actual fold 岸**：`S`（CRT 形）横向 selected
反射 digitbox 乘积。只依赖 `S` 的 actual selected
tuple，不依赖 mate。 -/
noncomputable def A0of74
    (S : Finset (CRTBox.Crt 3 2 p 2 2 1)) :
    Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)) :=
  axisBox65 3 2 (reflSel74 (sel65 S 0)) ×ˢ
    axisBox65 2 2 (reflSel74 (sel65 S 1))

theorem A0of74_card
    (S : Finset (CRTBox.Crt 3 2 p 2 2 1)) :
    (A0of74 S).card
      = 3 ^ (sel65 S 0).card * 2 ^ (sel65 S 1).card := by
  have h0 : ∀ α ∈ sel65 S 0, 1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have := sel65_bounds S 0 α hα
    simpa [CRTBox.axes] using this
  have h1 : ∀ α ∈ sel65 S 1, 1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have := sel65_bounds S 1 α hα
    simpa [CRTBox.axes] using this
  simp [A0of74, Finset.card_product,
    axisBox65_card (by norm_num : Nat.Prime 3)
      (reflSel74_bounds h0),
    axisBox65_card (by norm_num : Nat.Prime 2)
      (reflSel74_bounds h1),
    reflSel74_card _ h0, reflSel74_card _ h1]

/-! ## §2 铺砌 ⇒ CM、selected 基数、切片基数 -/

/-- `Red 3 2 p` 岸搬到 CRT 形（13A `redEquivCrt`）。 -/
noncomputable def toCrt74 (X : Finset (Red 3 2 p)) :
    Finset (CRTBox.Crt 3 2 p 2 2 1) :=
  X.image (redEquivCrt 3 2 p)

theorem toCrt74_card (X : Finset (Red 3 2 p)) :
    (toCrt74 X).card = X.card :=
  Finset.card_image_of_injective _
    (redEquivCrt 3 2 p).injective

theorem cm65_toCrt74 {X : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hX : TilesG X) : CM65 (toCrt74 X) := by
  apply cm65_of_tiles (by norm_num) (by norm_num) hp
    (by norm_num) (fun h => hp3 h.symm)
    (fun h => hp2 h.symm)
  exact (tilesG_image_addEquiv (redEquivCrt 3 2 p)).mpr hX

/-- 点数 `3p/6p` 定 selected 基数三元组。 -/
theorem sel_cards74 {X : Finset (CRTBox.Crt 3 2 p 2 2 1)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 X)
    (hcard : X.card = 3 * p ∨ X.card = 6 * p) :
    (sel65 X 0).card = 1 ∧ (sel65 X 2).card = 1 ∧
      ((X.card = 3 * p ∧ (sel65 X 1).card = 0) ∨
        (X.card = 6 * p ∧ (sel65 X 1).card = 1)) := by
  have hT1 := card_eq_of_finiteT1_65 hCM.1
  have ha : (sel65 X 0).card ≤ 2 := by
    have := sel65_card_le X 0
    simpa [CRTBox.axes] using this
  have hb : (sel65 X 1).card ≤ 2 := by
    have := sel65_card_le X 1
    simpa [CRTBox.axes] using this
  have hc : (sel65 X 2).card ≤ 1 := by
    have := sel65_card_le X 2
    simpa [CRTBox.axes] using this
  have hppos : 0 < p := hp.pos
  -- p ∣ |X| 且 |X| = 3^a 2^b p^c ⇒ c = 1
  have hpdvd : p ∣ X.card := by
    rcases hcard with h | h <;> rw [h]
    · exact ⟨3, by ring⟩
    · exact ⟨6, by ring⟩
  have hc1 : (sel65 X 2).card = 1 := by
    by_contra hc0
    have hc0' : (sel65 X 2).card = 0 := by omega
    rw [hT1, hc0'] at hpdvd
    simp only [pow_zero, mul_one] at hpdvd
    rcases (Nat.Prime.dvd_mul hp).mp hpdvd with hd | hd
    · have := hp.dvd_of_dvd_pow hd
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp
        (by norm_num)).mp this)
    · have := hp.dvd_of_dvd_pow hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp
        (by norm_num)).mp this)
  rw [hc1, pow_one] at hT1
  -- 消去 p：3^a 2^b = 3 或 6
  have hred : 3 ^ (sel65 X 0).card * 2 ^ (sel65 X 1).card
      = 3 ∨ 3 ^ (sel65 X 0).card * 2 ^ (sel65 X 1).card
      = 6 := by
    rcases hcard with h | h
    · left
      apply Nat.mul_right_cancel (m := p) hppos
      rw [← hT1, h]
    · right
      apply Nat.mul_right_cancel (m := p) hppos
      rw [← hT1, h]
  interval_cases h0 : (sel65 X 0).card <;>
    interval_cases h1 : (sel65 X 1).card <;>
    norm_num at hred
  all_goals norm_num at hT1
  all_goals
    first
      | exact ⟨rfl, hc1, Or.inl ⟨hcard.resolve_right
          (by intro h6; rw [h6] at hT1; omega), rfl⟩⟩
      | exact ⟨rfl, hc1, Or.inr ⟨hcard.resolve_left
          (by intro h3; rw [h3] at hT1; omega), rfl⟩⟩
      | omega

/-- selected 单点形：`sel₀={e}`、`sel₂={1}`，
`e ∈ {1,2}`。 -/
theorem sel_singleton74 {X : Finset (CRTBox.Crt 3 2 p 2 2 1)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 X)
    (hcard : X.card = 3 * p ∨ X.card = 6 * p) :
    ∃ e : ℕ, (e = 1 ∨ e = 2) ∧ sel65 X 0 = {e} ∧
      sel65 X 2 = {1} := by
  obtain ⟨ha, hc, -⟩ := sel_cards74 hp hp2 hp3 hCM hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp ha
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
  have he' : e ∈ sel65 X 0 := by rw [he]; simp
  have hg' : g ∈ sel65 X 2 := by rw [hg]; simp
  have hbe := sel65_bounds X 0 e he'
  have hbg := sel65_bounds X 2 g hg'
  simp [CRTBox.axes] at hbe hbg
  exact ⟨e, by omega, he, by
    rw [hg]; congr 1; omega⟩

/-! ## §3 切片基数、横向 Fourier、DFT 分离 -/

theorem val_ringEquivCongr_pow_one74 (t : ZMod p) :
    (ZMod.ringEquivCongr (pow_one p).symm t).val = t.val := by
  have h1 : ZMod.ringEquivCongr (pow_one p).symm t
      = ((t.val : ℕ) : ZMod (p ^ 1)) := by
    rw [← map_natCast (ZMod.ringEquivCongr (pow_one p).symm)
      t.val, ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt]
  rw [pow_one]
  exact ZMod.val_lt t

theorem digitAt65_one_redEquiv74 (y : Red 3 2 p) :
    digitAt65 1 (redEquivCrt 3 2 p y).2.2 = y.2.2.val := by
  rw [redEquivCrt_apply]
  simp [digitAt65, val_ringEquivCongr_pow_one74,
    Nat.mod_eq_of_lt (ZMod.val_lt y.2.2)]


/-- `slice65` 固定 selected `p` digit 的集合识别：
`slice65 (toCrt74 X) ∅ ∅ {1}`（digit 取 `j.val`）恰是
`{y ∈ X | y.2.2 = j}` 在 CRT 等价下的像。 -/
theorem slice65_eq74 (X : Finset (Red 3 2 p)) (j : ZMod p) :
    slice65 (toCrt74 X) ∅ ∅ {1}
        (fun α => (Finset.notMem_empty α.val
          α.property).elim)
        (fun β => (Finset.notMem_empty β.val
          β.property).elim)
        (fun _ => ⟨j.val, ZMod.val_lt j⟩)
      = (X.filter fun y => y.2.2 = j).image
          (redEquivCrt 3 2 p) := by
  ext x
  constructor
  · intro hx
    rw [slice65, Finset.mem_filter] at hx
    obtain ⟨y, hyX, rfl⟩ := Finset.mem_image.mp hx.1
    apply Finset.mem_image.mpr
    refine ⟨y, Finset.mem_filter.mpr ⟨hyX, ?_⟩, rfl⟩
    have hdig := hx.2.2.2 ⟨1, by simp⟩
    rw [digitAt65_one_redEquiv74] at hdig
    exact ZMod.val_injective (n := p) hdig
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
    show digitAt65 γ.val (redEquivCrt 3 2 p y).2.2
      = j.val
    rw [hγ, digitAt65_one_redEquiv74, hyj]

/-- `p` 切片基数 = 横向 selected 基数乘积
（65A1 `slice65_card` 固定 selected `p` digit）。 -/
theorem sliceH_card74 {X : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 (toCrt74 X))
    (hcard : X.card = 3 * p ∨ X.card = 6 * p)
    (j : ZMod p) :
    (sliceH X j).card
      = 3 ^ (sel65 (toCrt74 X) 0).card
        * 2 ^ (sel65 (toCrt74 X) 1).card := by
  classical
  have hcardCrt : (toCrt74 X).card = 3 * p
      ∨ (toCrt74 X).card = 6 * p := by
    rwa [toCrt74_card]
  obtain ⟨e, he, hsel0, hsel2⟩ :=
    sel_singleton74 hp hp2 hp3 hCM hcardCrt
  set t2 : ({1} : Finset ℕ) → Fin p :=
    fun _ => ⟨j.val, ZMod.val_lt j⟩ with ht2
  have hslice_card := slice65_card (by norm_num)
    (by norm_num) hp hCM (F0 := (∅ : Finset ℕ))
    (F1 := (∅ : Finset ℕ)) (F2 := ({1} : Finset ℕ))
    (Finset.empty_subset _) (Finset.empty_subset _)
    (by rw [hsel2]) (fun α =>
      (Finset.notMem_empty α.val α.property).elim)
    (fun β => (Finset.notMem_empty β.val β.property).elim)
    t2
  have hident := slice65_eq74 X j
  rw [hident, Finset.card_image_of_injective _
    (redEquivCrt 3 2 p).injective, ← sliceH_card] at hslice_card
  rw [hslice_card]
  simp [hsel2]

/-- 横向 Fourier 和（`C₉×C₄`）。 -/
noncomputable def Hfourier74
    (T : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)))
    (δ : ZMod (3 ^ 2) × ZMod (2 ^ 2)) : ℂ :=
  ∑ t ∈ T, CRTBridge.productChar₂ t δ

theorem Hfourier74_sliceH (X : Finset (Red 3 2 p))
    (l : ZMod p) (δ : ZMod (3 ^ 2) × ZMod (2 ^ 2)) :
    Hfourier74 (sliceH X l) δ
      = ∑ x ∈ X.filter (fun x => x.2.2 = l),
          CRTBridge.productChar₂ (x.1, x.2.1) δ := by
  classical
  unfold Hfourier74 sliceH
  rw [Finset.sum_image]
  intro x hx x' hx' he
  simp only [Finset.coe_filter, Finset.mem_coe,
    Set.mem_setOf_eq] at hx hx'
  have he2 : (x.1, x.2.1) = (x'.1, x'.2.1) := he
  apply Prod.ext
  · exact congrArg (Prod.fst : ZMod (3 ^ 2) × ZMod (2 ^ 2) → ZMod (3 ^ 2)) he2
  · apply Prod.ext
    · exact congrArg (Prod.snd : ZMod (3 ^ 2) × ZMod (2 ^ 2) → ZMod (2 ^ 2)) he2
    · rw [hx.2, hx'.2]

/-- 全 Fourier 按 `p` 切片分解。 -/
theorem fourier_toCrt74 (X : Finset (Red 3 2 p))
    (δ : ZMod (3 ^ 2) × ZMod (2 ^ 2)) (j : ZMod p) :
    ReverseDirection.fourier (toCrt74 X)
        (redEquivCrt 3 2 p (δ.1, δ.2, j))
      = ∑ l : ZMod p, ZMod.stdAddChar (l * j)
          * Hfourier74 (sliceH X l) δ := by
  classical
  have hsum : ReverseDirection.fourier (toCrt74 X)
        (redEquivCrt 3 2 p (δ.1, δ.2, j))
      = ∑ x ∈ X, CRTBridge.productChar₂ (x.1, x.2.1) δ
          * ZMod.stdAddChar (x.2.2 * j) := by
    unfold ReverseDirection.fourier toCrt74
    rw [Finset.sum_image
      (fun x _ y _ h =>
        (redEquivCrt 3 2 p).injective h)]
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
  rw [Hfourier74_sliceH, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨-, hxl⟩ := Finset.mem_filter.mp hx
  rw [hxl]; ring

/-- DFT 分离：全 Fourier 在一切 `p` 频率消失
⇒ 每片横向 Fourier 消失。 -/
theorem Hfourier74_eq_zero_of_forall74
    {X : Finset (Red 3 2 p)}
    (hp : p.Prime)
    {δ : ZMod (3 ^ 2) × ZMod (2 ^ 2)}
    (h : ∀ j : ZMod p, ReverseDirection.fourier (toCrt74 X)
      (redEquivCrt 3 2 p (δ.1, δ.2, j)) = 0)
    (l : ZMod p) :
    Hfourier74 (sliceH X l) δ = 0 := by
  classical
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
    simpa only [ZMod.addOrderOf_one] using
      SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
        (1 : ZMod p)
  have hC := SquareBatch65A2.eq_zero_of_dft_vanish65
    (K := ℂ) (n := p)
    (by exact_mod_cast hp.ne_zero) hζ
    (fun i : Fin p =>
      Hfourier74 (sliceH X (i.val : ZMod p)) δ)
    (by
      intro t
      have ht := h (t.val : ZMod p)
      rw [fourier_toCrt74] at ht
      rw [← ht]
      apply Finset.sum_bij (fun i _ => (i.val : ZMod p))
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
        have hcast : (i.val : ZMod p) * (t.val : ZMod p)
            = ((t.val * i.val : ℕ) : ZMod p) := by
          push_cast; ring
        rw [hcast, ← AddChar.map_nsmul_eq_pow]
        congr 1
        simp [nsmul_eq_mul])
    ⟨l.val, ZMod.val_lt l⟩
  simpa using hC


/-- 切片上的和 = 过滤集上的和（投影在固定第三坐标时单射）。 -/
theorem sum_sliceH74 (X : Finset (Red 3 2 p)) (j : ZMod p)
    (f : ZMod (3 ^ 2) × ZMod (2 ^ 2) → ℂ) :
    ∑ t ∈ sliceH X j, f t
      = ∑ y ∈ X.filter (fun y => y.2.2 = j),
          f (y.1, y.2.1) := by
  classical
  rw [sliceH, Finset.sum_image]
  intro x hx x' hx' he
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hx'
  have he2 : (x.1, x.2.1) = (x'.1, x'.2.1) := he
  apply Prod.ext
  · exact congrArg (Prod.fst :
      ZMod (3 ^ 2) × ZMod (2 ^ 2) → ZMod (3 ^ 2)) he2
  · apply Prod.ext
    · exact congrArg (Prod.snd :
        ZMod (3 ^ 2) × ZMod (2 ^ 2) → ZMod (2 ^ 2)) he2
    · rw [hx.2, hx'.2]

/-- 纯零字符桥：`stdAddChar (a * s^(2-k))`（在 `ZMod (s^2)`）
等于 `stdAddChar (a.val)`（在 `ZMod (s^k)`），`s ∈ {2,3}`，
`k ∈ {1,2}`。 -/
theorem stdAddChar_mul_pow74 {s k : ℕ} [NeZero s]
    (hs : s = 2 ∨ s = 3) (hk : k = 1 ∨ k = 2)
    (a : ZMod (s ^ 2)) :
    ZMod.stdAddChar (a * ((s ^ (2 - k) : ℕ) : ZMod (s ^ 2)))
      = ZMod.stdAddChar (((a.val : ℕ) : ZMod (s ^ k))) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs0⟩
  haveI : NeZero (s ^ k) := ⟨pow_ne_zero k hs0⟩
  have hζ : ZMod.stdAddChar (((s ^ (2 - k) : ℕ) : ZMod (s ^ 2)))
      = ZMod.stdAddChar (1 : ZMod (s ^ k)) := by
    have e1 : (((s ^ (2 - k) : ℕ) : ZMod (s ^ 2)))
        = ((((s ^ (2 - k) : ℕ) : ℤ)) : ZMod (s ^ 2)) := by
      push_cast
      ring
    have e2 : (1 : ZMod (s ^ k))
        = (((1 : ℤ)) : ZMod (s ^ k)) := by simp
    rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    rcases hs with rfl | rfl <;> rcases hk with rfl | rfl <;>
      norm_num <;> ring_nf
  have h1 : a * ((s ^ (2 - k) : ℕ) : ZMod (s ^ 2))
      = a.val • ((s ^ (2 - k) : ℕ) : ZMod (s ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [nsmul_eq_mul]
  rw [h1, AddChar.map_nsmul_eq_pow, hζ,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

/-- `ZMod p`（`p` 素数）非零元加法阶为 `p`。 -/
theorem addOrderOf_zmod_prime74 (hp : p.Prime)
    {j : ZMod p} (hj : j ≠ 0) : addOrderOf j = p := by
  have hdvd : addOrderOf j ∣ p := by
    have h := addOrderOf_dvd_card (G := ZMod p) (x := j)
    rwa [ZMod.card p] at h
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · exfalso
    exact hj (AddMonoid.addOrderOf_eq_one_iff.mp h)
  · exact h

/-- 纯零点下传到每片（3 轴）：`α ∈ sel₀(X)` 时每片在
`(ξ₁, 0)`（`addOrderOf ξ₁ = 3^α`）Fourier 消失。
经 `FiniteT2'` 在所有 `p` 频率消失 + DFT 分离。 -/
theorem Hfourier74_slice_pure_fst74 {X : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 (toCrt74 X))
    (hcard : X.card = 3 * p ∨ X.card = 6 * p)
    {α : ℕ} (hα : α ∈ sel65 (toCrt74 X) 0)
    {ξ1 : ZMod (3 ^ 2)} (hξ : addOrderOf ξ1 = 3 ^ α)
    (l : ZMod p) :
    Hfourier74 (sliceH X l) (ξ1, 0) = 0 := by
  have hcardCrt : (toCrt74 X).card = 3 * p
      ∨ (toCrt74 X).card = 6 * p := by
    rwa [toCrt74_card]
  obtain ⟨e, he, hsel0, hsel2⟩ :=
    sel_singleton74 hp hp2 hp3 hCM hcardCrt
  obtain ⟨hα1, hαle, hαpure⟩ := mem_sel65.mp hα
  have hαle2 : α ≤ 2 := by
    have h := hαle
    simp [CRTBox.axes] at h
    exact h
  have h1pure : CRTBox.PureZero (toCrt74 X) 2 1 := by
    have h1 : (1 : ℕ) ∈ sel65 (toCrt74 X) 2 := by
      rw [hsel2]; exact Finset.mem_singleton_self 1
    exact (mem_sel65.mp h1).2.2
  apply Hfourier74_eq_zero_of_forall74 hp
  intro j
  set γ : ℕ := if j = 0 then 0 else 1 with hγdef
  have hγle : γ ≤ 1 := by
    rw [hγdef]; split <;> norm_num
  have hγpure : γ = 0
      ∨ CRTBox.PureZero (toCrt74 X) 2 γ := by
    by_cases hj : j = 0
    · left; rw [hγdef, if_pos hj]
    · right; rw [hγdef, if_neg hj]; exact h1pure
  have hξ3 : addOrderOf
      (redEquivCrt 3 2 p (ξ1, (0 : ZMod (2 ^ 2)), j)).2.2
      = p ^ γ := by
    rw [redEquivCrt_apply]
    simp only []
    have hord : addOrderOf
        (ZMod.ringEquivCongr (pow_one p).symm j)
        = addOrderOf j := by
      have h := AddEquiv.addOrderOf_eq
        (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv j
      simpa using h
    rw [hord, hγdef]
    by_cases hj : j = 0
    · rw [if_pos hj, hj]; simp
    · rw [if_neg hj, addOrderOf_zmod_prime74 hp hj, pow_one]
  have h := hCM.2 α 0 γ hαle2 (Nat.zero_le 2) hγle
    (Or.inr hαpure) (Or.inl rfl) hγpure
    (by omega) (redEquivCrt 3 2 p (ξ1, (0 : ZMod (2 ^ 2)), j))
    (by rw [redEquivCrt_apply]; exact hξ)
    (by rw [redEquivCrt_apply]; simp)
    hξ3
  exact h

/-- 纯零点下传到每片（2 轴）：`β ∈ sel₁(X)` 时每片在
`(0, ξ₂)`（`addOrderOf ξ₂ = 2^β`）Fourier 消失。 -/
theorem Hfourier74_slice_pure_snd74 {X : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 (toCrt74 X))
    (hcard : X.card = 3 * p ∨ X.card = 6 * p)
    {β : ℕ} (hβ : β ∈ sel65 (toCrt74 X) 1)
    {ξ2 : ZMod (2 ^ 2)} (hξ : addOrderOf ξ2 = 2 ^ β)
    (l : ZMod p) :
    Hfourier74 (sliceH X l) (0, ξ2) = 0 := by
  have hcardCrt : (toCrt74 X).card = 3 * p
      ∨ (toCrt74 X).card = 6 * p := by
    rwa [toCrt74_card]
  obtain ⟨e, he, hsel0, hsel2⟩ :=
    sel_singleton74 hp hp2 hp3 hCM hcardCrt
  obtain ⟨hβ1, hβle, hβpure⟩ := mem_sel65.mp hβ
  have hβle2 : β ≤ 2 := by
    have h := hβle
    simp [CRTBox.axes] at h
    exact h
  have h1pure : CRTBox.PureZero (toCrt74 X) 2 1 := by
    have h1 : (1 : ℕ) ∈ sel65 (toCrt74 X) 2 := by
      rw [hsel2]; exact Finset.mem_singleton_self 1
    exact (mem_sel65.mp h1).2.2
  apply Hfourier74_eq_zero_of_forall74 hp
  intro j
  set γ : ℕ := if j = 0 then 0 else 1 with hγdef
  have hγle : γ ≤ 1 := by
    rw [hγdef]; split <;> norm_num
  have hγpure : γ = 0
      ∨ CRTBox.PureZero (toCrt74 X) 2 γ := by
    by_cases hj : j = 0
    · left; rw [hγdef, if_pos hj]
    · right; rw [hγdef, if_neg hj]; exact h1pure
  have hξ3 : addOrderOf
      (redEquivCrt 3 2 p ((0 : ZMod (3 ^ 2)), ξ2, j)).2.2
      = p ^ γ := by
    rw [redEquivCrt_apply]
    have hord : addOrderOf
        (ZMod.ringEquivCongr (pow_one p).symm j)
        = addOrderOf j := by
      have h := AddEquiv.addOrderOf_eq
        (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv j
      simpa using h
    rw [hord, hγdef]
    by_cases hj : j = 0
    · rw [if_pos hj, hj]; simp
    · rw [if_neg hj, addOrderOf_zmod_prime74 hp hj, pow_one]
  have h := hCM.2 0 β γ (Nat.zero_le 2) hβle2 hγle
    (Or.inl rfl) (Or.inr hβpure) hγpure
    (by omega) (redEquivCrt 3 2 p ((0 : ZMod (3 ^ 2)), ξ2, j))
    (by rw [redEquivCrt_apply]; simp)
    (by rw [redEquivCrt_apply]; exact hξ)
    hξ3
  exact h

#check @Hfourier74_slice_pure_fst74
#print axioms Hfourier74_slice_pure_fst74
#print axioms Hfourier74_slice_pure_snd74


/-! ## §4 切片层 CM 包

每片 `sliceH X l` dummy 嵌入 `Crt 3 2 5 2 2 0` 后是 actual
CM，selected 列表与 `X` 横向相同。路线：`slice65_cm` 给
`Z = slice65 (toCrt74 X) ∅ ∅ {1}` CM；纯零下传给
`sel X ⊆ sel Z`；基数算术给 sel 基数相等，故 sel 相等；
再经纯零和式/Fourier 和式把 CM 从 `Z` 转移到 dummy 嵌入。 -/

/-- 横向集合 dummy 嵌入三轴（第三轴指数 `0`，dummy 素数 `5`）。 -/
def embedH74 (T : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2))) :
    Finset (CRTBox.Crt 3 2 5 2 2 0) :=
  T.image (embedS71 (p := 3) (q := 2) (a := 2) (b := 2) 5)

theorem embedH74_card
    (T : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2))) :
    (embedH74 T).card = T.card := by
  rw [embedH74, Finset.card_image_of_injective _
    (embedS71_injective (p := 3) (q := 2) (a := 2) (b := 2) 5)]

/-- dummy 嵌入纯零点（3 轴）和式刻画。 -/
theorem pureZero_embedH74_fst
    (T : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2))) (k : ℕ) :
    CRTBox.PureZero (embedH74 T) 0 k
      ↔ ∑ t ∈ T, ZMod.stdAddChar
          (((t.1.val : ℕ) : ZMod (3 ^ k))) = 0 := by
  classical
  rw [CRTBox.pureZero_iff, embedH74, Finset.sum_image
    (fun x _ y _ h =>
      embedS71_injective (p := 3) (q := 2) (a := 2) (b := 2) 5 h)]
  refine Iff.of_eq ?_
  congr 1

/-- dummy 嵌入纯零点（2 轴）和式刻画。 -/
theorem pureZero_embedH74_snd
    (T : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2))) (k : ℕ) :
    CRTBox.PureZero (embedH74 T) 1 k
      ↔ ∑ t ∈ T, ZMod.stdAddChar
          (((t.2.val : ℕ) : ZMod (2 ^ k))) = 0 := by
  classical
  rw [CRTBox.pureZero_iff, embedH74, Finset.sum_image
    (fun x _ y _ h =>
      embedS71_injective (p := 3) (q := 2) (a := 2) (b := 2) 5 h)]
  refine Iff.of_eq ?_
  congr 1

/-- `slice65` 切片 `Z` 纯零点（3 轴）和式刻画（经切片识别）。 -/
theorem pureZero_slice65_fst74 (X : Finset (Red 3 2 p))
    (l : ZMod p) (k : ℕ) :
    CRTBox.PureZero
        (slice65 (toCrt74 X) ∅ ∅ {1}
          (fun α => (Finset.notMem_empty α.val
            α.property).elim)
          (fun β => (Finset.notMem_empty β.val
            β.property).elim)
          (fun _ => ⟨l.val, ZMod.val_lt l⟩)) 0 k
      ↔ ∑ t ∈ sliceH X l, ZMod.stdAddChar
          (((t.1.val : ℕ) : ZMod (3 ^ k))) = 0 := by
  classical
  rw [slice65_eq74, CRTBox.pureZero_iff, Finset.sum_image
    (fun x _ y _ h => (redEquivCrt 3 2 p).injective h),
    sum_sliceH74]
  refine Iff.of_eq ?_
  congr 1

/-- `slice65` 切片 `Z` 纯零点（2 轴）和式刻画。 -/
theorem pureZero_slice65_snd74 (X : Finset (Red 3 2 p))
    (l : ZMod p) (k : ℕ) :
    CRTBox.PureZero
        (slice65 (toCrt74 X) ∅ ∅ {1}
          (fun α => (Finset.notMem_empty α.val
            α.property).elim)
          (fun β => (Finset.notMem_empty β.val
            β.property).elim)
          (fun _ => ⟨l.val, ZMod.val_lt l⟩)) 1 k
      ↔ ∑ t ∈ sliceH X l, ZMod.stdAddChar
          (((t.2.val : ℕ) : ZMod (2 ^ k))) = 0 := by
  classical
  rw [slice65_eq74, CRTBox.pureZero_iff, Finset.sum_image
    (fun x _ y _ h => (redEquivCrt 3 2 p).injective h),
    sum_sliceH74]
  refine Iff.of_eq ?_
  congr 1

/-- 纯零下传：`α ∈ sel₀(X)` ⇒ 切片 dummy 嵌入在 3 轴
`α` 纯零（经纯 Fourier 零 + 字符桥）。 -/
theorem pureZero_embedH74_slice_fst74 {X : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 (toCrt74 X))
    (hcard : X.card = 3 * p ∨ X.card = 6 * p)
    {α : ℕ} (hα : α ∈ sel65 (toCrt74 X) 0) (l : ZMod p) :
    CRTBox.PureZero (embedH74 (sliceH X l)) 0 α := by
  obtain ⟨hα1, hαle, -⟩ := mem_sel65.mp hα
  have hαle2 : α ≤ 2 := by
    have h := hαle
    simp [CRTBox.axes] at h
    exact h
  have hα12 : α = 1 ∨ α = 2 := by omega
  rw [pureZero_embedH74_fst]
  have hF := Hfourier74_slice_pure_fst74 hp hp2 hp3 hCM hcard
    hα (ξ1 := ((3 ^ (2 - α) : ℕ) : ZMod (3 ^ 2)))
    (addOrderOf_natCast_prime_pow_sub (by norm_num) hαle2) l
  rw [Hfourier74] at hF
  rw [← hF]
  apply Finset.sum_congr rfl
  intro t _
  rw [CRTBridge.productChar₂]
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
  exact (stdAddChar_mul_pow74 (Or.inr rfl) hα12 t.1).symm

/-- 纯零下传（2 轴）。 -/
theorem pureZero_embedH74_slice_snd74 {X : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 (toCrt74 X))
    (hcard : X.card = 3 * p ∨ X.card = 6 * p)
    {β : ℕ} (hβ : β ∈ sel65 (toCrt74 X) 1) (l : ZMod p) :
    CRTBox.PureZero (embedH74 (sliceH X l)) 1 β := by
  obtain ⟨hβ1, hβle, -⟩ := mem_sel65.mp hβ
  have hβle2 : β ≤ 2 := by
    have h := hβle
    simp [CRTBox.axes] at h
    exact h
  have hβ12 : β = 1 ∨ β = 2 := by omega
  rw [pureZero_embedH74_snd]
  have hF := Hfourier74_slice_pure_snd74 hp hp2 hp3 hCM hcard
    hβ (ξ2 := ((2 ^ (2 - β) : ℕ) : ZMod (2 ^ 2)))
    (addOrderOf_natCast_prime_pow_sub (by norm_num) hβle2) l
  rw [Hfourier74] at hF
  rw [← hF]
  apply Finset.sum_congr rfl
  intro t _
  rw [CRTBridge.productChar₂]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
  exact (stdAddChar_mul_pow74 (Or.inl rfl) hβ12 t.2).symm

#check @pureZero_embedH74_slice_fst74
#print axioms pureZero_embedH74_slice_fst74


/-- 切片层 CM 包：每片 dummy 嵌入是 actual CM，selected
列表与 `X` 横向相同，第三轴无 selected。 -/
theorem slice_layer74 {X : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hCM : CM65 (toCrt74 X))
    (hcard : X.card = 3 * p ∨ X.card = 6 * p)
    (l : ZMod p) :
    CM65 (embedH74 (sliceH X l))
      ∧ sel65 (embedH74 (sliceH X l)) 0
          = sel65 (toCrt74 X) 0
      ∧ sel65 (embedH74 (sliceH X l)) 1
          = sel65 (toCrt74 X) 1
      ∧ sel65 (embedH74 (sliceH X l)) 2 = ∅ := by
  classical
  have hp5 : 5 ≤ p := by
    by_contra h
    push_neg at h
    have h2le := hp.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hp
  have hpne6 : p ≠ 6 := by
    intro h
    rw [h] at hp
    norm_num at hp
  have hcardCrt : (toCrt74 X).card = 3 * p
      ∨ (toCrt74 X).card = 6 * p := by
    rwa [toCrt74_card]
  obtain ⟨e, he, hsel0, hsel2⟩ :=
    sel_singleton74 hp hp2 hp3 hCM hcardCrt
  obtain ⟨hcard0, -, hcases⟩ :=
    sel_cards74 hp hp2 hp3 hCM hcardCrt
  have hb : (sel65 (toCrt74 X) 1).card = 0
      ∨ (sel65 (toCrt74 X) 1).card = 1 := by
    rcases hcases with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  -- Z := slice65 切片，CM 由 slice65_cm
  set Z := slice65 (toCrt74 X) ∅ ∅ {1}
      (fun α => (Finset.notMem_empty α.val
        α.property).elim)
      (fun β => (Finset.notMem_empty β.val
        β.property).elim)
      (fun _ => ⟨l.val, ZMod.val_lt l⟩) with hZdef
  have hZcm : CM65 Z :=
    slice65_cm (by norm_num) (by norm_num) hp
      (by norm_num) (fun h => hp3 h.symm)
      (fun h => hp2 h.symm) hCM
      (Finset.empty_subset _) (Finset.empty_subset _)
      (by rw [hsel2]) _ _ _
  have hZcard : Z.card = (sliceH X l).card := by
    rw [hZdef, slice65_eq74,
      Finset.card_image_of_injective _
        (redEquivCrt 3 2 p).injective, ← sliceH_card]
  have hslicecard : (sliceH X l).card
      = 3 ^ (sel65 (toCrt74 X) 0).card
        * 2 ^ (sel65 (toCrt74 X) 1).card :=
    sliceH_card74 hp hp2 hp3 hCM hcard l
  have hT1Z := card_eq_of_finiteT1_65 hZcm.1
  have haZ : (sel65 Z 0).card ≤ 2 := by
    have h := sel65_card_le Z 0
    simpa [CRTBox.axes] using h
  have hbZ : (sel65 Z 1).card ≤ 2 := by
    have h := sel65_card_le Z 1
    simpa [CRTBox.axes] using h
  have hcZ : (sel65 Z 2).card ≤ 1 := by
    have h := sel65_card_le Z 2
    simpa [CRTBox.axes] using h
  rw [hZcard, hslicecard, hcard0] at hT1Z
  have hselcards : (sel65 Z 0).card = 1
      ∧ (sel65 Z 1).card = (sel65 (toCrt74 X) 1).card
      ∧ (sel65 Z 2).card = 0 := by
    have haZ' := haZ
    have hbZ' := hbZ
    have hcZ' := hcZ
    set a := (sel65 Z 0).card with haDef
    set b := (sel65 Z 1).card with hbDef
    set c := (sel65 Z 2).card with hcDef
    interval_cases a <;>
      interval_cases b <;>
      interval_cases c <;>
      rcases hb with hb0 | hb0 <;>
      rw [hb0] at hT1Z ⊢ <;>
      norm_num at hT1Z <;> omega
  obtain ⟨haZ1, hbZeq, hcZ0⟩ := hselcards
  -- sel X ⊆ sel Z（纯零下传），基数相等故相等
  have hsub0 : sel65 (toCrt74 X) 0 ⊆ sel65 Z 0 := by
    intro α hα
    obtain ⟨hα1, hαle, -⟩ := mem_sel65.mp hα
    refine mem_sel65.mpr ⟨hα1, hαle, ?_⟩
    rw [hZdef, pureZero_slice65_fst74]
    exact (pureZero_embedH74_fst _ α).mp
      (pureZero_embedH74_slice_fst74 hp hp2 hp3 hCM hcard
        hα l)
  have hsub1 : sel65 (toCrt74 X) 1 ⊆ sel65 Z 1 := by
    intro β hβ
    obtain ⟨hβ1, hβle, -⟩ := mem_sel65.mp hβ
    refine mem_sel65.mpr ⟨hβ1, hβle, ?_⟩
    rw [hZdef, pureZero_slice65_snd74]
    exact (pureZero_embedH74_snd _ β).mp
      (pureZero_embedH74_slice_snd74 hp hp2 hp3 hCM hcard
        hβ l)
  have hselZ0 : sel65 Z 0 = sel65 (toCrt74 X) 0 :=
    (Finset.eq_of_subset_of_card_le hsub0
      (by rw [haZ1, hcard0])).symm
  have hselZ1 : sel65 Z 1 = sel65 (toCrt74 X) 1 :=
    (Finset.eq_of_subset_of_card_le hsub1
      (by rw [hbZeq])).symm
  -- sel embed = sel Z（纯零和式相同）
  have hselE0 : sel65 (embedH74 (sliceH X l)) 0
      = sel65 Z 0 := by
    ext k
    simp only [mem_sel65]
    constructor
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [hZdef, pureZero_slice65_fst74]
      exact (pureZero_embedH74_fst _ k).mp hk
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [pureZero_embedH74_fst]
      exact (pureZero_slice65_fst74 X l k).mp
        (by rwa [hZdef] at hk)
  have hselE1 : sel65 (embedH74 (sliceH X l)) 1
      = sel65 Z 1 := by
    ext k
    simp only [mem_sel65]
    constructor
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [hZdef, pureZero_slice65_snd74]
      exact (pureZero_embedH74_snd _ k).mp hk
    · rintro ⟨hk1, hkle, hk⟩
      refine ⟨hk1, hkle, ?_⟩
      rw [pureZero_embedH74_snd]
      exact (pureZero_slice65_snd74 X l k).mp
        (by rwa [hZdef] at hk)
  have hselE2 : sel65 (embedH74 (sliceH X l)) 2 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨hk1, hkle, -⟩ := mem_sel65.mp hk
    simp [CRTBox.axes] at hkle
    omega
  -- CM embed：T1 基数 + T2' 从 Z 转移
  have hT1 : FiniteT1 (embedH74 (sliceH X l)) := by
    rw [FiniteT1, Fin.prod_univ_three]
    simp only [CRTBox.axes, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [embedH74_card, hslicecard,
      show pureLevels (embedH74 (sliceH X l)) 0
        = sel65 (embedH74 (sliceH X l)) 0 from rfl,
      show pureLevels (embedH74 (sliceH X l)) 1
        = sel65 (embedH74 (sliceH X l)) 1 from rfl,
      show pureLevels (embedH74 (sliceH X l)) 2
        = sel65 (embedH74 (sliceH X l)) 2 from rfl,
      hselE0, hselZ0, hselE1, hselZ1, hselE2]
    simp
  have hT2 : FiniteT2' (embedH74 (sliceH X l)) := by
    intro α β γ hα hβ hγ hpureα hpureβ hpureγ hpos
      y hy1 hy2 hy3
    have hα2 : α ≤ 2 := hα
    have hβ2 : β ≤ 2 := hβ
    have hγ0 : γ = 0 := by
      have h := hγ
      simp [CRTBox.axes] at h
      omega
    subst hγ0
    have hpureZα : α = 0 ∨ CRTBox.PureZero Z 0 α := by
      rcases hpureα with h | h
      · exact Or.inl h
      · right
        rw [hZdef, pureZero_slice65_fst74]
        exact (pureZero_embedH74_fst _ α).mp h
    have hpureZβ : β = 0 ∨ CRTBox.PureZero Z 1 β := by
      rcases hpureβ with h | h
      · exact Or.inl h
      · right
        rw [hZdef, pureZero_slice65_snd74]
        exact (pureZero_embedH74_snd _ β).mp h
    have hZ := hZcm.2 α β 0 hα2 hβ2 (Nat.zero_le 1)
      hpureZα hpureZβ (Or.inl rfl) hpos
      (y.1, y.2.1, (0 : ZMod (p ^ 1))) hy1 hy2 (by simp)
    have hfour : ReverseDirection.fourier
          (embedH74 (sliceH X l)) y
        = ReverseDirection.fourier Z
          (y.1, y.2.1, (0 : ZMod (p ^ 1))) := by
      rw [embedH74, fourier_embedS71, hZdef, slice65_eq74]
      unfold ReverseDirection.fourier
      rw [Finset.sum_image
        (fun x _ y' _ h => (redEquivCrt 3 2 p).injective h),
        sum_sliceH74]
      apply Finset.sum_congr rfl
      intro t _
      simp [productChar, redEquivCrt_apply]
    rw [hfour]
    exact hZ
  exact ⟨⟨hT1, hT2⟩, hselE0.trans hselZ0,
    hselE1.trans hselZ1, hselE2⟩

#check @slice_layer74
#print axioms slice_layer74


/-! ## §5 Galois 阶类消失

mate 差 `Δ` 是 `S` 的 Fourier 零点；同阶类频率
`(δ, j)`（各分量加法阶与 `Δ` 相同）经单位乘子
`w`（与 `36p` 互素，CRT 合并三轴乘子）+ Galois 共轭
也是零点。于是同片/跨片两 unmarked 差 ⇒ 每片在
both-unmarked 横向频率消失，与 `no_both_unmarked70`
矛盾。 -/

/-- 素数幂轴元 = 单位 × 基 `s^(e-α)`（阶恰 `s^α`）。 -/
theorem exists_unit_mul_base74 {s e α : ℕ} (hs : s.Prime)
    (hα : α ≤ e) {a : ZMod (s ^ e)}
    (hord : addOrderOf a = s ^ α) :
    ∃ u : ℕ, Nat.Coprime u (s ^ e)
      ∧ a = (u : ZMod (s ^ e))
          * ((s ^ (e - α) : ℕ) : ZMod (s ^ e)) := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  rcases Nat.eq_zero_or_pos α with hα0 | hαpos
  · subst hα0
    refine ⟨1, Nat.coprime_one_left _, ?_⟩
    have ha0 : a = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hord)
    rw [ha0]
    simp
  · -- s^(e-α) ∣ a.val
    have h1 : s ^ α • a = 0 := by
      apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      rw [hord]
    have hcast : ((s ^ α * a.val : ℕ) : ZMod (s ^ e)) = 0 := by
      have h2 : s ^ α • a
          = ((s ^ α * a.val : ℕ) : ZMod (s ^ e)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        rw [nsmul_eq_mul]
        push_cast
        ring
      rw [h2] at h1
      exact h1
    have hdvd : s ^ e ∣ s ^ α * a.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hdiv : s ^ (e - α) ∣ a.val := by
      have heq : s ^ e = s ^ α * s ^ (e - α) := by
        rw [← pow_add]
        congr 1
        omega
      apply (Nat.mul_dvd_mul_iff_left
        (pow_pos hs.pos α)).mp
      rw [← heq]
      exact hdvd
    obtain ⟨u, hu⟩ := hdiv
    have hnsdvd : ¬ s ∣ u := by
      intro hsu
      obtain ⟨u', hu'⟩ := hsu
      have hcast2 : ((s ^ (α - 1) * a.val : ℕ)
          : ZMod (s ^ e)) = 0 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mpr
        refine ⟨u', ?_⟩
        rw [hu, hu']
        have hexp : s ^ (α - 1) * (s ^ (e - α) * (s * u'))
            = s ^ e * u' := by
          have h1 : s ^ (α - 1) * (s ^ (e - α) * (s * u'))
              = s ^ ((α - 1) + (e - α) + 1) * u' := by
            rw [pow_add, pow_add]
            ring
          rw [h1, show α - 1 + (e - α) + 1 = e by omega]
        exact hexp
      have hsmul : s ^ (α - 1) • a = 0 := by
        have h2 : s ^ (α - 1) • a
            = ((s ^ (α - 1) * a.val : ℕ) : ZMod (s ^ e)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val a]
          rw [nsmul_eq_mul]
          push_cast
          ring
        rw [h2]
        exact hcast2
      have hdvd2 : addOrderOf a ∣ s ^ (α - 1) :=
        (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hsmul
      rw [hord] at hdvd2
      have hle : s ^ α ≤ s ^ (α - 1) :=
        Nat.le_of_dvd (pow_pos hs.pos _) hdvd2
      have hlt : s ^ (α - 1) < s ^ α :=
        Nat.pow_lt_pow_right hs.one_lt (by omega)
      omega
    have hcop : Nat.Coprime u (s ^ e) := by
      have he0 : 0 < e := by omega
      rw [Nat.coprime_pow_right_iff he0]
      exact ((Nat.Prime.coprime_iff_not_dvd hs).mpr
        hnsdvd).symm
    refine ⟨u, hcop, ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [hu]
    push_cast
    ring

/-- 同阶类两元差一个单位乘子（素数幂轴）。 -/
theorem exists_coprime_mul_eq74 {s e α : ℕ} (hs : s.Prime)
    (hα : α ≤ e) {a b : ZMod (s ^ e)}
    (ha : addOrderOf a = s ^ α)
    (hb : addOrderOf b = s ^ α) :
    ∃ w : ℕ, Nat.Coprime w (s ^ e)
      ∧ (w : ZMod (s ^ e)) * a = b := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne_zero⟩
  obtain ⟨u, hu, hau⟩ := exists_unit_mul_base74 hs hα ha
  obtain ⟨v, hv, hbv⟩ := exists_unit_mul_base74 hs hα hb
  set unit := ZMod.unitOfCoprime u hu with hunitdef
  refine ⟨((v : ZMod (s ^ e)) * (unit⁻¹ : (ZMod (s ^ e))ˣ)).val,
    ?_, ?_⟩
  · apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact IsUnit.mul ((ZMod.isUnit_iff_coprime v _).mpr hv)
      (Units.isUnit _)
  · rw [ZMod.natCast_zmod_val, hau, hbv]
    have hunit : (unit : ZMod (s ^ e)) = (u : ZMod (s ^ e)) :=
      ZMod.coe_unitOfCoprime u hu
    have hinv : ((unit⁻¹ : (ZMod (s ^ e))ˣ) : ZMod (s ^ e))
        * (u : ZMod (s ^ e)) = 1 := by
      rw [← hunit]
      simp
    calc (v : ZMod (s ^ e))
          * ((unit⁻¹ : (ZMod (s ^ e))ˣ) : ZMod (s ^ e))
          * ((u : ZMod (s ^ e))
            * ((s ^ (e - α) : ℕ) : ZMod (s ^ e)))
        = (v : ZMod (s ^ e))
            * (((unit⁻¹ : (ZMod (s ^ e))ˣ) : ZMod (s ^ e))
              * (u : ZMod (s ^ e)))
            * ((s ^ (e - α) : ℕ) : ZMod (s ^ e)) := by ring
      _ = (v : ZMod (s ^ e))
            * ((s ^ (e - α) : ℕ) : ZMod (s ^ e)) := by
          rw [hinv]; ring

#check @exists_coprime_mul_eq74
#print axioms exists_coprime_mul_eq74


/-- 全 conductor `36p` 原始根。 -/
noncomputable def theta74 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((36 * p : ℕ) : ℂ))

theorem theta74_primitive (hp : p.Prime) :
    IsPrimitiveRoot (theta74 (p := p)) (36 * p) :=
  Complex.isPrimitiveRoot_exp (36 * p)
    (Nat.mul_ne_zero (by norm_num) hp.ne_zero)

theorem theta74_pow_fst (hp : p.Prime) :
    (theta74 (p := p)) ^ (4 * p)
      = ZMod.stdAddChar (1 : ZMod (3 ^ 2)) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  rw [theta74, ← Complex.exp_nat_mul]
  have e1 : (1 : ZMod (3 ^ 2)) = ((1 : ℤ) : ZMod (3 ^ 2)) := by
    simp
  rw [e1, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp
  ring

theorem theta74_pow_snd (hp : p.Prime) :
    (theta74 (p := p)) ^ (9 * p)
      = ZMod.stdAddChar (1 : ZMod (2 ^ 2)) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  rw [theta74, ← Complex.exp_nat_mul]
  have e1 : (1 : ZMod (2 ^ 2)) = ((1 : ℤ) : ZMod (2 ^ 2)) := by
    simp
  rw [e1, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp
  ring

theorem theta74_pow_thd (hp : p.Prime) :
    (theta74 (p := p)) ^ 36
      = ZMod.stdAddChar (1 : ZMod p) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  rw [theta74, ← Complex.exp_nat_mul]
  have e1 : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by simp
  rw [e1, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- 分量字符 = 单位字符的 `val` 乘积次幂。 -/
theorem stdAddChar_mul_eq_pow74 {m : ℕ} [NeZero m]
    (x y : ZMod m) :
    ZMod.stdAddChar (x * y)
      = (ZMod.stdAddChar (1 : ZMod m)) ^ (x.val * y.val) := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

/-- 单位字符乘子次幂 = 乘子缩放后的分量字符。 -/
theorem stdAddChar_one_pow_mul74 {m : ℕ} [NeZero m]
    (w : ℕ) (x y : ZMod m) :
    (ZMod.stdAddChar (1 : ZMod m)) ^ (w * (x.val * y.val))
      = ZMod.stdAddChar (x * ((w : ZMod m) * y)) := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

/-- `productChar` 的 θ 指数公式。 -/
theorem productChar_eq_theta74_pow (hp : p.Prime)
    (s ξ : Red 3 2 p) :
    productChar s ξ
      = (theta74 (p := p)) ^ (4 * p * (s.1.val * ξ.1.val)
          + 9 * p * (s.2.1.val * ξ.2.1.val)
          + 36 * (s.2.2.val * ξ.2.2.val)) := by
  rw [productChar, stdAddChar_mul_eq_pow74,
    stdAddChar_mul_eq_pow74, stdAddChar_mul_eq_pow74,
    ← theta74_pow_fst hp, ← theta74_pow_snd hp,
    ← theta74_pow_thd hp, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add]

/-- θ 指数乘 `w` = 频率分量乘 `w` 的 `productChar`。 -/
theorem theta74_pow_mul_eq_productChar (hp : p.Prime)
    (w : ℕ) (s Δ : Red 3 2 p) :
    (theta74 (p := p)) ^ (w * (4 * p * (s.1.val * Δ.1.val)
          + 9 * p * (s.2.1.val * Δ.2.1.val)
          + 36 * (s.2.2.val * Δ.2.2.val)))
      = productChar s ((w : ZMod (3 ^ 2)) * Δ.1,
          (w : ZMod (2 ^ 2)) * Δ.2.1, (w : ZMod p) * Δ.2.2) := by
  rw [productChar]
  have h1 : (theta74 (p := p))
        ^ (w * (4 * p * (s.1.val * Δ.1.val)))
      = ZMod.stdAddChar
          (s.1 * ((w : ZMod (3 ^ 2)) * Δ.1)) := by
    rw [show w * (4 * p * (s.1.val * Δ.1.val))
        = 4 * p * (w * (s.1.val * Δ.1.val)) by ring,
      pow_mul, theta74_pow_fst hp,
      stdAddChar_one_pow_mul74]
  have h2 : (theta74 (p := p))
        ^ (w * (9 * p * (s.2.1.val * Δ.2.1.val)))
      = ZMod.stdAddChar
          (s.2.1 * ((w : ZMod (2 ^ 2)) * Δ.2.1)) := by
    rw [show w * (9 * p * (s.2.1.val * Δ.2.1.val))
        = 9 * p * (w * (s.2.1.val * Δ.2.1.val)) by ring,
      pow_mul, theta74_pow_snd hp,
      stdAddChar_one_pow_mul74]
  have h3 : (theta74 (p := p))
        ^ (w * (36 * (s.2.2.val * Δ.2.2.val)))
      = ZMod.stdAddChar
          (s.2.2 * ((w : ZMod p) * Δ.2.2)) := by
    rw [show w * (36 * (s.2.2.val * Δ.2.2.val))
        = 36 * (w * (s.2.2.val * Δ.2.2.val)) by ring,
      pow_mul, theta74_pow_thd hp,
      stdAddChar_one_pow_mul74]
  rw [Nat.mul_add, Nat.mul_add, pow_add, pow_add, h1, h2, h3]

#check @theta74_pow_mul_eq_productChar
#print axioms theta74_pow_mul_eq_productChar



/-- 模等保持互素。 -/
theorem coprime_of_modEq74 {w u n : ℕ} [NeZero n]
    (h : w ≡ u [MOD n]) (hu : Nat.Coprime u n) :
    Nat.Coprime w n := by
  set unit := ZMod.unitOfCoprime u hu with hunitdef
  set uinv := ((unit⁻¹ : (ZMod n)ˣ) : ZMod n).val with huinvdef
  have huinv : uinv * u ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [huinvdef, ZMod.natCast_zmod_val]
    have hunit : (unit : ZMod n) = (u : ZMod n) :=
      ZMod.coe_unitOfCoprime u hu
    rw [← hunit]
    simp
  apply Nat.coprime_of_mul_modEq_one uinv
  calc w * uinv ≡ u * uinv [MOD n] := h.mul_right uinv
    _ = uinv * u := mul_comm u uinv
    _ ≡ 1 [MOD n] := huinv

/-- **阶类消失**：mate 差 `Δ = y' - y` 的各分量阶为
`(3^α, 2^β, p^γ)` 时，`S` 在一切同阶类频率
`(δ₁, δ₂, j)` 处 Fourier 消失（单位乘子 + Galois）。 -/
theorem fourier_eq_zero_of_levels74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hspec : IsSpectralPair S Y)
    {y y' : Red 3 2 p} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hne : y ≠ y')
    {α β γ : ℕ} (hα : α ≤ 2) (hβ : β ≤ 2) (hγ : γ ≤ 1)
    (hΔ1 : addOrderOf (y' - y).1 = 3 ^ α)
    (hΔ2 : addOrderOf (y' - y).2.1 = 2 ^ β)
    (hΔ3 : addOrderOf (y' - y).2.2 = p ^ γ)
    {δ1 : ZMod (3 ^ 2)} {δ2 : ZMod (2 ^ 2)} {j : ZMod p}
    (hδ1 : addOrderOf δ1 = 3 ^ α)
    (hδ2 : addOrderOf δ2 = 2 ^ β)
    (hj : addOrderOf j = p ^ γ) :
    ReverseDirection.fourier (toCrt74 S)
        (redEquivCrt 3 2 p (δ1, δ2, j)) = 0 := by
  classical
  -- 三轴单位乘子
  obtain ⟨w9, hw9cop, hw9⟩ := exists_coprime_mul_eq74
    (by norm_num : Nat.Prime 3) hα hΔ1 hδ1
  obtain ⟨w4, hw4cop, hw4⟩ := exists_coprime_mul_eq74
    (by norm_num : Nat.Prime 2) hβ hΔ2 hδ2
  have hΔ3' : addOrderOf
      (ZMod.ringEquivCongr (pow_one p).symm (y' - y).2.2)
      = p ^ γ := by
    have h := AddEquiv.addOrderOf_eq
      (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv
      (y' - y).2.2
    rw [hΔ3] at h
    exact h
  have hj' : addOrderOf
      (ZMod.ringEquivCongr (pow_one p).symm j) = p ^ γ := by
    have h := AddEquiv.addOrderOf_eq
      (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv j
    rw [hj] at h
    exact h
  obtain ⟨wp, hwpcop, hwp⟩ := exists_coprime_mul_eq74
    hp hγ hΔ3' hj'
  have hwp' : (wp : ZMod p) * (y' - y).2.2 = j := by
    apply (ZMod.ringEquivCongr (pow_one p).symm).injective
    rw [map_mul]
    have hcast : ZMod.ringEquivCongr (pow_one p).symm
        (wp : ZMod p) = (wp : ZMod (p ^ 1)) := by
      rw [← map_natCast (ZMod.ringEquivCongr (pow_one p).symm) wp]
    rw [hcast]
    exact hwp
  -- CRT 合并乘子
  obtain ⟨w36, hw36_9, hw36_4⟩ := Nat.chineseRemainder
    (by norm_num : Nat.Coprime 9 4) w9 w4
  have hcop36p : Nat.Coprime 36 p := by
    have h1 : Nat.Coprime p 2 :=
      (Nat.coprime_primes hp (by norm_num)).mpr hp2
    have h2 : Nat.Coprime p 3 :=
      (Nat.coprime_primes hp (by norm_num)).mpr hp3
    have h3 : Nat.Coprime p (2 ^ 2 * 3 ^ 2) :=
      Nat.Coprime.mul_right (h1.pow_right 2) (h2.pow_right 2)
    norm_num at h3 ⊢
    exact h3.symm
  obtain ⟨w, hw_36, hw_p⟩ := Nat.chineseRemainder
    hcop36p w36 wp
  have hw9mod : w ≡ w9 [MOD 9] :=
    (hw_36.of_dvd ⟨4, rfl⟩).trans hw36_9
  have hw4mod : w ≡ w4 [MOD 4] :=
    (hw_36.of_dvd ⟨9, by norm_num⟩).trans hw36_4
  have hwcop36 : Nat.Coprime w 36 := by
    have h9 : Nat.Coprime w 9 :=
      coprime_of_modEq74 hw9mod hw9cop
    have h4 : Nat.Coprime w 4 :=
      coprime_of_modEq74 hw4mod hw4cop
    have h := (Nat.coprime_mul_iff_right).mpr ⟨h9, h4⟩
    norm_num at h ⊢
    exact h
  have hwcop : Nat.Coprime w (36 * p) := by
    apply Nat.coprime_mul_iff_right.mpr
    refine ⟨hwcop36, ?_⟩
    have hwp1 : Nat.Coprime wp p := by
      simpa using hwpcop
    exact coprime_of_modEq74 hw_p hwp1
  -- w 缩放 Δ 得目标频率
  have hcomp1 : (w : ZMod (3 ^ 2)) * (y' - y).1 = δ1 := by
    have hcast : (w : ZMod (3 ^ 2)) = (w9 : ZMod (3 ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff w w9 (3 ^ 2)).mpr hw9mod
    rw [hcast]
    exact hw9
  have hcomp2 : (w : ZMod (2 ^ 2)) * (y' - y).2.1 = δ2 := by
    have hcast : (w : ZMod (2 ^ 2)) = (w4 : ZMod (2 ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff w w4 (2 ^ 2)).mpr hw4mod
    rw [hcast]
    exact hw4
  have hcomp3 : (w : ZMod p) * (y' - y).2.2 = j := by
    have hcast : (w : ZMod p) = (wp : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff w wp p).mpr hw_p
    rw [hcast]
    exact hwp'
  -- Galois 共轭
  have hΔfour : ReverseDirection.fourier S (y' - y) = 0 :=
    (isSpectralPair_iff_fourier.mp hspec).2 y hy y' hy' hne
  set e : Red 3 2 p → ℕ := fun s =>
    4 * p * (s.1.val * (y' - y).1.val)
      + 9 * p * (s.2.1.val * (y' - y).2.1.val)
      + 36 * (s.2.2.val * (y' - y).2.2.val) with hedef
  have hseed : ∑ s ∈ S, ((1 : ℤ) : ℂ)
        * (theta74 (p := p)) ^ (e s) = 0 := by
    rw [← hΔfour]
    unfold ReverseDirection.fourier
    apply Finset.sum_congr rfl
    intro s _
    rw [hedef]
    simp only [Int.cast_one, one_mul]
    exact (productChar_eq_theta74_pow hp s (y' - y)).symm
  have hgal := SquareBatch65A2.galois_vanish65
    (Nat.mul_pos (by norm_num) hp.pos)
    (theta74_primitive hp)
    (fun _ : S => (1 : ℤ)) (fun s : S => e s.val)
    (by
      rw [Finset.sum_coe_sort S
        (fun s => ((1 : ℤ) : ℂ) * (theta74 (p := p)) ^ (e s))]
      exact hseed) hwcop
  -- 目标频率 Fourier = 共轭和
  have htarget : ReverseDirection.fourier (toCrt74 S)
        (redEquivCrt 3 2 p (δ1, δ2, j))
      = ∑ s ∈ S, ((1 : ℤ) : ℂ)
          * ((theta74 (p := p)) ^ w) ^ (e s) := by
    unfold ReverseDirection.fourier toCrt74
    rw [Finset.sum_image
      (fun x _ y'' _ h => (redEquivCrt 3 2 p).injective h)]
    apply Finset.sum_congr rfl
    intro s _
    rw [productChar_redEquivCrt, ← pow_mul]
    simp only [Int.cast_one, one_mul]
    have hδeq : (δ1, δ2, j)
        = ((w : ZMod (3 ^ 2)) * (y' - y).1,
            (w : ZMod (2 ^ 2)) * (y' - y).2.1,
            (w : ZMod p) * (y' - y).2.2) := by
      rw [hcomp1, hcomp2, hcomp3]
    rw [hδeq, ← theta74_pow_mul_eq_productChar hp w s (y' - y)]
  rw [htarget, ← Finset.sum_coe_sort S
    (fun s => ((1 : ℤ) : ℂ)
      * ((theta74 (p := p)) ^ w) ^ (e s))]
  exact hgal

#check @fourier_eq_zero_of_levels74
#print axioms fourier_eq_zero_of_levels74


set_option maxHeartbeats 800000 in
/-- **both-unmarked 差对矛盾**：mate `Y` 有同片差与跨片差，
横向分量阶皆 `(3^i, 2^j)`、`i ∉ sel₀(S)`、`j ∉ sel₁(S)`
⇒ 矛盾（阶类消失 + DFT + 切片层 `no_both_unmarked70`）。 -/
theorem false_of_both_unmarked_diffs74
    {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hStiles : TilesG S)
    (hcardS : S.card = 3 * p ∨ S.card = 6 * p)
    (hspec : IsSpectralPair S Y)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hiS : i ∉ sel65 (toCrt74 S) 0)
    (hjS : j ∉ sel65 (toCrt74 S) 1)
    (hsame : ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y'
      ∧ addOrderOf (y' - y).1 = 3 ^ i
      ∧ addOrderOf (y' - y).2.1 = 2 ^ j
      ∧ (y' - y).2.2 = 0)
    (hcross : ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y'
      ∧ addOrderOf (y' - y).1 = 3 ^ i
      ∧ addOrderOf (y' - y).2.1 = 2 ^ j
      ∧ addOrderOf (y' - y).2.2 = p) : False := by
  classical
  have hSCM : CM65 (toCrt74 S) :=
    cm65_toCrt74 hp hp2 hp3 hStiles
  obtain ⟨y0, hy0, y0', hy0', hne0, h10, h20, h30⟩ := hsame
  obtain ⟨y1, hy1, y1', hy1', hne1, h11, h21, h31⟩ := hcross
  set δ1 : ZMod (3 ^ 2) := ((3 ^ (2 - i) : ℕ) : ZMod (3 ^ 2))
    with hδ1def
  set δ2 : ZMod (2 ^ 2) := ((2 ^ (2 - j) : ℕ) : ZMod (2 ^ 2))
    with hδ2def
  have hδ1ord : addOrderOf δ1 = 3 ^ i :=
    addOrderOf_natCast_prime_pow_sub (by norm_num) hi2
  have hδ2ord : addOrderOf δ2 = 2 ^ j :=
    addOrderOf_natCast_prime_pow_sub (by norm_num) hj2
  have hfour : ∀ t : ZMod p,
      ReverseDirection.fourier (toCrt74 S)
        (redEquivCrt 3 2 p (δ1, δ2, t)) = 0 := by
    intro t
    by_cases ht : t = 0
    · subst ht
      apply fourier_eq_zero_of_levels74 hp hp2 hp3 hspec
        hy0 hy0' hne0 hi2 hj2 (Nat.zero_le 1) h10 h20
        (by rw [h30]; simp) hδ1ord hδ2ord (by simp)
    · apply fourier_eq_zero_of_levels74 hp hp2 hp3 hspec
        hy1 hy1' hne1 hi2 hj2 (le_refl 1) h11 h21
        (by rw [h31, pow_one]) hδ1ord hδ2ord
        (by rw [addOrderOf_zmod_prime74 hp ht, pow_one])
  have hH : Hfourier74 (sliceH S 0) (δ1, δ2) = 0 :=
    Hfourier74_eq_zero_of_forall74 (δ := (δ1, δ2)) hp hfour 0
  obtain ⟨hCMslice, hsel0, hsel1, -⟩ :=
    slice_layer74 hp hp2 hp3 hSCM hcardS 0
  have hMixed : MixedZero70 (embedH74 (sliceH S 0)) i j := by
    refine ⟨(δ1, δ2, (0 : ZMod (5 ^ 0))), hδ1ord, hδ2ord, ?_⟩
    rw [embedH74, fourier_embedS71, ← hH, Hfourier74]
    apply Finset.sum_congr rfl
    intro t _
    rw [CRTBridge.productChar₂]
  exact no_both_unmarked70 (p := 3) (q := 2) (r := 5)
    (a := 2) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hCMslice hi1 hi2 hj1 hj2
    (by rw [hsel0]; exact hiS) (by rw [hsel1]; exact hjS)
    hMixed

/-- **纯差矛盾（3 轴）**：mate 有纯 3 轴差阶 `3^i`、
`i ∉ sel₀(S)` ⇒ 矛盾（阶类消失给纯频率零点 =
`PureZero S 0 i`）。 -/
theorem false_of_pure_diff_fst74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hspec : IsSpectralPair S Y)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (hiS : i ∉ sel65 (toCrt74 S) 0)
    (hdiff : ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y'
      ∧ addOrderOf (y' - y).1 = 3 ^ i
      ∧ (y' - y).2.1 = 0 ∧ (y' - y).2.2 = 0) : False := by
  classical
  obtain ⟨y, hy, y', hy', hne, h1, h2, h3⟩ := hdiff
  have hi12 : i = 1 ∨ i = 2 := by omega
  set δ1 : ZMod (3 ^ 2) := ((3 ^ (2 - i) : ℕ) : ZMod (3 ^ 2))
    with hδ1def
  have hfour := fourier_eq_zero_of_levels74 (δ1 := δ1) (δ2 := 0) (j := 0) hp hp2 hp3 hspec
    hy hy' hne hi2 (Nat.zero_le 2) (Nat.zero_le 1) h1
    (by rw [h2]; simp) (by rw [h3]; simp)
    (addOrderOf_natCast_prime_pow_sub (by norm_num) hi2)
    (by simp) (by simp)
  apply hiS
  refine mem_sel65.mpr ⟨hi1, by simpa [CRTBox.axes] using hi2,
    ?_⟩
  rw [CRTBox.pureZero_iff, toCrt74, Finset.sum_image
    (fun x _ y'' _ h => (redEquivCrt 3 2 p).injective h)]
  rw [← hfour]
  unfold ReverseDirection.fourier toCrt74
  rw [Finset.sum_image
    (fun x _ y'' _ h => (redEquivCrt 3 2 p).injective h)]
  apply Finset.sum_congr rfl
  intro s _
  rw [productChar_redEquivCrt]
  show _ = ZMod.stdAddChar (s.1 * δ1)
    * ZMod.stdAddChar (s.2.1 * 0)
    * ZMod.stdAddChar (s.2.2 * 0)
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
  rw [stdAddChar_mul_pow74 (Or.inr rfl) hi12 s.1]
  rfl

/-- **纯差矛盾（2 轴）**。 -/
theorem false_of_pure_diff_snd74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hspec : IsSpectralPair S Y)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hjS : j ∉ sel65 (toCrt74 S) 1)
    (hdiff : ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y'
      ∧ (y' - y).1 = 0
      ∧ addOrderOf (y' - y).2.1 = 2 ^ j
      ∧ (y' - y).2.2 = 0) : False := by
  classical
  obtain ⟨y, hy, y', hy', hne, h1, h2, h3⟩ := hdiff
  have hj12 : j = 1 ∨ j = 2 := by omega
  set δ2 : ZMod (2 ^ 2) := ((2 ^ (2 - j) : ℕ) : ZMod (2 ^ 2))
    with hδ2def
  have hfour := fourier_eq_zero_of_levels74 (δ1 := 0) (δ2 := δ2) (j := 0) hp hp2 hp3 hspec
    hy hy' hne (Nat.zero_le 2) hj2 (Nat.zero_le 1)
    (by rw [h1]; simp) h2 (by rw [h3]; simp)
    (by simp)
    (addOrderOf_natCast_prime_pow_sub (by norm_num) hj2)
    (by simp)
  apply hjS
  refine mem_sel65.mpr ⟨hj1, by simpa [CRTBox.axes] using hj2,
    ?_⟩
  rw [CRTBox.pureZero_iff, toCrt74, Finset.sum_image
    (fun x _ y'' _ h => (redEquivCrt 3 2 p).injective h)]
  rw [← hfour]
  unfold ReverseDirection.fourier toCrt74
  rw [Finset.sum_image
    (fun x _ y'' _ h => (redEquivCrt 3 2 p).injective h)]
  apply Finset.sum_congr rfl
  intro s _
  rw [productChar_redEquivCrt]
  show _ = ZMod.stdAddChar (s.1 * 0)
    * ZMod.stdAddChar (s.2.1 * δ2)
    * ZMod.stdAddChar (s.2.2 * 0)
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul,
    mul_one]
  rw [stdAddChar_mul_pow74 (Or.inl rfl) hj12 s.2.1]
  rfl

#check @false_of_both_unmarked_diffs74
#print axioms false_of_both_unmarked_diffs74
#print axioms false_of_pure_diff_fst74
#print axioms false_of_pure_diff_snd74


/-! ## §6 selected digit 参数化与反射

mate `Y`（CM，sel 横向 `(e', f')`）的点由 selected
digits `(d₃, d₂, j)` 参数化（`selTuple65_bijective`）；
未选 digit 函数 `α, β` 的约束由纯差/both-unmarked
consumer 与切片 PureZero 给出，反射 `e' = 3 - e`
（及 card `6p` 时 `f' = 3 - f`）由此闭合。 -/

theorem digitAt65_one74 {s : ℕ} (x : ZMod (s ^ 2)) :
    digitAt65 1 x = x.val % s := by
  simp [digitAt65]

theorem digitAt65_two74 {s : ℕ} (x : ZMod (s ^ 2)) :
    digitAt65 2 x = x.val / s % s := by
  simp [digitAt65]

theorem digitAt65_lt74 {s : ℕ} [NeZero s] (α : ℕ)
    (x : ZMod (s ^ 2)) : digitAt65 α x < s := by
  unfold digitAt65
  exact Nat.mod_lt _ (NeZero.pos s)

/-- 两位 digit 重构 `val`。 -/
theorem val_eq_digits74 {s : ℕ} [NeZero s] (hs : 0 < s)
    (x : ZMod (s ^ 2)) :
    x.val = digitAt65 1 x + s * digitAt65 2 x := by
  have hval : x.val < s ^ 2 := ZMod.val_lt x
  have hdiv : x.val / s < s := by
    rw [Nat.div_lt_iff_lt_mul hs]
    nlinarith [hval]
  rw [digitAt65_one74, digitAt65_two74,
    Nat.mod_eq_of_lt hdiv]
  have h := Nat.div_add_mod x.val s
  omega

theorem eq_of_digits74 {s : ℕ} [NeZero s] (hs : 0 < s)
    {x x' : ZMod (s ^ 2)}
    (h1 : digitAt65 1 x = digitAt65 1 x')
    (h2 : digitAt65 2 x = digitAt65 2 x') : x = x' := by
  apply ZMod.val_injective
  rw [val_eq_digits74 hs x, val_eq_digits74 hs x', h1, h2]

/-- `s • x` 只看低位 digit。 -/
theorem smul_eq_digit_one74 {s : ℕ} [NeZero s] (hs : 0 < s)
    (x : ZMod (s ^ 2)) :
    s • x = ((s * digitAt65 1 x : ℕ) : ZMod (s ^ 2)) := by
  have h1 : s • x = ((s * x.val : ℕ) : ZMod (s ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [h1]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  rw [val_eq_digits74 hs x]
  have h2 : s * (digitAt65 1 x + s * digitAt65 2 x)
      = s * digitAt65 1 x + s ^ 2 * digitAt65 2 x := by ring
  rw [h2]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

/-- 低位 digit 不同 ⇒ 差阶 `s^2`。 -/
theorem order_of_digit_one_ne74 {s : ℕ} (hs : s.Prime)
    {x x' : ZMod (s ^ 2)}
    (h : digitAt65 1 x ≠ digitAt65 1 x') :
    addOrderOf (x' - x) = s ^ 2 := by
  haveI : NeZero s := ⟨hs.ne_zero⟩
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  have hdvd : addOrderOf (x' - x) ∣ s ^ 2 := by
    have h1 := addOrderOf_dvd_card (G := ZMod (s ^ 2))
      (x := x' - x)
    rwa [ZMod.card] at h1
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hs).mp hdvd
  interval_cases k
  · exfalso
    have h0 : x' - x = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hk)
    have hxx : x' = x := sub_eq_zero.mp h0
    exact h (by rw [hxx])
  · exfalso
    have hsmul : s • (x' - x) = 0 := by
      apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      rw [hk, pow_one]
    rw [smul_sub, smul_eq_digit_one74 hs.pos,
      smul_eq_digit_one74 hs.pos] at hsmul
    have hcast : ((s * digitAt65 1 x' : ℕ) : ZMod (s ^ 2))
        = ((s * digitAt65 1 x : ℕ) : ZMod (s ^ 2)) :=
      sub_eq_zero.mp hsmul
    have hval1 : ((((s * digitAt65 1 x' : ℕ)) : ZMod (s ^ 2))).val
        = s * digitAt65 1 x' := by
      apply ZMod.val_natCast_of_lt
      have h1 : digitAt65 1 x' < s := digitAt65_lt74 1 x'
      nlinarith [h1, hs.pos]
    have hval2 : ((((s * digitAt65 1 x : ℕ)) : ZMod (s ^ 2))).val
        = s * digitAt65 1 x := by
      apply ZMod.val_natCast_of_lt
      have h1 : digitAt65 1 x < s := digitAt65_lt74 1 x
      nlinarith [h1, hs.pos]
    have heq : s * digitAt65 1 x' = s * digitAt65 1 x := by
      rw [← hval1, ← hval2, hcast]
    exact h (Nat.mul_left_cancel hs.pos heq).symm
  · exact hk

/-- 低位 digit 相同、高位不同 ⇒ 差阶 `s`。 -/
theorem order_of_digit_eq_ne74 {s : ℕ} (hs : s.Prime)
    {x x' : ZMod (s ^ 2)}
    (h1 : digitAt65 1 x = digitAt65 1 x')
    (h2 : digitAt65 2 x ≠ digitAt65 2 x') :
    addOrderOf (x' - x) = s ^ 1 := by
  haveI : NeZero s := ⟨hs.ne_zero⟩
  have hsmul : s • (x' - x) = 0 := by
    rw [smul_sub, smul_eq_digit_one74 hs.pos,
      smul_eq_digit_one74 hs.pos, h1, sub_self]
  have hdvd : addOrderOf (x' - x) ∣ s :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hsmul
  rcases (Nat.dvd_prime hs).mp hdvd with h | h
  · exfalso
    have h0 : x' - x = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp h
    have hxx : x' = x := sub_eq_zero.mp h0
    exact h2 (by rw [hxx])
  · rw [h, pow_one]

#check @order_of_digit_one_ne74
#print axioms order_of_digit_one_ne74
#print axioms order_of_digit_eq_ne74


/-- card `6p` selected digit 参数化：`Y` 点由
`(d₃, d₂, j) ∈ Fin 3 × Fin 2 × ZMod p` 唯一给出。 -/
theorem exists_param6_74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    {e' f' : ℕ}
    (hsel0 : sel65 (toCrt74 Y) 0 = {e'})
    (hsel1 : sel65 (toCrt74 Y) 1 = {f'})
    (hsel2 : sel65 (toCrt74 Y) 2 = {1}) :
    ∃ P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p,
      (∀ d3 d2 j, P d3 d2 j ∈ Y
        ∧ digitAt65 e' (P d3 d2 j).1 = d3.val
        ∧ digitAt65 f' (P d3 d2 j).2.1 = d2.val
        ∧ (P d3 d2 j).2.2 = j)
      ∧ ∀ y ∈ Y, y = P ⟨digitAt65 e' y.1,
            digitAt65_lt74 e' y.1⟩
          ⟨digitAt65 f' y.2.1, digitAt65_lt74 f' y.2.1⟩
          y.2.2 := by
  classical
  have hbij := selTuple65_bijective (p := 3) (q := 2) (r := p)
    (a := 2) (b := 2) (c := 1) (by norm_num) (by norm_num)
    hp hYCM
  have hex : ∀ d3 : Fin 3, ∀ d2 : Fin 2, ∀ j : ZMod p,
      ∃ y : Red 3 2 p, y ∈ Y
        ∧ digitAt65 e' y.1 = d3.val
        ∧ digitAt65 f' y.2.1 = d2.val
        ∧ y.2.2 = j := by
    intro d3 d2 j
    obtain ⟨x, hx⟩ := hbij.2
      (fun _ => d3, fun _ => d2,
        fun _ => ⟨j.val, ZMod.val_lt j⟩)
    obtain ⟨y, hyY, hyx⟩ := Finset.mem_image.mp x.property
    refine ⟨y, hyY, ?_, ?_, ?_⟩
    · have hcomp := congrFun (congrArg Prod.fst hx)
        ⟨e', by rw [hsel0]; exact Finset.mem_singleton_self e'⟩
      simp only [selTuple65] at hcomp
      rw [← hyx] at hcomp
      exact congrArg Fin.val hcomp
    · have hcomp := congrFun (congrArg Prod.fst
        (congrArg Prod.snd hx))
        ⟨f', by rw [hsel1]; exact Finset.mem_singleton_self f'⟩
      simp only [selTuple65] at hcomp
      rw [← hyx] at hcomp
      exact congrArg Fin.val hcomp
    · have hcomp := congrFun (congrArg Prod.snd
        (congrArg Prod.snd hx))
        ⟨1, by rw [hsel2]; exact Finset.mem_singleton_self 1⟩
      simp only [selTuple65] at hcomp
      rw [← hyx] at hcomp
      have hdig : digitAt65 1 (redEquivCrt 3 2 p y).2.2
          = j.val := congrArg Fin.val hcomp
      rw [digitAt65_one_redEquiv74] at hdig
      exact ZMod.val_injective (n := p) hdig
  choose P hP using hex
  refine ⟨P, hP, ?_⟩
  intro y hyY
  set d3 : Fin 3 := ⟨digitAt65 e' y.1, digitAt65_lt74 e' y.1⟩
  set d2 : Fin 2 := ⟨digitAt65 f' y.2.1,
    digitAt65_lt74 f' y.2.1⟩
  obtain ⟨hPY, hd3, hd2, hj⟩ := hP d3 d2 y.2.2
  -- selTuple 单射 ⇒ P tuple = y
  have htuple : selTuple65 (toCrt74 Y)
        (redEquivCrt 3 2 p (P d3 d2 y.2.2))
      = selTuple65 (toCrt74 Y) (redEquivCrt 3 2 p y) := by
    unfold selTuple65
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext α
      have hα : α.val = e' := by
        have h : α.val ∈ ({e'} : Finset ℕ) := by
          rw [← hsel0]; exact α.property
        exact Finset.mem_singleton.mp h
      apply Fin.ext
      simp only []
      rw [hα]
      have h1 : (redEquivCrt 3 2 p (P d3 d2 y.2.2)).1
          = (P d3 d2 y.2.2).1 := rfl
      have h2 : (redEquivCrt 3 2 p y).1 = y.1 := rfl
      rw [h1, h2, hd3]
    · funext β
      have hβ : β.val = f' := by
        have h : β.val ∈ ({f'} : Finset ℕ) := by
          rw [← hsel1]; exact β.property
        exact Finset.mem_singleton.mp h
      apply Fin.ext
      simp only []
      rw [hβ]
      have h1 : (redEquivCrt 3 2 p (P d3 d2 y.2.2)).2.1
          = (P d3 d2 y.2.2).2.1 := rfl
      have h2 : (redEquivCrt 3 2 p y).2.1 = y.2.1 := rfl
      rw [h1, h2, hd2]
    · funext γ
      have hγ : γ.val = 1 := by
        have h : γ.val ∈ ({1} : Finset ℕ) := by
          rw [← hsel2]; exact γ.property
        exact Finset.mem_singleton.mp h
      apply Fin.ext
      simp only []
      rw [hγ, digitAt65_one_redEquiv74,
        digitAt65_one_redEquiv74, hj]
  have hinj := hbij.1 (a₁ := ⟨redEquivCrt 3 2 p (P d3 d2 y.2.2),
      Finset.mem_image.mpr ⟨P d3 d2 y.2.2, hPY, rfl⟩⟩)
    (a₂ := ⟨redEquivCrt 3 2 p y,
      Finset.mem_image.mpr ⟨y, hyY, rfl⟩⟩) htuple
  have heq : redEquivCrt 3 2 p (P d3 d2 y.2.2)
      = redEquivCrt 3 2 p y := congrArg Subtype.val hinj
  exact ((redEquivCrt 3 2 p).injective heq).symm

/-- card `3p` selected digit 参数化：`Y` 点由
`(d₃, j) ∈ Fin 3 × ZMod p` 唯一给出。 -/
theorem exists_param3_74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    {e' : ℕ}
    (hsel0 : sel65 (toCrt74 Y) 0 = {e'})
    (hsel1 : sel65 (toCrt74 Y) 1 = ∅)
    (hsel2 : sel65 (toCrt74 Y) 2 = {1}) :
    ∃ P : Fin 3 → ZMod p → Red 3 2 p,
      (∀ d3 j, P d3 j ∈ Y
        ∧ digitAt65 e' (P d3 j).1 = d3.val
        ∧ (P d3 j).2.2 = j)
      ∧ ∀ y ∈ Y, y = P ⟨digitAt65 e' y.1,
            digitAt65_lt74 e' y.1⟩ y.2.2 := by
  classical
  have hbij := selTuple65_bijective (p := 3) (q := 2) (r := p)
    (a := 2) (b := 2) (c := 1) (by norm_num) (by norm_num)
    hp hYCM
  have hex : ∀ d3 : Fin 3, ∀ j : ZMod p,
      ∃ y : Red 3 2 p, y ∈ Y
        ∧ digitAt65 e' y.1 = d3.val
        ∧ y.2.2 = j := by
    intro d3 j
    obtain ⟨x, hx⟩ := hbij.2
      (fun _ => d3, fun β => absurd β.property
          (by simp [hsel1]),
        fun _ => ⟨j.val, ZMod.val_lt j⟩)
    obtain ⟨y, hyY, hyx⟩ := Finset.mem_image.mp x.property
    refine ⟨y, hyY, ?_, ?_⟩
    · have hcomp := congrFun (congrArg Prod.fst hx)
        ⟨e', by rw [hsel0]; exact Finset.mem_singleton_self e'⟩
      simp only [selTuple65] at hcomp
      rw [← hyx] at hcomp
      exact congrArg Fin.val hcomp
    · have hcomp := congrFun (congrArg Prod.snd
        (congrArg Prod.snd hx))
        ⟨1, by rw [hsel2]; exact Finset.mem_singleton_self 1⟩
      simp only [selTuple65] at hcomp
      rw [← hyx] at hcomp
      have hdig : digitAt65 1 (redEquivCrt 3 2 p y).2.2
          = j.val := congrArg Fin.val hcomp
      rw [digitAt65_one_redEquiv74] at hdig
      exact ZMod.val_injective (n := p) hdig
  choose P hP using hex
  refine ⟨P, hP, ?_⟩
  intro y hyY
  set d3 : Fin 3 := ⟨digitAt65 e' y.1, digitAt65_lt74 e' y.1⟩
  obtain ⟨hPY, hd3, hj⟩ := hP d3 y.2.2
  have htuple : selTuple65 (toCrt74 Y)
        (redEquivCrt 3 2 p (P d3 y.2.2))
      = selTuple65 (toCrt74 Y) (redEquivCrt 3 2 p y) := by
    unfold selTuple65
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext α
      have hα : α.val = e' := by
        have h : α.val ∈ ({e'} : Finset ℕ) := by
          rw [← hsel0]; exact α.property
        exact Finset.mem_singleton.mp h
      apply Fin.ext
      simp only []
      rw [hα]
      have h1 : (redEquivCrt 3 2 p (P d3 y.2.2)).1
          = (P d3 y.2.2).1 := rfl
      have h2 : (redEquivCrt 3 2 p y).1 = y.1 := rfl
      rw [h1, h2, hd3]
    · funext β
      exact absurd β.property
        (by simp [hsel1])
    · funext γ
      have hγ : γ.val = 1 := by
        have h : γ.val ∈ ({1} : Finset ℕ) := by
          rw [← hsel2]; exact γ.property
        exact Finset.mem_singleton.mp h
      apply Fin.ext
      simp only []
      rw [hγ, digitAt65_one_redEquiv74,
        digitAt65_one_redEquiv74, hj]
  have hinj := hbij.1 (a₁ := ⟨redEquivCrt 3 2 p (P d3 y.2.2),
      Finset.mem_image.mpr ⟨P d3 y.2.2, hPY, rfl⟩⟩)
    (a₂ := ⟨redEquivCrt 3 2 p y,
      Finset.mem_image.mpr ⟨y, hyY, rfl⟩⟩) htuple
  have heq : redEquivCrt 3 2 p (P d3 y.2.2)
      = redEquivCrt 3 2 p y := congrArg Subtype.val hinj
  exact ((redEquivCrt 3 2 p).injective heq).symm

#check @exists_param6_74
#print axioms exists_param6_74
#print axioms exists_param3_74


/-- 分圆整除 ⇒ 系数沿 `s^t` 步长恒定（child count 等式，
仿 PureListReflection `child_card_eq_of_pureMark` 的系数抽取）。 -/
theorem coeff_eq_of_cyclotomic_prime_pow_dvd74
    {s t : ℕ} (hs : s.Prime) {P : Polynomial ℚ}
    (hdvd : Polynomial.cyclotomic (s ^ (t + 1)) ℚ ∣ P)
    (hdeg : P.natDegree ≤ s ^ (t + 1) - 1)
    {L u : ℕ} (hL : L < s ^ t) (hu : u < s) :
    P.coeff (L + u * s ^ t) = P.coeff L := by
  classical
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hs] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have hchild : ∀ v < s, P.coeff (L + v * s ^ t)
      = Q.coeff L := by
    intro v hv
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp [hQ]
    · have hΦdeg : (∑ w ∈ Finset.range s,
            (Polynomial.X ^ s ^ t : Polynomial ℚ) ^ w).natDegree
          = s ^ t * (s - 1) := by
        rw [← Polynomial.cyclotomic_prime_pow_eq_geom_sum hs,
          Polynomial.natDegree_cyclotomic,
          Nat.totient_prime_pow hs (by omega)]
        congr 2
      have hΦ0 : (∑ w ∈ Finset.range s,
            (Polynomial.X ^ s ^ t : Polynomial ℚ) ^ w) ≠ 0 := by
        rw [← Polynomial.cyclotomic_prime_pow_eq_geom_sum hs]
        exact (Polynomial.cyclotomic.monic _ ℚ).ne_zero
      have hdegQ : Q.natDegree < s ^ t := by
        have hmul := Polynomial.natDegree_mul hΦ0 hQ0
        rw [← hQ, hΦdeg] at hmul
        have hpow : s ^ (t + 1) = s * s ^ t := by
          rw [pow_succ]; ring
        have hsplit : s ^ t * (s - 1) + s ^ t = s * s ^ t := by
          calc s ^ t * (s - 1) + s ^ t
              = s ^ t * ((s - 1) + 1) := by ring
            _ = s ^ t * s := by
                rw [Nat.sub_add_cancel hs.one_le]
            _ = s * s ^ t := by ring
        have hpos : 0 < s ^ (t + 1) := pow_pos hs.pos _
        omega
      rw [hQ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single (v * s ^ t)]
      · have hcoeff : (∑ w ∈ Finset.range s,
              (Polynomial.X ^ s ^ t : Polynomial ℚ) ^ w).coeff
              (v * s ^ t) = 1 := by
          rw [Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single v]
          · simp only [← pow_mul, Polynomial.coeff_X_pow]
            exact if_pos (mul_comm v (s ^ t))
          · intro w hw hwv
            rw [Finset.mem_range] at hw
            simp only [← pow_mul, Polynomial.coeff_X_pow]
            rw [if_neg]
            intro h
            apply hwv
            have hpos : 0 < s ^ t := pow_pos hs.pos t
            have : w * s ^ t = v * s ^ t := by
              calc w * s ^ t = s ^ t * w := mul_comm _ _
                _ = v * s ^ t := h.symm
            exact Nat.mul_right_cancel hpos this
          · intro hmem
            rw [Finset.mem_range] at hmem
            omega
        rw [hcoeff, one_mul]
        congr 1
        omega
      · intro a ha hane
        rw [Finset.mem_range] at ha
        by_cases hΦa : (∑ w ∈ Finset.range s,
              (Polynomial.X ^ s ^ t : Polynomial ℚ) ^ w).coeff
              a = 0
        · rw [hΦa, zero_mul]
        · have hex : ∃ w < s, a = w * s ^ t := by
            by_contra hcon
            apply hΦa
            rw [Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro w hw
            rw [Finset.mem_range] at hw
            simp only [← pow_mul, Polynomial.coeff_X_pow]
            rw [if_neg]
            intro h
            exact hcon ⟨w, hw, by rw [h, mul_comm]⟩
          obtain ⟨w, hw, rfl⟩ := hex
          have hwv : w ≠ v := by
            intro he
            apply hane
            rw [he]
          rcases lt_or_gt_of_ne hwv with hlt | hgt
          · have hidx : s ^ t
                ≤ L + v * s ^ t - w * s ^ t := by
              have hle : (w + 1) * s ^ t ≤ v * s ^ t :=
                Nat.mul_le_mul_right _ hlt
              have hexp : (w + 1) * s ^ t
                  = w * s ^ t + s ^ t := by ring
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le hdegQ hidx), mul_zero]
          · exfalso
            have hle : (v + 1) * s ^ t ≤ w * s ^ t :=
              Nat.mul_le_mul_right _ hgt
            have hexp : (v + 1) * s ^ t
                = v * s ^ t + s ^ t := by ring
            omega
      · intro hmem
        rw [Finset.mem_range] at hmem
        have hpos : 0 < s ^ t := pow_pos hs.pos t
        nlinarith [hmem, hL, hv, hpos]
  have e1 := hchild u hu
  have e2 := hchild 0 hs.pos
  simp only [zero_mul, add_zero] at e2
  rw [e1, e2]

#check @coeff_eq_of_cyclotomic_prime_pow_dvd74
#print axioms coeff_eq_of_cyclotomic_prime_pow_dvd74


/-- 切片点参数化表示（card `6p`）。 -/
theorem mem_sliceH_param6_74 {Y : Finset (Red 3 2 p)}
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    {e' f' : ℕ}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 e' (P d3 d2 j).1 = d3.val
      ∧ digitAt65 f' (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 e' y.1,
          digitAt65_lt74 e' y.1⟩
        ⟨digitAt65 f' y.2.1, digitAt65_lt74 f' y.2.1⟩
        y.2.2)
    (j : ZMod p)
    {t : ZMod (3 ^ 2) × ZMod (2 ^ 2)} :
    t ∈ sliceH Y j
      ↔ ∃ d3 d2, t = ((P d3 d2 j).1, (P d3 d2 j).2.1) := by
  constructor
  · intro ht
    rw [sliceH, Finset.mem_image] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    rw [Finset.mem_filter] at hy
    obtain ⟨hyY, hyj⟩ := hy
    refine ⟨⟨digitAt65 e' y.1, digitAt65_lt74 e' y.1⟩,
      ⟨digitAt65 f' y.2.1, digitAt65_lt74 f' y.2.1⟩, ?_⟩
    have hyrep := hrep y hyY
    rw [hyj] at hyrep
    rw [← hyrep]
  · rintro ⟨d3, d2, rfl⟩
    rw [sliceH, Finset.mem_image]
    exact ⟨P d3 d2 j,
      Finset.mem_filter.mpr ⟨(hP d3 d2 j).1, (hP d3 d2 j).2.2.2⟩,
      rfl⟩

/-- `count70` 在 dummy 嵌入上 = 切片过滤计数。 -/
theorem count70_embedH74
    (T : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)))
    (i' j' : ℕ) (A : Fin (3 ^ (i' + 1))) (B : Fin (2 ^ (j' + 1))) :
    count70 (embedH74 T) i' j' A B
      = (T.filter (fun t => pref70 (s := 3) (e := 2) (i' + 1) t.1 = A
          ∧ pref70 (s := 2) (e := 2) (j' + 1) t.2 = B)).card := by
  classical
  have hembed : embedH74 T
      = T.image (embedS71 (p := 3) (q := 2) (a := 2) (b := 2) 5) :=
    rfl
  rw [count70, hembed, Finset.filter_image,
    Finset.card_image_of_injective _
      (embedS71_injective (p := 3) (q := 2) (a := 2) (b := 2) 5)]
  congr 1

/-- PureZero（3 轴 level 2）⇒ `α` 行计数恒定。 -/
theorem alpha_count_eq74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    (hcardY : Y.card = 3 * p ∨ Y.card = 6 * p)
    (hsel0 : sel65 (toCrt74 Y) 0 = {2})
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    {f' : ℕ}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 2 (P d3 d2 j).1 = d3.val
      ∧ digitAt65 f' (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 2 y.1,
          digitAt65_lt74 2 y.1⟩
        ⟨digitAt65 f' y.2.1, digitAt65_lt74 f' y.2.1⟩
        y.2.2)
    (j : ZMod p) (a d3 d3' : Fin 3) :
    (Finset.univ.filter (fun d2 : Fin 2 =>
        digitAt65 1 (P d3 d2 j).1 = a.val)).card
      = (Finset.univ.filter (fun d2 : Fin 2 =>
          digitAt65 1 (P d3' d2 j).1 = a.val)).card := by
  classical
  set T := sliceH Y j with hTdef
  set P0 : Polynomial ℚ := ∑ t ∈ T, Polynomial.X ^ t.1.val
    with hP0def
  have h2mem : (2 : ℕ) ∈ sel65 (toCrt74 Y) 0 := by
    rw [hsel0]; exact Finset.mem_singleton_self 2
  have hpure : CRTBox.PureZero (embedH74 T) 0 2 :=
    pureZero_embedH74_slice_fst74 hp hp2 hp3 hYCM hcardY
      h2mem j
  rw [pureZero_embedH74_fst] at hpure
  have hdvd : Polynomial.cyclotomic (3 ^ (1 + 1)) ℚ ∣ P0 := by
    have hζ : IsPrimitiveRoot
        (ZMod.stdAddChar (1 : ZMod (3 ^ 2))) (3 ^ 2) := by
      have e1 : (1 : ZMod (3 ^ 2)) = ((1 : ℤ) : ZMod (3 ^ 2)) := by
        simp
      rw [e1, ZMod.stdAddChar_coe]
      simpa using Complex.isPrimitiveRoot_exp 9 (by norm_num)
    have hP0eval : Polynomial.aeval
        (ZMod.stdAddChar (1 : ZMod (3 ^ 2))) P0 = 0 := by
      rw [hP0def, map_sum]
      rw [← hpure]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_pow, Polynomial.aeval_X]
      rw [show ((t.1.val : ℕ) : ZMod (3 ^ 2))
          = t.1.val • (1 : ZMod (3 ^ 2)) by simp,
        AddChar.map_nsmul_eq_pow]
    have hmin := minpoly.dvd_iff.mpr hP0eval
    rwa [← Polynomial.cyclotomic_eq_minpoly_rat hζ
      (by norm_num)] at hmin
  have hdeg : P0.natDegree ≤ 3 ^ (1 + 1) - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro t _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X,
      mul_one]
    have hval : t.1.val < 3 ^ 2 := ZMod.val_lt t.1
    norm_num at hval ⊢
    omega
  have hcoeff : ∀ dd : Fin 3,
      P0.coeff (a.val + dd.val * 3 ^ 1)
        = ((Finset.univ.filter (fun d2 : Fin 2 =>
            digitAt65 1 (P dd d2 j).1 = a.val)).card : ℚ) := by
    intro dd
    rw [hP0def, Polynomial.finsetSum_coeff]
    have hsum : (∑ t ∈ T,
          (Polynomial.X ^ t.1.val : Polynomial ℚ).coeff
            (a.val + dd.val * 3 ^ 1))
        = ((T.filter (fun t =>
            t.1.val = a.val + dd.val * 3)).card : ℚ) := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro t _
      rw [Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · norm_num
      · omega
      · omega
      · norm_num
    rw [hsum]
    congr 1
    apply Finset.card_bij
      (fun t _ => ⟨digitAt65 f' t.2,
        digitAt65_lt74 f' t.2⟩)
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨htT, htval⟩ := ht
      rw [hTdef, mem_sliceH_param6_74 hP hrep] at htT
      obtain ⟨e3, e2, rfl⟩ := htT
      change (P e3 e2 j).1.val = a.val + dd.val * 3 at htval
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdig2 : digitAt65 2 (P e3 e2 j).1 = e3.val :=
        (hP e3 e2 j).2.1
      have hvaleq : (P e3 e2 j).1.val
          = digitAt65 1 (P e3 e2 j).1 + 3 * e3.val := by
        have h := val_eq_digits74 (s := 3) (by norm_num)
          (P e3 e2 j).1
        rw [hdig2] at h
        omega
      have he3 : e3 = dd := by
        apply Fin.ext
        have hαlt : digitAt65 1 (P e3 e2 j).1 < 3 :=
          digitAt65_lt74 1 _
        omega
      have he3val : e3.val = dd.val := congrArg Fin.val he3
      have hα : digitAt65 1 (P e3 e2 j).1 = a.val := by
        have hαlt : digitAt65 1 (P e3 e2 j).1 < 3 :=
          digitAt65_lt74 1 _
        omega
      have hd2eq : (⟨digitAt65 f' (P e3 e2 j).2.1,
            digitAt65_lt74 f' (P e3 e2 j).2.1⟩ : Fin 2) = e2 := by
        apply Fin.ext
        exact (hP e3 e2 j).2.2.1
      rw [hd2eq, ← he3]
      exact hα
    · intro t ht t' ht' heq
      rw [Finset.mem_filter] at ht ht'
      obtain ⟨htT, htval⟩ := ht
      obtain ⟨htT', htval'⟩ := ht'
      rw [hTdef, mem_sliceH_param6_74 hP hrep] at htT htT'
      obtain ⟨e3, e2, rfl⟩ := htT
      obtain ⟨e3', e2', rfl⟩ := htT'
      change (P e3 e2 j).1.val = a.val + dd.val * 3 at htval
      change (P e3' e2' j).1.val = a.val + dd.val * 3 at htval'
      have hdig2 : digitAt65 2 (P e3 e2 j).1 = e3.val :=
        (hP e3 e2 j).2.1
      have hdig2' : digitAt65 2 (P e3' e2' j).1 = e3'.val :=
        (hP e3' e2' j).2.1
      have hvaleq : (P e3 e2 j).1.val
          = digitAt65 1 (P e3 e2 j).1 + 3 * e3.val := by
        have h := val_eq_digits74 (s := 3) (by norm_num)
          (P e3 e2 j).1
        rw [hdig2] at h
        omega
      have hvaleq' : (P e3' e2' j).1.val
          = digitAt65 1 (P e3' e2' j).1 + 3 * e3'.val := by
        have h := val_eq_digits74 (s := 3) (by norm_num)
          (P e3' e2' j).1
        rw [hdig2'] at h
        omega
      have he3 : e3 = dd := by
        apply Fin.ext
        have hαlt : digitAt65 1 (P e3 e2 j).1 < 3 :=
          digitAt65_lt74 1 _
        omega
      have he3' : e3' = dd := by
        apply Fin.ext
        have hαlt : digitAt65 1 (P e3' e2' j).1 < 3 :=
          digitAt65_lt74 1 _
        omega
      rw [he3, he3'] at heq
      have he2 : e2 = e2' := by
        have h1 : (⟨digitAt65 f' (P dd e2 j).2.1,
              digitAt65_lt74 f' (P dd e2 j).2.1⟩ : Fin 2)
            = e2 := Fin.ext (hP dd e2 j).2.2.1
        have h2 : (⟨digitAt65 f' (P dd e2' j).2.1,
              digitAt65_lt74 f' (P dd e2' j).2.1⟩ : Fin 2)
            = e2' := Fin.ext (hP dd e2' j).2.2.1
        rw [h1, h2] at heq
        exact heq
      subst he2
      rw [he3, he3']
    · intro d2 hd2
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hd2
      refine ⟨((P dd d2 j).1, (P dd d2 j).2.1), ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · rw [hTdef, mem_sliceH_param6_74 hP hrep]
          exact ⟨dd, d2, rfl⟩
        · have hdig2 : digitAt65 2 (P dd d2 j).1 = dd.val :=
            (hP dd d2 j).2.1
          have h := val_eq_digits74 (s := 3) (by norm_num)
            (P dd d2 j).1
          rw [hdig2, hd2] at h
          change (P dd d2 j).1.val = a.val + dd.val * 3
          omega
      · apply Fin.ext
        exact (hP dd d2 j).2.2.1
  have heq := coeff_eq_of_cyclotomic_prime_pow_dvd74
    (s := 3) (t := 1) (by norm_num) hdvd hdeg
    (L := a.val) (u := d3.val) (by simpa using a.isLt)
    d3.isLt
  have heq' := coeff_eq_of_cyclotomic_prime_pow_dvd74
    (s := 3) (t := 1) (by norm_num) hdvd hdeg
    (L := a.val) (u := d3'.val) (by simpa using a.isLt)
    d3'.isLt
  rw [hcoeff d3] at heq
  rw [hcoeff d3'] at heq'
  have hcast : ((Finset.univ.filter (fun d2 : Fin 2 =>
        digitAt65 1 (P d3 d2 j).1 = a.val)).card : ℚ)
      = ((Finset.univ.filter (fun d2 : Fin 2 =>
          digitAt65 1 (P d3' d2 j).1 = a.val)).card : ℚ) :=
    heq.trans heq'.symm
  exact_mod_cast hcast

#check @alpha_count_eq74
#print axioms alpha_count_eq74

/-- PureZero（2 轴 level 2）⇒ `β` 列计数恒定。 -/
theorem beta_count_eq74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    (hcardY : Y.card = 3 * p ∨ Y.card = 6 * p)
    (hsel1 : sel65 (toCrt74 Y) 1 = {2})
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    {e' : ℕ}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 e' (P d3 d2 j).1 = d3.val
      ∧ digitAt65 2 (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 e' y.1,
          digitAt65_lt74 e' y.1⟩
        ⟨digitAt65 2 y.2.1, digitAt65_lt74 2 y.2.1⟩
        y.2.2)
    (j : ZMod p) (b : Fin 2) (d2 d2' : Fin 2) :
    (Finset.univ.filter (fun d3 : Fin 3 =>
        digitAt65 1 (P d3 d2 j).2.1 = b.val)).card
      = (Finset.univ.filter (fun d3 : Fin 3 =>
          digitAt65 1 (P d3 d2' j).2.1 = b.val)).card := by
  classical
  set T := sliceH Y j with hTdef
  set P0 : Polynomial ℚ := ∑ t ∈ T, Polynomial.X ^ t.2.val
    with hP0def
  have h2mem : (2 : ℕ) ∈ sel65 (toCrt74 Y) 1 := by
    rw [hsel1]; exact Finset.mem_singleton_self 2
  have hpure : CRTBox.PureZero (embedH74 T) 1 2 :=
    pureZero_embedH74_slice_snd74 hp hp2 hp3 hYCM hcardY
      h2mem j
  rw [pureZero_embedH74_snd] at hpure
  have hdvd : Polynomial.cyclotomic (2 ^ (1 + 1)) ℚ ∣ P0 := by
    have hζ : IsPrimitiveRoot
        (ZMod.stdAddChar (1 : ZMod (2 ^ 2))) (2 ^ 2) := by
      have e1 : (1 : ZMod (2 ^ 2)) = ((1 : ℤ) : ZMod (2 ^ 2)) := by
        simp
      rw [e1, ZMod.stdAddChar_coe]
      simpa using Complex.isPrimitiveRoot_exp 4 (by norm_num)
    have hP0eval : Polynomial.aeval
        (ZMod.stdAddChar (1 : ZMod (2 ^ 2))) P0 = 0 := by
      rw [hP0def, map_sum]
      rw [← hpure]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_pow, Polynomial.aeval_X]
      rw [show ((t.2.val : ℕ) : ZMod (2 ^ 2))
          = t.2.val • (1 : ZMod (2 ^ 2)) by simp,
        AddChar.map_nsmul_eq_pow]
    have hmin := minpoly.dvd_iff.mpr hP0eval
    rwa [← Polynomial.cyclotomic_eq_minpoly_rat hζ
      (by norm_num)] at hmin
  have hdeg : P0.natDegree ≤ 2 ^ (1 + 1) - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro t _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X,
      mul_one]
    have hval : t.2.val < 2 ^ 2 := ZMod.val_lt t.2
    norm_num at hval ⊢
    omega
  have hcoeff : ∀ dd : Fin 2,
      P0.coeff (b.val + dd.val * 2 ^ 1)
        = ((Finset.univ.filter (fun d3 : Fin 3 =>
            digitAt65 1 (P d3 dd j).2.1 = b.val)).card : ℚ) := by
    intro dd
    rw [hP0def, Polynomial.finsetSum_coeff]
    have hsum : (∑ t ∈ T,
          (Polynomial.X ^ t.2.val : Polynomial ℚ).coeff
            (b.val + dd.val * 2 ^ 1))
        = ((T.filter (fun t =>
            t.2.val = b.val + dd.val * 2)).card : ℚ) := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro t _
      rw [Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · norm_num
      · omega
      · omega
      · norm_num
    rw [hsum]
    congr 1
    apply Finset.card_bij
      (fun t _ => ⟨digitAt65 e' t.1,
        digitAt65_lt74 e' t.1⟩)
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨htT, htval⟩ := ht
      rw [hTdef, mem_sliceH_param6_74 hP hrep] at htT
      obtain ⟨e3, e2, rfl⟩ := htT
      change (P e3 e2 j).2.1.val = b.val + dd.val * 2 at htval
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdig2 : digitAt65 2 (P e3 e2 j).2.1 = e2.val :=
        (hP e3 e2 j).2.2.1
      have hvaleq : (P e3 e2 j).2.1.val
          = digitAt65 1 (P e3 e2 j).2.1 + 2 * e2.val := by
        have h := val_eq_digits74 (s := 2) (by norm_num)
          (P e3 e2 j).2.1
        rw [hdig2] at h
        omega
      have he2 : e2 = dd := by
        apply Fin.ext
        have hβlt : digitAt65 1 (P e3 e2 j).2.1 < 2 :=
          digitAt65_lt74 1 _
        omega
      have he2val : e2.val = dd.val := congrArg Fin.val he2
      have hβ : digitAt65 1 (P e3 e2 j).2.1 = b.val := by
        have hβlt : digitAt65 1 (P e3 e2 j).2.1 < 2 :=
          digitAt65_lt74 1 _
        omega
      have hd3eq : (⟨digitAt65 e' (P e3 e2 j).1,
            digitAt65_lt74 e' (P e3 e2 j).1⟩ : Fin 3) = e3 := by
        apply Fin.ext
        exact (hP e3 e2 j).2.1
      rw [hd3eq, ← he2]
      exact hβ
    · intro t ht t' ht' heq
      rw [Finset.mem_filter] at ht ht'
      obtain ⟨htT, htval⟩ := ht
      obtain ⟨htT', htval'⟩ := ht'
      rw [hTdef, mem_sliceH_param6_74 hP hrep] at htT htT'
      obtain ⟨e3, e2, rfl⟩ := htT
      obtain ⟨e3', e2', rfl⟩ := htT'
      change (P e3 e2 j).2.1.val = b.val + dd.val * 2 at htval
      change (P e3' e2' j).2.1.val = b.val + dd.val * 2
        at htval'
      have hdig2 : digitAt65 2 (P e3 e2 j).2.1 = e2.val :=
        (hP e3 e2 j).2.2.1
      have hdig2' : digitAt65 2 (P e3' e2' j).2.1 = e2'.val :=
        (hP e3' e2' j).2.2.1
      have hvaleq : (P e3 e2 j).2.1.val
          = digitAt65 1 (P e3 e2 j).2.1 + 2 * e2.val := by
        have h := val_eq_digits74 (s := 2) (by norm_num)
          (P e3 e2 j).2.1
        rw [hdig2] at h
        omega
      have hvaleq' : (P e3' e2' j).2.1.val
          = digitAt65 1 (P e3' e2' j).2.1 + 2 * e2'.val := by
        have h := val_eq_digits74 (s := 2) (by norm_num)
          (P e3' e2' j).2.1
        rw [hdig2'] at h
        omega
      have he2 : e2 = dd := by
        apply Fin.ext
        have hβlt : digitAt65 1 (P e3 e2 j).2.1 < 2 :=
          digitAt65_lt74 1 _
        omega
      have he2' : e2' = dd := by
        apply Fin.ext
        have hβlt : digitAt65 1 (P e3' e2' j).2.1 < 2 :=
          digitAt65_lt74 1 _
        omega
      rw [he2, he2'] at heq
      have he3 : e3 = e3' := by
        have h1 : (⟨digitAt65 e' (P e3 dd j).1,
              digitAt65_lt74 e' (P e3 dd j).1⟩ : Fin 3)
            = e3 := Fin.ext (hP e3 dd j).2.1
        have h2 : (⟨digitAt65 e' (P e3' dd j).1,
              digitAt65_lt74 e' (P e3' dd j).1⟩ : Fin 3)
            = e3' := Fin.ext (hP e3' dd j).2.1
        rw [h1, h2] at heq
        exact heq
      subst he3
      rw [he2, he2']
    · intro d3 hd3
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hd3
      refine ⟨((P d3 dd j).1, (P d3 dd j).2.1), ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · rw [hTdef, mem_sliceH_param6_74 hP hrep]
          exact ⟨d3, dd, rfl⟩
        · have hdig2 : digitAt65 2 (P d3 dd j).2.1 = dd.val :=
            (hP d3 dd j).2.2.1
          have h := val_eq_digits74 (s := 2) (by norm_num)
            (P d3 dd j).2.1
          rw [hdig2, hd3] at h
          change (P d3 dd j).2.1.val = b.val + dd.val * 2
          omega
      · apply Fin.ext
        exact (hP d3 dd j).2.1
  have heq := coeff_eq_of_cyclotomic_prime_pow_dvd74
    (s := 2) (t := 1) (by norm_num) hdvd hdeg
    (L := b.val) (u := d2.val) (by simpa using b.isLt)
    d2.isLt
  have heq' := coeff_eq_of_cyclotomic_prime_pow_dvd74
    (s := 2) (t := 1) (by norm_num) hdvd hdeg
    (L := b.val) (u := d2'.val) (by simpa using b.isLt)
    d2'.isLt
  rw [hcoeff d2] at heq
  rw [hcoeff d2'] at heq'
  have hcast : ((Finset.univ.filter (fun d3 : Fin 3 =>
        digitAt65 1 (P d3 d2 j).2.1 = b.val)).card : ℚ)
      = ((Finset.univ.filter (fun d3 : Fin 3 =>
          digitAt65 1 (P d3 d2' j).2.1 = b.val)).card : ℚ) :=
    heq.trans heq'.symm
  exact_mod_cast hcast

#check @beta_count_eq74
#print axioms beta_count_eq74


/-! ## §7 切片分类（contrast + PureZero 计数） -/

/-- 切片嵌入的混合零：selected levels `(e', f')`。 -/
theorem mixedZero_slice74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    (hcardY : Y.card = 3 * p ∨ Y.card = 6 * p)
    {e' f' : ℕ}
    (hsel0 : sel65 (toCrt74 Y) 0 = {e'})
    (hsel1 : sel65 (toCrt74 Y) 1 = {f'})
    (he' : e' = 1 ∨ e' = 2) (hf' : f' = 1 ∨ f' = 2)
    (j : ZMod p) :
    MixedZero70 (embedH74 (sliceH Y j)) e' f' := by
  classical
  obtain ⟨hCM, hselE0, hselE1, -⟩ :=
    slice_layer74 hp hp2 hp3 hYCM hcardY j
  have he'mem : e' ∈ sel65 (embedH74 (sliceH Y j)) 0 := by
    rw [hselE0, hsel0]; exact Finset.mem_singleton_self e'
  have hf'mem : f' ∈ sel65 (embedH74 (sliceH Y j)) 1 := by
    rw [hselE1, hsel1]; exact Finset.mem_singleton_self f'
  have hpure0 : CRTBox.PureZero (embedH74 (sliceH Y j)) 0 e' :=
    (mem_sel65.mp he'mem).2.2
  have hpure1 : CRTBox.PureZero (embedH74 (sliceH Y j)) 1 f' :=
    (mem_sel65.mp hf'mem).2.2
  refine ⟨(((3 ^ (2 - e') : ℕ) : ZMod (3 ^ 2)),
    ((2 ^ (2 - f') : ℕ) : ZMod (2 ^ 2)), 0), ?_, ?_, ?_⟩
  · exact addOrderOf_natCast_prime_pow_sub (by norm_num)
      (by omega)
  · exact addOrderOf_natCast_prime_pow_sub (by norm_num)
      (by omega)
  · have hT2 := hCM.2 e' f' 0 (by omega) (by omega)
      (by norm_num) (Or.inr hpure0) (Or.inr hpure1)
      (Or.inl rfl) (by omega)
    apply hT2
    · exact addOrderOf_natCast_prime_pow_sub (by norm_num)
        (by omega)
    · exact addOrderOf_natCast_prime_pow_sub (by norm_num)
        (by omega)
    · simp

/-- `pref70 2` 在 `ZMod 9` 上就是 val。 -/
theorem pref70_two_fst74 (x : ZMod (3 ^ 2)) :
    (pref70 (s := 3) (e := 2) 2 x).val = x.val := by
  rw [pref70_val]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

/-- `pref70 1` 在 `ZMod 9` 上是 digit1。 -/
theorem pref70_one_fst74 (x : ZMod (3 ^ 2)) :
    (pref70 (s := 3) (e := 2) 1 x).val = digitAt65 1 x := by
  rw [pref70_val, digitAt65_one74]
  norm_num

/-- `pref70 2` 在 `ZMod 4` 上就是 val。 -/
theorem pref70_two_snd74 (x : ZMod (2 ^ 2)) :
    (pref70 (s := 2) (e := 2) 2 x).val = x.val := by
  rw [pref70_val]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

/-- `pref70 1` 在 `ZMod 4` 上是 digit1。 -/
theorem pref70_one_snd74 (x : ZMod (2 ^ 2)) :
    (pref70 (s := 2) (e := 2) 1 x).val = digitAt65 1 x := by
  rw [pref70_val, digitAt65_one74]
  norm_num

#check @mixedZero_slice74
#print axioms mixedZero_slice74


/-- 过滤集至多单点时的计数指示函数。 -/
theorem card_filter_eq_indicator74 {α : Type*}
    (T : Finset α) (t0 : α) (P : α → Prop) [DecidablePred P]
    (cond : Prop) [Decidable cond]
    (hsub : ∀ t ∈ T, P t → t = t0) (ht0 : t0 ∈ T)
    (hcond : P t0 ↔ cond) :
    (T.filter P).card = if cond then 1 else 0 := by
  classical
  by_cases hc : cond
  · rw [if_pos hc]
    apply Finset.card_eq_one.mpr
    refine ⟨t0, ?_⟩
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨htT, htP⟩
      exact hsub t htT htP
    · intro rfl
      exact ⟨ht0, hcond.mpr hc⟩
  · rw [if_neg hc]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    rw [Finset.mem_filter] at ht
    have : t = t0 := hsub t ht.1 ht.2
    subst this
    exact hc (hcond.mp ht.2)

/-- type `(2,1)` 的 contrast 计数 = `α` 指示函数。 -/
theorem count_indicator21_74 {Y : Finset (Red 3 2 p)}
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 2 (P d3 d2 j).1 = d3.val
      ∧ digitAt65 1 (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 2 y.1,
          digitAt65_lt74 2 y.1⟩
        ⟨digitAt65 1 y.2.1, digitAt65_lt74 1 y.2.1⟩
        y.2.2)
    (j : ZMod p) (a d3 : Fin 3) (d2 : Fin 2) :
    count70 (embedH74 (sliceH Y j)) 1 0
        ⟨a.val + 3 * d3.val, by
          have ha := a.isLt; have hd := d3.isLt; omega⟩
        ⟨d2.val, by have hd := d2.isLt; omega⟩
      = if digitAt65 1 (P d3 d2 j).1 = a.val then 1 else 0 := by
  classical
  rw [count70_embedH74]
  apply card_filter_eq_indicator74 _ ((P d3 d2 j).1,
    (P d3 d2 j).2.1)
  · intro t htT htP
    rw [mem_sliceH_param6_74 hP hrep] at htT
    obtain ⟨e3, e2, rfl⟩ := htT
    obtain ⟨hA, hB⟩ := htP
    have hAval := congrArg Fin.val hA
    have hBval := congrArg Fin.val hB
    simp only [] at hAval hBval
    rw [pref70_two_fst74] at hAval
    rw [pref70_one_snd74] at hBval
    have hdig2 : digitAt65 2 (P e3 e2 j).1 = e3.val :=
      (hP e3 e2 j).2.1
    have hval := val_eq_digits74 (s := 3) (by norm_num)
      (P e3 e2 j).1
    rw [hdig2] at hval
    have hαlt : digitAt65 1 (P e3 e2 j).1 < 3 :=
      digitAt65_lt74 1 _
    have he3 : e3 = d3 := by
      apply Fin.ext; omega
    have he2 : e2 = d2 := by
      apply Fin.ext
      have := (hP e3 e2 j).2.2.1
      omega
    rw [he3, he2]
  · rw [mem_sliceH_param6_74 hP hrep]
    exact ⟨d3, d2, rfl⟩
  · constructor
    · rintro ⟨hA, -⟩
      have hAval := congrArg Fin.val hA
      simp only [] at hAval
      rw [pref70_two_fst74] at hAval
      have hdig2 : digitAt65 2 (P d3 d2 j).1 = d3.val :=
        (hP d3 d2 j).2.1
      have hval := val_eq_digits74 (s := 3) (by norm_num)
        (P d3 d2 j).1
      rw [hdig2] at hval
      have hαlt : digitAt65 1 (P d3 d2 j).1 < 3 :=
        digitAt65_lt74 1 _
      omega
    · intro hα
      constructor
      · apply Fin.ext
        simp only []
        rw [pref70_two_fst74]
        have hdig2 : digitAt65 2 (P d3 d2 j).1 = d3.val :=
          (hP d3 d2 j).2.1
        have hval := val_eq_digits74 (s := 3) (by norm_num)
          (P d3 d2 j).1
        rw [hdig2, hα] at hval
        omega
      · apply Fin.ext
        simp only []
        rw [pref70_one_snd74]
        exact (hP d3 d2 j).2.2.1

/-- type `(1,2)` 的 contrast 计数 = `β` 指示函数。 -/
theorem count_indicator12_74 {Y : Finset (Red 3 2 p)}
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 1 (P d3 d2 j).1 = d3.val
      ∧ digitAt65 2 (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 1 y.1,
          digitAt65_lt74 1 y.1⟩
        ⟨digitAt65 2 y.2.1, digitAt65_lt74 2 y.2.1⟩
        y.2.2)
    (j : ZMod p) (d3 : Fin 3) (b d2 : Fin 2) :
    count70 (embedH74 (sliceH Y j)) 0 1
        ⟨d3.val, by have hd := d3.isLt; omega⟩
        ⟨b.val + 2 * d2.val, by
          have hb := b.isLt; have hd := d2.isLt; omega⟩
      = if digitAt65 1 (P d3 d2 j).2.1 = b.val then 1 else 0 := by
  classical
  rw [count70_embedH74]
  apply card_filter_eq_indicator74 _ ((P d3 d2 j).1,
    (P d3 d2 j).2.1)
  · intro t htT htP
    rw [mem_sliceH_param6_74 hP hrep] at htT
    obtain ⟨e3, e2, rfl⟩ := htT
    obtain ⟨hA, hB⟩ := htP
    have hAval := congrArg Fin.val hA
    have hBval := congrArg Fin.val hB
    simp only [] at hAval hBval
    rw [pref70_one_fst74] at hAval
    rw [pref70_two_snd74] at hBval
    have hdig2 : digitAt65 2 (P e3 e2 j).2.1 = e2.val :=
      (hP e3 e2 j).2.2.1
    have hval := val_eq_digits74 (s := 2) (by norm_num)
      (P e3 e2 j).2.1
    rw [hdig2] at hval
    have hβlt : digitAt65 1 (P e3 e2 j).2.1 < 2 :=
      digitAt65_lt74 1 _
    have he3 : e3 = d3 := by
      apply Fin.ext
      have := (hP e3 e2 j).2.1
      omega
    have he2 : e2 = d2 := by
      apply Fin.ext; omega
    rw [he3, he2]
  · rw [mem_sliceH_param6_74 hP hrep]
    exact ⟨d3, d2, rfl⟩
  · constructor
    · rintro ⟨-, hB⟩
      have hBval := congrArg Fin.val hB
      simp only [] at hBval
      rw [pref70_two_snd74] at hBval
      have hdig2 : digitAt65 2 (P d3 d2 j).2.1 = d2.val :=
        (hP d3 d2 j).2.2.1
      have hval := val_eq_digits74 (s := 2) (by norm_num)
        (P d3 d2 j).2.1
      rw [hdig2] at hval
      have hβlt : digitAt65 1 (P d3 d2 j).2.1 < 2 :=
        digitAt65_lt74 1 _
      omega
    · intro hβ
      constructor
      · apply Fin.ext
        simp only []
        rw [pref70_one_fst74]
        exact (hP d3 d2 j).2.1
      · apply Fin.ext
        simp only []
        rw [pref70_two_snd74]
        have hdig2 : digitAt65 2 (P d3 d2 j).2.1 = d2.val :=
          (hP d3 d2 j).2.2.1
        have hval := val_eq_digits74 (s := 2) (by norm_num)
          (P d3 d2 j).2.1
        rw [hdig2, hβ] at hval
        omega

/-- type `(2,2)` 的 contrast 计数 = `αβ` 指示函数。 -/
theorem count_indicator22_74 {Y : Finset (Red 3 2 p)}
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 2 (P d3 d2 j).1 = d3.val
      ∧ digitAt65 2 (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 2 y.1,
          digitAt65_lt74 2 y.1⟩
        ⟨digitAt65 2 y.2.1, digitAt65_lt74 2 y.2.1⟩
        y.2.2)
    (j : ZMod p) (a d3 : Fin 3) (b d2 : Fin 2) :
    count70 (embedH74 (sliceH Y j)) 1 1
        ⟨a.val + 3 * d3.val, by
          have ha := a.isLt; have hd := d3.isLt; omega⟩
        ⟨b.val + 2 * d2.val, by
          have hb := b.isLt; have hd := d2.isLt; omega⟩
      = if digitAt65 1 (P d3 d2 j).1 = a.val
          ∧ digitAt65 1 (P d3 d2 j).2.1 = b.val
        then 1 else 0 := by
  classical
  rw [count70_embedH74]
  apply card_filter_eq_indicator74 _ ((P d3 d2 j).1,
    (P d3 d2 j).2.1)
  · intro t htT htP
    rw [mem_sliceH_param6_74 hP hrep] at htT
    obtain ⟨e3, e2, rfl⟩ := htT
    obtain ⟨hA, hB⟩ := htP
    have hAval := congrArg Fin.val hA
    have hBval := congrArg Fin.val hB
    simp only [] at hAval hBval
    rw [pref70_two_fst74] at hAval
    rw [pref70_two_snd74] at hBval
    have hdig2 : digitAt65 2 (P e3 e2 j).1 = e3.val :=
      (hP e3 e2 j).2.1
    have hval := val_eq_digits74 (s := 3) (by norm_num)
      (P e3 e2 j).1
    rw [hdig2] at hval
    have hαlt : digitAt65 1 (P e3 e2 j).1 < 3 :=
      digitAt65_lt74 1 _
    have hdig2' : digitAt65 2 (P e3 e2 j).2.1 = e2.val :=
      (hP e3 e2 j).2.2.1
    have hval' := val_eq_digits74 (s := 2) (by norm_num)
      (P e3 e2 j).2.1
    rw [hdig2'] at hval'
    have hβlt : digitAt65 1 (P e3 e2 j).2.1 < 2 :=
      digitAt65_lt74 1 _
    have he3 : e3 = d3 := by
      apply Fin.ext; omega
    have he2 : e2 = d2 := by
      apply Fin.ext; omega
    rw [he3, he2]
  · rw [mem_sliceH_param6_74 hP hrep]
    exact ⟨d3, d2, rfl⟩
  · constructor
    · rintro ⟨hA, hB⟩
      have hAval := congrArg Fin.val hA
      have hBval := congrArg Fin.val hB
      simp only [] at hAval hBval
      rw [pref70_two_fst74] at hAval
      rw [pref70_two_snd74] at hBval
      have hdig2 : digitAt65 2 (P d3 d2 j).1 = d3.val :=
        (hP d3 d2 j).2.1
      have hval := val_eq_digits74 (s := 3) (by norm_num)
        (P d3 d2 j).1
      rw [hdig2] at hval
      have hαlt : digitAt65 1 (P d3 d2 j).1 < 3 :=
        digitAt65_lt74 1 _
      have hdig2' : digitAt65 2 (P d3 d2 j).2.1 = d2.val :=
        (hP d3 d2 j).2.2.1
      have hval' := val_eq_digits74 (s := 2) (by norm_num)
        (P d3 d2 j).2.1
      rw [hdig2'] at hval'
      have hβlt : digitAt65 1 (P d3 d2 j).2.1 < 2 :=
        digitAt65_lt74 1 _
      constructor <;> omega
    · rintro ⟨hα, hβ⟩
      constructor
      · apply Fin.ext
        simp only []
        rw [pref70_two_fst74]
        have hdig2 : digitAt65 2 (P d3 d2 j).1 = d3.val :=
          (hP d3 d2 j).2.1
        have hval := val_eq_digits74 (s := 3) (by norm_num)
          (P d3 d2 j).1
        rw [hdig2, hα] at hval
        omega
      · apply Fin.ext
        simp only []
        rw [pref70_two_snd74]
        have hdig2 : digitAt65 2 (P d3 d2 j).2.1 = d2.val :=
          (hP d3 d2 j).2.2.1
        have hval := val_eq_digits74 (s := 2) (by norm_num)
          (P d3 d2 j).2.1
        rw [hdig2, hβ] at hval
        omega

#check @count_indicator21_74
#check @count_indicator12_74
#check @count_indicator22_74
#print axioms count_indicator22_74


/-- `Fin 2` 过滤计数 = 两指示函数和。 -/
theorem card_filter_fin2_74 (f : Fin 2 → Prop)
    [DecidablePred f] :
    (Finset.univ.filter f).card
      = (if f 0 then 1 else 0) + (if f 1 then 1 else 0) := by
  classical
  rw [Finset.card_filter, Fin.sum_univ_two]

/-- `Fin 3` 过滤计数 = 三指示函数和。 -/
theorem card_filter_fin3_74 (f : Fin 3 → Prop)
    [DecidablePred f] :
    (Finset.univ.filter f).card
      = (if f 0 then 1 else 0) + (if f 1 then 1 else 0)
        + (if f 2 then 1 else 0) := by
  classical
  rw [Finset.card_filter, Fin.sum_univ_three]

/-- α 与行无关：PureZero 行计数 + type `(2,1)` contrast。 -/
theorem alpha_indep21_74 {α : Fin 3 → Fin 2 → ℕ}
    (hαlt : ∀ d3 d2, α d3 d2 < 3)
    (hcount : ∀ (a : Fin 3) (d3 d3' : Fin 3),
      (Finset.univ.filter (fun d2 : Fin 2 =>
          α d3 d2 = a.val)).card
        = (Finset.univ.filter (fun d2 : Fin 2 =>
            α d3' d2 = a.val)).card)
    (hcontrast : ∀ (a : Fin 3) (d3 d3' : Fin 3)
        (d2 d2' : Fin 2),
      (if α d3 d2 = a.val then 1 else 0)
          + (if α d3' d2' = a.val then 1 else 0)
        = (if α d3 d2' = a.val then 1 else 0)
          + (if α d3' d2 = a.val then 1 else 0)) :
    ∀ d3 d3' d2, α d3 d2 = α d3' d2 := by
  classical
  have key : ∀ (d3 d3' : Fin 3) (d2 d2o : Fin 2),
      d2 ≠ d2o →
      (∀ (a : Fin 3) (r r' : Fin 3),
        (if α r d2 = a.val then 1 else 0)
            + (if α r d2o = a.val then 1 else 0)
          = (if α r' d2 = a.val then 1 else 0)
            + (if α r' d2o = a.val then 1 else 0)) →
      α d3 d2 = α d3' d2 := by
    intro d3 d3' d2 d2o _ hsum
    by_contra hne
    set a0 : Fin 3 := ⟨α d3 d2, hαlt d3 d2⟩ with ha0def
    set b0 : Fin 3 := ⟨α d3' d2, hαlt d3' d2⟩ with hb0def
    have hcountA := hsum a0 d3 d3'
    have hcountB := hsum b0 d3 d3'
    have hconA := hcontrast a0 d3 d3' d2 d2o
    have hb : ∀ (a : Fin 3) (r : Fin 3) (c : Fin 2),
        (if α r c = a.val then 1 else 0) ≤ 1 := by
      intro a r c; split <;> omega
    have hb1 := hb a0 d3 d2o
    have hb2 := hb a0 d3' d2o
    have e1 : (if α d3 d2 = a0.val then 1 else 0) = 1 :=
      if_pos rfl
    have e2 : (if α d3' d2 = a0.val then 1 else 0) = 0 :=
      if_neg (Ne.symm hne)
    have e3 : (if α d3 d2 = b0.val then 1 else 0) = 0 :=
      if_neg hne
    have e4 : (if α d3' d2 = b0.val then 1 else 0) = 1 :=
      if_pos rfl
    rw [e1, e2] at hcountA
    rw [e3, e4] at hcountB
    rw [e1, e2] at hconA
    omega
  intro d3 d3' d2
  fin_cases d2
  · apply key d3 d3' 0 1 (by decide)
    intro a r r'
    have h := hcount a r r'
    rw [card_filter_fin2_74, card_filter_fin2_74] at h
    exact h
  · apply key d3 d3' 1 0 (by decide)
    intro a r r'
    have h := hcount a r r'
    rw [card_filter_fin2_74, card_filter_fin2_74] at h
    omega

/-- β 与列无关：PureZero 列计数 + type `(1,2)` contrast。 -/
theorem beta_indep12_74 {β : Fin 3 → Fin 2 → ℕ}
    (hβlt : ∀ d3 d2, β d3 d2 < 2)
    (hcount : ∀ (b : Fin 2) (d2 d2' : Fin 2),
      (Finset.univ.filter (fun d3 : Fin 3 =>
          β d3 d2 = b.val)).card
        = (Finset.univ.filter (fun d3 : Fin 3 =>
            β d3 d2' = b.val)).card)
    (hcontrast : ∀ (b : Fin 2) (d3 d3' : Fin 3)
        (d2 d2' : Fin 2),
      (if β d3 d2 = b.val then 1 else 0)
          + (if β d3' d2' = b.val then 1 else 0)
        = (if β d3 d2' = b.val then 1 else 0)
          + (if β d3' d2 = b.val then 1 else 0)) :
    ∀ d3 d2 d2', β d3 d2 = β d3 d2' := by
  classical
  intro d3 d2 d2'
  by_cases hdd : d2 = d2'
  · rw [hdd]
  by_contra hne
  set b0 : Fin 2 := ⟨β d3 d2, hβlt d3 d2⟩ with hb0def
  have hcountB := hcount b0 d2 d2'
  rw [card_filter_fin3_74, card_filter_fin3_74] at hcountB
  have hcon0 := hcontrast b0 d3 0 d2 d2'
  have hcon1 := hcontrast b0 d3 1 d2 d2'
  have hcon2 := hcontrast b0 d3 2 d2 d2'
  have hb : ∀ (r : Fin 3) (c : Fin 2),
      (if β r c = b0.val then 1 else 0) ≤ 1 := by
    intro r c; split <;> omega
  have hb00 := hb 0 d2
  have hb01 := hb 0 d2'
  have hb10 := hb 1 d2
  have hb11 := hb 1 d2'
  have hb20 := hb 2 d2
  have hb21 := hb 2 d2'
  have e1 : (if β d3 d2 = b0.val then 1 else 0) = 1 := by
    rw [if_pos rfl]
  have e2 : (if β d3 d2' = b0.val then 1 else 0) = 0 := by
    rw [if_neg (fun h => hne h.symm)]
  rw [e1, e2] at hcon0 hcon1 hcon2
  fin_cases d3 <;> simp only [hb0def] at hcountB <;> split_ifs at hcountB hcon0 hcon1 hcon2 hb00 hb01 hb10 hb11 hb20 hb21 <;> omega

/-- type `(2,2)`：α 与行无关。 -/
theorem alpha_indep22_74 {α : Fin 3 → Fin 2 → ℕ}
    {β : Fin 3 → Fin 2 → ℕ}
    (hαlt : ∀ d3 d2, α d3 d2 < 3)
    (hβlt : ∀ d3 d2, β d3 d2 < 2)
    (hcount : ∀ (a : Fin 3) (d3 d3' : Fin 3),
      (Finset.univ.filter (fun d2 : Fin 2 =>
          α d3 d2 = a.val)).card
        = (Finset.univ.filter (fun d2 : Fin 2 =>
            α d3' d2 = a.val)).card)
    (hcontrast : ∀ (a : Fin 3) (b : Fin 2) (d3 d3' : Fin 3)
        (d2 d2' : Fin 2),
      (if α d3 d2 = a.val ∧ β d3 d2 = b.val then 1 else 0)
          + (if α d3' d2' = a.val ∧ β d3' d2' = b.val
              then 1 else 0)
        = (if α d3 d2' = a.val ∧ β d3 d2' = b.val
              then 1 else 0)
          + (if α d3' d2 = a.val ∧ β d3' d2 = b.val
              then 1 else 0)) :
    ∀ d3 d3' d2, α d3 d2 = α d3' d2 := by
  classical
  have key : ∀ (d3 d3' : Fin 3) (d2 d2o : Fin 2),
      (∀ (a : Fin 3) (r r' : Fin 3),
        (if α r d2 = a.val then 1 else 0)
            + (if α r d2o = a.val then 1 else 0)
          = (if α r' d2 = a.val then 1 else 0)
            + (if α r' d2o = a.val then 1 else 0)) →
      α d3 d2 = α d3' d2 := by
    intro d3 d3' d2 d2o hsum
    by_contra hne
    set a0 : Fin 3 := ⟨α d3 d2, hαlt d3 d2⟩ with ha0def
    set b0 : Fin 2 := ⟨β d3 d2, hβlt d3 d2⟩ with hb0def
    have hcountA := hsum a0 d3 d3'
    have hcon := hcontrast a0 b0 d3 d3' d2 d2o
    have hb : ∀ (r : Fin 3) (c : Fin 2),
        (if α r c = a0.val then 1 else 0) ≤ 1 := by
      intro r c; split <;> omega
    have hb1 := hb d3 d2o
    have hb2 := hb d3' d2o
    have hle : (if α d3 d2o = a0.val ∧ β d3 d2o = b0.val
          then 1 else 0)
        ≤ (if α d3 d2o = a0.val then 1 else 0) := by
      split_ifs <;> omega
    have e1 : (if α d3 d2 = a0.val ∧ β d3 d2 = b0.val then 1 else 0) = 1 :=
      if_pos ⟨rfl, rfl⟩
    have e2 : (if α d3' d2 = a0.val ∧ β d3' d2 = b0.val then 1 else 0) = 0 :=
      if_neg (fun h => hne h.1.symm)
    have e3 : (if α d3 d2 = a0.val then 1 else 0) = 1 :=
      if_pos rfl
    have e4 : (if α d3' d2 = a0.val then 1 else 0) = 0 :=
      if_neg (Ne.symm hne)
    rw [e3, e4] at hcountA
    rw [e1, e2] at hcon
    omega
  intro d3 d3' d2
  fin_cases d2
  · apply key d3 d3' 0 1
    intro a r r'
    have h := hcount a r r'
    rw [card_filter_fin2_74, card_filter_fin2_74] at h
    exact h
  · apply key d3 d3' 1 0
    intro a r r'
    have h := hcount a r r'
    rw [card_filter_fin2_74, card_filter_fin2_74] at h
    omega

#check @alpha_indep21_74
#check @beta_indep12_74
#check @alpha_indep22_74
#print axioms alpha_indep22_74


/-- type `(2,1)` 切片：`α` 与行无关。 -/
theorem alpha_indep_slice21_74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    (hcardY : Y.card = 3 * p ∨ Y.card = 6 * p)
    (hsel0 : sel65 (toCrt74 Y) 0 = {2})
    (hsel1 : sel65 (toCrt74 Y) 1 = {1})
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 2 (P d3 d2 j).1 = d3.val
      ∧ digitAt65 1 (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 2 y.1,
          digitAt65_lt74 2 y.1⟩
        ⟨digitAt65 1 y.2.1, digitAt65_lt74 1 y.2.1⟩
        y.2.2)
    (j : ZMod p) :
    ∀ d3 d3' d2,
      digitAt65 1 (P d3 d2 j).1
        = digitAt65 1 (P d3' d2 j).1 := by
  classical
  apply alpha_indep21_74
    (α := fun d3 d2 => digitAt65 1 (P d3 d2 j).1)
  · intro d3 d2; exact digitAt65_lt74 1 _
  · intro a d3 d3'
    exact alpha_count_eq74 hp hp2 hp3 hYCM hcardY hsel0
      hP hrep j a d3 d3'
  · intro a d3 d3' d2 d2'
    have hcon := contrast_of_mixedZero70 (p := 3) (q := 2)
      (r := 5) (a := 2) (b := 2) (by norm_num) (by norm_num)
      (by norm_num) (i' := 1) (j' := 0) (by norm_num)
      (by norm_num)
      (mixedZero_slice74 hp hp2 hp3 hYCM hcardY hsel0 hsel1
        (Or.inr rfl) (Or.inl rfl) j)
    have h := hcon
      ⟨a.val + 3 * d3.val, by
        have ha := a.isLt; have hd := d3.isLt; omega⟩
      ⟨a.val + 3 * d3'.val, by
        have ha := a.isLt; have hd := d3'.isLt; omega⟩
      ⟨d2.val, by have hd := d2.isLt; omega⟩
      ⟨d2'.val, by have hd := d2'.isLt; omega⟩
      (by
        simp only []
        have ha : a.val % 3 = a.val :=
          Nat.mod_eq_of_lt a.isLt
        omega)
      (by simp [Nat.mod_one])
    rwa [count_indicator21_74 hP hrep j a d3 d2,
      count_indicator21_74 hP hrep j a d3' d2',
      count_indicator21_74 hP hrep j a d3 d2',
      count_indicator21_74 hP hrep j a d3' d2] at h

/-- type `(1,2)` 切片：`β` 与列无关。 -/
theorem beta_indep_slice12_74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    (hcardY : Y.card = 3 * p ∨ Y.card = 6 * p)
    (hsel0 : sel65 (toCrt74 Y) 0 = {1})
    (hsel1 : sel65 (toCrt74 Y) 1 = {2})
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 1 (P d3 d2 j).1 = d3.val
      ∧ digitAt65 2 (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 1 y.1,
          digitAt65_lt74 1 y.1⟩
        ⟨digitAt65 2 y.2.1, digitAt65_lt74 2 y.2.1⟩
        y.2.2)
    (j : ZMod p) :
    ∀ d3 d2 d2',
      digitAt65 1 (P d3 d2 j).2.1
        = digitAt65 1 (P d3 d2' j).2.1 := by
  classical
  apply beta_indep12_74
    (β := fun d3 d2 => digitAt65 1 (P d3 d2 j).2.1)
  · intro d3 d2; exact digitAt65_lt74 1 _
  · intro b d2 d2'
    exact beta_count_eq74 hp hp2 hp3 hYCM hcardY hsel1
      hP hrep j b d2 d2'
  · intro b d3 d3' d2 d2'
    have hcon := contrast_of_mixedZero70 (p := 3) (q := 2)
      (r := 5) (a := 2) (b := 2) (by norm_num) (by norm_num)
      (by norm_num) (i' := 0) (j' := 1) (by norm_num)
      (by norm_num)
      (mixedZero_slice74 hp hp2 hp3 hYCM hcardY hsel0 hsel1
        (Or.inl rfl) (Or.inr rfl) j)
    have h := hcon
      ⟨d3.val, by have hd := d3.isLt; omega⟩
      ⟨d3'.val, by have hd := d3'.isLt; omega⟩
      ⟨b.val + 2 * d2.val, by
        have hb := b.isLt; have hd := d2.isLt; omega⟩
      ⟨b.val + 2 * d2'.val, by
        have hb := b.isLt; have hd := d2'.isLt; omega⟩
      (by simp [Nat.mod_one])
      (by
        simp only []
        have hb : b.val % 2 = b.val :=
          Nat.mod_eq_of_lt b.isLt
        omega)
    rwa [count_indicator12_74 hP hrep j d3 b d2,
      count_indicator12_74 hP hrep j d3' b d2',
      count_indicator12_74 hP hrep j d3 b d2',
      count_indicator12_74 hP hrep j d3' b d2] at h

#check @alpha_indep_slice21_74
#check @beta_indep_slice12_74
#print axioms beta_indep_slice12_74


/-- type `(2,2)` 抽象分类：α 行无关、β 列无关、其一常值。 -/
theorem classify22_74 {α : Fin 3 → Fin 2 → ℕ}
    {β : Fin 3 → Fin 2 → ℕ}
    (hαlt : ∀ d3 d2, α d3 d2 < 3)
    (hβlt : ∀ d3 d2, β d3 d2 < 2)
    (hcountα : ∀ (a : Fin 3) (d3 d3' : Fin 3),
      (Finset.univ.filter (fun d2 : Fin 2 =>
          α d3 d2 = a.val)).card
        = (Finset.univ.filter (fun d2 : Fin 2 =>
            α d3' d2 = a.val)).card)
    (hcountβ : ∀ (b : Fin 2) (d2 d2' : Fin 2),
      (Finset.univ.filter (fun d3 : Fin 3 =>
          β d3 d2 = b.val)).card
        = (Finset.univ.filter (fun d3 : Fin 3 =>
            β d3 d2' = b.val)).card)
    (hcontrast : ∀ (a : Fin 3) (b : Fin 2) (d3 d3' : Fin 3)
        (d2 d2' : Fin 2),
      (if α d3 d2 = a.val ∧ β d3 d2 = b.val then 1 else 0)
          + (if α d3' d2' = a.val ∧ β d3' d2' = b.val
              then 1 else 0)
        = (if α d3 d2' = a.val ∧ β d3 d2' = b.val
              then 1 else 0)
          + (if α d3' d2 = a.val ∧ β d3' d2 = b.val
              then 1 else 0)) :
    (∀ d3 d3' d2, α d3 d2 = α d3' d2)
      ∧ (∀ d3 d2 d2', β d3 d2 = β d3 d2')
      ∧ ((∀ d3 d2 d3' d2', α d3 d2 = α d3' d2')
          ∨ (∀ d3 d2 d3' d2', β d3 d2 = β d3' d2')) := by
  classical
  have hαindep : ∀ d3 d3' d2, α d3 d2 = α d3' d2 :=
    alpha_indep22_74 hαlt hβlt hcountα hcontrast
  by_cases hαconst : ∀ d3 d2, α d3 d2 = α 0 0
  · have hβindep : ∀ d3 d2 d2', β d3 d2 = β d3 d2' := by
      apply beta_indep12_74 hβlt hcountβ
      intro b d3 d3' d2 d2'
      have hcon := hcontrast ⟨α 0 0, hαlt 0 0⟩ b d3 d3' d2 d2'
      simp only [hαconst, true_and] at hcon
      exact hcon
    exact ⟨hαindep, hβindep, Or.inl (fun d3 d2 d3' d2' => by
      rw [hαconst d3 d2, hαconst d3' d2'])⟩
  · push_neg at hαconst
    obtain ⟨r0, c0, hne0⟩ := hαconst
    have hαcols : α 0 0 ≠ α 0 1 := by
      fin_cases c0
      · intro h
        apply hne0
        show α r0 0 = α 0 0
        rw [hαindep r0 0 0]
      · intro h
        apply hne0
        show α r0 1 = α 0 0
        rw [hαindep r0 0 1, ← h]
    have hβrow : ∀ (r r' : Fin 3) (c : Fin 2),
        β r c = β r' c := by
      intro r r' c
      have key : ∀ co : Fin 2, α r co ≠ α r c →
          β r c = β r' c := by
        intro co hαne
        have hcon := hcontrast ⟨α r c, hαlt r c⟩
          ⟨β r c, hβlt r c⟩ r r' c co
        have e1 : (if α r c = (⟨α r c, hαlt r c⟩ : Fin 3).val
              ∧ β r c = (⟨β r c, hβlt r c⟩ : Fin 2).val
            then 1 else 0) = 1 := if_pos ⟨rfl, rfl⟩
        have e2 : (if α r' co = (⟨α r c, hαlt r c⟩ : Fin 3).val
              ∧ β r' co = (⟨β r c, hβlt r c⟩ : Fin 2).val
            then 1 else 0) = 0 := by
          apply if_neg
          rintro ⟨hαeq, -⟩
          apply hαne
          have htmp := hαindep r' r co
          simp only [] at hαeq
          omega
        have e3 : (if α r co = (⟨α r c, hαlt r c⟩ : Fin 3).val
              ∧ β r co = (⟨β r c, hβlt r c⟩ : Fin 2).val
            then 1 else 0) = 0 :=
          if_neg (fun h => hαne h.1)
        rw [e1, e2, e3] at hcon
        have hI : (if α r' c = (⟨α r c, hαlt r c⟩ : Fin 3).val
              ∧ β r' c = (⟨β r c, hβlt r c⟩ : Fin 2).val
            then 1 else 0) = 1 := by omega
        by_cases hcond : α r' c
            = (⟨α r c, hαlt r c⟩ : Fin 3).val
            ∧ β r' c = (⟨β r c, hβlt r c⟩ : Fin 2).val
        · exact hcond.2.symm
        · rw [if_neg hcond] at hI
          omega
      fin_cases c
      · apply key 1
        show α r 1 ≠ α r 0
        rw [hαindep r 0 1, hαindep r 0 0]
        exact Ne.symm hαcols
      · apply key 0
        show α r 0 ≠ α r 1
        rw [hαindep r 0 0, hαindep r 0 1]
        exact hαcols
    have hβcols : β 0 0 = β 0 1 := by
      by_contra hne
      have hcount := hcountβ ⟨β 0 0, hβlt 0 0⟩ 0 1
      have hfilter0 : (Finset.univ.filter (fun d3 : Fin 3 =>
            β d3 0 = (⟨β 0 0, hβlt 0 0⟩ : Fin 2).val))
          = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro d3
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hβrow d3 0 0
      have hfilter1 : (Finset.univ.filter (fun d3 : Fin 3 =>
            β d3 1 = (⟨β 0 0, hβlt 0 0⟩ : Fin 2).val))
          = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro d3 hd3
        rw [Finset.mem_filter] at hd3
        apply hne
        exact hd3.2.symm.trans (hβrow d3 0 1)
      rw [hfilter0, hfilter1] at hcount
      simp at hcount
    have hβconst : ∀ d3 d2 d3' d2',
        β d3 d2 = β d3' d2' := by
      intro d3 d2 d3' d2'
      rw [hβrow d3 0 d2, hβrow d3' 0 d2']
      fin_cases d2 <;> fin_cases d2'
      · rfl
      · exact hβcols
      · exact hβcols.symm
      · rfl
    exact ⟨hαindep,
      fun d3 d2 d2' => hβconst d3 d2 d3 d2',
      Or.inr hβconst⟩

/-- type `(2,2)` 切片分类。 -/
theorem classify_slice22_74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    (hcardY : Y.card = 3 * p ∨ Y.card = 6 * p)
    (hsel0 : sel65 (toCrt74 Y) 0 = {2})
    (hsel1 : sel65 (toCrt74 Y) 1 = {2})
    {P : Fin 3 → Fin 2 → ZMod p → Red 3 2 p}
    (hP : ∀ d3 d2 j, P d3 d2 j ∈ Y
      ∧ digitAt65 2 (P d3 d2 j).1 = d3.val
      ∧ digitAt65 2 (P d3 d2 j).2.1 = d2.val
      ∧ (P d3 d2 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 2 y.1,
          digitAt65_lt74 2 y.1⟩
        ⟨digitAt65 2 y.2.1, digitAt65_lt74 2 y.2.1⟩
        y.2.2)
    (j : ZMod p) :
    (∀ d3 d3' d2,
        digitAt65 1 (P d3 d2 j).1
          = digitAt65 1 (P d3' d2 j).1)
      ∧ (∀ d3 d2 d2',
          digitAt65 1 (P d3 d2 j).2.1
            = digitAt65 1 (P d3 d2' j).2.1)
      ∧ ((∀ d3 d2 d3' d2',
            digitAt65 1 (P d3 d2 j).1
              = digitAt65 1 (P d3' d2' j).1)
          ∨ (∀ d3 d2 d3' d2',
              digitAt65 1 (P d3 d2 j).2.1
                = digitAt65 1 (P d3' d2' j).2.1)) := by
  classical
  apply classify22_74
    (α := fun d3 d2 => digitAt65 1 (P d3 d2 j).1)
    (β := fun d3 d2 => digitAt65 1 (P d3 d2 j).2.1)
  · intro d3 d2; exact digitAt65_lt74 1 _
  · intro d3 d2; exact digitAt65_lt74 1 _
  · intro a d3 d3'
    exact alpha_count_eq74 hp hp2 hp3 hYCM hcardY hsel0
      hP hrep j a d3 d3'
  · intro b d2 d2'
    exact beta_count_eq74 hp hp2 hp3 hYCM hcardY hsel1
      hP hrep j b d2 d2'
  · intro a b d3 d3' d2 d2'
    have hcon := contrast_of_mixedZero70 (p := 3) (q := 2)
      (r := 5) (a := 2) (b := 2) (by norm_num) (by norm_num)
      (by norm_num) (i' := 1) (j' := 1) (by norm_num)
      (by norm_num)
      (mixedZero_slice74 hp hp2 hp3 hYCM hcardY hsel0 hsel1
        (Or.inr rfl) (Or.inr rfl) j)
    have h := hcon
      ⟨a.val + 3 * d3.val, by
        have ha := a.isLt; have hd := d3.isLt; omega⟩
      ⟨a.val + 3 * d3'.val, by
        have ha := a.isLt; have hd := d3'.isLt; omega⟩
      ⟨b.val + 2 * d2.val, by
        have hb := b.isLt; have hd := d2.isLt; omega⟩
      ⟨b.val + 2 * d2'.val, by
        have hb := b.isLt; have hd := d2'.isLt; omega⟩
      (by
        simp only []
        have ha : a.val % 3 = a.val :=
          Nat.mod_eq_of_lt a.isLt
        omega)
      (by
        simp only []
        have hb : b.val % 2 = b.val :=
          Nat.mod_eq_of_lt b.isLt
        omega)
    rwa [count_indicator22_74 hP hrep j a d3 b d2,
      count_indicator22_74 hP hrep j a d3' b d2',
      count_indicator22_74 hP hrep j a d3 b d2',
      count_indicator22_74 hP hrep j a d3' b d2] at h

#check @classify22_74
#check @classify_slice22_74
#print axioms classify_slice22_74


/-- param3 切片成员刻画。 -/
theorem mem_sliceH_param3_74 {Y : Finset (Red 3 2 p)}
    {P : Fin 3 → ZMod p → Red 3 2 p}
    {e' : ℕ}
    (hP : ∀ d3 j, P d3 j ∈ Y
      ∧ digitAt65 e' (P d3 j).1 = d3.val
      ∧ (P d3 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 e' y.1,
          digitAt65_lt74 e' y.1⟩ y.2.2)
    (j : ZMod p)
    {t : ZMod (3 ^ 2) × ZMod (2 ^ 2)} :
    t ∈ sliceH Y j
      ↔ ∃ d3, t = ((P d3 j).1, (P d3 j).2.1) := by
  constructor
  · intro ht
    rw [sliceH, Finset.mem_image] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    rw [Finset.mem_filter] at hy
    obtain ⟨hyY, hyj⟩ := hy
    have hyrep := hrep y hyY
    rw [hyj] at hyrep
    exact ⟨⟨digitAt65 e' y.1, digitAt65_lt74 e' y.1⟩, by
      rw [← hyrep]⟩
  · rintro ⟨d3, rfl⟩
    rw [sliceH, Finset.mem_image]
    exact ⟨P d3 j,
      Finset.mem_filter.mpr ⟨(hP d3 j).1, (hP d3 j).2.2⟩,
      rfl⟩

/-- card `3p`、type `(2,∅)` 切片：`α` 常值。 -/
theorem alpha_const_slice3_74 {Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hYCM : CM65 (toCrt74 Y))
    (hcardY : Y.card = 3 * p ∨ Y.card = 6 * p)
    (hsel0 : sel65 (toCrt74 Y) 0 = {2})
    {P : Fin 3 → ZMod p → Red 3 2 p}
    (hP : ∀ d3 j, P d3 j ∈ Y
      ∧ digitAt65 2 (P d3 j).1 = d3.val
      ∧ (P d3 j).2.2 = j)
    (hrep : ∀ y ∈ Y, y = P ⟨digitAt65 2 y.1,
          digitAt65_lt74 2 y.1⟩ y.2.2)
    (j : ZMod p) (d3 d3' : Fin 3) :
    digitAt65 1 (P d3 j).1 = digitAt65 1 (P d3' j).1 := by
  classical
  set T := sliceH Y j with hTdef
  set P0 : Polynomial ℚ := ∑ t ∈ T, Polynomial.X ^ t.1.val
    with hP0def
  have h2mem : (2 : ℕ) ∈ sel65 (toCrt74 Y) 0 := by
    rw [hsel0]; exact Finset.mem_singleton_self 2
  have hpure : CRTBox.PureZero (embedH74 T) 0 2 :=
    pureZero_embedH74_slice_fst74 hp hp2 hp3 hYCM hcardY
      h2mem j
  rw [pureZero_embedH74_fst] at hpure
  have hdvd : Polynomial.cyclotomic (3 ^ (1 + 1)) ℚ ∣ P0 := by
    have hζ : IsPrimitiveRoot
        (ZMod.stdAddChar (1 : ZMod (3 ^ 2))) (3 ^ 2) := by
      have e1 : (1 : ZMod (3 ^ 2)) = ((1 : ℤ) : ZMod (3 ^ 2)) := by
        simp
      rw [e1, ZMod.stdAddChar_coe]
      simpa using Complex.isPrimitiveRoot_exp 9 (by norm_num)
    have hP0eval : Polynomial.aeval
        (ZMod.stdAddChar (1 : ZMod (3 ^ 2))) P0 = 0 := by
      rw [hP0def, map_sum]
      rw [← hpure]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_pow, Polynomial.aeval_X]
      rw [show ((t.1.val : ℕ) : ZMod (3 ^ 2))
          = t.1.val • (1 : ZMod (3 ^ 2)) by simp,
        AddChar.map_nsmul_eq_pow]
    have hmin := minpoly.dvd_iff.mpr hP0eval
    rwa [← Polynomial.cyclotomic_eq_minpoly_rat hζ
      (by norm_num)] at hmin
  have hdeg : P0.natDegree ≤ 3 ^ (1 + 1) - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro t _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X,
      mul_one]
    have hval : t.1.val < 3 ^ 2 := ZMod.val_lt t.1
    norm_num at hval ⊢
    omega
  have hcoeff : ∀ (a dd : Fin 3),
      P0.coeff (a.val + dd.val * 3 ^ 1)
        = (if digitAt65 1 (P dd j).1 = a.val then 1 else 0 : ℚ) := by
    intro a dd
    rw [hP0def, Polynomial.finsetSum_coeff]
    have hsum : (∑ t ∈ T,
          (Polynomial.X ^ t.1.val : Polynomial ℚ).coeff
            (a.val + dd.val * 3 ^ 1))
        = ((T.filter (fun t =>
            t.1.val = a.val + dd.val * 3)).card : ℚ) := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro t _
      rw [Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · norm_num
      · omega
      · omega
      · norm_num
    rw [hsum]
    congr 1
    exact_mod_cast card_filter_eq_indicator74 T
      ((P dd j).1, (P dd j).2.1)
      (fun t => t.1.val = a.val + dd.val * 3)
      (digitAt65 1 (P dd j).1 = a.val)
      (by
        intro t htT htval
        rw [hTdef, mem_sliceH_param3_74 hP hrep] at htT
        obtain ⟨e3, rfl⟩ := htT
        change (P e3 j).1.val = a.val + dd.val * 3 at htval
        have hdig2 : digitAt65 2 (P e3 j).1 = e3.val :=
          (hP e3 j).2.1
        have hval := val_eq_digits74 (s := 3) (by norm_num)
          (P e3 j).1
        rw [hdig2] at hval
        have hαlt : digitAt65 1 (P e3 j).1 < 3 :=
          digitAt65_lt74 1 _
        have he3 : e3 = dd := by
          apply Fin.ext; omega
        rw [he3])
      (by
        rw [hTdef, mem_sliceH_param3_74 hP hrep]
        exact ⟨dd, rfl⟩)
      (by
        constructor
        · intro htval
          change (P dd j).1.val = a.val + dd.val * 3 at htval
          have hdig2 : digitAt65 2 (P dd j).1 = dd.val :=
            (hP dd j).2.1
          have hval := val_eq_digits74 (s := 3) (by norm_num)
            (P dd j).1
          rw [hdig2] at hval
          have hαlt : digitAt65 1 (P dd j).1 < 3 :=
            digitAt65_lt74 1 _
          omega
        · intro hα
          change (P dd j).1.val = a.val + dd.val * 3
          have hdig2 : digitAt65 2 (P dd j).1 = dd.val :=
            (hP dd j).2.1
          have hval := val_eq_digits74 (s := 3) (by norm_num)
            (P dd j).1
          rw [hdig2, hα] at hval
          omega)
  set a0 : Fin 3 := ⟨digitAt65 1 (P d3 j).1,
    digitAt65_lt74 1 _⟩ with ha0def
  have heq := coeff_eq_of_cyclotomic_prime_pow_dvd74
    (s := 3) (t := 1) (by norm_num) hdvd hdeg
    (L := a0.val) (u := d3.val) (by simpa using a0.isLt)
    d3.isLt
  have heq' := coeff_eq_of_cyclotomic_prime_pow_dvd74
    (s := 3) (t := 1) (by norm_num) hdvd hdeg
    (L := a0.val) (u := d3'.val) (by simpa using a0.isLt)
    d3'.isLt
  rw [hcoeff a0 d3] at heq
  rw [hcoeff a0 d3'] at heq'
  have hcast := heq.trans heq'.symm
  rw [if_pos rfl] at hcast
  by_cases hα : digitAt65 1 (P d3' j).1 = a0.val
  · exact hα.symm
  · rw [if_neg hα] at hcast
    norm_num at hcast

#check @alpha_const_slice3_74
#print axioms alpha_const_slice3_74


/-! ## §8 反射组合有限引理 -/

/-- `Fin 3 → Fin 2` 必有重复。 -/
theorem exists_repeat_fin2_74 (f : Fin 3 → Fin 2) :
    ∃ d d' : Fin 3, d ≠ d' ∧ f d = f d' := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    exact h x y hne hxy
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

/-- 三个不同 `ZMod 4` 值给出 level 1 与 level 2 差。 -/
theorem zmod4_levels74 {β : Fin 3 → ZMod (2 ^ 2)}
    (hinj : Function.Injective β) :
    (∃ d d' : Fin 3, d ≠ d'
      ∧ addOrderOf (β d' - β d) = 2 ^ 1)
    ∧ (∃ d d' : Fin 3, d ≠ d'
      ∧ addOrderOf (β d' - β d) = 2 ^ 2) := by
  classical
  constructor
  · obtain ⟨d, d', hne, hdig⟩ := exists_repeat_fin2_74
      (fun d => ⟨digitAt65 1 (β d), digitAt65_lt74 1 _⟩)
    refine ⟨d, d', hne, ?_⟩
    apply order_of_digit_eq_ne74 (by norm_num)
    · exact congrArg Fin.val hdig
    · intro hdig2
      apply hne
      apply hinj
      exact eq_of_digits74 (s := 2) (by norm_num)
        (congrArg Fin.val hdig) hdig2
  · by_contra h
    push_neg at h
    have hdig1 : ∀ d d' : Fin 3,
        digitAt65 1 (β d) = digitAt65 1 (β d') := by
      intro d d'
      by_contra hne
      by_cases hdd : d = d'
      · subst hdd; exact hne rfl
      · exact h d d' hdd
          (order_of_digit_one_ne74 (by norm_num) hne)
    obtain ⟨d, d', hne, hdig⟩ := exists_repeat_fin2_74
      (fun d => ⟨digitAt65 2 (β d), digitAt65_lt74 2 _⟩)
    apply hne
    apply hinj
    exact eq_of_digits74 (s := 2) (by norm_num)
      (hdig1 d d') (congrArg Fin.val hdig)

/-- 三切片有序对 swap 引理（有限判定）。 -/
theorem three_slice_swap74 (u v : Fin 3 → Fin 3)
    (huv : ∀ i, u i ≠ v i) :
    ∃ i i' : Fin 3, i ≠ i'
      ∧ (u i ≠ v i' ∨ v i ≠ u i') := by
  revert u v huv
  decide

/-- 五个 `Fin 2` 值中三者相同（有限判定）。 -/
theorem five_fin2_three74 (f : Fin 5 → Fin 2) :
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k
      ∧ f i = f j ∧ f i = f k := by
  revert f
  decide

/-- 四个 `Fin 3` 值中两者相同（有限判定）。 -/
theorem four_fin3_pair74 (f : Fin 4 → Fin 3) :
    ∃ i j : Fin 4, i ≠ j ∧ f i = f j := by
  revert f
  decide

#check @zmod4_levels74
#check @three_slice_swap74
#print axioms three_slice_swap74


/-- 点对版 pure fst consumer。 -/
theorem false_of_pure_fst_points74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hspec : IsSpectralPair S Y)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (hiS : i ∉ sel65 (toCrt74 S) 0)
    {y y' : Red 3 2 p} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (horder : addOrderOf (y'.1 - y.1) = 3 ^ i)
    (h2 : y'.2.1 = y.2.1) (h3 : y'.2.2 = y.2.2) : False := by
  apply false_of_pure_diff_fst74 hp hp2 hp3 hspec hi1 hi2 hiS
  refine ⟨y, hy, y', hy', ?_, ?_, ?_, ?_⟩
  · intro heq
    subst heq
    simp at horder
    have hpow : 3 ^ 1 ≤ 3 ^ i :=
      Nat.pow_le_pow_right (by norm_num) hi1
    omega
  · exact horder
  · show y'.2.1 - y.2.1 = 0
    rw [h2, sub_self]
  · show y'.2.2 - y.2.2 = 0
    rw [h3, sub_self]

/-- 点对版 pure snd consumer。 -/
theorem false_of_pure_snd_points74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hspec : IsSpectralPair S Y)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hjS : j ∉ sel65 (toCrt74 S) 1)
    {y y' : Red 3 2 p} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (h1 : y'.1 = y.1)
    (horder : addOrderOf (y'.2.1 - y.2.1) = 2 ^ j)
    (h3 : y'.2.2 = y.2.2) : False := by
  apply false_of_pure_diff_snd74 hp hp2 hp3 hspec hj1 hj2 hjS
  refine ⟨y, hy, y', hy', ?_, ?_, ?_, ?_⟩
  · intro heq
    subst heq
    simp at horder
    have hpow : 2 ^ 1 ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num) hj1
    omega
  · show y'.1 - y.1 = 0
    rw [h1, sub_self]
  · exact horder
  · show y'.2.2 - y.2.2 = 0
    rw [h3, sub_self]

/-- 点对版 both-unmarked consumer。 -/
theorem false_of_both_points74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hStiles : TilesG S)
    (hcardS : S.card = 3 * p ∨ S.card = 6 * p)
    (hspec : IsSpectralPair S Y)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hiS : i ∉ sel65 (toCrt74 S) 0)
    (hjS : j ∉ sel65 (toCrt74 S) 1)
    {y y' z z' : Red 3 2 p}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (hz : z ∈ Y) (hz' : z' ∈ Y)
    (horder1 : addOrderOf (y'.1 - y.1) = 3 ^ i)
    (horder2 : addOrderOf (y'.2.1 - y.2.1) = 2 ^ j)
    (h3same : y'.2.2 = y.2.2)
    (horder1' : addOrderOf (z'.1 - z.1) = 3 ^ i)
    (horder2' : addOrderOf (z'.2.1 - z.2.1) = 2 ^ j)
    (h3cross : z'.2.2 ≠ z.2.2) : False := by
  apply false_of_both_unmarked_diffs74 hp hp2 hp3 hStiles
    hcardS hspec hi1 hi2 hj1 hj2 hiS hjS
  · refine ⟨y, hy, y', hy', ?_, horder1, horder2, ?_⟩
    · intro heq
      subst heq
      simp at horder1
      have hpow : 3 ^ 1 ≤ 3 ^ i :=
        Nat.pow_le_pow_right (by norm_num) hi1
      omega
    · show y'.2.2 - y.2.2 = 0
      rw [h3same, sub_self]
  · refine ⟨z, hz, z', hz', ?_, horder1', horder2', ?_⟩
    · intro heq
      subst heq
      exact h3cross rfl
    · show addOrderOf (z'.2.2 - z.2.2) = p
      apply addOrderOf_zmod_prime74 hp
      exact sub_ne_zero.mpr h3cross

#check @false_of_both_points74
#print axioms false_of_both_points74


/-! ## §9 反射 selected lists -/

/-- card `6p`：`e' = 3 - e`。 -/
theorem reflect_e_card6_74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hStiles : TilesG S) (hYtiles : TilesG Y)
    (hcardS : S.card = 6 * p) (hcardY : Y.card = 6 * p)
    (hspec : IsSpectralPair S Y)
    {e f e' f' : ℕ}
    (he : e = 1 ∨ e = 2) (he' : e' = 1 ∨ e' = 2)
    (hf' : f' = 1 ∨ f' = 2)
    (hselS0 : sel65 (toCrt74 S) 0 = {e})
    (hselY0 : sel65 (toCrt74 Y) 0 = {e'})
    (hselY1 : sel65 (toCrt74 Y) 1 = {f'})
    (hselY2 : sel65 (toCrt74 Y) 2 = {1}) :
    e' = 3 - e := by
  classical
  have hYCM : CM65 (toCrt74 Y) :=
    cm65_toCrt74 hp hp2 hp3 hYtiles
  by_contra hne
  have hee : e' = e := by omega
  subst hee
  obtain ⟨P, hP, hrep⟩ := exists_param6_74 hp hp2 hp3 hYCM
    hselY0 hselY1 hselY2
  -- 未选第二 digit 在 d3 上重复 ⇒ 第二坐标相等
  have hrepeat : ∃ d3 d3' : Fin 3, d3 ≠ d3'
      ∧ (P d3' 0 0).2.1 = (P d3 0 0).2.1 := by
    by_cases hf'1 : f' = 1
    · subst hf'1
      obtain ⟨d3, d3', hne, hdig⟩ := exists_repeat_fin2_74
        (fun d3 => ⟨digitAt65 2 (P d3 0 0).2.1,
          digitAt65_lt74 2 _⟩)
      refine ⟨d3, d3', hne, ?_⟩
      apply eq_of_digits74 (s := 2) (by norm_num)
      · rw [(hP d3' 0 0).2.2.1, (hP d3 0 0).2.2.1]
      · exact congrArg Fin.val hdig.symm
    · have hf'2 : f' = 2 := by omega
      subst hf'2
      obtain ⟨d3, d3', hne, hdig⟩ := exists_repeat_fin2_74
        (fun d3 => ⟨digitAt65 1 (P d3 0 0).2.1,
          digitAt65_lt74 1 _⟩)
      refine ⟨d3, d3', hne, ?_⟩
      apply eq_of_digits74 (s := 2) (by norm_num)
      · exact congrArg Fin.val hdig.symm
      · rw [(hP d3' 0 0).2.2.1, (hP d3 0 0).2.2.1]
  obtain ⟨d3, d3', hdne, hsecond⟩ := hrepeat
  rcases he with rfl | rfl
  · -- e = e' = 1：pure fst level 2
    apply false_of_pure_fst_points74 hp hp2 hp3 hspec
      (i := 2) (by norm_num) (by norm_num) ?_
      (hP d3 0 0).1 (hP d3' 0 0).1 ?_ hsecond ?_
    · rw [hselS0]
      simp
    · apply order_of_digit_one_ne74 (by norm_num)
      rw [(hP d3 0 0).2.1, (hP d3' 0 0).2.1]
      exact fun h => hdne (Fin.ext h)
    · rw [(hP d3' 0 0).2.2.2, (hP d3 0 0).2.2.2]
  · -- e = e' = 2：α 行无关 + pure fst level 1
    have hαindep : ∀ d3 d3' d2,
        digitAt65 1 (P d3 d2 0).1
          = digitAt65 1 (P d3' d2 0).1 := by
      rcases hf' with rfl | rfl
      · exact alpha_indep_slice21_74 hp hp2 hp3 hYCM
          (Or.inr hcardY) hselY0 hselY1 hP hrep 0
      · exact (classify_slice22_74 hp hp2 hp3 hYCM
          (Or.inr hcardY) hselY0 hselY1 hP hrep 0).1
    apply false_of_pure_fst_points74 hp hp2 hp3 hspec
      (i := 1) (by norm_num) (by norm_num) ?_
      (hP d3 0 0).1 (hP d3' 0 0).1 ?_ hsecond ?_
    · rw [hselS0]
      simp
    · apply order_of_digit_eq_ne74 (by norm_num)
      · exact hαindep d3 d3' 0
      · rw [(hP d3 0 0).2.1, (hP d3' 0 0).2.1]
        exact fun h => hdne (Fin.ext h)
    · rw [(hP d3' 0 0).2.2.2, (hP d3 0 0).2.2.2]

#check @reflect_e_card6_74
#print axioms reflect_e_card6_74


/-- 两切片 β 各单射 ⇒ 跨切片异行 β 不等对。 -/
theorem cross_beta_unequal74 {β : ZMod p → Fin 3 → ZMod (2 ^ 2)}
    (hinj : ∀ j, Function.Injective (β j))
    {j j' : ZMod p} (hjj : j ≠ j') :
    ∃ d d' : Fin 3, d ≠ d' ∧ β j d ≠ β j' d' := by
  by_contra h
  push_neg at h
  have h1 : β j 0 = β j' 1 := h 0 1 (by decide)
  have h2 : β j 2 = β j' 1 := h 2 1 (by decide)
  have : (0 : Fin 3) = 2 := hinj j (h1.trans h2.symm)
  exact (by decide : (0 : Fin 3) ≠ 2) this

/-- `ZMod 4` 不等值的差 level 是 1 或 2。 -/
theorem zmod4_diff_level74 {x x' : ZMod (2 ^ 2)}
    (h : x' ≠ x) :
    addOrderOf (x' - x) = 2 ^ 1
      ∨ addOrderOf (x' - x) = 2 ^ 2 := by
  by_cases hdig1 : digitAt65 1 x = digitAt65 1 x'
  · left
    apply order_of_digit_eq_ne74 (by norm_num) hdig1
    intro hdig2
    exact h (eq_of_digits74 (s := 2) (by norm_num)
      hdig1 hdig2).symm
  · right
    exact order_of_digit_one_ne74 (by norm_num) hdig1

/-- card `3p`：`e' = 3 - e`。 -/
theorem reflect_e_card3_74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hStiles : TilesG S) (hYtiles : TilesG Y)
    (hcardS : S.card = 3 * p) (hcardY : Y.card = 3 * p)
    (hspec : IsSpectralPair S Y)
    {e e' : ℕ}
    (he : e = 1 ∨ e = 2) (he' : e' = 1 ∨ e' = 2)
    (hselS0 : sel65 (toCrt74 S) 0 = {e})
    (hselS1 : sel65 (toCrt74 S) 1 = ∅)
    (hselY0 : sel65 (toCrt74 Y) 0 = {e'})
    (hselY1 : sel65 (toCrt74 Y) 1 = ∅)
    (hselY2 : sel65 (toCrt74 Y) 2 = {1}) :
    e' = 3 - e := by
  classical
  have hp5 : 5 ≤ p := by
    by_contra h
    push_neg at h
    have h2le := hp.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hp
  have h01 : (0 : ZMod p) ≠ 1 := by
    haveI : Fact (1 < p) := ⟨by omega⟩
    exact Ne.symm one_ne_zero
  have hYCM : CM65 (toCrt74 Y) :=
    cm65_toCrt74 hp hp2 hp3 hYtiles
  by_contra hne
  have hee : e' = e := by omega
  subst hee
  obtain ⟨P, hP, hrep⟩ := exists_param3_74 hp hp2 hp3 hYCM
    hselY0 hselY1 hselY2
  rcases he with rfl | rfl
  · -- e = e' = 1
    have hinj : ∀ j, Function.Injective
        (fun d3 => (P d3 j).2.1) := by
      intro j d3 d3' hβ
      by_contra hdne
      exact false_of_pure_fst_points74 hp hp2 hp3 hspec
        (i := 2) (by norm_num) (by norm_num)
        (by rw [hselS0]; simp)
        (hP d3 j).1 (hP d3' j).1
        (order_of_digit_one_ne74 (by norm_num) (by
          rw [(hP d3 j).2.1, (hP d3' j).2.1]
          exact fun h => hdne (Fin.ext h)))
        hβ.symm
        (by rw [(hP d3' j).2.2, (hP d3 j).2.2])
    obtain ⟨⟨d1, d1', hd1, hlevel1⟩,
      ⟨d2, d2', hd2, hlevel2⟩⟩ :=
      zmod4_levels74 (hinj 0)
    obtain ⟨dc, dc', hdc, hβne⟩ :=
      cross_beta_unequal74 hinj (j := (0 : ZMod p))
        (j' := (1 : ZMod p)) h01
    rcases zmod4_diff_level74 hβne.symm with hlevel | hlevel
    · exact false_of_both_points74 hp hp2 hp3 hStiles
        (Or.inl hcardS) hspec (i := 2) (j := 1)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [hselS0]; simp)
        (by rw [hselS1]; simp)
        (hP d1 0).1 (hP d1' 0).1 (hP dc 0).1 (hP dc' 1).1
        (order_of_digit_one_ne74 (by norm_num) (by
          rw [(hP d1 0).2.1, (hP d1' 0).2.1]
          exact fun h => hd1 (Fin.ext h)))
        hlevel1
        (by rw [(hP d1' 0).2.2, (hP d1 0).2.2])
        (order_of_digit_one_ne74 (by norm_num) (by
          rw [(hP dc 0).2.1, (hP dc' 1).2.1]
          exact fun h => hdc (Fin.ext h)))
        hlevel
        (by
          rw [(hP dc' 1).2.2, (hP dc 0).2.2]
          exact Ne.symm h01)
    · exact false_of_both_points74 hp hp2 hp3 hStiles
        (Or.inl hcardS) hspec (i := 2) (j := 2)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [hselS0]; simp)
        (by rw [hselS1]; simp)
        (hP d2 0).1 (hP d2' 0).1 (hP dc 0).1 (hP dc' 1).1
        (order_of_digit_one_ne74 (by norm_num) (by
          rw [(hP d2 0).2.1, (hP d2' 0).2.1]
          exact fun h => hd2 (Fin.ext h)))
        hlevel2
        (by rw [(hP d2' 0).2.2, (hP d2 0).2.2])
        (order_of_digit_one_ne74 (by norm_num) (by
          rw [(hP dc 0).2.1, (hP dc' 1).2.1]
          exact fun h => hdc (Fin.ext h)))
        hlevel
        (by
          rw [(hP dc' 1).2.2, (hP dc 0).2.2]
          exact Ne.symm h01)
  · -- e = e' = 2
    have hαconst : ∀ (j : ZMod p) (d3 d3' : Fin 3),
        digitAt65 1 (P d3 j).1 = digitAt65 1 (P d3' j).1 :=
      fun j d3 d3' => alpha_const_slice3_74 hp hp2 hp3 hYCM
        (Or.inl hcardY) hselY0 hP hrep j d3 d3'
    have hinj : ∀ j, Function.Injective
        (fun d3 => (P d3 j).2.1) := by
      intro j d3 d3' hβ
      by_contra hdne
      exact false_of_pure_fst_points74 hp hp2 hp3 hspec
        (i := 1) (by norm_num) (by norm_num)
        (by rw [hselS0]; simp)
        (hP d3 j).1 (hP d3' j).1
        (order_of_digit_eq_ne74 (by norm_num)
          (hαconst j d3 d3') (by
            rw [(hP d3 j).2.1, (hP d3' j).2.1]
            exact fun h => hdne (Fin.ext h)))
        hβ.symm
        (by rw [(hP d3' j).2.2, (hP d3 j).2.2])
    -- 四切片中两切片 α 相同
    obtain ⟨i, k, hik, hαik⟩ := four_fin3_pair74
      (fun i : Fin 4 => ⟨digitAt65 1
        (P 0 ((i.val : ℕ) : ZMod p)).1,
        digitAt65_lt74 1 _⟩)
    set j : ZMod p := ((i.val : ℕ) : ZMod p) with hjdef
    set j' : ZMod p := ((k.val : ℕ) : ZMod p) with hj'def
    have hjj : j ≠ j' := by
      intro h
      apply hik
      apply Fin.ext
      have hval := congrArg ZMod.val h
      rw [hjdef, hj'def, ZMod.val_natCast_of_lt (by
        have := i.isLt; omega), ZMod.val_natCast_of_lt (by
        have := k.isLt; omega)] at hval
      exact hval
    have hαjj : ∀ d3 d3' : Fin 3,
        digitAt65 1 (P d3 j).1
          = digitAt65 1 (P d3' j').1 := by
      intro d3 d3'
      rw [hαconst j d3 0, hαconst j' d3' 0]
      exact congrArg Fin.val hαik
    obtain ⟨⟨d1, d1', hd1, hlevel1⟩,
      ⟨d2, d2', hd2, hlevel2⟩⟩ :=
      zmod4_levels74 (hinj j)
    obtain ⟨dc, dc', hdc, hβne⟩ :=
      cross_beta_unequal74 hinj hjj
    rcases zmod4_diff_level74 hβne.symm with hlevel | hlevel
    · exact false_of_both_points74 hp hp2 hp3 hStiles
        (Or.inl hcardS) hspec (i := 1) (j := 1)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [hselS0]; simp)
        (by rw [hselS1]; simp)
        (hP d1 j).1 (hP d1' j).1 (hP dc j).1 (hP dc' j').1
        (order_of_digit_eq_ne74 (by norm_num)
          (hαconst j d1 d1') (by
            rw [(hP d1 j).2.1, (hP d1' j).2.1]
            exact fun h => hd1 (Fin.ext h)))
        hlevel1
        (by rw [(hP d1' j).2.2, (hP d1 j).2.2])
        (order_of_digit_eq_ne74 (by norm_num)
          (hαjj dc dc') (by
            rw [(hP dc j).2.1, (hP dc' j').2.1]
            exact fun h => hdc (Fin.ext h)))
        hlevel
        (by rw [(hP dc' j').2.2, (hP dc j).2.2]
            exact Ne.symm hjj)
    · exact false_of_both_points74 hp hp2 hp3 hStiles
        (Or.inl hcardS) hspec (i := 1) (j := 2)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [hselS0]; simp)
        (by rw [hselS1]; simp)
        (hP d2 j).1 (hP d2' j).1 (hP dc j).1 (hP dc' j').1
        (order_of_digit_eq_ne74 (by norm_num)
          (hαconst j d2 d2') (by
            rw [(hP d2 j).2.1, (hP d2' j).2.1]
            exact fun h => hd2 (Fin.ext h)))
        hlevel2
        (by rw [(hP d2' j).2.2, (hP d2 j).2.2])
        (order_of_digit_eq_ne74 (by norm_num)
          (hαjj dc dc') (by
            rw [(hP dc j).2.1, (hP dc' j').2.1]
            exact fun h => hdc (Fin.ext h)))
        hlevel
        (by rw [(hP dc' j').2.2, (hP dc j).2.2]
            exact Ne.symm hjj)

#check @reflect_e_card3_74
#print axioms reflect_e_card3_74


/-- type `(2,2)` mate + `f = f' = 2`、`e = 1` 的 both-unmarked
矛盾（`f` 反射的直接半边，另一半边 swap 调用）。 -/
theorem false_of_type22_f2_74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hStiles : TilesG S) (hYtiles : TilesG Y)
    (hcardS : S.card = 6 * p) (hcardY : Y.card = 6 * p)
    (hspec : IsSpectralPair S Y)
    (hselS0 : sel65 (toCrt74 S) 0 = {1})
    (hselS1 : sel65 (toCrt74 S) 1 = {2})
    (hselY0 : sel65 (toCrt74 Y) 0 = {2})
    (hselY1 : sel65 (toCrt74 Y) 1 = {2})
    (hselY2 : sel65 (toCrt74 Y) 2 = {1}) : False := by
  classical
  have hp5 : 5 ≤ p := by
    by_contra h
    push_neg at h
    have h2le := hp.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hp
  have hYCM : CM65 (toCrt74 Y) :=
    cm65_toCrt74 hp hp2 hp3 hYtiles
  obtain ⟨P, hP, hrep⟩ := exists_param6_74 hp hp2 hp3 hYCM
    hselY0 hselY1 hselY2
  -- 每切片分类 + pure snd 迫 β 常值、α 两列不同
  have hclass : ∀ j : ZMod p,
      (∀ d3 d3' d2,
          digitAt65 1 (P d3 d2 j).1
            = digitAt65 1 (P d3' d2 j).1)
        ∧ (∀ d3 d2 d2',
            digitAt65 1 (P d3 d2 j).2.1
              = digitAt65 1 (P d3 d2' j).2.1)
        ∧ (∀ d3 d2 d3' d2',
            digitAt65 1 (P d3 d2 j).2.1
              = digitAt65 1 (P d3' d2' j).2.1)
        ∧ digitAt65 1 (P 0 0 j).1
            ≠ digitAt65 1 (P 0 1 j).1 := by
    intro j
    obtain ⟨hαindep, hβindep, hconst⟩ :=
      classify_slice22_74 hp hp2 hp3 hYCM (Or.inr hcardY)
        hselY0 hselY1 hP hrep j
    have hαcols : digitAt65 1 (P 0 0 j).1
        ≠ digitAt65 1 (P 0 1 j).1 := by
      intro hαeq
      exact false_of_pure_snd_points74 hp hp2 hp3 hspec
        (j := 1) (by norm_num) (by norm_num)
        (by rw [hselS1]; simp)
        (hP 0 0 j).1 (hP 0 1 j).1
        (eq_of_digits74 (s := 3) (by norm_num) hαeq.symm
          (by rw [(hP 0 1 j).2.1, (hP 0 0 j).2.1]))
        (order_of_digit_eq_ne74 (by norm_num)
          (hβindep 0 0 1)
          (by rw [(hP 0 0 j).2.2.1, (hP 0 1 j).2.2.1]
              decide))
        (by rw [(hP 0 1 j).2.2.2, (hP 0 0 j).2.2.2])
    have hβconst : ∀ d3 d2 d3' d2',
        digitAt65 1 (P d3 d2 j).2.1
          = digitAt65 1 (P d3' d2' j).2.1 := by
      rcases hconst with hαconst | hβconst
      · exfalso
        exact hαcols (hαconst 0 0 0 1)
      · exact hβconst
    exact ⟨hαindep, hβindep, hβconst, hαcols⟩
  -- 五切片中三切片 β 常值相同
  obtain ⟨i1, i2, i3, hi12, hi13, hi23, hb12, hb13⟩ :=
    five_fin2_three74 (fun i : Fin 5 =>
      ⟨digitAt65 1 (P 0 0 ((i.val : ℕ) : ZMod p)).2.1,
        digitAt65_lt74 1 _⟩)
  -- 三切片 α 有序对 swap
  set sl : Fin 3 → ZMod p := fun t =>
    if t = 0 then ((i1.val : ℕ) : ZMod p)
    else if t = 1 then ((i2.val : ℕ) : ZMod p)
    else ((i3.val : ℕ) : ZMod p)
    with hsldef
  have hslinj : ∀ a b : Fin 3, a ≠ b → sl a ≠ sl b := by
    intro a b hab h
    apply hab
    have hval := congrArg ZMod.val h
    have hi1lt : i1.val < p := by have := i1.isLt; omega
    have hi2lt : i2.val < p := by have := i2.isLt; omega
    have hi3lt : i3.val < p := by have := i3.isLt; omega
    fin_cases a <;> fin_cases b <;>
      simp [hsldef, ZMod.val_natCast_of_lt hi1lt,
        ZMod.val_natCast_of_lt hi2lt,
        ZMod.val_natCast_of_lt hi3lt] at hval
    · exact absurd rfl hab
    · exact absurd (Fin.ext hval) hi12
    · exact absurd (Fin.ext hval) hi13
    · exact absurd (Fin.ext hval.symm) hi12
    · exact absurd rfl hab
    · exact absurd (Fin.ext hval) hi23
    · exact absurd (Fin.ext hval.symm) hi13
    · exact absurd (Fin.ext hval.symm) hi23
    · exact absurd rfl hab
  obtain ⟨a, b, hab, hswap⟩ := three_slice_swap74
    (fun t => ⟨digitAt65 1 (P 0 0 (sl t)).1,
      digitAt65_lt74 1 _⟩)
    (fun t => ⟨digitAt65 1 (P 0 1 (sl t)).1,
      digitAt65_lt74 1 _⟩)
    (fun t h => (hclass (sl t)).2.2.2
      (congrArg Fin.val h))
  have hβsame : ∀ (c c' : Fin 2),
      digitAt65 1 (P 0 c (sl a)).2.1
        = digitAt65 1 (P 0 c' (sl b)).2.1 := by
    intro c c'
    rw [(hclass (sl a)).2.2.1 0 c 0 0,
      (hclass (sl b)).2.2.1 0 c' 0 0]
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · show digitAt65 1 (P 0 0 ((i1.val : ℕ) : ZMod p)).2.1
          = digitAt65 1 (P 0 0 ((i2.val : ℕ) : ZMod p)).2.1
      exact congrArg Fin.val hb12
    · show digitAt65 1 (P 0 0 ((i1.val : ℕ) : ZMod p)).2.1
          = digitAt65 1 (P 0 0 ((i3.val : ℕ) : ZMod p)).2.1
      exact congrArg Fin.val hb13
    · show digitAt65 1 (P 0 0 ((i2.val : ℕ) : ZMod p)).2.1
          = digitAt65 1 (P 0 0 ((i1.val : ℕ) : ZMod p)).2.1
      exact congrArg Fin.val hb12.symm
    · exact absurd rfl hab
    · show digitAt65 1 (P 0 0 ((i2.val : ℕ) : ZMod p)).2.1
          = digitAt65 1 (P 0 0 ((i3.val : ℕ) : ZMod p)).2.1
      exact congrArg Fin.val (hb12.symm.trans hb13)
    · show digitAt65 1 (P 0 0 ((i3.val : ℕ) : ZMod p)).2.1
          = digitAt65 1 (P 0 0 ((i1.val : ℕ) : ZMod p)).2.1
      exact congrArg Fin.val hb13.symm
    · show digitAt65 1 (P 0 0 ((i3.val : ℕ) : ZMod p)).2.1
          = digitAt65 1 (P 0 0 ((i2.val : ℕ) : ZMod p)).2.1
      exact congrArg Fin.val (hb13.symm.trans hb12)
    · exact absurd rfl hab
  -- 同切片对（sl a）与跨切片对
  rcases hswap with hswap | hswap
  · exact false_of_both_points74 hp hp2 hp3 hStiles
      (Or.inr hcardS) hspec (i := 2) (j := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hselS0]; simp)
      (by rw [hselS1]; simp)
      (hP 0 0 (sl a)).1 (hP 0 1 (sl a)).1
      (hP 0 0 (sl a)).1 (hP 0 1 (sl b)).1
      (order_of_digit_one_ne74 (by norm_num)
        (hclass (sl a)).2.2.2)
      (order_of_digit_eq_ne74 (by norm_num)
        ((hclass (sl a)).2.1 0 0 1)
        (by rw [(hP 0 0 (sl a)).2.2.1,
            (hP 0 1 (sl a)).2.2.1]; decide))
      (by rw [(hP 0 1 (sl a)).2.2.2,
          (hP 0 0 (sl a)).2.2.2])
      (order_of_digit_one_ne74 (by norm_num)
        (fun h => hswap (Fin.ext h)))
      (order_of_digit_eq_ne74 (by norm_num)
        (hβsame 0 1)
        (by rw [(hP 0 0 (sl a)).2.2.1,
            (hP 0 1 (sl b)).2.2.1]; decide))
      (by rw [(hP 0 1 (sl b)).2.2.2,
          (hP 0 0 (sl a)).2.2.2]
          exact Ne.symm (hslinj a b hab))
  · exact false_of_both_points74 hp hp2 hp3 hStiles
      (Or.inr hcardS) hspec (i := 2) (j := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hselS0]; simp)
      (by rw [hselS1]; simp)
      (hP 0 0 (sl a)).1 (hP 0 1 (sl a)).1
      (hP 0 1 (sl a)).1 (hP 0 0 (sl b)).1
      (order_of_digit_one_ne74 (by norm_num)
        (hclass (sl a)).2.2.2)
      (order_of_digit_eq_ne74 (by norm_num)
        ((hclass (sl a)).2.1 0 0 1)
        (by rw [(hP 0 0 (sl a)).2.2.1,
            (hP 0 1 (sl a)).2.2.1]; decide))
      (by rw [(hP 0 1 (sl a)).2.2.2,
          (hP 0 0 (sl a)).2.2.2])
      (order_of_digit_one_ne74 (by norm_num)
        (fun h => hswap (Fin.ext h)))
      (order_of_digit_eq_ne74 (by norm_num)
        (hβsame 1 0)
        (by rw [(hP 0 1 (sl a)).2.2.1,
            (hP 0 0 (sl b)).2.2.1]; decide))
      (by rw [(hP 0 0 (sl b)).2.2.2,
          (hP 0 1 (sl a)).2.2.2]
          exact Ne.symm (hslinj a b hab))

#check @false_of_type22_f2_74
#print axioms false_of_type22_f2_74


/-- card `6p`，已知 `e' = 3 - e`：`f' = 3 - f`。 -/
theorem reflect_f_card6_74 {S Y : Finset (Red 3 2 p)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hStiles : TilesG S) (hYtiles : TilesG Y)
    (hcardS : S.card = 6 * p) (hcardY : Y.card = 6 * p)
    (hspec : IsSpectralPair S Y)
    {e f e' f' : ℕ}
    (he : e = 1 ∨ e = 2) (hf : f = 1 ∨ f = 2)
    (he' : e' = 1 ∨ e' = 2) (hf' : f' = 1 ∨ f' = 2)
    (herefl : e' = 3 - e)
    (hselS0 : sel65 (toCrt74 S) 0 = {e})
    (hselS1 : sel65 (toCrt74 S) 1 = {f})
    (hselS2 : sel65 (toCrt74 S) 2 = {1})
    (hselY0 : sel65 (toCrt74 Y) 0 = {e'})
    (hselY1 : sel65 (toCrt74 Y) 1 = {f'})
    (hselY2 : sel65 (toCrt74 Y) 2 = {1}) :
    f' = 3 - f := by
  classical
  have hp5 : 5 ≤ p := by
    by_contra h
    push_neg at h
    have h2le := hp.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hp
  have hYCM : CM65 (toCrt74 Y) :=
    cm65_toCrt74 hp hp2 hp3 hYtiles
  by_contra hne
  have hff : f' = f := by omega
  subst hff
  rcases hf with rfl | rfl
  · -- f = f' = 1
    obtain ⟨P, hP, hrep⟩ := exists_param6_74 hp hp2 hp3 hYCM
      hselY0 hselY1 hselY2
    have hcastne : ∀ a b : Fin 3, a ≠ b →
        ((a.val : ℕ) : ZMod p) ≠ ((b.val : ℕ) : ZMod p) := by
      intro a b hab h
      apply hab
      apply Fin.ext
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by
        have := a.isLt; omega),
        ZMod.val_natCast_of_lt (by
        have := b.isLt; omega)] at hval
      exact hval
    rcases he' with rfl | rfl
    · -- e' = 1, e = 2, type (1,1)
      have he2 : e = 2 := by omega
      subst he2
      have hdigcols : ∀ j : ZMod p,
          digitAt65 2 (P 0 0 j).1
            ≠ digitAt65 2 (P 0 1 j).1 := by
        intro j hdig
        exact false_of_pure_snd_points74 hp hp2 hp3 hspec
          (j := 2) (by norm_num) (by norm_num)
          (by rw [hselS1]; simp)
          (hP 0 0 j).1 (hP 0 1 j).1
          (eq_of_digits74 (s := 3) (by norm_num)
            (by rw [(hP 0 0 j).2.1, (hP 0 1 j).2.1])
            hdig.symm)
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 j).2.2.1, (hP 0 1 j).2.2.1]
            decide))
          (by rw [(hP 0 1 j).2.2.2, (hP 0 0 j).2.2.2])
      obtain ⟨a, b, hab, hswap⟩ := three_slice_swap74
        (fun t => ⟨digitAt65 2
          (P 0 0 ((t.val : ℕ) : ZMod p)).1,
          digitAt65_lt74 2 _⟩)
        (fun t => ⟨digitAt65 2
          (P 0 1 ((t.val : ℕ) : ZMod p)).1,
          digitAt65_lt74 2 _⟩)
        (fun t h => hdigcols _ (congrArg Fin.val h))
      set ja : ZMod p := ((a.val : ℕ) : ZMod p) with hjadef
      set jb : ZMod p := ((b.val : ℕ) : ZMod p) with hjbdef
      rcases hswap with hswap | hswap
      · exact false_of_both_points74 hp hp2 hp3 hStiles
          (Or.inr hcardS) hspec (i := 1) (j := 2)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by rw [hselS0]; simp)
          (by rw [hselS1]; simp)
          (hP 0 0 ja).1 (hP 0 1 ja).1
          (hP 0 0 ja).1 (hP 0 1 jb).1
          (order_of_digit_eq_ne74 (by norm_num)
            (by rw [(hP 0 0 ja).2.1, (hP 0 1 ja).2.1])
            (hdigcols ja))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 ja).2.2.1, (hP 0 1 ja).2.2.1]
            decide))
          (by rw [(hP 0 1 ja).2.2.2, (hP 0 0 ja).2.2.2])
          (order_of_digit_eq_ne74 (by norm_num)
            (by rw [(hP 0 0 ja).2.1, (hP 0 1 jb).2.1])
            (fun h => hswap (Fin.ext h)))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 ja).2.2.1, (hP 0 1 jb).2.2.1]
            decide))
          (by rw [(hP 0 1 jb).2.2.2, (hP 0 0 ja).2.2.2]
              exact Ne.symm (hcastne a b hab))
      · exact false_of_both_points74 hp hp2 hp3 hStiles
          (Or.inr hcardS) hspec (i := 1) (j := 2)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by rw [hselS0]; simp)
          (by rw [hselS1]; simp)
          (hP 0 0 ja).1 (hP 0 1 ja).1
          (hP 0 1 ja).1 (hP 0 0 jb).1
          (order_of_digit_eq_ne74 (by norm_num)
            (by rw [(hP 0 0 ja).2.1, (hP 0 1 ja).2.1])
            (hdigcols ja))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 ja).2.2.1, (hP 0 1 ja).2.2.1]
            decide))
          (by rw [(hP 0 1 ja).2.2.2, (hP 0 0 ja).2.2.2])
          (order_of_digit_eq_ne74 (by norm_num)
            (by rw [(hP 0 1 ja).2.1, (hP 0 0 jb).2.1])
            (fun h => hswap (Fin.ext h)))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 1 ja).2.2.1, (hP 0 0 jb).2.2.1]
            decide))
          (by rw [(hP 0 0 jb).2.2.2, (hP 0 1 ja).2.2.2]
              exact Ne.symm (hcastne a b hab))
    · -- e' = 2, e = 1, type (2,1)
      have he1 : e = 1 := by omega
      subst he1
      have hαindep : ∀ (j : ZMod p) (d3 d3' : Fin 3)
          (d2 : Fin 2),
          digitAt65 1 (P d3 d2 j).1
            = digitAt65 1 (P d3' d2 j).1 :=
        fun j => alpha_indep_slice21_74 hp hp2 hp3 hYCM
          (Or.inr hcardY) hselY0 hselY1 hP hrep j
      have hαcols : ∀ j : ZMod p,
          digitAt65 1 (P 0 0 j).1
            ≠ digitAt65 1 (P 0 1 j).1 := by
        intro j hα
        exact false_of_pure_snd_points74 hp hp2 hp3 hspec
          (j := 2) (by norm_num) (by norm_num)
          (by rw [hselS1]; simp)
          (hP 0 0 j).1 (hP 0 1 j).1
          (eq_of_digits74 (s := 3) (by norm_num) hα.symm
            (by rw [(hP 0 1 j).2.1, (hP 0 0 j).2.1]))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 j).2.2.1, (hP 0 1 j).2.2.1]
            decide))
          (by rw [(hP 0 1 j).2.2.2, (hP 0 0 j).2.2.2])
      obtain ⟨a, b, hab, hswap⟩ := three_slice_swap74
        (fun t => ⟨digitAt65 1
          (P 0 0 ((t.val : ℕ) : ZMod p)).1,
          digitAt65_lt74 1 _⟩)
        (fun t => ⟨digitAt65 1
          (P 0 1 ((t.val : ℕ) : ZMod p)).1,
          digitAt65_lt74 1 _⟩)
        (fun t h => hαcols _ (congrArg Fin.val h))
      set ja : ZMod p := ((a.val : ℕ) : ZMod p) with hjadef
      set jb : ZMod p := ((b.val : ℕ) : ZMod p) with hjbdef
      rcases hswap with hswap | hswap
      · exact false_of_both_points74 hp hp2 hp3 hStiles
          (Or.inr hcardS) hspec (i := 2) (j := 2)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by rw [hselS0]; simp)
          (by rw [hselS1]; simp)
          (hP 0 0 ja).1 (hP 1 1 ja).1
          (hP 0 0 ja).1 (hP 1 1 jb).1
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [hαindep ja 1 0 1]
            exact hαcols ja))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 ja).2.2.1, (hP 1 1 ja).2.2.1]
            decide))
          (by rw [(hP 1 1 ja).2.2.2, (hP 0 0 ja).2.2.2])
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [hαindep jb 1 0 1]
            exact fun h => hswap (Fin.ext h)))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 ja).2.2.1, (hP 1 1 jb).2.2.1]
            decide))
          (by rw [(hP 1 1 jb).2.2.2, (hP 0 0 ja).2.2.2]
              exact Ne.symm (hcastne a b hab))
      · exact false_of_both_points74 hp hp2 hp3 hStiles
          (Or.inr hcardS) hspec (i := 2) (j := 2)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by rw [hselS0]; simp)
          (by rw [hselS1]; simp)
          (hP 0 0 ja).1 (hP 1 1 ja).1
          (hP 0 1 ja).1 (hP 1 0 jb).1
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [hαindep ja 1 0 1]
            exact hαcols ja))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 0 ja).2.2.1, (hP 1 1 ja).2.2.1]
            decide))
          (by rw [(hP 1 1 ja).2.2.2, (hP 0 0 ja).2.2.2])
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [hαindep jb 1 0 0]
            exact fun h => hswap (Fin.ext h)))
          (order_of_digit_one_ne74 (by norm_num) (by
            rw [(hP 0 1 ja).2.2.1, (hP 1 0 jb).2.2.1]
            decide))
          (by rw [(hP 1 0 jb).2.2.2, (hP 0 1 ja).2.2.2]
              exact Ne.symm (hcastne a b hab))
  · -- f = f' = 2
    rcases he' with rfl | rfl
    · have he2 : e = 2 := by omega
      subst he2
      exact false_of_type22_f2_74 hp hp2 hp3 hYtiles hStiles
        hcardY hcardS hspec.symm hselY0 hselY1 hselS0 hselS1
        hselS2
    · have he1 : e = 1 := by omega
      subst he1
      exact false_of_type22_f2_74 hp hp2 hp3 hStiles hYtiles
        hcardS hcardY hspec hselS0 hselS1 hselY0 hselY1
        hselY2

#check @reflect_f_card6_74
#print axioms reflect_f_card6_74


/-! ## §10 组装：原签名 `h32` -/

/-- 切片 canonical lambda = actual fold 岸的 dummy 嵌入。 -/
theorem lambda_embed_slice74 {S Y : Finset (Red 3 2 p)}
    (j : ZMod p)
    (hsel0 : sel65 (embedH74 (sliceH Y j)) 0
      = reflSel74 (sel65 (toCrt74 S) 0))
    (hsel1 : sel65 (embedH74 (sliceH Y j)) 1
      = reflSel74 (sel65 (toCrt74 S) 1))
    (hsel2 : sel65 (embedH74 (sliceH Y j)) 2 = ∅) :
    lambda65 (embedH74 (sliceH Y j))
      = embedH74 (A0of74 (toCrt74 S)) := by
  classical
  rw [lambda65, hsel0, hsel1, hsel2]
  ext ⟨x1, x2, x3⟩
  simp only [embedH74, A0of74,
    Finset.mem_product, Finset.mem_image, embedS71]
  constructor
  · rintro ⟨hx1, hx2, hx3⟩
    have hx30 : x3 = 0 := by
      apply ZMod.val_injective
      have hlt := ZMod.val_lt x3
      simp only [pow_zero] at hlt
      simp only [ZMod.val_zero]
      omega
    exact ⟨(x1, x2), ⟨hx1, hx2⟩, by
      simp [hx30]⟩
  · rintro ⟨⟨y1, y2⟩, ⟨hy1, hy2⟩, hxy⟩
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl, rfl⟩ := hxy
    refine ⟨hy1, hy2, ?_⟩
    rw [axisBox65]
    exact Finset.mem_image.mpr
      ⟨(fun _ => (0 : Fin 5) : (∅ : Finset ℕ) → Fin 5), Finset.mem_univ _, by
        apply ZMod.val_injective
        have hlt := ZMod.val_lt (digitSum (L := (∅ : Finset ℕ)) 0 (fun _ => (0 : Fin 5)))
        simp only [pow_zero] at hlt
        simp only [ZMod.val_zero]
        omega⟩

/-- **`h32` 原签名**（batch72B4 `note222_forward73`
的 `h32` 假设逐字）：actual fold source 真供给。 -/
theorem h32_original74 :
    ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j) := by
  classical
  intro p _ hp hp2 hp3 S hStiles hcardS
  have hSCM : CM65 (toCrt74 S) :=
    cm65_toCrt74 hp hp2 hp3 hStiles
  obtain ⟨e, he, hselS0, hselS2⟩ :=
    sel_singleton74 hp hp2 hp3 hSCM (by
      rwa [toCrt74_card])
  refine ⟨A0of74 (toCrt74 S), ?_⟩
  intro Y hspec j
  have hSnonempty : S.Nonempty := by
    apply Finset.card_pos.mp
    rcases hcardS with h | h <;> rw [h] <;>
      have := hp.pos <;> omega
  obtain ⟨-, hYtiles⟩ := tilesG_of_mate (by norm_num)
    (by norm_num) hp (by norm_num)
    hp3 hp2 hSnonempty hspec
  have hcardY : Y.card = 3 * p ∨ Y.card = 6 * p := by
    have hcard := (isSpectralPair_iff_fourier.mp hspec).1
    rw [← hcard]
    exact hcardS
  have hYCM : CM65 (toCrt74 Y) :=
    cm65_toCrt74 hp hp2 hp3 hYtiles
  obtain ⟨e', he', hselY0, hselY2⟩ :=
    sel_singleton74 hp hp2 hp3 hYCM (by
      rwa [toCrt74_card])
  obtain ⟨hCMslice, hselE0, hselE1, hselE2⟩ :=
    slice_layer74 hp hp2 hp3 hYCM hcardY j
  -- selected 反射识别
  have hrefl0 : sel65 (embedH74 (sliceH Y j)) 0
      = reflSel74 (sel65 (toCrt74 S) 0) := by
    rw [hselE0, hselY0, hselS0]
    simp [reflSel74]
    congr 1
    rcases hcardS with hcardS3 | hcardS6
    · have hcardY3 : Y.card = 3 * p :=
        (isSpectralPair_iff_fourier.mp hspec).1.symm.trans
          hcardS3
      exact reflect_e_card3_74 hp hp2 hp3 hStiles hYtiles
        hcardS3 hcardY3 hspec he he' hselS0
        (by
          have h := (sel_cards74 hp hp2 hp3 hSCM (by
            rw [toCrt74_card]; exact Or.inl hcardS3)).2.2
          rcases h with ⟨-, h0⟩ | ⟨h6, -⟩
          · exact Finset.card_eq_zero.mp h0
          · rw [toCrt74_card] at h6; have := hp.pos; omega)
        hselY0
        (by
          have h := (sel_cards74 hp hp2 hp3 hYCM (by
            rw [toCrt74_card]; exact Or.inl hcardY3)).2.2
          rcases h with ⟨-, h0⟩ | ⟨h6, -⟩
          · exact Finset.card_eq_zero.mp h0
          · rw [toCrt74_card] at h6; have := hp.pos; omega)
        hselY2
    · have hcardY6 : Y.card = 6 * p :=
        (isSpectralPair_iff_fourier.mp hspec).1.symm.trans
          hcardS6
      obtain ⟨f, hf, hselS1⟩ : ∃ f : ℕ, (f = 1 ∨ f = 2)
          ∧ sel65 (toCrt74 S) 1 = {f} := by
        have h := (sel_cards74 hp hp2 hp3 hSCM (by
          rw [toCrt74_card]; exact Or.inr hcardS6)).2.2
        rcases h with ⟨h3, -⟩ | ⟨-, h1⟩
        · rw [toCrt74_card] at h3; have := hp.pos; omega
        · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h1
          have hfmem : f ∈ sel65 (toCrt74 S) 1 := by
            rw [hf]; simp
          have hb := sel65_bounds _ 1 f hfmem
          simp [CRTBox.axes] at hb
          exact ⟨f, by omega, hf⟩
      obtain ⟨f', hf', hselY1⟩ : ∃ f' : ℕ,
          (f' = 1 ∨ f' = 2)
            ∧ sel65 (toCrt74 Y) 1 = {f'} := by
        have h := (sel_cards74 hp hp2 hp3 hYCM (by
          rw [toCrt74_card]; exact Or.inr hcardY6)).2.2
        rcases h with ⟨h3, -⟩ | ⟨-, h1⟩
        · rw [toCrt74_card] at h3; have := hp.pos; omega
        · obtain ⟨f', hf'⟩ := Finset.card_eq_one.mp h1
          have hfmem : f' ∈ sel65 (toCrt74 Y) 1 := by
            rw [hf']; simp
          have hb := sel65_bounds _ 1 f' hfmem
          simp [CRTBox.axes] at hb
          exact ⟨f', by omega, hf'⟩
      exact reflect_e_card6_74 (f := f) hp hp2 hp3 hStiles hYtiles
        hcardS6 hcardY6 hspec he he' hf' hselS0 hselY0
        hselY1 hselY2
  have hrefl1 : sel65 (embedH74 (sliceH Y j)) 1
      = reflSel74 (sel65 (toCrt74 S) 1) := by
    rcases hcardS with hcardS3 | hcardS6
    · have hcardY3 : Y.card = 3 * p :=
        (isSpectralPair_iff_fourier.mp hspec).1.symm.trans
          hcardS3
      have hselS1 : sel65 (toCrt74 S) 1 = ∅ := by
        have h := (sel_cards74 hp hp2 hp3 hSCM (by
          rw [toCrt74_card]; exact Or.inl hcardS3)).2.2
        rcases h with ⟨-, h0⟩ | ⟨h6, -⟩
        · exact Finset.card_eq_zero.mp h0
        · rw [toCrt74_card] at h6; have := hp.pos; omega
      have hselY1 : sel65 (toCrt74 Y) 1 = ∅ := by
        have h := (sel_cards74 hp hp2 hp3 hYCM (by
          rw [toCrt74_card]; exact Or.inl hcardY3)).2.2
        rcases h with ⟨-, h0⟩ | ⟨h6, -⟩
        · exact Finset.card_eq_zero.mp h0
        · rw [toCrt74_card] at h6; have := hp.pos; omega
      rw [hselE1, hselY1, hselS1]
      simp [reflSel74]
    · have hcardY6 : Y.card = 6 * p :=
        (isSpectralPair_iff_fourier.mp hspec).1.symm.trans
          hcardS6
      obtain ⟨f, hf, hselS1⟩ : ∃ f : ℕ, (f = 1 ∨ f = 2)
          ∧ sel65 (toCrt74 S) 1 = {f} := by
        have h := (sel_cards74 hp hp2 hp3 hSCM (by
          rw [toCrt74_card]; exact Or.inr hcardS6)).2.2
        rcases h with ⟨h3, -⟩ | ⟨-, h1⟩
        · rw [toCrt74_card] at h3; have := hp.pos; omega
        · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h1
          have hfmem : f ∈ sel65 (toCrt74 S) 1 := by
            rw [hf]; simp
          have hb := sel65_bounds _ 1 f hfmem
          simp [CRTBox.axes] at hb
          exact ⟨f, by omega, hf⟩
      obtain ⟨f', hf', hselY1⟩ : ∃ f' : ℕ,
          (f' = 1 ∨ f' = 2)
            ∧ sel65 (toCrt74 Y) 1 = {f'} := by
        have h := (sel_cards74 hp hp2 hp3 hYCM (by
          rw [toCrt74_card]; exact Or.inr hcardY6)).2.2
        rcases h with ⟨h3, -⟩ | ⟨-, h1⟩
        · rw [toCrt74_card] at h3; have := hp.pos; omega
        · obtain ⟨f', hf'⟩ := Finset.card_eq_one.mp h1
          have hfmem : f' ∈ sel65 (toCrt74 Y) 1 := by
            rw [hf']; simp
          have hb := sel65_bounds _ 1 f' hfmem
          simp [CRTBox.axes] at hb
          exact ⟨f', by omega, hf'⟩
      have herefl : e' = 3 - e :=
        reflect_e_card6_74 (f := f) hp hp2 hp3 hStiles hYtiles
          hcardS6 hcardY6 hspec he he' hf' hselS0 hselY0
          hselY1 hselY2
      have hfrefl : f' = 3 - f :=
        reflect_f_card6_74 hp hp2 hp3 hStiles hYtiles
          hcardS6 hcardY6 hspec he hf he' hf' herefl
          hselS0 hselS1 hselS2 hselY0 hselY1 hselY2
      rw [hselE1, hselY1, hselS1]
      simp [reflSel74, hfrefl]
  have hlam := isSpectralPair_lambda65 (p := 3) (q := 2)
    (r := 5) (a := 2) (b := 2) (c := 0)
    (by norm_num) (by norm_num) (by norm_num) hCMslice
  rw [lambda_embed_slice74 j hrefl0 hrefl1 hselE2] at hlam
  exact (spectralPair_embedS71 (p := 3) (q := 2) 5).mp
    hlam.symm

#check @h32_original74
#print axioms h32_original74

#check @sliceH_card74
#check @fourier_toCrt74
#check @Hfourier74_eq_zero_of_forall74

#print axioms sliceH_card74
#print axioms Hfourier74_eq_zero_of_forall74

end PaqBRC.SquareBatch74A2
