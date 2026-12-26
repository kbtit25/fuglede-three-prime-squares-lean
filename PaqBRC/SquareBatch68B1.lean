module

public import PaqBRC.SquareBatch67B1

@[expose] public section
/-!
# 三平方 batch68 项 B1：67B1 fixed LOW chart 纠正 派单 batch68 B1。67B1 `note222_forward67` 的
`htransOdd/htransEven`（universal fixed LOW chart `selLow67` 在 mate 投影/每片单射）为 **假**：本文件
复现派单精确非空有限 foil 并 REPLACE proxy 为 actual adaptive reflected chart 消费者；67 历史定理 原样保留（import 不改），actual top theorem 不弱化。
* §1 foil（odd）：`S = low_q × low_r × {0}`、 `Y = top_q × top_r × {0}`（`Red q r 2`），product
  Fourier 真谱（`spectralTable_topLine_low` × `spectralPair_product` + 对称）、`|S| = qr`，然 `selLow67` 在 `projH Y` 常零 ⇒ 非单射。⇒
  universal `htransOdd` 假。这不是 Fuglede 反例， 只是 fixed LOW proxy chart 假。
* §2 foil（even）：full `C₂` factor 两岸， `|S| = 2qr`，每片 `sliceH Y j` 上 `selLow67` 常零 ⇒ 非单射。⇒ universal `htransEven` 假。
  `hquota` 不被 foil 否证：foil 每片恰 `qr`。
* §3 adaptive reflected chart：selected list `(εq, εr : Bool)`（actual source pure mark list
  的反射选择）决定 chart 与补集 `D`：`ε = true` 用 LOW chart（`castHom`）+ TOP 补集；`ε = false` 用 TOP chart（high digit）+ LOW 补集，后者不变性
  只在 top-aligned 元上成立（66B1 localized cover 恰消费此形）。不同 CM profile 需不同 `D`，无 fixed canonical complement。
* §4 corrected consumer：`h23/h32` common fold （`TilesG S` 形）与 `hquota` 原样保留； `htransOdd/Even` 换成 selected-list 形：每 `S`
  存在由其 pure mark list 决定的 `(εq, εr)`， 对一切 mate 切片/投影 chart 单射且 aligned （truthful OR / actual common profile，同一
  `(εq, εr)` 对一切 mate 共用）。⇒ 与 67 同结论 的 `note222_forward68`。supply 本体未证者具名 文末，不 claim universal 供给已证。
* §5 q hierarchy / capacity / common mark：source `H` union full column rank（显式输入）⇒ 一切
  target fiber 共一 mark ⇒ true fold 的有限核； capacity 界与 hierarchy 单调性真证，Fourier 输入显式具名不冒充。
* §6 MateCover65 mixed mate OR 未证登记：普通 CM foil 不自动是谱对反例，精确 obligations 文末。
定义对照：`Red/projH/sliceH/selLow67/canonD67` 沿 64B1/67B1 原义未改；本文件新定义 `lowSet68/topSet68/foilS68/foilY68/foilS2_68/
foilY2_68/hiDigit68/axisChart68/axisD68/chart68/ compD68/aligned68`。
-/
set_option linter.unusedSectionVars false
namespace PaqBRC.SquareBatch68B1
open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65B1
open PaqBRC.SquareBatch66B1
open PaqBRC.SquareBatch67B1
/-! ## §1 foil odd：fixed LOW chart 在真谱对上常零 -/
section Foil68
variable {q r : ℕ} [NeZero q] [NeZero r]
/-- LOW digits：`{0, 1, …, p-1} ⊆ ZMod (p^2)`。 -/
def lowSet68 (p : ℕ) : Finset (ZMod (p ^ 2)) :=
  (range p).image fun j => ((j : ℕ) : ZMod (p ^ 2))
/-- TOP digits：`{0, p, 2p, …, (p-1)p} ⊆ ZMod (p^2)`。 -/
def topSet68 (p : ℕ) : Finset (ZMod (p ^ 2)) :=
  (range p).image fun i => ((p * i : ℕ) : ZMod (p ^ 2))
theorem lowSet68_card (p : ℕ) [NeZero p] :
    (lowSet68 p).card = p := by
  unfold lowSet68
  rw [card_image_of_injOn]
  · simp
  · intro i hi j hj h
    simp only [mem_coe, mem_range] at hi hj
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by nlinarith [NeZero.pos p]), ZMod.val_natCast_of_lt (by nlinarith [NeZero.pos p])] at hval
theorem topSet68_card (p : ℕ) [NeZero p] :
    (topSet68 p).card = p := by
  unfold topSet68
  rw [card_image_of_injOn]
  · simp
  · intro i hi j hj h
    simp only [mem_coe, mem_range] at hi hj
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by nlinarith [NeZero.pos p]), ZMod.val_natCast_of_lt (by nlinarith [NeZero.pos p])] at hval
    exact Nat.mul_left_cancel (NeZero.pos p) hval
theorem mem_lowSet68 {p : ℕ} {x : ZMod (p ^ 2)} :
    x ∈ lowSet68 p ↔ ∃ j < p, x = ((j : ℕ) : ZMod (p ^ 2)) := by
  unfold lowSet68
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact ⟨j, mem_range.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩
theorem mem_topSet68 {p : ℕ} {x : ZMod (p ^ 2)} :
    x ∈ topSet68 p ↔
      ∃ i < p, x = ((p * i : ℕ) : ZMod (p ^ 2)) := by
  unfold topSet68
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨i, mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
theorem zero_mem_lowSet68 (p : ℕ) [NeZero p] :
    (0 : ZMod (p ^ 2)) ∈ lowSet68 p :=
  mem_lowSet68.mpr ⟨0, NeZero.pos p, by simp⟩
theorem zero_mem_topSet68 (p : ℕ) [NeZero p] :
    (0 : ZMod (p ^ 2)) ∈ topSet68 p :=
  mem_topSet68.mpr ⟨0, NeZero.pos p, by simp⟩
/-- castHom（LOW chart 单轴）杀 TOP digits。 -/
theorem castHom_topSet68_eq_zero {p : ℕ} [NeZero p]
    {x : ZMod (p ^ 2)} (hx : x ∈ topSet68 p) :
    ZMod.castHom (by exact ⟨p, by ring⟩) (ZMod p) x = 0 := by
  obtain ⟨i, -, rfl⟩ := mem_topSet68.mp hx
  rw [map_natCast]
  push_cast
  simp
/-- **foil odd 源岸**：LOW×LOW×{0}。 -/
def foilS68 (q r : ℕ) : Finset (Red q r 2) :=
  lowSet68 q ×ˢ (lowSet68 r ×ˢ {0})
/-- **foil odd mate 岸**：TOP×TOP×{0}。 -/
def foilY68 (q r : ℕ) : Finset (Red q r 2) :=
  topSet68 q ×ˢ (topSet68 r ×ˢ {0})
/-- **foil 真谱**：product Fourier（topLine/low 单轴表
× singleton + 对称），非空有限真谱对。 -/
theorem foil68_spectral (hq : q.Prime) (hr : r.Prime) :
    IsSpectralPair (foilS68 q r) (foilY68 q r) :=
  (PaqBRC.SquareBranches.spectralPair_product
    (PaqBRC.SquareBranches.spectralTable_topLine_low hq)
    (PaqBRC.SquareBranches.spectralTable_topLine_low hr)
    (PaqBRC.SquareBranches.spectralTable_singleton
      (0 : ZMod 2))).symm
theorem foilS68_card : (foilS68 q r).card = q * r := by
  unfold foilS68
  rw [card_product, card_product, lowSet68_card, lowSet68_card]
  simp
theorem foilY68_card : (foilY68 q r).card = q * r := by
  unfold foilY68
  rw [card_product, card_product, topSet68_card, topSet68_card]
  simp
theorem foilS68_nonempty : (foilS68 q r).Nonempty :=
  ⟨(0, 0, 0), mem_product.mpr
    ⟨zero_mem_lowSet68 q, mem_product.mpr
      ⟨zero_mem_lowSet68 r, mem_singleton_self 0⟩⟩⟩
theorem foilY68_nonempty : (foilY68 q r).Nonempty :=
  ⟨(0, 0, 0), mem_product.mpr
    ⟨zero_mem_topSet68 q, mem_product.mpr
      ⟨zero_mem_topSet68 r, mem_singleton_self 0⟩⟩⟩
/-- projH foilY 的元两轴皆 TOP。 -/
theorem top_of_mem_projH_foilY68
    {x : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hx : x ∈ projH (foilY68 q r)) :
    x.1 ∈ topSet68 q ∧ x.2 ∈ topSet68 r := by
  unfold projH at hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨hy1, hy2⟩ := mem_product.mp hy
  exact ⟨hy1, (mem_product.mp hy2).1⟩
/-- **selLow67 在 projH foilY 常零**。 -/
theorem selLow67_eq_zero_of_mem_projH_foilY68
    {x : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hx : x ∈ projH (foilY68 q r)) :
    selLow67 x = 0 := by
  obtain ⟨h1, h2⟩ := top_of_mem_projH_foilY68 hx
  unfold selLow67
  exact Prod.ext (castHom_topSet68_eq_zero h1)
    (castHom_topSet68_eq_zero h2)
/-- 两不同元同在 projH foilY：`(q, 0)` 与 `(0, 0)`
（`q > 1`）。 -/
theorem q_zero_mem_projH_foilY68 (hq : q.Prime) :
    (((q : ℕ) : ZMod (q ^ 2)), (0 : ZMod (r ^ 2))) ∈
      projH (foilY68 q r) := by
  unfold projH foilY68
  refine mem_image.mpr ⟨(((q : ℕ) : ZMod (q ^ 2)), 0, 0), mem_product.mpr ⟨?_, mem_product.mpr
      ⟨zero_mem_topSet68 r, mem_singleton_self 0⟩⟩, rfl⟩
  exact mem_topSet68.mpr ⟨1, hq.one_lt, by simp⟩
theorem zero_zero_mem_projH_foilY68 :
    ((0 : ZMod (q ^ 2)), (0 : ZMod (r ^ 2))) ∈
      projH (foilY68 q r) := by
  unfold projH foilY68
  refine mem_image.mpr ⟨(0, 0, 0), mem_product.mpr ⟨zero_mem_topSet68 q, mem_product.mpr
      ⟨zero_mem_topSet68 r, mem_singleton_self 0⟩⟩, rfl⟩
/-- **foil odd 非单射**：`selLow67` 在 `projH foilY`
常零而至少两元（`q, r > 1`）。 -/
theorem not_injOn_selLow67_projH_foilY68 (hq : q.Prime) :
    ¬ Set.InjOn (selLow67 (q := q) (r := r))
      (↑(projH (foilY68 q r)) :
        Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
  intro hinj
  have h1 := q_zero_mem_projH_foilY68 (q := q) (r := r) hq
  have h0 := zero_zero_mem_projH_foilY68 (q := q) (r := r)
  have heq := hinj h1 h0
    ((selLow67_eq_zero_of_mem_projH_foilY68 h1).trans
      (selLow67_eq_zero_of_mem_projH_foilY68 h0).symm)
  have hfst : ((q : ℕ) : ZMod (q ^ 2)) = 0 :=
    congrArg Prod.fst heq
  have hval := congrArg ZMod.val hfst
  rw [ZMod.val_natCast_of_lt (by nlinarith [hq.one_lt])] at hval
  simp only [ZMod.val_zero] at hval
  have := hq.one_lt
  omega
/-- **universal htransOdd 为假**（67B1 proxy 原签名 逐字）：存在非空 `S`、`|S| = qr`、真谱 mate `Y`
使 fixed LOW chart 在 `projH Y` 非单射。非 Fuglede
反例：foil 两岸皆铺砌，假的只是 fixed chart。 -/
theorem htransOdd67_false (hq : q.Prime) (hr : r.Prime) :
    ¬ ∀ S : Finset (Red q r 2), S.Nonempty → S.card = q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → Set.InjOn (selLow67 (q := q) (r := r))
          (↑(projH Y) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
  intro h
  exact not_injOn_selLow67_projH_foilY68 hq
    (h (foilS68 q r) foilS68_nonempty foilS68_card
      (foilY68 q r) (foil68_spectral hq hr))
end Foil68
/-! ## §2 foil even：full C₂ factor，每片常零 -/
section FoilEven68
variable {q r : ℕ} [NeZero q] [NeZero r]
/-- **foil even 源岸**：LOW×LOW×C₂。 -/
def foilS2_68 (q r : ℕ) : Finset (Red q r 2) :=
  lowSet68 q ×ˢ (lowSet68 r ×ˢ Finset.univ)
/-- **foil even mate 岸**：TOP×TOP×C₂。 -/
def foilY2_68 (q r : ℕ) : Finset (Red q r 2) :=
  topSet68 q ×ˢ (topSet68 r ×ˢ Finset.univ)
/-- **foil even 真谱**（full C₂ 单轴全集表）。 -/
theorem foil2_68_spectral (hq : q.Prime) (hr : r.Prime) :
    IsSpectralPair (foilS2_68 q r) (foilY2_68 q r) :=
  (PaqBRC.SquareBranches.spectralPair_product
    (PaqBRC.SquareBranches.spectralTable_topLine_low hq)
    (PaqBRC.SquareBranches.spectralTable_topLine_low hr)
    PaqBRC.SquareBatch2A.spectralTable_univ).symm
theorem foilS2_68_card : (foilS2_68 q r).card = 2 * q * r := by
  unfold foilS2_68
  rw [card_product, card_product, lowSet68_card, lowSet68_card]
  simp [Finset.card_univ]
  ring
theorem foilY2_68_card : (foilY2_68 q r).card = 2 * q * r := by
  unfold foilY2_68
  rw [card_product, card_product, topSet68_card, topSet68_card]
  simp [Finset.card_univ]
  ring
theorem foilS2_68_nonempty : (foilS2_68 q r).Nonempty :=
  ⟨(0, 0, 0), mem_product.mpr
    ⟨zero_mem_lowSet68 q, mem_product.mpr
      ⟨zero_mem_lowSet68 r, mem_univ 0⟩⟩⟩
/-- 每片恰为 TOP×TOP。 -/
theorem sliceH_foilY2_68 (j : ZMod 2) :
    sliceH (foilY2_68 q r) j =
      topSet68 q ×ˢ topSet68 r := by
  ext x
  constructor
  · intro hx
    unfold sliceH at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hyY, -⟩ := mem_filter.mp hy
    obtain ⟨hy1, hy2⟩ := mem_product.mp hyY
    exact mem_product.mpr ⟨hy1, (mem_product.mp hy2).1⟩
  · intro hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    unfold sliceH foilY2_68
    refine mem_image.mpr ⟨(x.1, x.2, j), mem_filter.mpr ⟨mem_product.mpr
        ⟨hx1, mem_product.mpr ⟨hx2, mem_univ j⟩⟩, rfl⟩, ?_⟩
    exact Prod.ext rfl rfl
theorem sliceH_foilY2_68_card (j : ZMod 2) :
    (sliceH (foilY2_68 q r) j).card = q * r := by
  rw [sliceH_foilY2_68, card_product, topSet68_card, topSet68_card]
/-- `hquota` 不被 foil 否证：foil 每片恰 `qr ≤ qr`。 -/
theorem hquota_foilY2_68 (j : ZMod 2) :
    (sliceH (foilY2_68 q r) j).card ≤ q * r :=
  le_of_eq (sliceH_foilY2_68_card j)
/-- **selLow67 在每片常零**。 -/
theorem selLow67_eq_zero_of_mem_sliceH_foilY2_68
    (j : ZMod 2)
    {x : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hx : x ∈ sliceH (foilY2_68 q r) j) :
    selLow67 x = 0 := by
  rw [sliceH_foilY2_68] at hx
  obtain ⟨h1, h2⟩ := mem_product.mp hx
  unfold selLow67
  exact Prod.ext (castHom_topSet68_eq_zero h1)
    (castHom_topSet68_eq_zero h2)
/-- **foil even 每片非单射**。 -/
theorem not_injOn_selLow67_sliceH_foilY2_68
    (hq : q.Prime) (j : ZMod 2) :
    ¬ Set.InjOn (selLow67 (q := q) (r := r))
      (↑(sliceH (foilY2_68 q r) j) :
        Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
  intro hinj
  rw [sliceH_foilY2_68] at hinj
  have h1 : (((q : ℕ) : ZMod (q ^ 2)), (0 : ZMod (r ^ 2))) ∈ topSet68 q ×ˢ topSet68 r :=
    mem_product.mpr
      ⟨mem_topSet68.mpr ⟨1, hq.one_lt, by simp⟩, zero_mem_topSet68 r⟩
  have h0 : ((0 : ZMod (q ^ 2)), (0 : ZMod (r ^ 2))) ∈
      topSet68 q ×ˢ topSet68 r :=
    mem_product.mpr
      ⟨zero_mem_topSet68 q, zero_mem_topSet68 r⟩
  have hz1 : selLow67
      (((q : ℕ) : ZMod (q ^ 2)), (0 : ZMod (r ^ 2))) = 0 := by
    unfold selLow67
    exact Prod.ext
      (castHom_topSet68_eq_zero
        (mem_topSet68.mpr ⟨1, hq.one_lt, by simp⟩))
      (castHom_topSet68_eq_zero (zero_mem_topSet68 r))
  have hz0 : selLow67
      ((0 : ZMod (q ^ 2)), (0 : ZMod (r ^ 2))) = 0 := by
    unfold selLow67
    exact Prod.ext
      (castHom_topSet68_eq_zero (zero_mem_topSet68 q))
      (castHom_topSet68_eq_zero (zero_mem_topSet68 r))
  have heq := hinj h1 h0 (hz1.trans hz0.symm)
  have hfst : ((q : ℕ) : ZMod (q ^ 2)) = 0 :=
    congrArg Prod.fst heq
  have hval := congrArg ZMod.val hfst
  rw [ZMod.val_natCast_of_lt (by nlinarith [hq.one_lt])] at hval
  simp only [ZMod.val_zero] at hval
  have := hq.one_lt
  omega
/-- **universal htransEven 为假**（67B1 proxy 原签名
逐字）。 -/
theorem htransEven67_false (hq : q.Prime) (hr : r.Prime) :
    ¬ ∀ S : Finset (Red q r 2), S.Nonempty → S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, Set.InjOn (selLow67 (q := q) (r := r))
            (↑(sliceH Y j) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
  intro h
  exact not_injOn_selLow67_sliceH_foilY2_68 hq 0
    (h (foilS2_68 q r) foilS2_68_nonempty foilS2_68_card
      (foilY2_68 q r) (foil2_68_spectral hq hr) 0)
end FoilEven68
/-! ## §3 adaptive reflected chart（selected list 决定） -/
section Adaptive68
variable {q r : ℕ} [NeZero q] [NeZero r]
/-- TOP chart 单轴：high digit。source pure mark 在
LOW 位时 mate 的 reflected selected tuple 取此位。 -/
def hiDigit68 (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p :=
  ((x.val / p : ℕ) : ZMod p)
/-- 单轴 selected chart：`ε = true` 取 LOW 位 （castHom），`ε = false` 取 TOP 位。`ε` 来自 actual
source pure mark list 的反射，不是 fixed LOW。 -/
def axisChart68 (ε : Bool) (p : ℕ) [NeZero p] :
    ZMod (p ^ 2) → ZMod p :=
  if ε then
    ZMod.castHom (by exact ⟨p, by ring⟩) (ZMod p)
  else hiDigit68 p
/-- 单轴 adaptive 补集：LOW chart 配 TOP 补集，
TOP chart 配 LOW 补集。不同 profile 不同 `D`。 -/
def axisD68 (ε : Bool) (p : ℕ) : Finset (ZMod (p ^ 2)) :=
  if ε then topSet68 p else lowSet68 p
/-- 单轴 aligned（common profile 轴分量）：LOW chart
无条件；TOP chart 需 top-aligned，否则 LOW 补集
平移进位改 high digit。 -/
def alignedAxis68 (ε : Bool) (p : ℕ)
    (x : ZMod (p ^ 2)) : Prop :=
  ε = true ∨ x.val % p = 0
/-- 两轴 adaptive chart。 -/
def chart68 (εq εr : Bool) :
    ZMod (q ^ 2) × ZMod (r ^ 2) → ZMod q × ZMod r :=
  fun x => (axisChart68 εq q x.1, axisChart68 εr r x.2)
/-- 两轴 adaptive 补集（只依赖 selected list）。 -/
def compD68 (εq εr : Bool) :
    Finset (ZMod (q ^ 2) × ZMod (r ^ 2)) :=
  axisD68 εq q ×ˢ axisD68 εr r
/-- 两轴 aligned（common profile）。 -/
def aligned68 (εq εr : Bool)
    (X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  ∀ x ∈ X, alignedAxis68 εq q x.1 ∧ alignedAxis68 εr r x.2
theorem axisChart68_true (p : ℕ) [NeZero p]
    (x : ZMod (p ^ 2)) :
    axisChart68 true p x =
      ZMod.castHom (by exact ⟨p, by ring⟩) (ZMod p) x :=
  rfl
theorem axisChart68_false (p : ℕ) [NeZero p]
    (x : ZMod (p ^ 2)) :
    axisChart68 false p x = hiDigit68 p x :=
  rfl
theorem axisD68_true (p : ℕ) :
    axisD68 true p = topSet68 p := rfl
theorem axisD68_false (p : ℕ) :
    axisD68 false p = lowSet68 p := rfl
theorem axisD68_card (ε : Bool) (p : ℕ) [NeZero p] :
    (axisD68 ε p).card = p := by
  cases ε
  · exact lowSet68_card p
  · exact topSet68_card p
theorem compD68_card (εq εr : Bool) :
    (compD68 (q := q) (r := r) εq εr).card = q * r := by
  unfold compD68
  rw [card_product, axisD68_card, axisD68_card]
theorem axisChart68_zero (ε : Bool) (p : ℕ) [NeZero p] :
    axisChart68 ε p 0 = 0 := by
  cases ε
  · simp [axisChart68_false, hiDigit68]
  · simp [axisChart68_true]
/-- `ε = (true, true)` 时 adaptive chart 即 67 的
fixed LOW chart（历史兼容，foil 证其不能 universal）。 -/
theorem chart68_true_true :
    chart68 (q := q) (r := r) true true = selLow67 := by
  funext x
  rfl
/-- **单轴 localized 不变性**：aligned 元加 adaptive 补集元，selected chart 不变。TOP chart 情形用
top-aligned 无进位（66B1 localized cover 消费形）。 -/
theorem axisChart68_add_axisD68 {ε : Bool} {p : ℕ}
    [NeZero p] {x d : ZMod (p ^ 2)}
    (hx : alignedAxis68 ε p x) (hd : d ∈ axisD68 ε p) :
    axisChart68 ε p (x + d) = axisChart68 ε p x := by
  cases ε with
  | true =>
    rw [axisD68_true] at hd
    show ZMod.castHom _ _ (x + d) =
      ZMod.castHom _ _ x
    rw [map_add, castHom_topSet68_eq_zero hd, add_zero]
  | false =>
    rw [axisD68_false] at hd
    obtain ⟨j, hj, rfl⟩ := mem_lowSet68.mp hd
    have hx0 : x.val % p = 0 := by
      rcases hx with h | h
      · simp at h
      · exact h
    have hp : 0 < p := NeZero.pos p
    have hxv : x.val < p ^ 2 := ZMod.val_lt x
    have hsplit : x.val = p * (x.val / p) := by
      have hdm := Nat.div_add_mod x.val p
      omega
    have hk : x.val / p < p := by
      apply Nat.div_lt_of_lt_mul
      nlinarith [hxv]
    have hlt : x.val + j < p ^ 2 := by
      nlinarith [hsplit, hk, hj, hp]
    have hsum : x + ((j : ℕ) : ZMod (p ^ 2)) =
        ((x.val + j : ℕ) : ZMod (p ^ 2)) := by
      nth_rewrite 1 [← ZMod.natCast_zmod_val x]
      rw [← Nat.cast_add]
    show hiDigit68 p (x + ((j : ℕ) : ZMod (p ^ 2))) =
      hiDigit68 p x
    unfold hiDigit68
    rw [hsum, ZMod.val_natCast_of_lt hlt]
    congr 1
    rw [hsplit, Nat.add_comm (p * (x.val / p)) j, Nat.add_mul_div_left j (x.val / p) hp,
      Nat.div_eq_of_lt hj, zero_add, Nat.mul_div_cancel_left _ hp]
/-- **adaptive chart 铺砌判据**：`|X| = qr` + chart
单射 + aligned ⇒ adaptive 补集铺砌 `X`。`D` 只
依赖 selected list，不对 mate 逐个选。 -/
theorem tilesWith_compD68 {εq εr : Bool}
    {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX : X.card = q * r)
    (hinj : Set.InjOn (chart68 (q := q) (r := r) εq εr)
      (↑X : Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (hal : aligned68 εq εr X) :
    TilesWith X ↑(compD68 (q := q) (r := r) εq εr) := by
  refine tilesWith_of_selectedCover66
    (chart68 (q := q) (r := r) εq εr) ?_ hinj ?_
  · rw [hX, compD68_card]
    simp [Fintype.card_prod, ZMod.card]
    ring
  · intro x hx d hd
    obtain ⟨hd1, hd2⟩ := mem_product.mp hd
    obtain ⟨hx1, hx2⟩ := hal x hx
    show chart68 εq εr (x + d) = chart68 εq εr x
    unfold chart68
    exact Prod.ext
      (axisChart68_add_axisD68 hx1 hd1)
      (axisChart68_add_axisD68 hx2 hd2)
/-- hiDigit 在 TOP digits 上读出 top digit 本身。 -/
theorem hiDigit68_topSet68 {p : ℕ} [NeZero p]
    {i : ℕ} (hi : i < p) :
    hiDigit68 p ((p * i : ℕ) : ZMod (p ^ 2)) =
      ((i : ℕ) : ZMod p) := by
  unfold hiDigit68
  rw [ZMod.val_natCast_of_lt (by nlinarith [NeZero.pos p]), Nat.mul_div_cancel_left i (NeZero.pos p)]
/-- projH foilY 恰为 TOP×TOP。 -/
theorem projH_foilY68 :
    projH (foilY68 q r) = topSet68 q ×ˢ topSet68 r := by
  ext x
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := top_of_mem_projH_foilY68 hx
    exact mem_product.mpr ⟨h1, h2⟩
  · intro hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    unfold projH foilY68
    refine mem_image.mpr ⟨(x.1, x.2, 0), mem_product.mpr ⟨hx1, mem_product.mpr
        ⟨hx2, mem_singleton_self 0⟩⟩, ?_⟩
    exact Prod.ext rfl rfl
theorem projH_foilY68_card :
    (projH (foilY68 q r)).card = q * r := by
  rw [projH_foilY68, card_product, topSet68_card, topSet68_card]
/-- **adaptive chart 修复 foil**：`ε = (false, false)`
时 chart 在 `projH foilY` 单射且 aligned。 -/
theorem injOn_chart68_false_false_projH_foilY68 :
    Set.InjOn (chart68 (q := q) (r := r) false false)
      (↑(projH (foilY68 q r)) :
        Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧ aligned68 false false (projH (foilY68 q r)) := by
  constructor
  · intro x hx x' hx' h
    obtain ⟨hx1, hx2⟩ := top_of_mem_projH_foilY68 hx
    obtain ⟨hx1', hx2'⟩ := top_of_mem_projH_foilY68 hx'
    obtain ⟨i, hi, hi_eq⟩ := mem_topSet68.mp hx1
    obtain ⟨j, hj, hj_eq⟩ := mem_topSet68.mp hx2
    obtain ⟨i', hi', hi'_eq⟩ := mem_topSet68.mp hx1'
    obtain ⟨j', hj', hj'_eq⟩ := mem_topSet68.mp hx2'
    have h1 : ((i : ℕ) : ZMod q) = ((i' : ℕ) : ZMod q) := by
      have hfst := congrArg Prod.fst h
      change axisChart68 false q x.1 =
        axisChart68 false q x'.1 at hfst
      rw [hi_eq, hi'_eq, axisChart68_false, axisChart68_false, hiDigit68_topSet68 hi, hiDigit68_topSet68 hi'] at hfst
      exact hfst
    have h2 : ((j : ℕ) : ZMod r) = ((j' : ℕ) : ZMod r) := by
      have hsnd := congrArg Prod.snd h
      change axisChart68 false r x.2 =
        axisChart68 false r x'.2 at hsnd
      rw [hj_eq, hj'_eq, axisChart68_false, axisChart68_false, hiDigit68_topSet68 hj, hiDigit68_topSet68 hj'] at hsnd
      exact hsnd
    have hii : i = i' := by
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hi'] at hv
    have hjj : j = j' := by
      have hv := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hj'] at hv
    exact Prod.ext (by rw [hi_eq, hi'_eq, hii])
      (by rw [hj_eq, hj'_eq, hjj])
  · intro x hx
    obtain ⟨hx1, hx2⟩ := top_of_mem_projH_foilY68 hx
    obtain ⟨i, hi, hi_eq⟩ := mem_topSet68.mp hx1
    obtain ⟨j, hj, hj_eq⟩ := mem_topSet68.mp hx2
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [hi_eq, ZMod.val_natCast_of_lt
        (by nlinarith [NeZero.pos q])]
      exact Nat.mul_mod_right q i
    · rw [hj_eq, ZMod.val_natCast_of_lt
        (by nlinarith [NeZero.pos r])]
      exact Nat.mul_mod_right r j
/-- foil 投影被 adaptive 补集 LOW×LOW 铺砌。 -/
theorem tilesWith_projH_foilY68_compD68_false_false :
    TilesWith (projH (foilY68 q r))
      ↑(compD68 (q := q) (r := r) false false) :=
  tilesWith_compD68 projH_foilY68_card
    injOn_chart68_false_false_projH_foilY68.1
    injOn_chart68_false_false_projH_foilY68.2
/-- **selected list 必须随 source 变（necessity）**：
foil mate 上单射的 `chart68 εq εr` 必 `εq = εr = false`；fixed `(true, true)` 只是失败
一例。 -/
theorem eq_false_false_of_injOn_chart68_projH_foilY68
    (hq : q.Prime) (hr : r.Prime) {εq εr : Bool}
    (hinj : Set.InjOn (chart68 (q := q) (r := r) εq εr)
      (↑(projH (foilY68 q r)) :
        Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    εq = false ∧ εr = false := by
  have key : ∀ {p : ℕ} [NeZero p], p.Prime → ∀ {ε : Bool},
      (∀ a b : ZMod (p ^ 2), a ∈ topSet68 p → b ∈ topSet68 p → axisChart68 ε p a =
          axisChart68 ε p b → a = b) → ε = false := by
    intro p _ hp ε haxis
    by_contra hε
    have hεt : ε = true := by
      cases ε with
      | false => exact absurd rfl hε
      | true => rfl
    have ha : ((p : ℕ) : ZMod (p ^ 2)) ∈ topSet68 p :=
      mem_topSet68.mpr ⟨1, hp.one_lt, by simp⟩
    have hb : (0 : ZMod (p ^ 2)) ∈ topSet68 p :=
      zero_mem_topSet68 p
    have hchart : axisChart68 ε p
        ((p : ℕ) : ZMod (p ^ 2)) =
        axisChart68 ε p 0 := by
      rw [hεt, axisChart68_true, axisChart68_true, castHom_topSet68_eq_zero ha, castHom_topSet68_eq_zero hb]
    have heq := haxis _ _ ha hb hchart
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by nlinarith [hp.one_lt])]
      at hval
    simp only [ZMod.val_zero] at hval
    have := hp.one_lt
    omega
  constructor
  · apply key hq
    intro a b ha hb hab
    have h1 : (a, (0 : ZMod (r ^ 2))) ∈ projH (foilY68 q r) := by
      rw [projH_foilY68]
      exact mem_product.mpr ⟨ha, zero_mem_topSet68 r⟩
    have h2 : (b, (0 : ZMod (r ^ 2))) ∈ projH (foilY68 q r) := by
      rw [projH_foilY68]
      exact mem_product.mpr ⟨hb, zero_mem_topSet68 r⟩
    have hchart : chart68 (q := q) (r := r) εq εr
        (a, (0 : ZMod (r ^ 2))) =
        chart68 (q := q) (r := r) εq εr
          (b, (0 : ZMod (r ^ 2))) :=
      Prod.ext hab rfl
    exact congrArg Prod.fst (hinj h1 h2 hchart)
  · apply key hr
    intro a b ha hb hab
    have h1 : ((0 : ZMod (q ^ 2)), a) ∈ projH (foilY68 q r) := by
      rw [projH_foilY68]
      exact mem_product.mpr ⟨zero_mem_topSet68 q, ha⟩
    have h2 : ((0 : ZMod (q ^ 2)), b) ∈ projH (foilY68 q r) := by
      rw [projH_foilY68]
      exact mem_product.mpr ⟨zero_mem_topSet68 q, hb⟩
    have hchart : chart68 (q := q) (r := r) εq εr
        ((0 : ZMod (q ^ 2)), a) =
        chart68 (q := q) (r := r) εq εr
          ((0 : ZMod (q ^ 2)), b) :=
      Prod.ext rfl hab
    exact congrArg Prod.snd (hinj h1 h2 hchart)
end Adaptive68
/-! ## §4 corrected consumer（selected list 形） -/
section Consumer68
variable {q r : ℕ} [NeZero q] [NeZero r]
/-- **even corrected 消费者**：`hquota` 原样保留；
`htransEven`（fixed LOW，§2 已证假）换成 selected list 形——每 `S` 存在由其 actual source pure mark
list 反射决定的 `(εq, εr)`，同一 `(εq, εr)` 对一切 mate 每片 chart 单射且 aligned（truthful OR /
actual common profile）⇒ `BinaryEvenInput64` 原
签名，`D := compD68 εq εr` 只依赖 `S` 的 list。 -/
theorem binaryEvenInput64_of_selected68
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty → S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (hsel : ∀ S : Finset (Red q r 2), S.Nonempty → S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, Set.InjOn (chart68 (q := q) (r := r) εq εr)
              (↑(sliceH Y j) :
                Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧ aligned68 εq εr (sliceH Y j)) :
    BinaryEvenInput64 q r := by
  intro S hS hcard
  obtain ⟨εq, εr, hε⟩ := hsel S hS hcard
  refine ⟨↑(compD68 (q := q) (r := r) εq εr), fun Y hY j => ?_⟩
  exact tilesWith_compD68
    (slice_card_eq_qr_of_quotaY67 hY hcard
      (hquota S hS hcard Y hY) j)
    (hε Y hY j).1 (hε Y hY j).2
/-- **odd corrected 消费者**：`htransOdd`（fixed LOW，§1 已证假）换成 selected list 形 ⇒
`BinaryOddInput64` 原签名。 -/
theorem binaryOddInput64_of_selected68 (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hsel : ∀ S : Finset (Red q r 2), S.Nonempty → S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → Set.InjOn (chart68 (q := q) (r := r) εq εr)
            (↑(projH Y) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧ aligned68 εq εr (projH Y)) :
    BinaryOddInput64 q r := by
  apply binaryOddInput_of_tiles65 hq hr hq2 hr2
  intro S hS hcard
  obtain ⟨εq, εr, hε⟩ := hsel S hS hcard
  refine ⟨↑(compD68 (q := q) (r := r) εq εr), fun Y hY => ?_⟩
  exact tilesWith_compD68
    (binary_odd_injOn65 hq hr hq2 hr2 hY hcard).2.2.1
    (hε Y hY).1 (hε Y hY).2
/-- **note222 正向组装（batch68 corrected 版）**：
`h23/h32` common fold（`TilesG S` 形）与 `hquota` 与 67 逐字相同；`htransEven/htransOdd` 换成
selected-list 形（§1/§2 证 fixed LOW 形为假， 不得再用）。结论与 67 同强度（binary 共补集、 CM canonical 共补集），chart 判据换成 adaptive
形。supply 本体未证者具名文末，不标无条件。 -/
theorem note222_forward68 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) → ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y → ∀ j : ZMod p, SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 → ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) → ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y → ∀ j : ZMod p, SquareBatch4D.IsSpectralPair₂₂ A₀
                (sliceH Y j))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty → S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (hselEven : ∀ S : Finset (Red q r 2), S.Nonempty → S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, Set.InjOn (chart68 (q := q) (r := r) εq εr)
              (↑(sliceH Y j) :
                Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧ aligned68 εq εr (sliceH Y j))
    (hselOdd : ∀ S : Finset (Red q r 2), S.Nonempty → S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → Set.InjOn (chart68 (q := q) (r := r) εq εr)
            (↑(projH Y) :
              Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧ aligned68 εq εr (projH Y)) :
    SquareBatch52A.FKMSOdd23 ∧ (∀ S : Finset (Red q r 2), S.Nonempty →
        ∃ C : Set (Red q r 2), ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
            TilesWith Y C) ∧ (∀ (X B : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X → IsSpectralPair X B → SquareBatch65A1.MateCover65 X B →
        TilesWith B ↑(SquareBatch65A1.dBox65 X)) ∧ ∀ (εq εr : Bool)
        {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}, X.card = q * r → Set.InjOn (chart68 (q := q) (r := r) εq εr)
          (↑X : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) → aligned68 εq εr X → TilesWith X ↑(compD68 (q := q) (r := r) εq εr) := by
  refine ⟨fkmsOdd23_of_fold_tilesG67 h23 h32, fun S hS => ?_, fun X B hCM hspec hcover => ?_, fun εq εr {X} hX hinj hal =>
      tilesWith_compD68 hX hinj hal⟩
  · exact exists_common_binaryClose_of_inputs hq hr hq2
      hr2 hqr hS
      (binaryOddInput64_of_selected68 hq hr hq2 hr2
        hselOdd)
      (binaryEvenInput64_of_selected68 hquota hselEven)
  · haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
    exact tilesWith_dBox65_of_mateCover67 hq hr
      (by norm_num) hCM hspec hcover
end Consumer68
/-! ## §5 capacity / hierarchy / common mark 有限核 -/
section Capacity68
variable {q r : ℕ} [NeZero q] [NeZero r]
/-- **capacity**：adaptive chart 单射 ⇒ `|X| ≤ qr`
（codomain 基数）。特别 selected supply 蕴含 quota 形界（下条）；`hquota` 仍按派单原样保留在
consumer 中，未删。 -/
theorem card_le_qr_of_injOn_chart68 {εq εr : Bool}
    {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hinj : Set.InjOn (chart68 (q := q) (r := r) εq εr)
      (↑X : Set (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    X.card ≤ q * r := by
  have h := card_le_card_of_injOn
    (chart68 (q := q) (r := r) εq εr)
    (fun x _ => mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_prod, ZMod.card]
    using h
/-- selected even supply ⇒ `hquota` 形界（登记：
quota 本体未被 foil 否证，且被 selected chart
supply 蕴含；consumer 中仍保留原假设）。 -/
theorem hquota_of_selected68
    (hsel : ∀ S : Finset (Red q r 2), S.Nonempty → S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, Set.InjOn (chart68 (q := q) (r := r) εq εr)
              (↑(sliceH Y j) :
                Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧ aligned68 εq εr (sliceH Y j)) :
    ∀ S : Finset (Red q r 2), S.Nonempty → S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r := by
  intro S hS hcard Y hY j
  obtain ⟨εq, εr, hε⟩ := hsel S hS hcard
  exact card_le_qr_of_injOn_chart68 (hε Y hY j).1
/-- **q hierarchy fiber capacity**：固定 r 轴 chart
值的 fiber 至多 `q` 元（q 轴 capacity）；总
capacity `qr` 为两轴乘积（`compD68_card`）。 -/
theorem fiber_card_le_q_of_injOn_chart68 {εq εr : Bool}
    {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hinj : Set.InjOn (chart68 (q := q) (r := r) εq εr)
      (↑X : Set (ZMod (q ^ 2) × ZMod (r ^ 2))))
    (b : ZMod r) :
    (X.filter (fun x =>
      (chart68 (q := q) (r := r) εq εr x).2 = b)).card
      ≤ q := by
  have hinj' : Set.InjOn
      (fun x => (chart68 (q := q) (r := r) εq εr x).1)
      (↑(X.filter (fun x =>
        (chart68 (q := q) (r := r) εq εr x).2 = b)) :
        Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
    intro x hx x' hx' h
    obtain ⟨hxX, hxb⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'b⟩ := mem_filter.mp hx'
    apply hinj hxX hx'X
    exact Prod.ext h (hxb.trans hx'b.symm)
  have h := card_le_card_of_injOn
    (fun x => (chart68 (q := q) (r := r) εq εr x).1)
    (fun x _ => mem_univ _) hinj'
  simpa [Finset.card_univ, ZMod.card] using h
/-- hierarchy 单调性：轴 capacity 乘积随轴单调。 -/
theorem capacity_mono68 {q q' r : ℕ} (h : q ≤ q') :
    q * r ≤ q' * r :=
  Nat.mul_le_mul_right r h
/-- **full column rank 有限核**：union Gram 非退化 （full column rank 的 Gram 形，显式输入：非零
contrast 的 Gram 二次型非零）+ contrast 被 Gram 杀（正交输入，显式具名）⇒ contrast 为零。
Fourier 本体不在此冒充。 -/
theorem eq_zero_of_gram68 {ι : Type*} [Fintype ι]
    {G : ι → ι → ℂ}
    (hG : ∀ d : ι → ℂ, d ≠ 0 → (∑ i, star (d i) * ∑ j, G i j * d j) ≠ 0)
    {d : ι → ℂ}
    (h : ∀ i, (∑ j, G i j * d j) = 0) : d = 0 := by
  by_contra hd
  apply hG d hd
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, mul_zero]
/-- **common mark**：各 target fiber 的 mark `ε : ι → Bool`，mark contrast 被非退化 union
Gram 杀 ⇒ 一切 fiber 同一 mark（= 基准 `i₀`）。 -/
theorem commonMark_of_fullRank68 {ι : Type*}
    [Fintype ι] (i₀ : ι) (ε : ι → Bool)
    {G : ι → ι → ℂ}
    (hG : ∀ d : ι → ℂ, d ≠ 0 → (∑ i, star (d i) * ∑ j, G i j * d j) ≠ 0)
    (horth : ∀ i, (∑ j, G i j *
      ((if ε j then (1 : ℂ) else 0) -
        (if ε i₀ then (1 : ℂ) else 0))) = 0) :
    ∀ i, ε i = ε i₀ := by
  have hd := eq_zero_of_gram68 hG horth
  intro i
  have hi : (if ε i then (1 : ℂ) else 0) -
      (if ε i₀ then (1 : ℂ) else 0) = 0 :=
    congrFun hd i
  cases hεi : ε i <;> cases hε₀ : ε i₀ <;>
    simp [hεi, hε₀] at hi ⊢
/-- **true fold（exact）**：common selected list `(εq, εr)` + 每片单射/aligned + quota 基数 ⇒
同一 `D = compD68 εq εr` 铺砌一切 mate 每片
（fold 不对 mate 逐个换 D）。 -/
theorem fold_exact_of_common68 {S : Finset (Red q r 2)}
    (hcard : S.card = 2 * q * r) (εq εr : Bool)
    (hquotaY : ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (hcommon : ∀ Y : Finset (Red q r 2), IsSpectralPair S Y → ∀ j : ZMod 2, Set.InjOn (chart68 (q := q) (r := r) εq εr)
          (↑(sliceH Y j) :
            Set (ZMod (q ^ 2) × ZMod (r ^ 2))) ∧ aligned68 εq εr (sliceH Y j)) :
    ∃ D : Set (ZMod (q ^ 2) × ZMod (r ^ 2)), ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, TilesWith (sliceH Y j) D :=
  ⟨↑(compD68 (q := q) (r := r) εq εr), fun Y hY j =>
    tilesWith_compD68
      (slice_card_eq_qr_of_quotaY67 hY hcard
        (hquotaY Y hY) j)
      (hcommon Y hY j).1 (hcommon Y hY j).2⟩
end Capacity68
/-! ## 回归真调用 -/
/-- 回归：foil odd 真调用（q=3, r=5 具体非空）。 -/
example : IsSpectralPair (foilS68 3 5) (foilY68 3 5) ∧ (foilS68 3 5).card = 15 ∧ ¬ Set.InjOn (selLow67 (q := 3) (r := 5))
      (↑(projH (foilY68 3 5)) :
        Set (ZMod (3 ^ 2) × ZMod (5 ^ 2))) :=
  ⟨foil68_spectral (by norm_num) (by norm_num), foilS68_card, not_injOn_selLow67_projH_foilY68
      (by norm_num)⟩
/-- 回归：foil even 真调用（q=3, r=5）。 -/
example : IsSpectralPair (foilS2_68 3 5) (foilY2_68 3 5) ∧ (foilS2_68 3 5).card = 30 ∧
    ∀ j : ZMod 2, ¬ Set.InjOn (selLow67 (q := 3) (r := 5))
      (↑(sliceH (foilY2_68 3 5) j) :
        Set (ZMod (3 ^ 2) × ZMod (5 ^ 2))) :=
  ⟨foil2_68_spectral (by norm_num) (by norm_num), foilS2_68_card, fun j =>
      not_injOn_selLow67_sliceH_foilY2_68 (by norm_num) j⟩
/-- 回归：adaptive chart 修复 foil 真调用。 -/
example : TilesWith (projH (foilY68 3 5))
    ↑(compD68 (q := 3) (r := 5) false false) :=
  tilesWith_projH_foilY68_compD68_false_false
/-- 回归：necessity 真调用。 -/
example {εq εr : Bool}
    (hinj : Set.InjOn (chart68 (q := 3) (r := 5) εq εr)
      (↑(projH (foilY68 3 5)) :
        Set (ZMod (3 ^ 2) × ZMod (5 ^ 2)))) :
    εq = false ∧ εr = false :=
  eq_false_false_of_injOn_chart68_projH_foilY68
    (by norm_num) (by norm_num) hinj
/-- 回归：corrected consumer 真调用（假设形）。 -/
example
    (hquota : ∀ S : Finset (Red 3 5 2), S.Nonempty → S.card = 30 →
      ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y → ∀ j : ZMod 2, (sliceH Y j).card ≤ 15)
    (hsel : ∀ S : Finset (Red 3 5 2), S.Nonempty → S.card = 30 → ∃ εq εr : Bool, ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y →
          ∀ j : ZMod 2, Set.InjOn (chart68 (q := 3) (r := 5) εq εr)
              (↑(sliceH Y j) :
                Set (ZMod (3 ^ 2) × ZMod (5 ^ 2))) ∧ aligned68 εq εr (sliceH Y j)) :
    BinaryEvenInput64 3 5 :=
  binaryEvenInput64_of_selected68 hquota hsel
#check @foil68_spectral
#check @htransOdd67_false
#check @foil2_68_spectral
#check @htransEven67_false
#check @hquota_foilY2_68
#print axioms foil68_spectral
#print axioms htransOdd67_false
#print axioms foil2_68_spectral
#print axioms htransEven67_false
#print axioms hquota_foilY2_68
#check @tilesWith_compD68
#check @injOn_chart68_false_false_projH_foilY68
#check @eq_false_false_of_injOn_chart68_projH_foilY68
#print axioms tilesWith_compD68
#print axioms injOn_chart68_false_false_projH_foilY68
#print axioms eq_false_false_of_injOn_chart68_projH_foilY68
#check @binaryEvenInput64_of_selected68
#check @binaryOddInput64_of_selected68
#check @note222_forward68
#print axioms binaryEvenInput64_of_selected68
#print axioms binaryOddInput64_of_selected68
#print axioms note222_forward68
#check @card_le_qr_of_injOn_chart68
#check @fiber_card_le_q_of_injOn_chart68
#check @commonMark_of_fullRank68
#check @fold_exact_of_common68
#print axioms card_le_qr_of_injOn_chart68
#print axioms fiber_card_le_q_of_injOn_chart68
#print axioms commonMark_of_fullRank68
#print axioms fold_exact_of_common68
/-!
## 残余 obligations（精确登记，未证，不 claim false） forward 仍 conditional。67 历史定理 `note222_forward67` 原样保留，但其
`htransOdd/htransEven` 假设已被 §1/§2 foil 证
**不可满足**（universal fixed LOW chart 假）， 故 67 组装只能作历史兼容，不得再以其五接口 推进；corrected 路线为 `note222_forward68`。
1. `h23/h32`（`TilesG S` 形，与 67 逐字）：odd singleton common fold 本体未证。
2. `hquota`（mate 岸形，与 67 逐字）：binary quota 本体未证；foil 不否证它（每片恰 `qr`）， 且 selected even supply 蕴含它
   （`hquota_of_selected68`），consumer 中仍保留。
3. `hselEven/hselOdd`（selected list 形，本文件 REPLACE 的新接口）：每 `S` 由 actual source pure mark list 反射出 `(εq, εr)`，一切 mate
   切片/投影 chart 单射 + aligned（common profile）。本体未证：需 actual paper 的 selected reflected chart 来源（pure mark list
   → 反射位 + truthful OR/actual common profile 供给），且 `(εq, εr)` 必须随 `S` 变 （necessity 已证 foil 需 `(false,false)`，
   fixed list 不可能）。本文件只证 consumer + foil + necessity，不 claim universal 供给。
   若 paper 用更窄 canonical normalization， 需在该中间阶段以其 established 假设给出 legal transport 到此形，不得加进 final。
4. common mark 的 Fourier 输入：union full column rank（Gram 正定）与 contrast 正交 本文件只作显式输入的有限核
   （`commonMark_of_fullRank68`）；actual source `H` union 列满秩与正交关系的来源未证。
5. CM 混合差 `MateCover65 X B` 本体未证（混合 conductor cover）；普通 CM extra all-unmarked mixed zero 例不自动是谱对反例，mixed mate OR
   不 claim false，须保留 exact spectral 要求。
-/
end PaqBRC.SquareBatch68B1
