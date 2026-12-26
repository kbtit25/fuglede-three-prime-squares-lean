module

public import PaqBRC.SquareMissing
public import PaqBRC.SquareBranches
public import PaqBRC.CRTBridge
public import PaqBRC.ActiveRecursion

@[expose] public section

/-!
# 三平方支线第二批 C 路：供给本体审计 + 周期商 q/r 搬运 + CRT 桥

工作区独立副本；第四批 A 路模块化迁移（2026-12-19）：由项目根目录
移入 `PaqBRC/`，经 `PaqBRC.lean` 默认导入；证明内容未改。纸稿：note-202/205/207/222 §0/§2，
`00-先读.md`。Lean 4.35.0，只标准公理，无 `sorry`/占位。

## 结论先行（供给本体）

batch1 的两个供给签名**字面为假**，不是仅仅未证：
`SquareMissing.OddSingletonCanonicalSupply q r t` 与
`BinarySingletonEndpointSupply q r` 都没有非空假设，取
`X' = Y' = ∅` 即为真谱对（基数相等、Gram 空真），而空集不可能
铺砌非空群。本文件证明两条否定
（`not_oddSingletonCanonicalSupply` /
`not_binarySingletonEndpointSupply`），故 batch1 的
`tiles_of_odd_canonical` / `tiles_of_binary_endpoint` 是以假假设为
前提的条件定理，不能按原签名接本体。

修正签名（纸稿真实范围：不同素数、奇单点 `t ≠ 2`、非空）记为
`OddSingletonCanonicalSupply'` / `BinarySingletonEndpointSupply'`，
并重证两条组装（`tiles_of_odd_canonical'` /
`tiles_of_binary_endpoint'`）。修正本体仍是 note-207 / 公开二元单点
端点的实质内容，本文件不冒充已证；已闭合的是：

* 基数 `1` 与满基数子情形的共同补集 / 双岸铺砌（无条件）；
* 奇供给 ⇐ `ActiveRecursion.CanonicalFamilySupply`（全尺寸）+
  纯标记互反性（`oddSupply'_of_canonicalFamily`）：把卡点精确收缩为
  「canonical 家族供给 + mate 纯标记由固定岸决定」两件，
  与 note-207「pure lists reflect exactly + canonical complement」
  一一对应；
* 二元供给 ⟺ `C₂` 在首轴的公开形状（`binarySupply'_iff_twoFirst`）。

## 周期商 q/r 轴（已闭合）

`PeriodQ/PeriodR`、`quotQ/resetQ/lowSliceQ`、`quotR/resetR/lowSliceR`
与 `spectralPair_quotQ_of_periodQ` / `spectralPair_quotR_of_periodR`：
经 `SquareBranches.rotate/rotate2` 把 q/r 轴搬到 p 轴位置，调用
batch1 的 `spectralPair_quotP_of_periodP`，再经坐标回置换
`rotBackQ/rotBackR` 搬回；商/重置/低位片与原点的对应都是字面
恒等式（`quotQ_eq` 等，`rfl` 级）。公共补集与原岸提回不在此
（note-216 §3，仍缺）。

## CRT 桥（已闭合，字面循环群）

复用副本内 `CRTBridge.crtPhi₃/crtPsi₃`（频率侧单位缩放 `Ψ₃`，
非朴素余数），特化指数 `2,2,2`、互素由不同素数导出：
`isCyclicSpectralPair_square_iff`、`tiles_square_crt_iff`、
`tiles_square_crtPsi_iff`，以及双向条件组装
`cyclic_tiles_of_product_tiles` / `product_tiles_of_cyclic_tiles`
（产品侧正向定理 ⟺ 字面 `ZMod (p²*q²*r²)` 正向定理，
原频率岸 `Y` 本身铺砌）。顶层正向本身未闭合，不标
「三平方正向过 Lean」；反向单列未做。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch2C

open Finset
open PaqBRC.SquareMissing PaqBRC.SquareBranches

variable {p q r t : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero t]

/-! ## 0. 铺砌基础小引理 -/

theorem not_tilesWith_empty {G : Type*} [AddCommGroup G] [Nonempty G]
    (T : Set G) : ¬ TilesWith (∅ : Finset G) T := by
  intro h
  obtain ⟨a, -, -⟩ := h 0
  exact (Finset.notMem_empty _ a.1.2).elim

theorem tilesWith_singleton_univ {G : Type*} [AddCommGroup G] (y : G) :
    TilesWith ({y} : Finset G) Set.univ := by
  intro z
  refine ⟨(⟨y, mem_singleton_self y⟩, ⟨z - y, Set.mem_univ _⟩), ?_, ?_⟩
  · show y + (z - y) = z
    rw [add_comm, sub_add_cancel]
  · intro b hb
    obtain ⟨⟨u, hu⟩, ⟨c, hc⟩⟩ := b
    have ha : u + c = z := hb
    rw [mem_singleton] at hu
    subst hu
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    show c = z - u
    rw [eq_sub_iff_add_eq, add_comm]
    exact ha

theorem tilesWith_univ_singleton_zero {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] :
    TilesWith (Finset.univ : Finset G) ({0} : Set G) := by
  intro z
  refine ⟨(⟨z, mem_univ z⟩, ⟨0, rfl⟩), add_zero z, ?_⟩
  intro b hb
  obtain ⟨⟨u, hu⟩, ⟨c, hc⟩⟩ := b
  have ha : u + c = z := hb
  have hc0 : c = 0 := hc
  subst hc0
  have ha' : u = z := by simpa using ha
  exact Prod.ext (Subtype.ext ha') (Subtype.ext rfl)

theorem tilesG_singleton {G : Type*} [AddCommGroup G] (y : G) :
    TilesG ({y} : Finset G) :=
  ⟨Set.univ, tilesWith_singleton_univ y⟩

theorem tilesG_univ {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] : TilesG (Finset.univ : Finset G) :=
  ⟨{0}, tilesWith_univ_singleton_zero⟩

/-- 空对是真谱对（基数相等、Gram 空真）——供给字面签名的反例核心。 -/
theorem spectralPair_empty_empty {m n k : ℕ} [NeZero m] [NeZero n]
    [NeZero k] :
    IsSpectralPair (∅ : Finset (ZMod m × ZMod n × ZMod k)) ∅ :=
  ⟨rfl, by simp⟩

/-! ## 1. 供给本体审计：字面签名为假 -/

/-- **batch1 奇供给字面为假**：无非空假设，`X' = ∅` 时要求空集
`Y' = ∅` 被某个补集铺砌，不可能。 -/
theorem not_oddSingletonCanonicalSupply :
    ¬ OddSingletonCanonicalSupply q r t := by
  intro h
  obtain ⟨C', hC'⟩ := h ∅
  exact not_tilesWith_empty C' (hC' ∅ spectralPair_empty_empty)

/-- **batch1 二元供给字面为假**：同上，`X' = Y' = ∅`。 -/
theorem not_binarySingletonEndpointSupply :
    ¬ BinarySingletonEndpointSupply q r := by
  intro h
  obtain ⟨⟨C', hC'⟩, -⟩ := h ∅ ∅ spectralPair_empty_empty
  exact not_tilesWith_empty C' hC'

/-! ## 2. 修正供给签名（纸稿真实范围）与组装

修正点只有两处，都是纸稿前提而非新假设：不同素数（奇单点
`t ≠ 2` / 二元单点时另两轴奇素数）与非空。 -/

/-- **note-207 canonical 供给，修正签名（最小卡点，未证）**：
不同素数 `q r t`、`t` 奇，`C_{q²}×C_{r²}×C_t` 中每个非空固定
数据岸 `X'` 有只依赖 `X'` 的补集 `C'`，铺砌一切与 `X'` 成谱对的
源岸 `Y'`。 -/
def OddSingletonCanonicalSupply' (q r t : ℕ) [NeZero q] [NeZero r]
    [NeZero t] : Prop :=
  q.Prime → r.Prime → t.Prime → t ≠ 2 → q ≠ r → t ≠ q → t ≠ r →
    ∀ X' : Finset (Red q r t), X'.Nonempty →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **二元单点端点，修正签名（最小卡点，未证）**：不同奇素数
`q r`，`C_{q²}×C_{r²}×C₂` 中每个非空真谱对双岸都铺砌
（公开 Hexagon 2612.00680v2 范围，轴序见
`binarySupply'_iff_twoFirst`）。 -/
def BinarySingletonEndpointSupply' (q r : ℕ) [NeZero q] [NeZero r] :
    Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      (∃ C' : Set (Red q r 2), TilesWith X' C') ∧
        (∃ D' : Set (Red q r 2), TilesWith Y' D')

/-- 奇缺位分支组装（修正供给版）：降阶 + 共同补集 + 进位提回 /
商原像 ⇒ 原双岸铺砌。与 batch1 `tiles_of_odd_canonical` 同证明，
但供给假设可满足（非空已补）。 -/
theorem tiles_of_odd_canonical' (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (htq : t ≠ q) (htr : t ≠ r) (ht2 : t ≠ 2)
    (hqr : q ≠ r) (hsupply : OddSingletonCanonicalSupply' q r t)
    {X Y : Finset (Amb q r t)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  classical
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  have red := square_missing_reduction ht hq hr htq htr hs miss
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  obtain ⟨C', hC'⟩ := hsupply hq hr ht ht2 hqr htq htr _
    ⟨dataMap x, mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hCcommon : ∀ s : ℕ → ZMod t,
      TilesWith (Y.image (sourceMap s)) C' :=
    fun s => hC' _ (red.spectral s)
  obtain ⟨D', hD'⟩ := hsupply hq hr ht ht2 hqr htq htr _
    ⟨sourceMap (fun _ => 0) y, mem_image.mpr ⟨y, hy, rfl⟩⟩
  have hDtiles : TilesWith (X.image dataMap) D' :=
    hD' _ (red.spectral (fun _ => 0)).symm
  exact ⟨⟨dataMap ⁻¹' D', tilesWith_data_preimage red.data_inj hDtiles⟩,
    ⟨insertSet C', tilesWith_source_insert red.source_inj hCcommon⟩⟩

/-- 二元缺位分支组装（修正供给版）：降阶 + 二元端点 +
子群/陪集提回 / 商原像 ⇒ 原双岸铺砌。 -/
theorem tiles_of_binary_endpoint' (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hsupply : BinarySingletonEndpointSupply' q r)
    {X Y : Finset (Amb q r 2)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < 2, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  classical
  have red := square_missing_reduction (t := 2) Nat.prime_two hq hr
    (fun h => hq2 h.symm) (fun h => hr2 h.symm) hs miss
  obtain ⟨x, hx⟩ := hX
  obtain ⟨⟨D', hD'⟩, ⟨C', hC'⟩⟩ :=
    hsupply hq hr hq2 hr2 hqr _ _
      ⟨dataMap x, mem_image.mpr ⟨x, hx, rfl⟩⟩
      (red.spectral (fun _ => 0))
  obtain ⟨C₀, hC₀⟩ := tilesWith_binary_source miss hC'
  exact ⟨⟨dataMap ⁻¹' D', tilesWith_data_preimage red.data_inj hD'⟩,
    ⟨C₀, hC₀⟩⟩

/-! ## 3. 供给的无条件子情形：基数 1 与满基数 -/

/-- 奇供给基数 1 子情形：共同补集 `univ` 服务一切单点 mate。 -/
theorem exists_common_complement_of_card_eq_one
    {X' : Finset (Red q r t)} (hX : X'.card = 1) :
    ∃ C' : Set (Red q r t),
      ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        TilesWith Y' C' := by
  refine ⟨Set.univ, fun Y' hs => ?_⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [← hs.card_eq, hX])
  rw [hy]
  exact tilesWith_singleton_univ y

/-- 奇供给满基数子情形：共同补集 `{0}`，mate 必为全群。 -/
theorem exists_common_complement_of_card_eq_group
    {X' : Finset (Red q r t)}
    (hX : X'.card = Fintype.card (Red q r t)) :
    ∃ C' : Set (Red q r t),
      ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        TilesWith Y' C' := by
  refine ⟨{0}, fun Y' hs => ?_⟩
  have hY : Y' = Finset.univ :=
    Finset.eq_univ_of_card Y' (by rw [← hs.card_eq, hX])
  rw [hY]
  exact tilesWith_univ_singleton_zero

/-- 二元端点基数 1 / 满基数子情形：双岸都铺砌。 -/
theorem binary_tiles_both_of_card_eq_one
    {X' Y' : Finset (Red q r 2)} (hs : IsSpectralPair X' Y')
    (hX : X'.card = 1) : TilesG X' ∧ TilesG Y' := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hX
  obtain ⟨y, hy⟩ :=
    Finset.card_eq_one.mp (by rw [← hs.card_eq, hX])
  rw [hx, hy]
  exact ⟨tilesG_singleton x, tilesG_singleton y⟩

theorem binary_tiles_both_of_card_eq_group
    {X' Y' : Finset (Red q r 2)} (hs : IsSpectralPair X' Y')
    (hX : X'.card = Fintype.card (Red q r 2)) :
    TilesG X' ∧ TilesG Y' := by
  have hXu : X' = Finset.univ := Finset.eq_univ_of_card X' hX
  have hYu : Y' = Finset.univ :=
    Finset.eq_univ_of_card Y' (by rw [← hs.card_eq, hX])
  rw [hXu, hYu]
  exact ⟨tilesG_univ, tilesG_univ⟩

/-! ## 4. 二元供给 ⟺ `C₂` 首轴公开形状 -/

/-- 把二元轴搬到首轴：`C_{q²}×C_{r²}×C₂ → C₂×C_{q²}×C_{r²}`。 -/
def permBin (u : Red q r 2) : ZMod 2 × ZMod (q ^ 2) × ZMod (r ^ 2) :=
  (u.2.2, u.1, u.2.1)

def permBinInv (u : ZMod 2 × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    Red q r 2 :=
  (u.2.1, u.2.2, u.1)

theorem permBin_injective : Function.Injective (permBin (q := q) (r := r)) := by
  intro a b h
  simp only [permBin, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)

theorem permBinInv_injective :
    Function.Injective (permBinInv (q := q) (r := r)) := by
  intro a b h
  simp only [permBinInv, Prod.mk.injEq] at h
  exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)

theorem permBinInv_permBin (u : Red q r 2) : permBinInv (permBin u) = u :=
  rfl

theorem permBin_permBinInv (u : ZMod 2 × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    permBin (permBinInv u) = u :=
  rfl

theorem spectralPair_image_permBin {X' Y' : Finset (Red q r 2)}
    (hs : IsSpectralPair X' Y') :
    IsSpectralPair (X'.image permBin) (Y'.image permBin) :=
  hs.image _ _ permBin_injective.injOn permBin_injective.injOn
    (fun x _ y _ => by simp only [permBin, productChar]; ring)

theorem spectralPair_image_permBinInv
    {X Y : Finset (ZMod 2 × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hs : IsSpectralPair X Y) :
    IsSpectralPair (X.image permBinInv) (Y.image permBinInv) :=
  hs.image _ _ permBinInv_injective.injOn permBinInv_injective.injOn
    (fun x _ y _ => by simp only [permBinInv, productChar]; ring)

theorem tilesG_image_permBin_iff {X' : Finset (Red q r 2)} :
    TilesG (X'.image permBin) ↔ TilesG X' := by
  constructor
  · rintro ⟨C', hC'⟩
    exact ⟨permBin ⁻¹' C',
      tilesWith_preimage permBin (fun a b => rfl) (fun a b => rfl)
        permBin_injective.injOn hC'⟩
  · rintro ⟨C', hC'⟩
    refine ⟨permBinInv ⁻¹' C', ?_⟩
    have himg : (X'.image permBin).image permBinInv = X' := by
      rw [Finset.image_image]
      simp only [Function.comp_def, permBinInv_permBin]
      exact Finset.image_id'
    exact tilesWith_preimage permBinInv (fun a b => rfl)
      (fun a b => rfl) permBinInv_injective.injOn
      (X := X'.image permBin) (C' := C') (by rwa [himg])

theorem tilesG_image_permBinInv_iff
    {X : Finset (ZMod 2 × ZMod (q ^ 2) × ZMod (r ^ 2))} :
    TilesG (X.image permBinInv) ↔ TilesG X := by
  constructor
  · rintro ⟨C', hC'⟩
    exact ⟨permBinInv ⁻¹' C',
      tilesWith_preimage permBinInv (fun a b => rfl) (fun a b => rfl)
        permBinInv_injective.injOn hC'⟩
  · rintro ⟨C', hC'⟩
    refine ⟨permBin ⁻¹' C', ?_⟩
    have himg : (X.image permBinInv).image permBin = X := by
      rw [Finset.image_image]
      simp only [Function.comp_def, permBin_permBinInv]
      exact Finset.image_id'
    exact tilesWith_preimage permBin (fun a b => rfl)
      (fun a b => rfl) permBin_injective.injOn
      (X := X.image permBinInv) (C' := C') (by rwa [himg])

/-- **二元供给的公开形状**：修正供给 ⟺ `C₂×C_{q²}×C_{r²}`
（note-222 §0 字面形状）中非空真谱对双岸铺砌。 -/
theorem binarySupply'_iff_twoFirst :
    BinarySingletonEndpointSupply' q r ↔
      (q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
        ∀ X Y : Finset (ZMod 2 × ZMod (q ^ 2) × ZMod (r ^ 2)),
          X.Nonempty → IsSpectralPair X Y → TilesG X ∧ TilesG Y) := by
  constructor
  · intro hsupply hq hr hq2 hr2 hqr X Y hX hs
    obtain ⟨x, hx⟩ := hX
    obtain ⟨⟨C', hC'⟩, ⟨D', hD'⟩⟩ := hsupply hq hr hq2 hr2 hqr
      (X.image permBinInv) (Y.image permBinInv)
      ⟨permBinInv x, mem_image.mpr ⟨x, hx, rfl⟩⟩
      (spectralPair_image_permBinInv hs)
    exact ⟨tilesG_image_permBinInv_iff.mp ⟨C', hC'⟩,
      tilesG_image_permBinInv_iff.mp ⟨D', hD'⟩⟩
  · intro htwo hq hr hq2 hr2 hqr X' Y' hX' hs
    obtain ⟨x, hx⟩ := hX'
    obtain ⟨hTX, hTY⟩ := htwo hq hr hq2 hr2 hqr
      (X'.image permBin) (Y'.image permBin)
      ⟨permBin x, mem_image.mpr ⟨x, hx, rfl⟩⟩
      (spectralPair_image_permBin hs)
    exact ⟨tilesG_image_permBin_iff.mp hTX,
      tilesG_image_permBin_iff.mp hTY⟩

/-! ## 5. 周期商 q/r 轴搬运 -/

/-- 沿 q 轴整顶周期。 -/
def PeriodQ (X : Finset (Sq p q r)) : Prop :=
  ∀ x ∈ X, ∀ j < q, shiftTopQ x j ∈ X

/-- 沿 r 轴整顶周期。 -/
def PeriodR (X : Finset (Sq p q r)) : Prop :=
  ∀ x ∈ X, ∀ k < r, shiftTopR x k ∈ X

/-- q 商映射：保留 q 低位与其余坐标。 -/
def quotQ (x : Sq p q r) : ZMod (p ^ 2) × ZMod q × ZMod (r ^ 2) :=
  (x.1, ((lowQ x : ℕ) : ZMod q), x.2.2)

/-- q 重置映射：保留 q 顶位与其余坐标。 -/
def resetQ (y : Sq p q r) : ZMod (p ^ 2) × ZMod q × ZMod (r ^ 2) :=
  (y.1, ((topQ y : ℕ) : ZMod q), y.2.2)

def lowSliceQ (Y : Finset (Sq p q r)) (s : ℕ) : Finset (Sq p q r) :=
  Y.filter fun y => lowQ y = s

def quotR (x : Sq p q r) : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod r :=
  (x.1, x.2.1, ((lowR x : ℕ) : ZMod r))

def resetR (y : Sq p q r) : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod r :=
  (y.1, y.2.1, ((topR y : ℕ) : ZMod r))

def lowSliceR (Y : Finset (Sq p q r)) (s : ℕ) : Finset (Sq p q r) :=
  Y.filter fun y => lowR y = s

/-- q 轴回置换：`(q, r², p²) → (p², q, r²)`。 -/
def rotBackQ (u : ZMod q × ZMod (r ^ 2) × ZMod (p ^ 2)) :
    ZMod (p ^ 2) × ZMod q × ZMod (r ^ 2) :=
  (u.2.2, u.1, u.2.1)

/-- r 轴回置换：`(r, p², q²) → (p², q², r)`。 -/
def rotBackR (u : ZMod r × ZMod (p ^ 2) × ZMod (q ^ 2)) :
    ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod r :=
  (u.2.1, u.2.2, u.1)

theorem rotBackQ_injective :
    Function.Injective (rotBackQ (p := p) (q := q) (r := r)) := by
  intro a b h
  simp only [rotBackQ, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)

theorem rotBackR_injective :
    Function.Injective (rotBackR (p := p) (q := q) (r := r)) := by
  intro a b h
  simp only [rotBackR, Prod.mk.injEq] at h
  exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)

theorem spectralPair_image_rotBackQ
    {X' Y' : Finset (ZMod q × ZMod (r ^ 2) × ZMod (p ^ 2))}
    (hs : IsSpectralPair X' Y') :
    IsSpectralPair (X'.image rotBackQ) (Y'.image rotBackQ) :=
  hs.image _ _ rotBackQ_injective.injOn rotBackQ_injective.injOn
    (fun x _ y _ => by simp only [rotBackQ, productChar]; ring)

theorem spectralPair_image_rotBackR
    {X' Y' : Finset (ZMod r × ZMod (p ^ 2) × ZMod (q ^ 2))}
    (hs : IsSpectralPair X' Y') :
    IsSpectralPair (X'.image rotBackR) (Y'.image rotBackR) :=
  hs.image _ _ rotBackR_injective.injOn rotBackR_injective.injOn
    (fun x _ y _ => by simp only [rotBackR, productChar]; ring)

/-- 商/重置映射与 p 轴版的字面对应（`rfl` 级恒等式）。 -/
theorem quotQ_eq (x : Sq p q r) :
    quotQ x = rotBackQ (quotP (rotate x)) := rfl

theorem resetQ_eq (y : Sq p q r) :
    resetQ y = rotBackQ (resetP (rotate y)) := rfl

theorem quotR_eq (x : Sq p q r) :
    quotR x = rotBackR (quotP (rotate2 x)) := rfl

theorem resetR_eq (y : Sq p q r) :
    resetR y = rotBackR (resetP (rotate2 y)) := rfl

theorem image_quotQ (X : Finset (Sq p q r)) :
    X.image quotQ = ((X.image rotate).image quotP).image rotBackQ := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun x _ => quotQ_eq x)

theorem image_quotR (X : Finset (Sq p q r)) :
    X.image quotR = ((X.image rotate2).image quotP).image rotBackR := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun x _ => quotR_eq x)

theorem lowSliceP_image_rotate (Y : Finset (Sq p q r)) (s : ℕ) :
    lowSliceP (Y.image rotate) s = (lowSliceQ Y s).image rotate := by
  ext u
  constructor
  · intro hu
    obtain ⟨huY, hulow⟩ := mem_filter.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp huY
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hulow⟩, rfl⟩
  · intro hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨hyY, hylow⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y, hyY, rfl⟩, hylow⟩

theorem lowSliceP_image_rotate2 (Y : Finset (Sq p q r)) (s : ℕ) :
    lowSliceP (Y.image rotate2) s = (lowSliceR Y s).image rotate2 := by
  ext u
  constructor
  · intro hu
    obtain ⟨huY, hulow⟩ := mem_filter.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp huY
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hulow⟩, rfl⟩
  · intro hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨hyY, hylow⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y, hyY, rfl⟩, hylow⟩

theorem image_resetQ_lowSliceQ (Y : Finset (Sq p q r)) (s : ℕ) :
    (lowSliceQ Y s).image resetQ =
      ((lowSliceP (Y.image rotate) s).image resetP).image rotBackQ := by
  rw [lowSliceP_image_rotate, Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun y _ => resetQ_eq y)

theorem image_resetR_lowSliceR (Y : Finset (Sq p q r)) (s : ℕ) :
    (lowSliceR Y s).image resetR =
      ((lowSliceP (Y.image rotate2) s).image resetP).image rotBackR := by
  rw [lowSliceP_image_rotate2, Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun y _ => resetR_eq y)

theorem periodP_image_rotate {X : Finset (Sq p q r)}
    (hper : PeriodQ X) : PeriodP (X.image rotate) := by
  intro u hu i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨shiftTopQ x i, hper x hx i hi, rfl⟩

theorem periodP_image_rotate2 {X : Finset (Sq p q r)}
    (hper : PeriodR X) : PeriodP (X.image rotate2) := by
  intro u hu i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨shiftTopR x i, hper x hx i hi, rfl⟩

theorem lineQ_subset_of_periodQ {X : Finset (Sq p q r)}
    (hper : PeriodQ X) {x : Sq p q r} (hx : x ∈ X) : lineQ x ⊆ X := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  exact hper x hx j (mem_range.mp hj)

theorem lineR_subset_of_periodR {X : Finset (Sq p q r)}
    (hper : PeriodR X) {x : Sq p q r} (hx : x ∈ X) : lineR x ⊆ X := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
  exact hper x hx k (mem_range.mp hk)

theorem pureTopQ_of_periodQ {X : Finset (Sq p q r)} (hq : q.Prime)
    (hX : X.Nonempty) (hper : PeriodQ X) : PureTopQ X := by
  obtain ⟨x, hx⟩ := hX
  exact pureTopQ_of_lineQ_subset hq (lineQ_subset_of_periodQ hper hx)

theorem pureTopR_of_periodR {X : Finset (Sq p q r)} (hr : r.Prime)
    (hX : X.Nonempty) (hper : PeriodR X) : PureTopR X := by
  obtain ⟨x, hx⟩ := hX
  exact pureTopR_of_lineR_subset hr (lineR_subset_of_periodR hper hx)

/-- **整顶周期商真谱对（q 轴）**：`X` 沿 q 整顶周期 ⇒ 商 `X'`
（保留 q 低位）与每个真实低位片 `Y_s` 的重置像（保留 q 顶位）
构成普通真谱对。经 rotate 搬运 batch1 的 p 轴版。 -/
theorem spectralPair_quotQ_of_periodQ {X Y : Finset (Sq p q r)}
    (hq : q.Prime) (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hper : PeriodQ X) {s : ℕ} (hslt : s < q) :
    IsSpectralPair (X.image quotQ) ((lowSliceQ Y s).image resetQ) ∧
      X.card = (X.image quotQ).card * q ∧
      Y.card = q * (lowSliceQ Y s).card ∧
      (lowSliceQ Y s).card = (X.image quotQ).card := by
  classical
  obtain ⟨x, hx⟩ := hX
  obtain ⟨hsp, hcardX, hcardY, hslice⟩ :=
    spectralPair_quotP_of_periodP (p := q) (q := r) (r := p) hq
      (spectralPair_rotate hs)
      ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩⟩
      (periodP_image_rotate hper) hslt
  have hquotcard : (X.image quotQ).card =
      ((X.image rotate).image quotP).card := by
    rw [image_quotQ, card_image_of_injective _ rotBackQ_injective]
  have hslicecard : (lowSliceQ Y s).card =
      (lowSliceP (Y.image rotate) s).card := by
    rw [lowSliceP_image_rotate,
      card_image_of_injective _ rotate_injective]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [image_quotQ, image_resetQ_lowSliceQ]
    exact spectralPair_image_rotBackQ hsp
  · rw [hquotcard, ← hcardX,
      card_image_of_injective _ rotate_injective]
  · rw [hslicecard, ← hcardY,
      card_image_of_injective _ rotate_injective]
  · rw [hslicecard, hslice, ← hquotcard]

/-- **整顶周期商真谱对（r 轴）**：经 rotate2 搬运 p 轴版。 -/
theorem spectralPair_quotR_of_periodR {X Y : Finset (Sq p q r)}
    (hr : r.Prime) (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hper : PeriodR X) {s : ℕ} (hslt : s < r) :
    IsSpectralPair (X.image quotR) ((lowSliceR Y s).image resetR) ∧
      X.card = (X.image quotR).card * r ∧
      Y.card = r * (lowSliceR Y s).card ∧
      (lowSliceR Y s).card = (X.image quotR).card := by
  classical
  obtain ⟨x, hx⟩ := hX
  obtain ⟨hsp, hcardX, hcardY, hslice⟩ :=
    spectralPair_quotP_of_periodP (p := r) (q := p) (r := q) hr
      (spectralPair_rotate2 hs)
      ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩⟩
      (periodP_image_rotate2 hper) hslt
  have hquotcard : (X.image quotR).card =
      ((X.image rotate2).image quotP).card := by
    rw [image_quotR, card_image_of_injective _ rotBackR_injective]
  have hslicecard : (lowSliceR Y s).card =
      (lowSliceP (Y.image rotate2) s).card := by
    rw [lowSliceP_image_rotate2,
      card_image_of_injective _ rotate2_injective]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [image_quotR, image_resetR_lowSliceR]
    exact spectralPair_image_rotBackR hsp
  · rw [hquotcard, ← hcardX,
      card_image_of_injective _ rotate2_injective]
  · rw [hslicecard, ← hcardY,
      card_image_of_injective _ rotate2_injective]
  · rw [hslicecard, hslice, ← hquotcard]

/-! ## 6. 奇供给归约：canonical 家族 + 纯标记互反性

`Red q r t = C_{q²}×C_{r²}×C_t` 与既有 canonical 机械的
`PrefixRankNorm.G (q^2) (r^2) t 1 = C_{q²}×C_{r²}×C_{t^1}`
只差第三轴 `t` vs `t^1` 的字面写法；`redToG` 是该恒等搬运，
相位不变。 -/

/-- 第三轴 `ZMod t → ZMod (t^1)` 的恒等搬运（其余坐标不动）。 -/
def redToG : Red q r t ≃+ PrefixRankNorm.G (q ^ 2) (r ^ 2) t 1 :=
  (AddEquiv.refl _).prodCongr
    ((AddEquiv.refl _).prodCongr
      (ZMod.ringEquivCongr (pow_one t).symm).toAddEquiv)

theorem stdAddChar_one_pow_one :
    ZMod.stdAddChar (1 : ZMod (t ^ 1)) =
      ZMod.stdAddChar (1 : ZMod t) := by
  have e1 : (1 : ZMod (t ^ 1)) = ((1 : ℤ) : ZMod (t ^ 1)) := by simp
  have e2 : (1 : ZMod t) = ((1 : ℤ) : ZMod t) := by simp
  rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 2
  simp [pow_one]

theorem stdAddChar_ringEquivCongr_pow_one (a : ZMod t) :
    ZMod.stdAddChar (ZMod.ringEquivCongr (pow_one t).symm a) =
      ZMod.stdAddChar a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val a]
  simp only [stdAddChar_natCast_pow, stdAddChar_one_pow_one]

theorem productChar_redToG (x y : Red q r t) :
    productChar (redToG x) (redToG y) = productChar x y := by
  have hx : redToG x =
      (x.1, x.2.1, ZMod.ringEquivCongr (pow_one t).symm x.2.2) := rfl
  have hy : redToG y =
      (y.1, y.2.1, ZMod.ringEquivCongr (pow_one t).symm y.2.2) := rfl
  rw [hx, hy]
  unfold productChar
  simp only []
  rw [← map_mul, stdAddChar_ringEquivCongr_pow_one]

theorem spectralPair_image_redToG {X' Y' : Finset (Red q r t)}
    (hs : IsSpectralPair X' Y') :
    IsSpectralPair (X'.image redToG) (Y'.image redToG) :=
  hs.image _ _ redToG.injective.injOn redToG.injective.injOn
    (fun x _ y _ => productChar_redToG x y)

/-- **奇供给的精确归约**：全尺寸 `CanonicalFamilySupply`
（note-207 canonical 家族本体）+ 纯标记互反性（mate 的纯标记
由固定岸的纯标记经固定 `φ` 决定，note-207 pure lists reflect）
⇒ 修正奇供给。两件输入都未证；本定理只把卡点收缩到这两件，
不冒充供给已闭合。 -/
theorem oddSupply'_of_canonicalFamily
    (hcanon : ∀ N₀ : ℕ,
      ActiveRecursion.CanonicalFamilySupply t (q ^ 2) (r ^ 2) 1 N₀)
    (hrecip : ∃ φ : Finset ℕ → Finset ℕ,
      ∀ X' Y' : Finset (Red q r t), X'.Nonempty →
        IsSpectralPair X' Y' →
        PrefixRankNorm.pureMarks (Y'.image redToG) 1 =
          φ (PrefixRankNorm.pureMarks (X'.image redToG) 1)) :
    OddSingletonCanonicalSupply' q r t := by
  classical
  intro _ _ _ _ _ _ _ X' hX'
  choose F hF using fun N₀ => hcanon N₀
  obtain ⟨φ, hφ⟩ := hrecip
  refine ⟨redToG ⁻¹'
    ↑(F X'.card (φ (PrefixRankNorm.pureMarks (X'.image redToG) 1))),
    fun Y' hs => ?_⟩
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  obtain ⟨y, hy⟩ := hY'
  apply tilesWith_preimage redToG (fun a b => map_add redToG a b)
    (fun a b => map_sub redToG a b) redToG.injective.injOn
  intro z
  have h := hF X'.card (Y'.image redToG) (X'.image redToG)
    (spectralPair_image_redToG hs.symm)
    ⟨redToG y, mem_image.mpr ⟨y, hy, rfl⟩⟩
    (by rw [card_image_of_injective _ redToG.injective, ← hs.card_eq])
    z
  rwa [hφ X' Y' hX' hs] at h

/-! ## 7. CRT 桥：字面 `ZMod (p²*q²*r²)` -/

theorem coprime_sq_of_prime_ne {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (h : a ≠ b) : (a ^ 2).Coprime (b ^ 2) :=
  Nat.Coprime.pow 2 2 ((Nat.coprime_primes ha hb).mpr h)

/-- 点侧 CRT 映射 `Φ₃`（三平方特化）。 -/
def squareCrtPhi (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ZMod (p ^ 2 * q ^ 2 * r ^ 2) ≃+ Sq p q r :=
  CRTBridge.crtPhi₃ (coprime_sq_of_prime_ne hp hq hpq)
    (coprime_sq_of_prime_ne hp hr hpr)
    (coprime_sq_of_prime_ne hq hr hqr)

/-- 频率侧 CRT 映射 `Ψ₃`（每轴单位缩放，非朴素余数）。 -/
def squareCrtPsi (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ZMod (p ^ 2 * q ^ 2 * r ^ 2) ≃+ Sq p q r :=
  CRTBridge.crtPsi₃ (coprime_sq_of_prime_ne hp hq hpq)
    (coprime_sq_of_prime_ne hp hr hpr)
    (coprime_sq_of_prime_ne hq hr hqr)

/-- 字面循环谱对 ⟺ 产品谱对（点 `Φ₃`、频率 `Ψ₃`）。 -/
theorem isCyclicSpectralPair_square_iff (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))} :
    CRTBridge.IsCyclicSpectralPair X Y ↔
      IsSpectralPair (X.image (squareCrtPhi hp hq hr hpq hpr hqr))
        (Y.image (squareCrtPsi hp hq hr hpq hpr hqr)) :=
  CRTBridge.isCyclicSpectralPair_crt₃_iff _ _ _

/-- 字面循环铺砌 ⟺ `Φ₃` 像在产品中铺砌。 -/
theorem tiles_square_crt_iff (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))} :
    ReflectDigit.Tiles X ↔
      TilesG (X.image (squareCrtPhi hp hq hr hpq hpr hqr)) :=
  CRTBridge.tiles_crt₃_iff _ _ _

/-- 字面循环铺砌 ⟺ `Ψ₃` 像在产品中铺砌（频率岸原集提回）。 -/
theorem tiles_square_crtPsi_iff (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))} :
    ReflectDigit.Tiles Y ↔
      TilesG (Y.image (squareCrtPsi hp hq hr hpq hpr hqr)) :=
  CRTBridge.tiles_image_addEquiv_iff _

/-- **CRT 组装（产品 ⇒ 字面）**：产品侧正向定理（显式假设，
未证）⇒ 字面 `ZMod (p²*q²*r²)` 非空真谱对双岸铺砌，
频率岸是原 `Y` 本身。 -/
theorem cyclic_tiles_of_product_tiles (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hprod : ∀ X' Y' : Finset (Sq p q r), X'.Nonempty →
      IsSpectralPair X' Y' → TilesG X' ∧ TilesG Y')
    {X Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))} (hX : X.Nonempty)
    (hs : CRTBridge.IsCyclicSpectralPair X Y) :
    ReflectDigit.Tiles X ∧ ReflectDigit.Tiles Y := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨hTX, hTY⟩ := hprod _ _
    ⟨squareCrtPhi hp hq hr hpq hpr hqr x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    ((isCyclicSpectralPair_square_iff hp hq hr hpq hpr hqr).mp hs)
  exact ⟨(tiles_square_crt_iff hp hq hr hpq hpr hqr).mpr hTX,
    (tiles_square_crtPsi_iff hp hq hr hpq hpr hqr).mpr hTY⟩

/-- **CRT 组装（字面 ⇒ 产品）**：字面侧正向定理（显式假设）
⇒ 产品侧双岸铺砌。两方向合起来：产品正向 ⟺ 字面正向，
桥本身无缺口。 -/
theorem product_tiles_of_cyclic_tiles (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcyc : ∀ X Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      X.Nonempty → CRTBridge.IsCyclicSpectralPair X Y →
      ReflectDigit.Tiles X ∧ ReflectDigit.Tiles Y)
    {X' Y' : Finset (Sq p q r)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') : TilesG X' ∧ TilesG Y' := by
  classical
  obtain ⟨x, hx⟩ := hX'
  have himgX : (X'.image (squareCrtPhi hp hq hr hpq hpr hqr).symm).image
      (squareCrtPhi hp hq hr hpq hpr hqr) = X' := by
    rw [Finset.image_image]
    simp only [Function.comp_def, AddEquiv.apply_symm_apply]
    exact Finset.image_id'
  have himgY : (Y'.image (squareCrtPsi hp hq hr hpq hpr hqr).symm).image
      (squareCrtPsi hp hq hr hpq hpr hqr) = Y' := by
    rw [Finset.image_image]
    simp only [Function.comp_def, AddEquiv.apply_symm_apply]
    exact Finset.image_id'
  obtain ⟨hTX, hTY⟩ := hcyc
    (X'.image (squareCrtPhi hp hq hr hpq hpr hqr).symm)
    (Y'.image (squareCrtPsi hp hq hr hpq hpr hqr).symm)
    ⟨(squareCrtPhi hp hq hr hpq hpr hqr).symm x,
      mem_image.mpr ⟨x, hx, rfl⟩⟩
    ((isCyclicSpectralPair_square_iff hp hq hr hpq hpr hqr).mpr
      (by rwa [himgX, himgY]))
  have h1 := (tiles_square_crt_iff hp hq hr hpq hpr hqr).mp hTX
  have h2 := (tiles_square_crtPsi_iff hp hq hr hpq hpr hqr).mp hTY
  rw [himgX] at h1
  rw [himgY] at h2
  exact ⟨h1, h2⟩

/-! ## 8. 真调用例（含 2） -/

/-- 例一数据岸：`Sq 2 3 5` 中 q=3 顶线 × 单点 × 单点。 -/
def exQX : Finset (Sq 2 3 5) :=
  ({0} : Finset (ZMod (2 ^ 2))).product
    (((range 3).image fun i => ((3 * i : ℕ) : ZMod (3 ^ 2))).product
      ({0} : Finset (ZMod (5 ^ 2))))

def exQY : Finset (Sq 2 3 5) :=
  ({0} : Finset (ZMod (2 ^ 2))).product
    (((range 3).image fun j => ((j : ℕ) : ZMod (3 ^ 2))).product
      ({0} : Finset (ZMod (5 ^ 2))))

theorem exQ_spectral : IsSpectralPair exQX exQY :=
  spectralPair_product (spectralTable_singleton 0)
    (spectralTable_topLine_low (by decide)) (spectralTable_singleton 0)

theorem exQ_period : PeriodQ exQX := by
  intro x hx j hj
  obtain ⟨hx1, hx23⟩ := mem_product.mp hx
  obtain ⟨hx2, hx3⟩ := mem_product.mp hx23
  obtain ⟨i, hi, hix⟩ := mem_image.mp hx2
  rw [mem_range] at hi
  have hlow : lowQ x = 0 := by
    unfold lowQ
    rw [← hix, ZMod.val_natCast_of_lt (by omega)]
    omega
  refine mem_product.mpr ⟨hx1, mem_product.mpr
    ⟨mem_image.mpr ⟨j, mem_range.mpr hj, ?_⟩, hx3⟩⟩
  show ((3 * j : ℕ) : ZMod (3 ^ 2)) = (shiftTopQ x j).2.1
  unfold shiftTopQ
  simp only []
  rw [hlow]
  simp

theorem exQ_nonempty : exQX.Nonempty := by
  refine ⟨(0, 0, 0), mem_product.mpr ⟨mem_singleton.mpr rfl,
    mem_product.mpr ⟨?_, mem_singleton.mpr rfl⟩⟩⟩
  exact mem_image.mpr ⟨0, mem_range.mpr (by decide), by simp⟩

/-- 例一真经 q 周期商入口（低位片 s=0,2）。 -/
theorem example_periodQ_fold :
    (IsSpectralPair (exQX.image quotQ) ((lowSliceQ exQY 0).image resetQ) ∧
      exQX.card = (exQX.image quotQ).card * 3 ∧
      exQY.card = 3 * (lowSliceQ exQY 0).card ∧
      (lowSliceQ exQY 0).card = (exQX.image quotQ).card) ∧
    (IsSpectralPair (exQX.image quotQ) ((lowSliceQ exQY 2).image resetQ) ∧
      exQX.card = (exQX.image quotQ).card * 3 ∧
      exQY.card = 3 * (lowSliceQ exQY 2).card ∧
      (lowSliceQ exQY 2).card = (exQX.image quotQ).card) ∧
    PureTopQ exQX :=
  ⟨spectralPair_quotQ_of_periodQ (by decide) exQ_spectral
      exQ_nonempty exQ_period (by decide),
    spectralPair_quotQ_of_periodQ (by decide) exQ_spectral
      exQ_nonempty exQ_period (by decide),
    pureTopQ_of_periodQ (by decide) exQ_nonempty exQ_period⟩

/-- 例二数据岸：`Sq 2 3 5` 中 r=5 顶线。 -/
def exRX : Finset (Sq 2 3 5) :=
  ({0} : Finset (ZMod (2 ^ 2))).product
    (({0} : Finset (ZMod (3 ^ 2))).product
      ((range 5).image fun i => ((5 * i : ℕ) : ZMod (5 ^ 2))))

def exRY : Finset (Sq 2 3 5) :=
  ({0} : Finset (ZMod (2 ^ 2))).product
    (({0} : Finset (ZMod (3 ^ 2))).product
      ((range 5).image fun j => ((j : ℕ) : ZMod (5 ^ 2))))

theorem exR_spectral : IsSpectralPair exRX exRY :=
  spectralPair_product (spectralTable_singleton 0)
    (spectralTable_singleton 0) (spectralTable_topLine_low (by decide))

theorem exR_period : PeriodR exRX := by
  intro x hx k hk
  obtain ⟨hx1, hx23⟩ := mem_product.mp hx
  obtain ⟨hx2, hx3⟩ := mem_product.mp hx23
  obtain ⟨i, hi, hix⟩ := mem_image.mp hx3
  rw [mem_range] at hi
  have hlow : lowR x = 0 := by
    unfold lowR
    rw [← hix, ZMod.val_natCast_of_lt (by omega)]
    omega
  refine mem_product.mpr ⟨hx1, mem_product.mpr
    ⟨hx2, mem_image.mpr ⟨k, mem_range.mpr hk, ?_⟩⟩⟩
  show ((5 * k : ℕ) : ZMod (5 ^ 2)) = (shiftTopR x k).2.2
  unfold shiftTopR
  simp only []
  rw [hlow]
  simp

theorem exR_nonempty : exRX.Nonempty := by
  refine ⟨(0, 0, 0), mem_product.mpr ⟨mem_singleton.mpr rfl,
    mem_product.mpr ⟨mem_singleton.mpr rfl, ?_⟩⟩⟩
  exact mem_image.mpr ⟨0, mem_range.mpr (by decide), by simp⟩

/-- 例二真经 r 周期商入口（低位片 s=0,4）。 -/
theorem example_periodR_fold :
    (IsSpectralPair (exRX.image quotR) ((lowSliceR exRY 0).image resetR) ∧
      exRX.card = (exRX.image quotR).card * 5 ∧
      exRY.card = 5 * (lowSliceR exRY 0).card ∧
      (lowSliceR exRY 0).card = (exRX.image quotR).card) ∧
    (IsSpectralPair (exRX.image quotR) ((lowSliceR exRY 4).image resetR) ∧
      exRX.card = (exRX.image quotR).card * 5 ∧
      exRY.card = 5 * (lowSliceR exRY 4).card ∧
      (lowSliceR exRY 4).card = (exRX.image quotR).card) ∧
    PureTopR exRX :=
  ⟨spectralPair_quotR_of_periodR (by decide) exR_spectral
      exR_nonempty exR_period (by decide),
    spectralPair_quotR_of_periodR (by decide) exR_spectral
      exR_nonempty exR_period (by decide),
    pureTopR_of_periodR (by decide) exR_nonempty exR_period⟩

/-- 例三真经 CRT 桥（含 2）：batch1 周期例 `exPerX/exPerY`
拉回字面 `ZMod (2²*3²*5²)` 仍是真谱对；单点铺砌经 `Φ₃` 搬运。 -/
theorem example_crt_2_3_5 :
    CRTBridge.IsCyclicSpectralPair
        (exPerX.image (squareCrtPhi Nat.prime_two (by decide) (by decide)
          (by decide) (by decide) (by decide)).symm)
        (exPerY.image (squareCrtPsi Nat.prime_two (by decide) (by decide)
          (by decide) (by decide) (by decide)).symm) ∧
      ReflectDigit.Tiles ({0} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))) ∧
      TilesG (({0} : Finset (ZMod (2 ^ 2 * 3 ^ 2 * 5 ^ 2))).image
        (squareCrtPhi Nat.prime_two (by decide) (by decide)
          (by decide) (by decide) (by decide))) := by
  have himgX : (exPerX.image (squareCrtPhi Nat.prime_two (by decide)
        (by decide) (by decide) (by decide) (by decide)).symm).image
      (squareCrtPhi Nat.prime_two (by decide) (by decide)
        (by decide) (by decide) (by decide)) = exPerX := by
    rw [Finset.image_image]
    simp only [Function.comp_def, AddEquiv.apply_symm_apply]
    exact Finset.image_id'
  have himgY : (exPerY.image (squareCrtPsi Nat.prime_two (by decide)
        (by decide) (by decide) (by decide) (by decide)).symm).image
      (squareCrtPsi Nat.prime_two (by decide) (by decide)
        (by decide) (by decide) (by decide)) = exPerY := by
    rw [Finset.image_image]
    simp only [Function.comp_def, AddEquiv.apply_symm_apply]
    exact Finset.image_id'
  refine ⟨(isCyclicSpectralPair_square_iff Nat.prime_two (by decide)
      (by decide) (by decide) (by decide) (by decide)).mpr
      (by rw [himgX, himgY]; exact exPer_spectral),
    tilesG_singleton 0, ?_⟩
  rw [Finset.image_singleton, map_zero]
  exact tilesG_singleton 0

/-- 例四：供给无条件子情形真调用（奇共同补集基数 1、二元双岸）。 -/
theorem example_supply_subcases :
    (∃ C' : Set (Red 2 5 3),
      ∀ Y' : Finset (Red 2 5 3),
        IsSpectralPair ({(0, 0, 0)} : Finset (Red 2 5 3)) Y' →
          TilesWith Y' C') ∧
    TilesG ({0} : Finset (Red 3 5 2)) ∧
      TilesG ({0} : Finset (Red 3 5 2)) :=
  ⟨exists_common_complement_of_card_eq_one (by simp),
    binary_tiles_both_of_card_eq_one
      ⟨rfl, fun y hy z hz hne => absurd
        (by rw [mem_singleton] at hy hz; rw [hy, hz]) hne⟩ (by simp)⟩

/-! ## 验收：签名与公理 -/

#check @not_oddSingletonCanonicalSupply
#check @not_binarySingletonEndpointSupply
#check @OddSingletonCanonicalSupply'
#check @BinarySingletonEndpointSupply'
#check @tiles_of_odd_canonical'
#check @tiles_of_binary_endpoint'
#check @exists_common_complement_of_card_eq_one
#check @exists_common_complement_of_card_eq_group
#check @binary_tiles_both_of_card_eq_one
#check @binarySupply'_iff_twoFirst
#check @oddSupply'_of_canonicalFamily
#check @spectralPair_quotQ_of_periodQ
#check @spectralPair_quotR_of_periodR
#check @isCyclicSpectralPair_square_iff
#check @tiles_square_crt_iff
#check @tiles_square_crtPsi_iff
#check @cyclic_tiles_of_product_tiles
#check @product_tiles_of_cyclic_tiles
#check @example_periodQ_fold
#check @example_periodR_fold
#check @example_crt_2_3_5
#check @example_supply_subcases

#print axioms not_oddSingletonCanonicalSupply
#print axioms not_binarySingletonEndpointSupply
#print axioms tiles_of_odd_canonical'
#print axioms tiles_of_binary_endpoint'
#print axioms binarySupply'_iff_twoFirst
#print axioms oddSupply'_of_canonicalFamily
#print axioms spectralPair_quotQ_of_periodQ
#print axioms spectralPair_quotR_of_periodR
#print axioms isCyclicSpectralPair_square_iff
#print axioms cyclic_tiles_of_product_tiles
#print axioms product_tiles_of_cyclic_tiles
#print axioms example_periodQ_fold
#print axioms example_periodR_fold
#print axioms example_crt_2_3_5
#print axioms example_supply_subcases

end PaqBRC.SquareBatch2C
