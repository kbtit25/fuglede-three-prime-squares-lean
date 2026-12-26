module

public import PaqBRC.SquareBatch2D
public import PaqBRC.ActiveRecursion

@[expose] public section

/-!
# 三平方支线第三批 C 路：missing 供给本体（修正版 Supply'）

纸稿：`note-207.md`（奇单点 canonical 共用补集：同一补集服务一切
合法源侧平移，pure lists reflect exactly）、`note-202.md`
（r-once 结构定理，207 的输入）、`note-205.md`（平方水平轴加权
折叠，207 §F 后非必需）、`note-222.md` §0（缺位降阶与回提）。
Lean 输入：`SquareMissing`（降阶/进位回提/二元子群回提已闭合）、
`SquareBatch2D.ForwardSupplies`（missingP/Q/R 签名）、根目录
`SquareBatch2C.lean`（batch1 两供给字面为假的空对反例 + 修正签名
Supply'；该文件不在库模块树内、不可 import，故修正签名在本文件
按字面重述并重证组装，不改已有文件）。

## 结论先行（本体未闭合，最小卡点在 §5）

1. **旧 `ForwardSupplies` 不可能满足**（`not_forwardSupplies`）：
   其 `missingP` 字段无论 `p = 2` 与否都要求 batch1 旧供给，
   而旧供给被空对 `X' = Y' = ∅` 证伪。故「与 ForwardSupplies
   签名匹配的无条件 missingP/Q/R」按字面不存在；必须换修正版。
2. **修正版组装全闭合**：`ForwardSupplies'`（missing 三字段换
   Supply'，bothFull/exactlyOne 不变）、`tiles_of_missing_source'`
   与顶层 `square_forward_of_supplies'` 全部真证。missing 支只剩
   修正供给本体。
3. **奇供给归约**（`oddSupply'_of_canonicalFamily`，与 2C 同内容、
   本模块内重证）：全尺寸 `CanonicalFamilySupply t (q²) (r²) 1`
   + 纯标记互反性 ⇒ `OddSingletonCanonicalSupply'`。
4. **二元供给等价形**（`binarySupply'_iff_tilesG`）：修正二元
   供给 ⟺ `Red q r 2` 中非空真谱对双岸 `TilesG`（公开
   Hexagon 2612.00680v2 形状，轴序在第三轴）。
5. 无条件子情形：基数 1 / 满基数的共同补集与二元双岸铺砌。

## 最小卡点（未证，不冒充）

* 奇本体 `OddSingletonCanonicalSupply' q r t`：note-207 本体。
  纸稿路线 = note-202 结构定理 + 两素数 Song–Wang 端点 +
  coindex 终端（207 §A）+ 水平指数归纳（207 §C–D）；三者在
  本仓库均未形式化到可用接口（Song–Wang 本体见
  `TwoPrimeEndpoint.SongWangRemainingGap`，202 结构定理无 Lean
  对应物）。§3 已把卡点精确收缩为 canonical 家族供给 + 纯标记
  互反两件。
* 二元本体 `BinarySingletonEndpointSupply' q r`：公开二元单点
  端点本体，仓库内无对应已证定理（`BinaryEndpoints` 的 B1/B2
  是点数形状受限的另一端点，不覆盖任意点数）。

在此之前不标 missing 支无条件闭合、不标三平方正向过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch3C

open Finset
open PaqBRC.SquareMissing

variable {p q r t : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero t]

/-! ## 0. 铺砌基础小引理与旧供给证伪 -/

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

/-- 空对是真谱对（基数相等、Gram 空真）——旧供给反例核心。 -/
theorem spectralPair_empty_empty {m n k : ℕ} [NeZero m] [NeZero n]
    [NeZero k] :
    IsSpectralPair (∅ : Finset (ZMod m × ZMod n × ZMod k)) ∅ :=
  ⟨rfl, by simp⟩

/-- batch1 奇供给字面为假（2C 已证，本模块重述供 §0 使用）。 -/
theorem not_oddSingletonCanonicalSupply :
    ¬ OddSingletonCanonicalSupply q r t := by
  intro h
  obtain ⟨C', hC'⟩ := h ∅
  exact not_tilesWith_empty C' (hC' ∅ spectralPair_empty_empty)

/-- batch1 二元供给字面为假。 -/
theorem not_binarySingletonEndpointSupply :
    ¬ BinarySingletonEndpointSupply q r := by
  intro h
  obtain ⟨⟨C', hC'⟩, -⟩ := h ∅ ∅ spectralPair_empty_empty
  exact not_tilesWith_empty C' hC'

/-- **`SquareBatch2D.ForwardSupplies` 按字面不可满足**：`missingP`
字段在 `p ≠ 2` 时要求旧奇供给、`p = 2` 时要求旧二元供给，
两者都被空对证伪。故 missingP/Q/R 不能按旧签名无条件供给，
顶层组装必须换 §2 的修正版 `ForwardSupplies'`。 -/
theorem not_forwardSupplies :
    ¬ SquareBatch2D.ForwardSupplies p q r := by
  intro hsup
  by_cases hp2 : p = 2
  · exact not_binarySingletonEndpointSupply (hsup.missingP.2 hp2)
  · exact not_oddSingletonCanonicalSupply (hsup.missingP.1 hp2)

/-! ## 1. 修正供给签名（与 SquareBatch2C 字面一致）与缺位组装 -/

/-- **note-207 canonical 供给，修正签名（本体未证，见文件头）**：
不同素数 `q r t`、`t` 奇，`C_{q²}×C_{r²}×C_t` 中每个非空固定
数据岸 `X'` 有只依赖 `X'` 的补集 `C'`，铺砌一切与 `X'` 成谱对的
源岸 `Y'`（同一补集服务一切合法源侧平移的实质内容）。 -/
def OddSingletonCanonicalSupply' (q r t : ℕ) [NeZero q] [NeZero r]
    [NeZero t] : Prop :=
  q.Prime → r.Prime → t.Prime → t ≠ 2 → q ≠ r → t ≠ q → t ≠ r →
    ∀ X' : Finset (Red q r t), X'.Nonempty →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **二元单点端点，修正签名（本体未证）**：不同奇素数 `q r`，
`C_{q²}×C_{r²}×C₂` 中每个非空真谱对双岸都铺砌。 -/
def BinarySingletonEndpointSupply' (q r : ℕ) [NeZero q] [NeZero r] :
    Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      (∃ C' : Set (Red q r 2), TilesWith X' C') ∧
        (∃ D' : Set (Red q r 2), TilesWith Y' D')

/-- 奇缺位分支组装（修正供给版）：降阶 + 共同补集 + 进位提回 /
商原像 ⇒ 原双岸铺砌。 -/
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

/-! ## 2. 修正版 missingP/Q/R 与顶层组装

字段形状与 `SquareBatch2D.ForwardSupplies.missingP/Q/R` 逐项对应，
只把旧供给换成修正版 Supply'；bothFull / exactlyOne 原样保留。 -/

/-- 修正版正向供给：missing 三字段为 Supply'，其余同 2D。 -/
structure ForwardSupplies' (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] : Prop where
  missingP' :
    (p ≠ 2 → OddSingletonCanonicalSupply' q r p) ∧
    (p = 2 → BinarySingletonEndpointSupply' q r)
  missingQ' :
    (q ≠ 2 → OddSingletonCanonicalSupply' p r q) ∧
    (q = 2 → BinarySingletonEndpointSupply' p r)
  missingR' :
    (r ≠ 2 → OddSingletonCanonicalSupply' p q r) ∧
    (r = 2 → BinarySingletonEndpointSupply' p q)
  bothFull :
    ∀ X Y : Finset (SquareBranches.Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      SquareBranches.FullPrimPair X → SquareBranches.FullPrimPair Y →
      TilesG X ∧ TilesG Y
  exactlyOne :
    ∀ X Y : Finset (SquareBranches.Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (SquareBranches.FullPrimPair X ∧
        ¬ SquareBranches.FullPrimPair Y) ∨
      (¬ SquareBranches.FullPrimPair X ∧
        SquareBranches.FullPrimPair Y) →
      TilesG X ∧ TilesG Y

/-- 源岸 `Y` 缺一最低标签（任一轴）⇒ 原两边都铺砌，条件只剩
对应位置的修正端点供给。轴置换搬运复用 2D 已证
`tilesG_rotate_iff / tilesG_swap23_iff` 与
`SquareBranches.spectralPair_rotate / spectralPair_swap23`。 -/
theorem tiles_of_missing_source' (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsup : ForwardSupplies' p q r)
    {X Y : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hs : IsSpectralPair X Y)
    (miss :
      (∃ a < p, ∀ y ∈ Y, SquareBranches.lowP y ≠ a) ∨
      (∃ b < q, ∀ y ∈ Y, SquareBranches.lowQ y ≠ b) ∨
      (∃ c < r, ∀ y ∈ Y, SquareBranches.lowR y ≠ c)) :
    TilesG X ∧ TilesG Y := by
  classical
  rcases miss with ⟨a, ha, hm⟩ | ⟨b, hb, hm⟩ | ⟨c, hc, hm⟩
  · have hs' := SquareBranches.spectralPair_rotate hs
    have miss' : ∃ a' < p, ∀ y ∈ Y.image SquareBranches.rotate,
        low y ≠ a' := by
      refine ⟨a, ha, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    obtain ⟨x, hx⟩ := hX
    have hX' : (X.image SquareBranches.rotate).Nonempty :=
      ⟨SquareBranches.rotate x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    by_cases hp2 : p = 2
    · subst hp2
      have h := tiles_of_binary_endpoint' hq hr
        (fun h => hpq h.symm) (fun h => hpr h.symm) hqr
        (hsup.missingP'.2 rfl) hX' hs' miss'
      exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
        SquareBatch2D.tilesG_rotate_iff.mp h.2⟩
    · have h := tiles_of_odd_canonical' hp hq hr hpq hpr hp2 hqr
        (hsup.missingP'.1 hp2) hX' hs' miss'
      exact ⟨SquareBatch2D.tilesG_rotate_iff.mp h.1,
        SquareBatch2D.tilesG_rotate_iff.mp h.2⟩
  · have hs' := SquareBranches.spectralPair_swap23 hs
    have miss' : ∃ b' < q, ∀ y ∈ Y.image SquareBranches.swap23,
        low y ≠ b' := by
      refine ⟨b, hb, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    obtain ⟨x, hx⟩ := hX
    have hX' : (X.image SquareBranches.swap23).Nonempty :=
      ⟨SquareBranches.swap23 x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    by_cases hq2 : q = 2
    · subst hq2
      have h := tiles_of_binary_endpoint' hp hr
        hpq (fun h => hqr h.symm) hpr
        (hsup.missingQ'.2 rfl) hX' hs' miss'
      exact ⟨SquareBatch2D.tilesG_swap23_iff.mp h.1,
        SquareBatch2D.tilesG_swap23_iff.mp h.2⟩
    · have h := tiles_of_odd_canonical' hq hp hr
        (fun h => hpq h.symm) hqr hq2 hpr
        (hsup.missingQ'.1 hq2) hX' hs' miss'
      exact ⟨SquareBatch2D.tilesG_swap23_iff.mp h.1,
        SquareBatch2D.tilesG_swap23_iff.mp h.2⟩
  · by_cases hr2 : r = 2
    · subst hr2
      exact tiles_of_binary_endpoint' hp hq
        hpr hqr hpq
        (hsup.missingR'.2 rfl) hX hs ⟨c, hc, hm⟩
    · exact tiles_of_odd_canonical' hr hp hq
        (fun h => hpr h.symm) (fun h => hqr h.symm) hr2 hpq
        (hsup.missingR'.1 hr2) hX hs ⟨c, hc, hm⟩

/-- **修正版顶层正向条件组装**：与 2D `square_forward_of_supplies`
同分流（§0 缺位 / §1 不可能 / §2 bothFull / §3 exactlyOne），
供给换 `ForwardSupplies'`。供给本体未证前不标三平方正向过 Lean。 -/
theorem square_forward_of_supplies' (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsup : ForwardSupplies' p q r)
    {X Y : Finset (SquareBranches.Sq p q r)}
    (hX : X.Nonempty) (hs : IsSpectralPair X Y) :
    TilesG X ∧ TilesG Y := by
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  by_cases hXm : SquareStar.FullMarginal X
  · by_cases hYm : SquareStar.FullMarginal Y
    · by_cases hXF : SquareBranches.FullPrimPair X
      · by_cases hYF : SquareBranches.FullPrimPair Y
        · exact hsup.bothFull X Y hs hXm hYm hXF hYF
        · exact hsup.exactlyOne X Y hs hXm hYm (Or.inl ⟨hXF, hYF⟩)
      · by_cases hYF : SquareBranches.FullPrimPair Y
        · exact hsup.exactlyOne X Y hs hXm hYm (Or.inr ⟨hXF, hYF⟩)
        · exact absurd
            (SquareStar.both_noFullDiff_impossible hp hq hr hpq hpr hqr
              hs (SquareBatch2D.noFullDiff_of_not_fullPrimPair hXF)
              (SquareBatch2D.noFullDiff_of_not_fullPrimPair hYF)
              hXm hYm)
            (by simp)
    · exact tiles_of_missing_source' hp hq hr hpq hpr hqr hsup hX hs
        (SquareBatch2D.missing_of_not_fullMarginal hYm)
  · have h := tiles_of_missing_source' hp hq hr hpq hpr hqr hsup hY
      hs.symm (SquareBatch2D.missing_of_not_fullMarginal hXm)
    exact ⟨h.2, h.1⟩

/-! ## 3. 奇供给归约：canonical 家族 + 纯标记互反性

`Red q r t` 与 canonical 机械的 `PrefixRankNorm.G (q^2) (r^2) t 1`
只差第三轴 `t` vs `t^1` 字面写法；`redToG` 为恒等搬运、相位不变
（与 2C §6 同构造，本模块内重证）。 -/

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
  simp only [SquareBranches.stdAddChar_natCast_pow, stdAddChar_one_pow_one]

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
（note-207 canonical 家族本体）+ 纯标记互反性（mate 纯标记由
固定岸经固定 `φ` 决定，207 pure lists reflect）⇒ 修正奇供给。
两件输入都未证；本定理只把卡点收缩到这两件。 -/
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

/-- 奇供给的必要面：供给成立 ⇒ 每个非空真谱对双岸都铺砌
（共同补集分别以两岸为固定岸）。反向不成立为已知结论：
逐对铺砌推不出共同补集，这正是 207 canonical 的实质。 -/
theorem tiles_both_of_oddSupply'
    (hsupply : OddSingletonCanonicalSupply' q r t)
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (ht2 : t ≠ 2)
    (hqr : q ≠ r) (htq : t ≠ q) (htr : t ≠ r)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') : TilesG X' ∧ TilesG Y' := by
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  obtain ⟨C', hC'⟩ := hsupply hq hr ht ht2 hqr htq htr X' hX'
  obtain ⟨D', hD'⟩ := hsupply hq hr ht ht2 hqr htq htr Y' hY'
  exact ⟨⟨D', hD' X' hs.symm⟩, ⟨C', hC' Y' hs⟩⟩

/-! ## 4. 二元供给等价形与无条件子情形 -/

/-- **二元供给 ⟺ 双岸 TilesG 形**（公开端点的字面形状）。 -/
theorem binarySupply'_iff_tilesG :
    BinarySingletonEndpointSupply' q r ↔
      (q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
        ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
          IsSpectralPair X' Y' → TilesG X' ∧ TilesG Y') :=
  Iff.rfl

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

/-! ## 5. 真调用例（两例，经新入口） -/

/-- 例一（奇，`(q,r,t) = (2,5,3)`）：共同补集基数 1 子情形 +
旧 ForwardSupplies 不可能 + 修正供给必要面签名真调用。 -/
theorem example_odd_253 :
    (∃ C' : Set (Red 2 5 3),
      ∀ Y' : Finset (Red 2 5 3),
        IsSpectralPair ({(0, 0, 0)} : Finset (Red 2 5 3)) Y' →
          TilesWith Y' C') ∧
    ¬ SquareBatch2D.ForwardSupplies 2 3 5 :=
  ⟨exists_common_complement_of_card_eq_one (by simp),
    not_forwardSupplies⟩

/-- 例二（二元，`(q,r) = (3,5)`）：二元双岸基数 1 子情形 +
二元供给等价形真调用。 -/
theorem example_binary_35 :
    TilesG ({0} : Finset (Red 3 5 2)) ∧
      TilesG ({0} : Finset (Red 3 5 2)) ∧
      (BinarySingletonEndpointSupply' 3 5 ↔
        (Nat.Prime 3 → Nat.Prime 5 → 3 ≠ 2 → 5 ≠ 2 → 3 ≠ 5 →
          ∀ X' Y' : Finset (Red 3 5 2), X'.Nonempty →
            IsSpectralPair X' Y' → TilesG X' ∧ TilesG Y')) :=
  ⟨(binary_tiles_both_of_card_eq_one
      ⟨rfl, fun y hy z hz hne => absurd
        (by rw [mem_singleton] at hy hz; rw [hy, hz]) hne⟩
      (by simp)).1,
    (binary_tiles_both_of_card_eq_one
      ⟨rfl, fun y hy z hz hne => absurd
        (by rw [mem_singleton] at hy hz; rw [hy, hz]) hne⟩
      (by simp)).2,
    binarySupply'_iff_tilesG⟩

/-! ## 验收：签名与公理 -/

#check @not_forwardSupplies
#check @OddSingletonCanonicalSupply'
#check @BinarySingletonEndpointSupply'
#check @ForwardSupplies'
#check @tiles_of_odd_canonical'
#check @tiles_of_binary_endpoint'
#check @tiles_of_missing_source'
#check @square_forward_of_supplies'
#check @oddSupply'_of_canonicalFamily
#check @tiles_both_of_oddSupply'
#check @binarySupply'_iff_tilesG
#check @exists_common_complement_of_card_eq_one
#check @exists_common_complement_of_card_eq_group
#check @binary_tiles_both_of_card_eq_one
#check @binary_tiles_both_of_card_eq_group
#check @example_odd_253
#check @example_binary_35

#print axioms not_forwardSupplies
#print axioms tiles_of_odd_canonical'
#print axioms tiles_of_binary_endpoint'
#print axioms tiles_of_missing_source'
#print axioms square_forward_of_supplies'
#print axioms oddSupply'_of_canonicalFamily
#print axioms tiles_both_of_oddSupply'
#print axioms binarySupply'_iff_tilesG
#print axioms exists_common_complement_of_card_eq_one
#print axioms binary_tiles_both_of_card_eq_one
#print axioms example_odd_253
#print axioms example_binary_35

end PaqBRC.SquareBatch3C
