module

public import PaqBRC.SquareBatch11A
public import PaqBRC.SquareBatch13A
public import PaqBRC.SquareBatch2C

@[expose] public section

/-!
# 平行线 S4（SwitchPeriodSmall11）：二元 active 折叠 + §3 小包普通面

工作目录为三平方工程平行副本；主线 batch19 先合，本模块之后重放，
冲突以主线定义为准（本文件只新建 `PaqBRC.ParallelS4` 命名空间，
不改现有定义/顶层、不改根 import）。

纸稿：`note-216.md` §2 scope check 后半（开关侧无 `A` 线、
整顶二元周期出口）与 §3（generic early whole binary top period：
active binary fold 后小包 + canonical/coindex 证书）。
分支图第十一/十二批：`SwitchPeriodSmall11`（二元 active 折叠 +
§3 小包：`d = 1` 奇尺寸 / `d = 2` 共指标），GPT 明说未核销。

## 本文件真证（无 sorry、无加假设冒充闭合）

1. **二元 active 折叠本体**：`Y` 沿二元轴 `q = 2` 整顶周期时，
   商岸 `Yq = Y.image quotQ`（保留二元低位）与开关低位片
   `Xs = (lowSliceQ X b).image resetQ`（保留二元顶位）在折叠环境
   `ZMod (p²) × ZMod 2 × ZMod (r²)` 构成真谱对
   （`spectralPair_quotQ_of_periodQ`，batch2C 已证），
   基数同为 `p²·r·d`（`d ∈ {1,2}`：`d = 1` 折叠尺寸奇、
   `d = 2` 二元共指标）。
2. **§3 小包普通面真消费**：折叠环境经轴交换对齐
   `Red p r 2 = ZMod (p²) × ZMod (r²) × ZMod 2`，
   小包 v2 普通端点 `smallPackV2Ordinary_proved`（batch13A
   无条件）给折叠双岸普通铺砌 `TilesG Yq ∧ TilesG Xs`。
   注意（note-216 §3 修订段）：普通铺砌不 furnishes canonical
   纯表/共同补集证书，故不冒充开关排除本体。
3. **折叠岸结构真证**：`Yq` 无字面 `P` 线（否则经周期调整
   二元顶位提回 `Y` 的 `A` 线）、`Yq` 无纯 `R` 顶比较
   （否则提回 `¬ PureTopR Y` 的反例）、`Yq` 有纯 `P` 顶比较
   （`PureTopP Y` 像）；开关立方在折叠片 `Xs` 的
   `(lowP = a, lowR = c)` 纤维上恰为两平面矩形
   `U' × V'` / `U'ᶜ × V'ᶜ`（`U'V'` 为原朝向或互补朝向，
   `V'` 真非空）。
4. **无损缩减**：`SwitchPeriodSmall11` 缩到
   `SwitchFoldedCoreS4 d`（`d = 1` / `d = 2` 两案分开登记）：
   与原核心同上下文，额外带上述已证折叠包 ⇒ 矛盾。
   剩余最小卡点即折叠环境中的 canonical 步：由折叠谱对
   （尺寸 `p²rd`、双岸普通铺砌、`Yq` 无 `P` 线/无纯 `R` 顶/
   有纯 `P` 顶、开关纤维两值）导出矛盾——纸稿 §3 的
   reciprocal pure lists / 共同 canonical 补集论证
   （`d = 1` 奇尺寸小包案、`d = 2` 共指标案），
   纸稿未给可直接形式化的完整论证，不硬上。

Terra 模块：未消费（两 zip 中无与本折叠/开关纤维真实对接的模块，
不批量迁移）。
含真调用例（开关纤维，`Sq 3 2 5`）。
不标顶层过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.ParallelS4

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch2A
open PaqBRC.SquareBatch4B
open PaqBRC.SquareBatch11A
open PaqBRC.SquareMissing

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

instance : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
instance : NeZero (q ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne q)⟩
instance : NeZero (r ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne r)⟩

/-! ## 1. 折叠环境与轴交换 -/

/-- 二元折叠环境：`ZMod (p²) × ZMod 2 × ZMod (r²)`
（`quotQ`/`resetQ` 在 `q = 2` 时的目标）。 -/
abbrev FoldAmb (p r : ℕ) := ZMod (p ^ 2) × ZMod 2 × ZMod (r ^ 2)

/-- 折叠环境轴交换到小包环境 `Red p r 2`。 -/
def swapFold (x : FoldAmb p r) : Red p r 2 := (x.1, x.2.2, x.2.1)

/-- 小包环境轴交换回折叠环境。 -/
def unswapFold (x : Red p r 2) : FoldAmb p r := (x.1, x.2.2, x.2.1)

theorem swapFold_injective :
    Function.Injective (swapFold (p := p) (r := r)) := by
  intro a b h
  simp only [swapFold, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)

theorem unswapFold_swapFold (x : FoldAmb p r) :
    unswapFold (swapFold x) = x := rfl

theorem swapFold_unswapFold (x : Red p r 2) :
    swapFold (unswapFold x) = x := rfl

theorem swapFold_add (x y : FoldAmb p r) :
    swapFold (x + y) = swapFold x + swapFold y := rfl

/-- 谱对沿折叠轴交换搬运。 -/
theorem spectralPair_image_swapFold
    {S T : Finset (FoldAmb p r)} (hs : IsSpectralPair S T) :
    IsSpectralPair (S.image swapFold) (T.image swapFold) :=
  hs.image _ _ swapFold_injective.injOn swapFold_injective.injOn
    (fun x _ y _ => by simp only [swapFold, productChar]; ring)

/-- 普通铺砌沿折叠轴交换搬运（双向）。 -/
theorem tilesG_image_swapFold_iff {S : Finset (FoldAmb p r)} :
    TilesG (S.image swapFold) ↔ TilesG S := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨unswapFold '' C, ?_⟩
    have h := (SquareBatch4C.tilesWith_image_bij
      (swapFold (p := p) (r := r)) (unswapFold (p := p) (r := r))
      swapFold_add unswapFold_swapFold swapFold_unswapFold
      (Y := S) (C := unswapFold '' C)).mp ?_
    · exact h
    · have himg : swapFold '' (unswapFold '' C) = C := by
        ext z
        constructor
        · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
          rwa [swapFold_unswapFold]
        · intro hz
          exact ⟨unswapFold z, ⟨z, hz, rfl⟩,
            swapFold_unswapFold z⟩
      rwa [himg]
  · rintro ⟨C, hC⟩
    exact ⟨swapFold '' C,
      (SquareBatch4C.tilesWith_image_bij
        (swapFold (p := p) (r := r)) (unswapFold (p := p) (r := r))
        swapFold_add unswapFold_swapFold swapFold_unswapFold
        (Y := S) (C := C)).mpr hC⟩

/-! ## 2. 折叠岸结构谓词 -/

/-- 折叠岸无字面 `P` 线：不存在固定二元/`R` 坐标、
`P` 顶位全覆盖的纤维。 -/
def NoLinePFold (S : Finset (FoldAmb p r)) : Prop :=
  ¬ ∃ y ∈ S, ∀ i < p,
    (((y.1.val % p + p * i : ℕ) : ZMod (p ^ 2)), y.2.1, y.2.2) ∈ S

/-- 折叠岸纯 `P` 顶比较。 -/
def PureTopPFold (S : Finset (FoldAmb p r)) : Prop :=
  ∃ y ∈ S, ∃ y' ∈ S, y.2 = y'.2 ∧
    y.1.val % p = y'.1.val % p ∧ y.1.val / p ≠ y'.1.val / p

/-- 折叠岸纯 `R` 顶比较。 -/
def PureTopRFold (S : Finset (FoldAmb p r)) : Prop :=
  ∃ y ∈ S, ∃ y' ∈ S, y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧
    y.2.2.val % r = y'.2.2.val % r ∧
    y.2.2.val / r ≠ y'.2.2.val / r

/-- 开关纤维：折叠片在 `(lowP = a, lowR = c)` 纤维上，
二元平面 `0` 恰为矩形 `U × V`、平面 `1` 恰为互补矩形
`Uᶜ × Vᶜ`（`P` 顶位 × `R` 顶位）。 -/
def SwitchFiberFold (S : Finset (FoldAmb p r)) (a c : ℕ)
    (U : Finset (Fin p)) (V : Finset (Fin r)) : Prop :=
  ∀ i (hi : i < p), ∀ t (ht : t < r),
    ((((a + p * i : ℕ) : ZMod (p ^ 2)), (0 : ZMod 2),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) ∈ S ↔
      (⟨i, hi⟩ : Fin p) ∈ U ∧ (⟨t, ht⟩ : Fin r) ∈ V) ∧
    ((((a + p * i : ℕ) : ZMod (p ^ 2)), (1 : ZMod 2),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) ∈ S ↔
      (⟨i, hi⟩ : Fin p) ∈ Uᶜ ∧ (⟨t, ht⟩ : Fin r) ∈ Vᶜ)

/-- **折叠包**：折叠谱对 + 基数 `p²rd` + 双岸普通铺砌
（小包 v2）+ `Yq` 结构（无 `P` 线、无纯 `R` 顶、有纯 `P` 顶）
+ 开关纤维（某朝向 `U'V'`，`V'` 真非空）。 -/
def FoldedPackage (p r a c d : ℕ) [NeZero p] [NeZero r]
    (U : Finset (Fin p))
    (V : Finset (Fin r)) (Yq Xs : Finset (FoldAmb p r)) : Prop :=
  IsSpectralPair Yq Xs ∧
  Yq.card = p ^ 2 * r * d ∧ Xs.card = p ^ 2 * r * d ∧
  Yq.Nonempty ∧ TilesG Yq ∧ TilesG Xs ∧
  NoLinePFold Yq ∧ ¬ PureTopRFold Yq ∧ PureTopPFold Yq ∧
  ∃ U' : Finset (Fin p), ∃ V' : Finset (Fin r),
    (U' = U ∧ V' = V ∨ U' = Uᶜ ∧ V' = Vᶜ) ∧
    V'.Nonempty ∧ V' ≠ Finset.univ ∧
    SwitchFiberFold Xs a c U' V'

/-! ## 3. 开关纤维本体 -/

/-- **开关立方 ⇒ 折叠片开关纤维**：`cube X a b c` 为朝向
`U, V` 的字面开关集时，重置像片 `(lowSliceQ X b).image resetQ`
在 `(a, c)` 纤维上恰为两平面矩形。 -/
theorem switchFiberFold_resetSlice_of_cube
    {X : Finset (Sq p 2 r)} {a b c : ℕ}
    (ha : a < p) (hb : b < 2) (hc : c < r)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hcube : cube X a b c = switchSetQ a b c U V) :
    SwitchFiberFold
      ((SquareBatch2C.lowSliceQ X b).image SquareBatch2C.resetQ)
      a c U V := by
  classical
  have hgen : ∀ i (hi : i < p), ∀ t (ht : t < r), ∀ j < 2,
      ((((a + p * i : ℕ) : ZMod (p ^ 2)), ((j : ℕ) : ZMod 2),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) ∈
        (SquareBatch2C.lowSliceQ X b).image
          SquareBatch2C.resetQ) ↔
        (j = 0 ∧ (⟨i, hi⟩ : Fin p) ∈ U ∧ (⟨t, ht⟩ : Fin r) ∈ V) ∨
        (j = 1 ∧ (⟨i, hi⟩ : Fin p) ∈ Uᶜ ∧
          (⟨t, ht⟩ : Fin r) ∈ Vᶜ) := by
    intro i hi t ht j hj
    constructor
    · intro hmem
      obtain ⟨x, hxSlice, hxeq⟩ := mem_image.mp hmem
      obtain ⟨hxX, hxlowQ⟩ := mem_filter.mp hxSlice
      -- resetQ x 的三坐标
      have hP : x.1 = ((a + p * i : ℕ) : ZMod (p ^ 2)) :=
        congrArg Prod.fst hxeq
      have hQ : ((topQ x : ℕ) : ZMod 2) = ((j : ℕ) : ZMod 2) :=
        congrArg (fun z : FoldAmb p r => z.2.1) hxeq
      have hR : x.2.2 = ((c + r * t : ℕ) : ZMod (r ^ 2)) :=
        congrArg (fun z : FoldAmb p r => z.2.2) hxeq
      have hlowP : lowP x = a := by
        unfold lowP
        rw [hP, val_mkCoord ha hi, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ha]
      have htopP : topP x = i := by
        unfold topP
        rw [hP, val_mkCoord ha hi,
          Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le a) ha),
          Nat.div_eq_of_lt ha, zero_add]
      have htopQ : topQ x = j := by
        have h1 : (topQ x) % 2 = j % 2 := by
          have := congrArg ZMod.val hQ
          rwa [ZMod.val_natCast, ZMod.val_natCast] at this
        have h2 : topQ x < 2 := topQ_lt (by norm_num) x
        omega
      have hlowR : lowR x = c := by
        unfold lowR
        rw [hR, val_mkCoord hc ht, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hc]
      have htopR : topR x = t := by
        unfold topR
        rw [hR, val_mkCoord hc ht,
          Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le c) hc),
          Nat.div_eq_of_lt hc, zero_add]
      have hxeq2 : x = mkTop (p := p) (q := 2) (r := r)
          a b c i j t := by
        apply eq_of_low_top
        · rw [hlowP, lowP_mkTop ha hi]
        · rw [htopP, topP_mkTop ha hi]
        · rw [hxlowQ, lowQ_mkTop hb hj]
        · rw [htopQ, topQ_mkTop hb hj]
        · rw [hlowR, lowR_mkTop hc ht]
        · rw [htopR, topR_mkTop hc ht]
      have hcubeMem : mkTop (p := p) (q := 2) (r := r)
            a b c i j t ∈ switchSetQ a b c U V := by
        rw [← hcube]
        exact mem_filter.mpr ⟨hxeq2 ▸ hxX, by
          rw [hxeq2] at hlowP; exact hlowP, by
          rw [hxeq2] at hxlowQ; exact hxlowQ, by
          rw [hxeq2] at hlowR; exact hlowR⟩
      exact (SquareBatch6A.mem_switchSetQ_mkTop_iff ha hb hc (by norm_num)
        (U := U) (V := V) (i := ⟨i, hi⟩) (t := ⟨t, ht⟩) hj).mp
        hcubeMem
    · intro hcase
      have hcubeMem : mkTop (p := p) (q := 2) (r := r)
            a b c i j t ∈ switchSetQ a b c U V :=
        (SquareBatch6A.mem_switchSetQ_mkTop_iff ha hb hc (by norm_num)
          (U := U) (V := V) (i := ⟨i, hi⟩) (t := ⟨t, ht⟩) hj).mpr
          hcase
      have hxX : mkTop (p := p) (q := 2) (r := r) a b c i j t ∈ X := by
        have h : mkTop (p := p) (q := 2) (r := r) a b c i j t ∈
            cube X a b c := by rw [hcube]; exact hcubeMem
        exact (mem_filter.mp h).1
      refine mem_image.mpr
        ⟨mkTop (p := p) (q := 2) (r := r) a b c i j t,
          mem_filter.mpr ⟨hxX, lowQ_mkTop hb hj a c i t⟩, ?_⟩
      show SquareBatch2C.resetQ
          (mkTop (p := p) (q := 2) (r := r) a b c i j t) = _
      unfold SquareBatch2C.resetQ
      rw [topQ_mkTop hb hj a c i t]
      rfl
  intro i hi t ht
  constructor
  · have h := hgen i hi t ht 0 (by norm_num)
    simpa using h
  · have h := hgen i hi t ht 1 (by norm_num)
    simpa using h

/-! ## 4. 折叠包本体：active 折叠 + 小包普通面 + 结构 -/

/-- **折叠包存在（真证）**：`SwitchPeriodSmall11` 上下文的
折叠相关输入（谱对、纯顶、二元周期、无 `A` 线、开关立方、
基数 `d`）⇒ 存在折叠包 `FoldedPackage p r a c d U V Yq Xs`。
链：batch2C 二元 active 折叠 → 轴交换 → 小包 v2 普通端点
（batch13A 无条件）→ 铺砌搬回；`Yq` 结构经周期调整提回；
开关纤维经 §3 本体。 -/
theorem exists_foldedPackage (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq2 : q = 2)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hnRY : ¬ PureTopR Y)
    (hperY : SquareBatch3A.PeriodQ Y)
    (hno : ¬ ∃ y ∈ Y, ∀ i < p, shiftTopP y i ∈ Y)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hV : V.Nonempty) (hV' : V ≠ Finset.univ)
    (hcube : cube X a b c = switchSetQ a b c U V ∨
      cube X a b c = switchSetQ a b c Uᶜ Vᶜ)
    {d : ℕ} (hdcard : X.card = p ^ 2 * q * r * d) :
    ∃ Yq Xs : Finset (FoldAmb p r),
      FoldedPackage p r a c d U V Yq Xs := by
  classical
  subst hq2
  have hp2 : p ≠ 2 := hpq
  have hr2 : r ≠ 2 := fun h => hqr h.symm
  have hPYcopy := hPY
  obtain ⟨y₀, hy₀, -, -, -⟩ := hPYcopy
  have hYne : Y.Nonempty := ⟨y₀, hy₀⟩
  have hperY' : SquareBatch2C.PeriodQ Y :=
    fun x hx j hj => hperY x hx j hj
  obtain ⟨hsp, hcardYq, -, -⟩ :=
    SquareBatch2C.spectralPair_quotQ_of_periodQ hq hs.symm hYne
      hperY' hb
  set Yq := Y.image SquareBatch2C.quotQ with hYqdef
  set Xs := (SquareBatch2C.lowSliceQ X b).image
    SquareBatch2C.resetQ with hXsdef
  have hYqne : Yq.Nonempty := hYne.image _
  -- 基数
  have hcardY : Y.card = p ^ 2 * 2 * r * d := by
    rw [← hs.card_eq, hdcard]
  have hYqcard : Yq.card = p ^ 2 * r * d := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
    rw [← hcardYq, hcardY]
    ring
  have hXscard : Xs.card = p ^ 2 * r * d := by
    rw [← hYqcard, hsp.card_eq]
  -- 小包 v2 普通面
  have hpack := SquareBatch13A.smallPackV2Ordinary_proved
    (a := p) (b := r) (c := 2) hp hr (by norm_num) hpr
    (fun h => hp2 h.symm) (fun h => hr2 h.symm)
    (Yq.image swapFold) (Xs.image swapFold) (hYqne.image _)
    (spectralPair_image_swapFold hsp)
  have htilesYq : TilesG Yq :=
    tilesG_image_swapFold_iff.mp hpack.1
  have htilesXs : TilesG Xs :=
    tilesG_image_swapFold_iff.mp hpack.2
  -- Yq 无 P 线
  have hnoLine : NoLinePFold Yq := by
    rintro ⟨y, hy, hline⟩
    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
    apply hno
    refine ⟨y0, hy0, fun i hi => ?_⟩
    obtain ⟨y1, hy1, hy1eq⟩ := mem_image.mp (hline i hi)
    have hP : y1.1 = ((lowP y0 + p * i : ℕ) : ZMod (p ^ 2)) :=
      congrArg Prod.fst hy1eq
    have hQ : ((lowQ y1 : ℕ) : ZMod 2) =
        ((lowQ y0 : ℕ) : ZMod 2) :=
      congrArg (fun z : FoldAmb p r => z.2.1) hy1eq
    have hR : y1.2.2 = y0.2.2 :=
      congrArg (fun z : FoldAmb p r => z.2.2) hy1eq
    have hlowQ : lowQ y1 = lowQ y0 := by
      have h1 : lowQ y1 % 2 = lowQ y0 % 2 := by
        have := congrArg ZMod.val hQ
        rwa [ZMod.val_natCast, ZMod.val_natCast] at this
      have h2 : lowQ y1 < 2 := lowQ_lt (by norm_num) y1
      have h3 : lowQ y0 < 2 := lowQ_lt (by norm_num) y0
      omega
    have hmem : shiftTopQ y1 (topQ y0) ∈ Y :=
      hperY y1 hy1 (topQ y0) (topQ_lt (by norm_num) y0)
    have heq : shiftTopQ y1 (topQ y0) = shiftTopP y0 i := by
      unfold shiftTopQ shiftTopP
      apply Prod.ext
      · exact hP
      · apply Prod.ext
        · show ((lowQ y1 + 2 * topQ y0 : ℕ) : ZMod (2 ^ 2)) =
            y0.2.1
          rw [hlowQ, ← coordQ_eq_cast y0]
        · exact hR
    rwa [heq] at hmem
  -- Yq 无纯 R 顶
  have hnoPureR : ¬ PureTopRFold Yq := by
    rintro ⟨y, hy, y', hy', h1, h2, hlow, htop⟩
    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
    obtain ⟨y1, hy1, rfl⟩ := mem_image.mp hy'
    apply hnRY
    have hlowQ : lowQ y0 = lowQ y1 := by
      have hQ : ((lowQ y0 : ℕ) : ZMod 2) =
          ((lowQ y1 : ℕ) : ZMod 2) := h2
      have h1' : lowQ y0 % 2 = lowQ y1 % 2 := by
        have := congrArg ZMod.val hQ
        rwa [ZMod.val_natCast, ZMod.val_natCast] at this
      have h2' : lowQ y0 < 2 := lowQ_lt (by norm_num) y0
      have h3' : lowQ y1 < 2 := lowQ_lt (by norm_num) y1
      omega
    refine ⟨shiftTopQ y0 (topQ y1),
      hperY y0 hy0 (topQ y1) (topQ_lt (by norm_num) y1),
      y1, hy1, ?_, ?_, ?_, ?_⟩
    · show y0.1 = y1.1
      exact h1
    · show ((lowQ y0 + 2 * topQ y1 : ℕ) : ZMod (2 ^ 2)) = y1.2.1
      rw [hlowQ, ← coordQ_eq_cast y1]
    · show lowR (shiftTopQ y0 (topQ y1)) = lowR y1
      unfold lowR shiftTopQ
      simp only
      exact hlow
    · show topR (shiftTopQ y0 (topQ y1)) ≠ topR y1
      unfold topR shiftTopQ
      simp only
      exact htop
  -- Yq 纯 P 顶
  have hpureP : PureTopPFold Yq := by
    obtain ⟨y, hy, y', hy', h2, hlow, htop⟩ := hPY
    refine ⟨SquareBatch2C.quotQ y, mem_image.mpr ⟨y, hy, rfl⟩,
      SquareBatch2C.quotQ y', mem_image.mpr ⟨y', hy', rfl⟩,
      ?_, ?_, ?_⟩
    · show (SquareBatch2C.quotQ y).2 =
        (SquareBatch2C.quotQ y').2
      unfold SquareBatch2C.quotQ
      show (((lowQ y : ℕ) : ZMod 2), y.2.2) =
        (((lowQ y' : ℕ) : ZMod 2), y'.2.2)
      apply Prod.ext
      · unfold lowQ
        rw [show y.2.1 = y'.2.1 from congrArg Prod.fst h2]
      · exact congrArg (fun z => z.2) h2
    · show y.1.val % p = y'.1.val % p
      exact hlow
    · show y.1.val / p ≠ y'.1.val / p
      exact htop
  -- 开关纤维（两朝向）
  have hfiber : ∃ U' : Finset (Fin p), ∃ V' : Finset (Fin r),
      (U' = U ∧ V' = V ∨ U' = Uᶜ ∧ V' = Vᶜ) ∧
      V'.Nonempty ∧ V' ≠ Finset.univ ∧
      SwitchFiberFold Xs a c U' V' := by
    rcases hcube with hcube | hcube
    · exact ⟨U, V, Or.inl ⟨rfl, rfl⟩, hV, hV',
        switchFiberFold_resetSlice_of_cube ha hb hc hcube⟩
    · refine ⟨Uᶜ, Vᶜ, Or.inr ⟨rfl, rfl⟩, ?_, ?_,
        switchFiberFold_resetSlice_of_cube ha hb hc hcube⟩
      · by_contra hne
        apply hV'
        apply Finset.eq_univ_of_forall
        intro t
        by_contra ht
        exact hne ⟨t, mem_compl.mpr ht⟩
      · intro h
        obtain ⟨t, ht⟩ := hV
        have : t ∈ Vᶜ := h ▸ mem_univ t
        exact (mem_compl.mp this) ht
  refine ⟨Yq, Xs, ?_⟩
  unfold FoldedPackage
  exact ⟨hsp, hYqcard, hXscard, hYqne, htilesYq,
    htilesXs, hnoLine, hnoPureR, hpureP, hfiber⟩

/-! ## 5. 最小卡点签名与无损缩减 -/

/-- **最小卡点（216 §3 canonical 步，未证）**：与
`SwitchPeriodSmall11` 同上下文，额外带本文件已证折叠包
（折叠谱对、基数 `p²rd`、小包普通铺砌、`Yq` 无 `P` 线/
无纯 `R` 顶/有纯 `P` 顶、开关纤维）⇒ 矛盾。
参数 `d` 分案登记：`d = 1` 奇尺寸小包案 / `d = 2` 共指标案。
剩余纸稿步：§3 reciprocal pure lists + 共同 canonical 补集
（普通铺砌不 furnishes 该证书），或等价的折叠环境
标记互反性论证。 -/
def SwitchFoldedCoreS4 (d : ℕ) : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y → SquareBatch3A.PeriodQ Y →
      (¬ ∃ y ∈ Y, ∀ i < p, shiftTopP y i ∈ Y) →
      ∀ a < p, ∀ b < q, ∀ c < r, ∀ U : Finset (Fin p),
        ∀ V : Finset (Fin r), V.Nonempty → V ≠ Finset.univ →
        (cube X a b c = switchSetQ a b c U V ∨
          cube X a b c = switchSetQ a b c Uᶜ Vᶜ) →
        (∃ d' : ℕ, X.card = p ^ 2 * q * r * d' ∧
          (d' = 1 ∨ d' = 2) ∧
          (∀ u < p, ∑ h : Haddr q r, foldWeight X u h =
            q * r * d') ∧
          (∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
            q * r * d')) →
        binMoment X a b c 1 1 ≠ 0 →
        (∀ s < p, ∀ b' < q, ∀ j' < q, ∀ c' < r,
          (∑ h : Haddr q r, foldWeight Y s h = (q : ℚ) ^ 2 * r) →
          ∑ t ∈ range r, foldWeight Y s
            (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
              ((c' + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
        (∀ s < p, ∀ b' < q, ∀ c' < r, ∀ j < q, ∀ j' < q,
          ∀ t < r,
          foldWeight Y s (((b' + q * j : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2))) =
          foldWeight Y s (((b' + q * j' : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2)))) →
        (∀ s : ℕ, ∀ h : Haddr q r, foldWeight Y s h ≠ 1) →
        (∀ t : ℕ, ∀ ht : t < r, lamX X a b c t =
          if (⟨t, ht⟩ : Fin r) ∈ V then (U.card : ℚ) / p
          else ((p - U.card : ℕ) : ℚ) / p) →
        ((U.card : ℚ) / p ≠ ((p - U.card : ℕ) : ℚ) / p) →
        (∀ a' < p, ∀ b' < q, ∀ c' < r,
          LineUnionPQ (cube Y a' b' c')) →
        (¬ CrossAnchor Y) →
        ((∀ s < p, ∑ h : Haddr q r, foldWeight Y s h =
            (q : ℚ) ^ 2 * r) →
          ∀ s < p, ∀ b' < q, ∀ c' < r,
            ∑ t ∈ range r, foldWeight Y s
              (((b' + q * 0 : ℕ) : ZMod (q ^ 2)),
                ((c' + r * t : ℕ) : ZMod (r ^ 2))) = 1) →
        (∃ Yq Xs : Finset (FoldAmb p r),
          FoldedPackage p r a c d U V Yq Xs) →
        False

/-- **无损缩减**：`d = 1` 与 `d = 2` 两案折叠核心
⇒ `SwitchPeriodSmall11`。折叠包由本文件本体真证供给
（active 折叠 + 小包普通面 + 结构 + 开关纤维），
`d` 分案由原核心的 `d ∈ {1, 2}` 输入决定。 -/
theorem switchPeriodSmall11_of_foldedCores
    (h1 : SwitchFoldedCoreS4 1) (h2 : SwitchFoldedCoreS4 2) :
    SwitchPeriodSmall11 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY hperY hno
    a ha b hb c hc U V hV hV' hcube hd hbin hcap hinv hunitless
    hlam hne hLU hncross hcap0
  obtain ⟨d, hdcard, hd12, hmassX, hmassY⟩ := hd
  have hpack : ∃ Yq Xs : Finset (FoldAmb p r),
      FoldedPackage p r a c d U V Yq Xs :=
    exists_foldedPackage hp hq hr hpq hpr hqr hq2 hs hPY hnRY
      hperY hno ha hb hc hV hV' hcube hdcard
  have hd' : ∃ d' : ℕ, X.card = p ^ 2 * q * r * d' ∧
      (d' = 1 ∨ d' = 2) ∧
      (∀ u < p, ∑ h : Haddr q r, foldWeight X u h = q * r * d') ∧
      (∀ s < p, ∑ h : Haddr q r, foldWeight Y s h = q * r * d') :=
    ⟨d, hdcard, hd12, hmassX, hmassY⟩
  rcases hd12 with rfl | rfl
  · exact h1 hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY hperY hno a ha b hb c hc U V
      hV hV' hcube hd' hbin hcap hinv hunitless hlam hne hLU
      hncross hcap0 hpack
  · exact h2 hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY hperY hno a ha b hb c hc U V
      hV hV' hcube hd' hbin hcap hinv hunitless hlam hne hLU
      hncross hcap0 hpack

/-- 折叠基数奇偶登记：`d = 1` 时折叠尺寸 `p²r` 为奇
（`p, r` 奇素数），`d = 2` 时为偶（二元共指标）。 -/
theorem folded_card_odd_even {Yq : Finset (FoldAmb p r)}
    {d : ℕ} (hp2 : p ≠ 2) (hr2 : r ≠ 2)
    (hp : p.Prime) (hr : r.Prime)
    (hcard : Yq.card = p ^ 2 * r * d) :
    (d = 1 → Odd Yq.card) ∧ (d = 2 → Even Yq.card) := by
  constructor
  · intro hd
    rw [hcard, hd, mul_one]
    exact (Odd.pow (hp.odd_of_ne_two hp2)).mul
      (hr.odd_of_ne_two hr2)
  · intro hd
    rw [hcard, hd]
    exact ⟨p ^ 2 * r, by ring⟩

/-! ## 6. 真调用例（含 2）与验收 -/

/-- 例（含 `q = 2`，`Sq 3 2 5`）：开关集
`switchSetQ 0 0 0 {0} {0,1}` 的折叠片开关纤维真调用
`switchFiberFold_resetSlice_of_cube` + `cube_switchSetQ_self`，
平面 `0` 的 `(0,0)` 在、`(1,0)` 不在，平面 `1` 的
`(1,2)` 在。 -/
theorem example_switchFiber_325 :
    ((((0 + 3 * 0 : ℕ) : ZMod (3 ^ 2)), (0 : ZMod 2),
        ((0 + 5 * 0 : ℕ) : ZMod (5 ^ 2))) ∈
      (SquareBatch2C.lowSliceQ
        (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
          {0} {0, 1}) 0).image SquareBatch2C.resetQ) ∧
    ¬ ((((0 + 3 * 1 : ℕ) : ZMod (3 ^ 2)), (0 : ZMod 2),
        ((0 + 5 * 0 : ℕ) : ZMod (5 ^ 2))) ∈
      (SquareBatch2C.lowSliceQ
        (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
          {0} {0, 1}) 0).image SquareBatch2C.resetQ) ∧
    ((((0 + 3 * 1 : ℕ) : ZMod (3 ^ 2)), (1 : ZMod 2),
        ((0 + 5 * 2 : ℕ) : ZMod (5 ^ 2))) ∈
      (SquareBatch2C.lowSliceQ
        (switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0
          {0} {0, 1}) 0).image SquareBatch2C.resetQ) := by
  have hcube : cube (switchSetQ (p := 3) (q := 2) (r := 5)
        0 0 0 {0} {0, 1}) 0 0 0 =
      switchSetQ (p := 3) (q := 2) (r := 5) 0 0 0 {0} {0, 1} :=
    cube_switchSetQ_self (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) {0} {0, 1}
  have hfiber := switchFiberFold_resetSlice_of_cube
    (p := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num)
    hcube
  refine ⟨?_, ?_, ?_⟩
  · exact (hfiber 0 (by norm_num) 0 (by norm_num)).1.mpr
      ⟨by decide, by decide⟩
  · intro h
    have h2 := (hfiber 1 (by norm_num) 0 (by norm_num)).1.mp h
    exact absurd h2.1 (by decide)
  · exact (hfiber 1 (by norm_num) 2 (by norm_num)).2.mpr
      ⟨by decide, by decide⟩

#check @FoldAmb
#check @swapFold
#check @spectralPair_image_swapFold
#check @tilesG_image_swapFold_iff
#check @NoLinePFold
#check @PureTopPFold
#check @PureTopRFold
#check @SwitchFiberFold
#check @FoldedPackage
#check @switchFiberFold_resetSlice_of_cube
#check @exists_foldedPackage
#check @SwitchFoldedCoreS4
#check @switchPeriodSmall11_of_foldedCores
#check @folded_card_odd_even
#check @example_switchFiber_325

#print axioms switchFiberFold_resetSlice_of_cube
#print axioms exists_foldedPackage
#print axioms switchPeriodSmall11_of_foldedCores
#print axioms example_switchFiber_325

end PaqBRC.ParallelS4
