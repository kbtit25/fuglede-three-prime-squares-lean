module

public import PaqBRC.SquareBatch3A
public import PaqBRC.SquareBatch3B
public import PaqBRC.SquareBatch3C
public import PaqBRC.SquareBatch2B

@[expose] public section

/-!
# 三平方支线第四批 C 路：PeriodExit216 共用补集供给、residual218、periodCarry、219/220/221 本体

纸稿：`~/workspace/fuglede_square/纸稿/note-216.md`（§1 单点 J 整周期出口、
§3 二元整周期小包审计）、`note-217.md`、`note-218.md`（§2–3 中位引理）、
`note-219.md`（§1 平面匹配、§2–3 投影不可能）、`note-220.md`
（§1 正则网格、§3 匹配表相等）、`note-221.md`（§1–5 一型铺砌/二型否决）、
`note-207.md`（canonical 共用补集）、`note-222.md` §2（周期折叠）。
分支图 `BRANCH_MAP_SQUARE.md` 只读未改；门槛线未动。

输入：`SquareBatch3A.PeriodExit216`（整顶 p 周期 + 缺纯顶 q,r ⇒ 两岸铺砌，
缺共用补集供给）、`SquareBatch3B.ExactlyOneSupplies`（六项中
residual218 / periodCarry / pureFreeCenterless(219) / pureFreeResidual(220) /
pureFreePeeled(221) 未证；purePeriod 由 A 路核销）、
`SquareBatch2A.period_fold_tiles`（公共补集供给缺）、周期商真谱对
`SquareBranches.spectralPair_quotP_of_periodP`、共指标终端
`SquareBatch3B.tiles_both_of_coindexP/Q/R`、218 全剥离支（2B）、
`SquareBatch3C.OddSingletonCanonicalSupply'`（207 修正供给，本体未证）、
`SquareBatch2B` 的 219/220/221 条件组装与型分类输入。

## 本文件真证（无 sorry / 占位 / 改命题 / 结论塞假设）

1. **共用补集核心打通**：商指数 `(1,2,2)` 环境
   `G122 p q r = ZMod p × ZMod (q^2) × ZMod (r^2)` 上的
   `CommonComplement122 p q r`（每个非空固定岸 `X'` 有只依赖 `X'` 的补集，
   铺砌一切谱伙伴）⇒ 任意整顶 p 周期谱对两岸铺砌
   （`tiles_both_of_periodP_common`，假设弱于 periodCarry 与
   PeriodExit216 两者：只需谱对 + `X` 非空 + `PeriodP X`）。
   由此分流：`periodCarry_of_common`（ExactlyOneSupplies.periodCarry 字段形）、
   `periodExit216_of_common_family`（PeriodExit216 本体，条件于三轴公共补集族）。
2. **奇轴归约到 207**：`p ≠ 2` 时 `OddSingletonCanonicalSupply' q r p`
   （3C 已登记未证本体）经轴轮换 transport ⇒ `CommonComplement122 p q r`；
   二元轴缩到显式 `BinaryCommonComplementSupply' q r`（Red 形公共补集，
   216 §3 小包审计的精确内容），并证它 ⇒ 3C 的
   `BinarySingletonEndpointSupply'`（逐对铺砌），即二元缺口恰是
   「公共性」而非逐对铺砌。合流定理
   `periodCarry_of_odd_binary_supplies` / `periodExit216_of_odd_binary_supplies`。
3. **无条件子情形**：商基数 1 / 满基数时公共补集显式（`univ` / `{0}`），
   整周期出口无条件闭合；共指标 `q^2 r^2 ∣ N` 时 periodCarry /
   PeriodExit216 实例无条件闭合（3B 终端）。
4. **residual218 第三分量无条件闭合**：残余 `R` 经缩放矩继承 +
   214 分类本体（3A）得循环模型；奇轴纯顶引理加强（`k = 轴长 ≥ 3`
   区间论证，2A 只有 `k < 轴长`）⇒ 每个奇轴在 `Y` 有真纯顶比较；
   `p` 奇时与 `X` 纯顶 p 合成 `p^2 ∣ N`。218 §3 中位引理本体
   （不交表 + 相同混合对比 ⇒ 每表加性）真证。
   剩余缩到 `Residual218MedianSupply`（奇非 A 轴：周期或该轴平方整除，
   即 218 §2–3 的 Fourier 等式 + 中位 + 孔洞分流本体）；
   证它 + 公共补集核心 ⇒ 残余支两岸铺砌（绕开 residual218 字面中
   二元轴 `4 ∣ N` 的额外强度：二元轴情形改走另两轴共指标），
   且它 + 二元轴供给 ⇒ 字面 `Residual218Supply`。
5. **219 平面匹配结构真证**：2B 型输入（同低位对型恰二元、三对型不全）
   ⇒ 每立方平面匹配（某轴顶位单射、另一轴顶位恒定）；
   剩余投影不可能缩到 `Planar219Supply`，证它 ⇒ 219 字段。
6. **220/221 组合核心真证**：220 §1 常数表引理（差恒定 + 每格有零表
   ⇒ 每表恒定）、220 §3/§4 匹配表相等引理（0/1 匹配表差加性 +
   等总量 ⇒ 相等，经 3A 开关形）、221 §3 二型公共最小轴算术否决
   （`BC ∣ m-1` 与 `m ≤ min B C` 不相容）。剩余本体分别缩到
   `RegularGrid220Supply` / `Peeled221Supply`（在 2B 条件组装输入之上
   再加已证结构），证它们 ⇒ 220/221 字段。

## 还缺（最小缺失式，见各节登记）

* 奇轴：`OddSingletonCanonicalSupply'` 本体（207；3C 已缩到
  canonical 家族 + 纯标记互反）。
* 二元轴：`BinaryCommonComplementSupply'` 本体（216 §3 审计：
  奇估值缺失/为二、特殊 `n = 2qr / qr` 分流）。
* `Residual218MedianSupply`、`Planar219Supply`、
  `RegularGrid220Supply`、`Peeled221Supply` 本体。

下一站：207 canonical 本体或 216 §3 二元审计任一闭合即经本文件
合流定理同时关 periodCarry 与 PeriodExit216；218 中位供给闭合后
exactlyOne 纯顶支只剩公共补集核心。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch4C

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 商环境 `(1,2,2)` 与公共补集核心

整顶 p 周期商岸 `X.image quotP` 与低位片重置像都在
`G122 p q r = ZMod p × ZMod (q^2) × ZMod (r^2)`。
`CommonComplement122` 是 207 canonical / 216 §3 小包在商环境中的
统一形：固定岸决定补集，同一补集服务一切真实伙伴。 -/

/-- 商环境：指数 `(1,2,2)`。 -/
abbrev G122 (p q r : ℕ) := ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)

/-- **公共补集供给（商指数 (1,2,2)）**：每个非空固定岸 `X'` 有
只依赖 `X'` 的补集 `C'`，铺砌一切与 `X'` 成真谱对的伙伴 `Y'`。
奇轴即 207 canonical（轴序 transport 见 §3），二元轴即 216 §3
小包审计的公共补集结论。 -/
def CommonComplement122 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Prop :=
  ∀ X' : Finset (G122 p q r), X'.Nonempty →
    ∃ C' : Set (G122 p q r),
      ∀ Y' : Finset (G122 p q r), IsSpectralPair X' Y' →
        SquareMissing.TilesWith Y' C'

/-- `shiftedReset 0` 即 `resetP`（2A 公共补集形与商谱对形的对齐）。 -/
theorem shiftedReset_zero_eq_resetP :
    SquareBatch2A.shiftedReset (p := p) (q := q) (r := r) 0 = resetP := by
  funext y
  simp [SquareBatch2A.shiftedReset, resetP]

/-- **核心提回**：公共补集供给 ⇒ 整顶 p 周期谱对两岸铺砌。
假设弱于 periodCarry（满阶差 + 完整星形 + 纯顶 p）与
PeriodExit216（双岸满边际 + 双岸满阶差 + 缺纯顶 q,r）两者：
公共补集以商岸 `X'` 为固定岸服务一切低位片重置像（真谱伙伴），
以第 0 片重置像为固定岸服务商岸本身；再经 2A
`period_fold_tiles` 提回原两岸。 -/
theorem tiles_both_of_periodP_common
    (hcommon : CommonComplement122 p q r) (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨C', hC'⟩ := hcommon (X.image quotP) (hX.image quotP)
  have hCcommon : SquareBatch2A.CommonResetComplement Y C' := by
    intro s hslt
    rw [shiftedReset_zero_eq_resetP]
    exact hC' _ (spectralPair_quotP_of_periodP hp hs hX hper hslt).1
  -- 第 0 片重置像非空（基数 = 商岸基数 > 0），以它为固定岸得商岸补集
  have hquot := spectralPair_quotP_of_periodP hp hs hX hper hp.pos
  have hslice_card : (lowSliceP Y 0).card = (X.image quotP).card :=
    hquot.2.2.2
  have hslice_ne : ((lowSliceP Y 0).image resetP).Nonempty := by
    rw [← Finset.card_pos, card_image_of_injOn
      (resetP_injOn_lowSliceP hp.pos Y 0), hslice_card]
    exact Finset.card_pos.mpr (hX.image quotP)
  obtain ⟨D', hD'⟩ := hcommon _ hslice_ne
  exact SquareBatch2A.period_fold_tiles hp hper
    (hD' _ hquot.1.symm) hCcommon

/-- **periodCarry 分流**：公共补集供给 ⇒ ExactlyOneSupplies.periodCarry
字段形（满阶差 + 完整星形 + 纯顶 p + 整周期 ⇒ 两岸铺砌）。 -/
theorem periodCarry_of_common (hcommon : CommonComplement122 p q r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hper : PeriodP X) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨x, hx, -⟩ := hX
  exact tiles_both_of_periodP_common hcommon hp hs ⟨x, hx⟩ hper

/-- **PeriodExit216 分流**：三轴公共补集族 ⇒ PeriodExit216 本体
（216 §1 单点 J 整周期出口；满边际/满阶差/缺纯顶假设在核心提回
下实际不需要，保留签名原样）。 -/
theorem periodExit216_of_common_family
    (hcommon : ∀ {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c],
      a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
      CommonComplement122 a b c) :
    SquareBatch3A.PeriodExit216 := by
  intro a b c _ _ _ ha hb hc hab hac hbc X Y hs _ _ hfpX _ hper _ _
  obtain ⟨x, hx, -⟩ := hfpX
  exact tiles_both_of_periodP_common (hcommon ha hb hc hab hac hbc)
    ha hs ⟨x, hx⟩ hper


/-! ## 2. 轴轮换 transport：`G122 p q r` ↔ `Red q r p`

207 供给（3C `OddSingletonCanonicalSupply'`）的单点轴在第三位，
商环境的单点轴在第一位；轮换 `(a,b,c) ↦ (b,c,a)` 对齐两者，
谱对与铺砌双向搬运。 -/

/-- 轮换：商环境 → 207 的 Red 环境。 -/
def rot122 (a : G122 p q r) : SquareMissing.Red q r p :=
  (a.2.1, a.2.2, a.1)

/-- 轮换逆。 -/
def unrot122 (b : SquareMissing.Red q r p) : G122 p q r :=
  (b.2.2, b.1, b.2.1)

theorem unrot122_rot122 (a : G122 p q r) : unrot122 (rot122 a) = a := rfl

theorem rot122_unrot122 (b : SquareMissing.Red q r p) :
    rot122 (unrot122 b) = b := rfl

theorem rot122_add (a b : G122 p q r) :
    rot122 (a + b) = rot122 a + rot122 b := rfl

theorem unrot122_add (a b : SquareMissing.Red q r p) :
    unrot122 (a + b) = unrot122 a + unrot122 b := rfl

theorem rot122_injective :
    Function.Injective (rot122 (p := p) (q := q) (r := r)) :=
  Function.LeftInverse.injective unrot122_rot122

theorem unrot122_injective :
    Function.Injective (unrot122 (p := p) (q := q) (r := r)) :=
  Function.LeftInverse.injective rot122_unrot122

theorem productChar_rot122 (x y : G122 p q r) :
    productChar (rot122 x) (rot122 y) = productChar x y := by
  unfold productChar rot122
  ring

theorem productChar_unrot122 (x y : SquareMissing.Red q r p) :
    productChar (unrot122 x) (unrot122 y) = productChar x y := by
  unfold productChar unrot122
  ring

theorem spectralPair_image_rot122 {X' Y' : Finset (G122 p q r)}
    (hs : IsSpectralPair X' Y') :
    IsSpectralPair (X'.image rot122) (Y'.image rot122) :=
  hs.image _ _ rot122_injective.injOn rot122_injective.injOn
    (fun x _ y _ => productChar_rot122 x y)

theorem spectralPair_image_unrot122
    {X' Y' : Finset (SquareMissing.Red q r p)}
    (hs : IsSpectralPair X' Y') :
    IsSpectralPair (X'.image unrot122) (Y'.image unrot122) :=
  hs.image _ _ unrot122_injective.injOn unrot122_injective.injOn
    (fun x _ y _ => productChar_unrot122 x y)

/-- 铺砌沿加法双射搬运（像集补集版）。 -/
theorem tilesWith_image_bij {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq H] (e : G → H) (f : H → G)
    (hadd : ∀ a b : G, e (a + b) = e a + e b)
    (hleft : ∀ a : G, f (e a) = a) (hright : ∀ b : H, e (f b) = b)
    {Y : Finset G} {C : Set G} :
    SquareMissing.TilesWith (Y.image e) (e '' C) ↔
      SquareMissing.TilesWith Y C := by
  constructor
  · intro h z
    obtain ⟨⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩, ha, hua⟩ := h (e z)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    obtain ⟨c, hc, rfl⟩ := hc'
    have haz : y + c = z := by
      apply Function.LeftInverse.injective hleft
      rw [← hadd] at ha
      exact ha
    refine ⟨⟨⟨y, hy⟩, ⟨c, hc⟩⟩, haz, ?_⟩
    intro u hu
    obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := u
    have hu' : u₁ + u₂ = z := hu
    have hred := hua (⟨e u₁, mem_image_of_mem e hu₁⟩,
      ⟨e u₂, ⟨u₂, hu₂, rfl⟩⟩) (by
      show e u₁ + e u₂ = e z
      rw [← hadd, hu'])
    have h1 : e u₁ = e y := congrArg (fun a => a.1.val) hred
    have h2 : e u₂ = e c := congrArg (fun a => a.2.val) hred
    exact Prod.ext (Subtype.ext (Function.LeftInverse.injective hleft h1))
      (Subtype.ext (Function.LeftInverse.injective hleft h2))
  · intro h z
    obtain ⟨⟨⟨y, hy⟩, ⟨c, hc⟩⟩, ha, hua⟩ := h (f z)
    refine ⟨⟨⟨e y, mem_image_of_mem e hy⟩, ⟨e c, ⟨c, hc, rfl⟩⟩⟩, ?_, ?_⟩
    · show e y + e c = z
      rw [← hadd, ha, hright]
    · intro u hu
      obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := u
      obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hu₁
      obtain ⟨v₂, hv₂, rfl⟩ := hu₂
      have hu' : e v₁ + e v₂ = z := hu
      have hred := hua (⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩) (by
        apply Function.LeftInverse.injective hleft
        rw [hadd, hu', hright])
      have h1 : v₁ = y := congrArg (fun a => a.1.val) hred
      have h2 : v₂ = c := congrArg (fun a => a.2.val) hred
      exact Prod.ext (Subtype.ext (congrArg e h1))
        (Subtype.ext (congrArg e h2))

/-- 轮换像的逆像对齐：`(Y'.image rot122).image unrot122 = Y'`。 -/
theorem image_unrot122_image_rot122 (Y' : Finset (G122 p q r)) :
    (Y'.image rot122).image unrot122 = Y' := by
  rw [image_image]
  have hcong := image_congr (s := Y') (f := unrot122 ∘ rot122)
    (g := id) (fun y _ => unrot122_rot122 y)
  rwa [image_id] at hcong

/-! ## 3. 奇轴归约到 207、二元轴公共性登记、合流

奇轴公共补集正是 207 canonical（3C 修正供给）；二元轴逐对铺砌
（3C `BinarySingletonEndpointSupply'`，公开小包形状）不含公共性，
216 §3 审计多证的正是公共性，登记为 `BinaryCommonComplementSupply'`。 -/

/-- **奇轴归约**：207 canonical 供给 ⇒ 商公共补集。 -/
theorem common122_of_oddSupply (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r)
    (hsup : SquareBatch3C.OddSingletonCanonicalSupply' q r p) :
    CommonComplement122 p q r := by
  intro X' hX'
  obtain ⟨C', hC'⟩ := hsup hq hr hp hp2 hqr hpq hpr
    (X'.image rot122) (hX'.image rot122)
  refine ⟨unrot122 '' C', fun Y' hs => ?_⟩
  have h := hC' (Y'.image rot122) (spectralPair_image_rot122 hs)
  have hiff := (tilesWith_image_bij (unrot122 (p := p) (q := q) (r := r))
    (rot122 (p := p) (q := q) (r := r)) unrot122_add rot122_unrot122
    unrot122_rot122 (Y := Y'.image rot122) (C := C')).mpr h
  rwa [image_unrot122_image_rot122] at hiff

/-- **二元公共补集供给（216 §3 本体，未证）**：`Red q r 2` 中每个
非空固定岸有只依赖它的补集，铺砌一切谱伙伴。比 3C 逐对端点
`BinarySingletonEndpointSupply'` 多的正是公共性（同一补集服务
一切低位片重置像），216 §3 的估值分流审计证的即此。 -/
def BinaryCommonComplementSupply' (q r : ℕ) [NeZero q] [NeZero r] :
    Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' : Finset (SquareMissing.Red q r 2), X'.Nonempty →
      ∃ C' : Set (SquareMissing.Red q r 2),
        ∀ Y' : Finset (SquareMissing.Red q r 2),
          IsSpectralPair X' Y' → SquareMissing.TilesWith Y' C'

/-- 二元公共供给 ⇒ 商公共补集（p = 2）。 -/
theorem common122_two_of_binaryCommon (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hsup : BinaryCommonComplementSupply' q r) :
    CommonComplement122 2 q r := by
  intro X' hX'
  obtain ⟨C', hC'⟩ := hsup hq hr hq2 hr2 hqr (X'.image rot122)
    (hX'.image rot122)
  refine ⟨unrot122 '' C', fun Y' hs => ?_⟩
  have h := hC' (Y'.image rot122) (spectralPair_image_rot122 hs)
  have hiff := (tilesWith_image_bij (unrot122 (p := 2) (q := q) (r := r))
    (rot122 (p := 2) (q := q) (r := r)) unrot122_add rot122_unrot122
    unrot122_rot122 (Y := Y'.image rot122) (C := C')).mpr h
  rwa [image_unrot122_image_rot122] at hiff

/-- **二元缺口恰是公共性**：公共供给 ⇒ 3C 逐对二元端点
（双岸分别以对方为固定岸）。反向（逐对 ⇒ 公共）即 216 §3
审计的实质，未证、不冒充。 -/
theorem binaryEndpoint'_of_binaryCommon
    (hsup : BinaryCommonComplementSupply' q r) :
    SquareBatch3C.BinarySingletonEndpointSupply' q r := by
  intro hq hr hq2 hr2 hqr X' Y' hX' hs
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  obtain ⟨C', hC'⟩ := hsup hq hr hq2 hr2 hqr X' hX'
  obtain ⟨D', hD'⟩ := hsup hq hr hq2 hr2 hqr Y' hY'
  exact ⟨⟨D', hD' X' hs.symm⟩, ⟨C', hC' Y' hs⟩⟩

/-- **合流（periodCarry）**：奇轴 207 供给 / 二元公共供给
⇒ periodCarry 字段形。 -/
theorem periodCarry_of_odd_binary_supplies
    (hodd : p ≠ 2 → SquareBatch3C.OddSingletonCanonicalSupply' q r p)
    (hbin : p = 2 → BinaryCommonComplementSupply' q r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hper : PeriodP X) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  by_cases hp2 : p = 2
  · subst hp2
    exact periodCarry_of_common
      (common122_two_of_binaryCommon hq hr (fun e => hpq e.symm)
        (fun e => hpr e.symm) hqr (hbin rfl))
      hp hq hr hpq hpr hqr hs hX hY hPure hper
  · exact periodCarry_of_common
      (common122_of_oddSupply hp hq hr hp2 hpq hpr hqr (hodd hp2))
      hp hq hr hpq hpr hqr hs hX hY hPure hper

/-- **合流（PeriodExit216）**：三轴奇供给族 + 二元公共供给族
⇒ PeriodExit216 本体。任一本体（207 或 216 §3）闭合后，
另一轴情形即由此同时关 periodCarry 与 PeriodExit216。 -/
theorem periodExit216_of_odd_binary_supplies
    (hodd : ∀ {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c],
      a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c → a ≠ 2 →
      SquareBatch3C.OddSingletonCanonicalSupply' b c a)
    (hbin : ∀ {b c : ℕ} [NeZero b] [NeZero c],
      BinaryCommonComplementSupply' b c) :
    SquareBatch3A.PeriodExit216 := by
  apply periodExit216_of_common_family
  intro a b c _ _ _ ha hb hc hab hac hbc
  by_cases ha2 : a = 2
  · subst ha2
    exact common122_two_of_binaryCommon hb hc (fun e => hab e.symm)
      (fun e => hac e.symm) hbc hbin
  · exact common122_of_oddSupply ha hb hc ha2 hab hac hbc
      (hodd ha hb hc hab hac hbc ha2)

/-! ## 4. 无条件子情形：商基数 1 / 满基数、共指标 -/

/-- 商基数 1：公共补集 `univ`（伙伴必单点）。 -/
theorem exists_common_complement122_of_card_eq_one
    {X' : Finset (G122 p q r)} (hX : X'.card = 1) :
    ∃ C' : Set (G122 p q r),
      ∀ Y' : Finset (G122 p q r), IsSpectralPair X' Y' →
        SquareMissing.TilesWith Y' C' := by
  refine ⟨Set.univ, fun Y' hs => ?_⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [← hs.card_eq, hX])
  rw [hy]
  exact SquareBatch3C.tilesWith_singleton_univ y

/-- 商满基数：公共补集 `{0}`（伙伴必全群）。 -/
theorem exists_common_complement122_of_card_eq_group
    {X' : Finset (G122 p q r)}
    (hX : X'.card = Fintype.card (G122 p q r)) :
    ∃ C' : Set (G122 p q r),
      ∀ Y' : Finset (G122 p q r), IsSpectralPair X' Y' →
        SquareMissing.TilesWith Y' C' := by
  refine ⟨{0}, fun Y' hs => ?_⟩
  have hY : Y' = Finset.univ :=
    Finset.eq_univ_of_card Y' (by rw [← hs.card_eq, hX])
  rw [hY]
  exact SquareBatch3C.tilesWith_univ_singleton_zero

/-- **整周期出口无条件子情形（商基数 1，即 N = p）**。 -/
theorem tiles_both_of_periodP_quot_card_eq_one (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X)
    (hcard : (X.image quotP).card = 1) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have hCcommon : SquareBatch2A.CommonResetComplement Y Set.univ := by
    intro s hslt
    rw [shiftedReset_zero_eq_resetP]
    have hslice := (spectralPair_quotP_of_periodP hp hs hX hper hslt).2.2.2
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by
      rw [card_image_of_injOn (resetP_injOn_lowSliceP hp.pos Y s),
        hslice, hcard])
    rw [hy]
    exact SquareBatch3C.tilesWith_singleton_univ y
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  exact SquareBatch2A.period_fold_tiles hp hper
    (by rw [hx]; exact SquareBatch3C.tilesWith_singleton_univ x) hCcommon

/-- **整周期出口无条件子情形（商满基数）**。 -/
theorem tiles_both_of_periodP_quot_card_eq_group (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hper : PeriodP X)
    (hcard : (X.image quotP).card = Fintype.card (G122 p q r)) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have hCcommon : SquareBatch2A.CommonResetComplement Y {0} := by
    intro s hslt
    rw [shiftedReset_zero_eq_resetP]
    have hslice := (spectralPair_quotP_of_periodP hp hs hX hper hslt).2.2.2
    have huniv : (lowSliceP Y s).image resetP = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [card_image_of_injOn (resetP_injOn_lowSliceP hp.pos Y s),
          hslice, hcard])
    rw [huniv]
    exact SquareBatch3C.tilesWith_univ_singleton_zero
  have huniv : X.image quotP = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  exact SquareBatch2A.period_fold_tiles hp hper
    (by rw [huniv]; exact SquareBatch3C.tilesWith_univ_singleton_zero)
    hCcommon

/-- **periodCarry 共指标无条件子情形**：`q^2 r^2 ∣ N` 时不需
公共补集（3B 共指标终端）。 -/
theorem periodCarry_of_coindex (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hdvd : q ^ 2 * r ^ 2 ∣ X.card) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨x, hx, -⟩ := hX
  exact SquareBatch3B.tiles_both_of_coindexP hp hq hr hpq hpr hs
    ⟨x, hx⟩ hdvd

/-! ## 5. residual218：中位引理、奇轴纯顶、第三分量闭合

218 §2–3 的组合核心是中位引理：`D ≥ 3` 张非负表两两不交支撑、
混合对比全同 ⇒ 每表加性。纸面用中位数；形式化用等价的
「至多一正一负」计数：行差向量至多一正一负，常数平移后仍然，
平移量必为零。 -/

/-- **218 §3 中位引理本体**：不交非负表 + 相同混合对比 ⇒ 加性。 -/
theorem additive_of_disjoint_tables {D E F : ℕ} [NeZero E] [NeZero F]
    (hD : 3 ≤ D) {W : Fin D → Fin E → Fin F → ℤ}
    (hnonneg : ∀ d e f, 0 ≤ W d e f)
    (hdisj : ∀ e f d d', d ≠ d' → W d e f = 0 ∨ W d' e f = 0)
    (hmixed : ∀ d d' e e' f f',
      W d e f - W d e' f - W d e f' + W d e' f' =
        W d' e f - W d' e' f - W d' e f' + W d' e' f') :
    ∀ d, ∃ α : Fin E → ℤ, ∃ β : Fin F → ℤ,
      ∀ e f, W d e f = α e + β f := by
  have key : ∀ d e e' f f',
      W d e f - W d e' f = W d e f' - W d e' f' := by
    intro d e e' f f'
    set v : Fin D → ℤ := fun t => W t e f - W t e' f with hv
    set v' : Fin D → ℤ := fun t => W t e f' - W t e' f' with hv'
    have hconst : ∀ t, v t - v' t = v d - v' d := by
      intro t
      have h := hmixed t d e e' f f'
      simp only [hv, hv']
      omega
    -- 行差至多一正（正 ⇒ 上格为正，不交）、至多一负
    have hpos1 : ∀ (u : Fin D → ℤ) (g : Fin F),
        u = (fun t => W t e g - W t e' g) →
        ∀ t t', t ≠ t' → ¬ (0 < u t ∧ 0 < u t') := by
      intro u g hu t t' htt ⟨h1, h2⟩
      rw [hu] at h1 h2
      simp only at h1 h2
      have hWt : 0 < W t e g := by
        have := hnonneg t e' g; omega
      have hWt' : 0 < W t' e g := by
        have := hnonneg t' e' g; omega
      rcases hdisj e g t t' htt with h | h <;> omega
    have hneg1 : ∀ (u : Fin D → ℤ) (g : Fin F),
        u = (fun t => W t e g - W t e' g) →
        ∀ t t', t ≠ t' → ¬ (u t < 0 ∧ u t' < 0) := by
      intro u g hu t t' htt ⟨h1, h2⟩
      rw [hu] at h1 h2
      simp only at h1 h2
      have hWt : 0 < W t e' g := by
        have := hnonneg t e g; omega
      have hWt' : 0 < W t' e' g := by
        have := hnonneg t' e g; omega
      rcases hdisj e' g t t' htt with h | h <;> omega
    set t0 : Fin D := ⟨0, by omega⟩ with ht0
    set t1 : Fin D := ⟨1, by omega⟩ with ht1
    set t2 : Fin D := ⟨2, by omega⟩ with ht2
    have h01 : t0 ≠ t1 := by simp [ht0, ht1]
    have h02 : t0 ≠ t2 := by simp [ht0, ht2]
    have h12 : t1 ≠ t2 := by simp [ht1, ht2]
    have hc : v d - v' d = 0 := by
      by_contra hcne
      rcases lt_or_gt_of_ne hcne with hc | hc
      · -- 平移量为负：两个 v ≥ 0 处 v' 为正，矛盾
        have two_nonneg : ∃ t t', t ≠ t' ∧ 0 ≤ v t ∧ 0 ≤ v t' := by
          by_cases h0 : 0 ≤ v t0
          · by_cases h1 : 0 ≤ v t1
            · exact ⟨t0, t1, h01, h0, h1⟩
            · refine ⟨t0, t2, h02, h0, le_of_not_gt fun hlt => ?_⟩
              exact hneg1 v f rfl t1 t2 h12 ⟨by omega, hlt⟩
          · refine ⟨t1, t2, h12, le_of_not_gt fun hlt => ?_,
              le_of_not_gt fun hlt => ?_⟩
            · exact hneg1 v f rfl t0 t1 h01 ⟨by omega, hlt⟩
            · exact hneg1 v f rfl t0 t2 h02 ⟨by omega, hlt⟩
        obtain ⟨t, t', htt, ht, ht'⟩ := two_nonneg
        have h1 := hconst t
        have h2 := hconst t'
        exact hpos1 v' f' rfl t t' htt ⟨by omega, by omega⟩
      · -- 平移量为正：两个 v ≤ 0 处 v' 为负，矛盾
        have two_nonpos : ∃ t t', t ≠ t' ∧ v t ≤ 0 ∧ v t' ≤ 0 := by
          by_cases h0 : v t0 ≤ 0
          · by_cases h1 : v t1 ≤ 0
            · exact ⟨t0, t1, h01, h0, h1⟩
            · refine ⟨t0, t2, h02, h0, le_of_not_gt fun hlt => ?_⟩
              exact hpos1 v f rfl t1 t2 h12 ⟨by omega, hlt⟩
          · refine ⟨t1, t2, h12, le_of_not_gt fun hlt => ?_,
              le_of_not_gt fun hlt => ?_⟩
            · exact hpos1 v f rfl t0 t1 h01 ⟨by omega, hlt⟩
            · exact hpos1 v f rfl t0 t2 h02 ⟨by omega, hlt⟩
        obtain ⟨t, t', htt, ht, ht'⟩ := two_nonpos
        have h1 := hconst t
        have h2 := hconst t'
        exact hneg1 v' f' rfl t t' htt ⟨by omega, by omega⟩
    simp only [hv, hv'] at hc
    omega
  intro d
  refine ⟨fun e => W d e ⟨0, NeZero.pos F⟩,
    fun f => W d ⟨0, NeZero.pos E⟩ f -
      W d ⟨0, NeZero.pos E⟩ ⟨0, NeZero.pos F⟩, fun e f => ?_⟩
  have h := key d e ⟨0, NeZero.pos E⟩ f ⟨0, NeZero.pos F⟩
  show W d e f = W d e ⟨0, NeZero.pos F⟩ +
    (W d ⟨0, NeZero.pos E⟩ f - W d ⟨0, NeZero.pos E⟩ ⟨0, NeZero.pos F⟩)
  omega

/-- **220 §1 常数表引理**：表差恒定（与格无关）+ 每格有零表
⇒ 每表恒定。 -/
theorem constant_of_diff_constant {D E F : ℕ} [Nonempty (Fin D)]
    {W : Fin D → Fin E → Fin F → ℤ}
    (hnonneg : ∀ d e f, 0 ≤ W d e f)
    (hdiff : ∀ d d' e f e' f',
      W d e f - W d' e f = W d e' f' - W d' e' f')
    (hzero : ∀ e f, ∃ d, W d e f = 0) :
    ∀ d e f e' f', W d e f = W d e' f' := by
  intro d e f e' f'
  obtain ⟨d₁, hd₁⟩ := hzero e f
  obtain ⟨d₂, hd₂⟩ := hzero e' f'
  have h1 := hdiff d d₁ e f e' f'
  have h2 := hdiff d d₂ e' f' e f
  have hn1 := hnonneg d₁ e' f'
  have hn2 := hnonneg d₂ e f
  omega

/-! ### 循环模型奇轴纯顶（2A 的 `k < 轴长` 加强到 `k ≤ 轴长`、轴奇）

`k = 轴长 ≥ 3` 时用区间论证（216 §1 / 218 §3：残余循环立方
每个奇轴有真纯顶比较）：固定其余两标签，区间含两个不同起点/
终点/内点。 -/

open SquareBatch2A

/-- 循环模型 + `k ≤ p` + `p > 2` ⇒ 纯顶 p（补 `k = p ≥ 3` 情形）。 -/
theorem pureTopP_of_cyclicModel_odd {R : Finset (Sq p q r)}
    {a b c k : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (hk : 2 ≤ k) (hkle : k ≤ p) (hp2 : 2 < p)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopP R := by
  by_cases hkp : k < p
  · exact pureTopP_of_cyclicModel ha hb hc hk hkp hβ hγ hmem
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨i, hi⟩ := hα ⟨1, by omega⟩
    obtain ⟨i', hi'⟩ := hα ⟨2, by omega⟩
    obtain ⟨j, hj⟩ := hβ ⟨0, by omega⟩
    obtain ⟨t, ht⟩ := hγ ⟨k - 1, by omega⟩
    have hcell : ∀ i₀ : Fin p, α i₀ = ⟨1, by omega⟩ ∨
        α i₀ = ⟨2, by omega⟩ →
        mkTop (p := p) (q := q) (r := r) a b c i₀.val j.val t.val ∈ R := by
      intro i₀ hi₀
      rw [hmem i₀ j t, hj, ht]
      rcases hi₀ with h | h <;> rw [h] <;>
        unfold InCyclicInterval
      · show (k - 1 + k - 1) % k < (0 + k - 1) % k
        have e1 : (k - 1 + k - 1) % k = k - 2 := by
          rw [show k - 1 + k - 1 = (k - 2) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (0 + k - 1) % k = k - 1 := by
          rw [show 0 + k - 1 = k - 1 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e1, e2]; omega
      · show (k - 1 + k - 2) % k < (0 + k - 2) % k
        have e1 : (k - 1 + k - 2) % k = k - 3 := by
          rw [show k - 1 + k - 2 = (k - 3) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (0 + k - 2) % k = k - 2 := by
          rw [show 0 + k - 2 = k - 2 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e1, e2]; omega
    refine ⟨mkTop a b c i.val j.val t.val, hcell i (Or.inl hi),
      mkTop a b c i'.val j.val t.val, hcell i' (Or.inr hi'), rfl, ?_, ?_⟩
    · rw [lowP_mkTop ha i.isLt, lowP_mkTop ha i'.isLt]
    · rw [topP_mkTop ha i.isLt, topP_mkTop ha i'.isLt]
      intro hval
      have hii : i = i' := Fin.ext hval
      subst hii
      rw [hi] at hi'
      exact absurd (congrArg Fin.val hi') (by simp)

/-- 循环模型 + `k ≤ q` + `q > 2` ⇒ 纯顶 q。 -/
theorem pureTopQ_of_cyclicModel_odd {R : Finset (Sq p q r)}
    {a b c k : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (hk : 2 ≤ k) (hkle : k ≤ q) (hq2 : 2 < q)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopQ R := by
  by_cases hkq : k < q
  · exact pureTopQ_of_cyclicModel ha hb hc hk hkq hα hγ hmem
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨i, hi⟩ := hα ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := hβ ⟨1, by omega⟩
    obtain ⟨j', hj'⟩ := hβ ⟨2, by omega⟩
    obtain ⟨t, ht⟩ := hγ ⟨0, by omega⟩
    have hcell : ∀ j₀ : Fin q, β j₀ = ⟨1, by omega⟩ ∨
        β j₀ = ⟨2, by omega⟩ →
        mkTop (p := p) (q := q) (r := r) a b c i.val j₀.val t.val ∈ R := by
      intro j₀ hj₀
      rw [hmem i j₀ t, hi, ht]
      rcases hj₀ with h | h <;> rw [h]
      · exact inCyclicInterval_self (by simp)
      · exact inCyclicInterval_self (by simp)
    refine ⟨mkTop a b c i.val j.val t.val, hcell j (Or.inl hj),
      mkTop a b c i.val j'.val t.val, hcell j' (Or.inr hj'),
      rfl, rfl, ?_, ?_⟩
    · rw [lowQ_mkTop hb j.isLt, lowQ_mkTop hb j'.isLt]
    · rw [topQ_mkTop hb j.isLt, topQ_mkTop hb j'.isLt]
      intro hval
      have hjj : j = j' := Fin.ext hval
      subst hjj
      rw [hj] at hj'
      exact absurd (congrArg Fin.val hj') (by simp)

/-- 循环模型 + `k ≤ r` + `r > 2` ⇒ 纯顶 r。 -/
theorem pureTopR_of_cyclicModel_odd {R : Finset (Sq p q r)}
    {a b c k : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (hk : 2 ≤ k) (hkle : k ≤ r) (hr2 : 2 < r)
    {α : Fin p → Fin k} {β : Fin q → Fin k} {γ : Fin r → Fin k}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Surjective γ)
    (hmem : ∀ i : Fin p, ∀ j : Fin q, ∀ t : Fin r,
      mkTop (p := p) (q := q) (r := r) a b c i.val j.val t.val ∈ R ↔
        InCyclicInterval (α i) (β j) (γ t)) :
    PureTopR R := by
  by_cases hkr : k < r
  · exact pureTopR_of_cyclicModel ha hb hc hk hkr hα hβ hmem
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨i, hi⟩ := hα ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := hβ ⟨k - 1, by omega⟩
    obtain ⟨t, ht⟩ := hγ ⟨0, by omega⟩
    obtain ⟨t', ht'⟩ := hγ ⟨1, by omega⟩
    have hcell : ∀ t₀ : Fin r, γ t₀ = ⟨0, by omega⟩ ∨
        γ t₀ = ⟨1, by omega⟩ →
        mkTop (p := p) (q := q) (r := r) a b c i.val j.val t₀.val ∈ R := by
      intro t₀ ht₀
      rw [hmem i j t₀, hi, hj]
      rcases ht₀ with h | h <;> rw [h] <;>
        unfold InCyclicInterval
      · show (0 + k - 0) % k < (k - 1 + k - 0) % k
        have e1 : (0 + k - 0) % k = 0 := by simp
        have e2 : (k - 1 + k - 0) % k = k - 1 := by
          rw [show k - 1 + k - 0 = (k - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1, e2]; omega
      · show (1 + k - 0) % k < (k - 1 + k - 0) % k
        have e1 : (1 + k - 0) % k = 1 := by
          rw [show 1 + k - 0 = 1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have e2 : (k - 1 + k - 0) % k = k - 1 := by
          rw [show k - 1 + k - 0 = (k - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1, e2]; omega
    refine ⟨mkTop a b c i.val j.val t.val, hcell t (Or.inl ht),
      mkTop a b c i.val j.val t'.val, hcell t' (Or.inr ht'),
      rfl, rfl, ?_, ?_⟩
    · rw [lowR_mkTop hc t.isLt, lowR_mkTop hc t'.isLt]
    · rw [topR_mkTop hc t.isLt, topR_mkTop hc t'.isLt]
      intro hval
      have htt : t = t' := Fin.ext hval
      subst htt
      rw [ht] at ht'
      exact absurd (congrArg Fin.val ht') (by simp)

/-- **residual218 奇轴纯顶与整除（无条件）**：残余非空时每个奇轴
在 `Y` 有真纯顶比较（缩放矩继承 + 214 分类本体 + 上节加强）；
`p` 奇时 `p^2 ∣ N`（与 `X` 纯顶 p 合成，218 第三分量闭合），
`q/r` 奇时该素数整除 `N`（平方整除待中位供给）。 -/
theorem residual218_pureTop_odd_axes (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    {L R : Finset (Sq p q r)} (hL : L ⊆ centerCube Y)
    (hR : R ⊆ centerCube Y) (hdisj : Disjoint L R)
    (hunion : L ∪ R = centerCube Y) (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (htop : topMoment R = 0) (hRne : R.Nonempty) :
    (p ≠ 2 → PureTopP Y) ∧ (q ≠ 2 → PureTopQ Y) ∧
      (r ≠ 2 → PureTopR Y) ∧ (p ≠ 2 → p ^ 2 ∣ X.card) ∧
      (q ≠ 2 → q ∣ X.card) ∧ (r ≠ 2 → r ∣ X.card) := by
  -- 残余继承一切本原缩放矩零
  have hscaled : ∀ u v w : ℕ, ¬ p ∣ u → ¬ q ∣ v → ¬ r ∣ w →
      scaledTopMoment R u v w = 0 := by
    intro u v w hu hv hw
    have hcenter : scaledTopMoment (cube Y 0 0 0) u v w = 0 :=
      scaledTopMoment_cube_eq_zero_of_fullPrim hp hq hr hpq hpr hqr
        hs hX hp.pos hq.pos hr.pos hu hv hw
    have hL0 : scaledTopMoment L u v w = 0 :=
      scaledTopMoment_lineUnion hp hq hr hline hu hv hw
    have hunion' : scaledTopMoment (L ∪ R) u v w = 0 := by
      rw [hunion]
      exact hcenter
    rw [scaledTopMoment_union_disjoint hdisj, hL0, zero_add] at hunion'
    exact hunion'
  obtain ⟨k, hkple, hkqle, hkrle, hk2, α, β, γ, hα, hβ, hγ, hmem⟩ :=
    SquareBatch3A.cyclicClassification214_proved hp hq hr hpq hpr hqr
      hp.pos hq.pos hr.pos hR hRne hfree hscaled
  have hRY : R ⊆ Y := fun y hy => (mem_filter.mp (hR hy)).1
  have hPureP : p ≠ 2 → PureTopP Y := fun hp2 =>
    pureTopP_mono hRY (pureTopP_of_cyclicModel_odd hp.pos hq.pos
      hr.pos hk2 hkple (by have := hp.two_le; omega) hα hβ hγ hmem)
  have hPureQ : q ≠ 2 → PureTopQ Y := fun hq2 =>
    pureTopQ_mono hRY (pureTopQ_of_cyclicModel_odd hp.pos hq.pos
      hr.pos hk2 hkqle (by have := hq.two_le; omega) hα hβ hγ hmem)
  have hPureR : r ≠ 2 → PureTopR Y := fun hr2 =>
    pureTopR_mono hRY (pureTopR_of_cyclicModel_odd hp.pos hq.pos
      hr.pos hk2 hkrle (by have := hr.two_le; omega) hα hβ hγ hmem)
  refine ⟨hPureP, hPureQ, hPureR, fun hp2 => ?_, fun hq2 => ?_,
    fun hr2 => ?_⟩
  · exact sq_dvd_card_of_common_pureTopP hp hq hr hpq hpr hs hPure
      (hPureP hp2)
  · have h := dvd_card_of_pureTopQ hq hs.symm (hPureQ hq2)
    rwa [← hs.card_eq] at h
  · have h := dvd_card_of_pureTopR hr hs.symm (hPureR hr2)
    rwa [← hs.card_eq] at h

/-- **218 中位供给（剩余本体，未证）**：奇非 A 轴 `D ∈ {q,r}` 上
整周期或 `D^2 ∣ N`。纸面内容 = 218 §2 原始 D 顶等式（相对
D 独立性）+ §3 中位引理（上节已证组合核心）+ 孔洞/内部/
例外分流；Fourier 等式与分流未形式化。 -/
def Residual218MedianSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → PureTopP X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y → R ⊆ centerCube Y →
    Disjoint L R → L ∪ R = centerCube Y → LineUnion L →
    (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
    topMoment R = 0 → R.Nonempty →
    (q ≠ 2 → PeriodP X ∨ q ^ 2 ∣ X.card) ∧
      (r ≠ 2 → PeriodP X ∨ r ^ 2 ∣ X.card)

/-- **218 二元轴供给（字面 residual218 的额外强度，未证）**：
`q = 2` 或 `r = 2` 时整周期或 `4 ∣ N`。218 纸面只给奇轴结论；
二元轴情形铺砌可由另两轴共指标绕开（下一定理），此供给仅为
字面 `Residual218Supply` 所需。 -/
def Residual218BinaryAxisSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → PureTopP X →
    ∀ L R : Finset (Sq p q r), L ⊆ centerCube Y → R ⊆ centerCube Y →
    Disjoint L R → L ∪ R = centerCube Y → LineUnion L →
    (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) →
    topMoment R = 0 → R.Nonempty →
    (q = 2 → PeriodP X ∨ q ^ 2 ∣ X.card) ∧
      (r = 2 → PeriodP X ∨ r ^ 2 ∣ X.card)

/-- 中位供给 + 二元轴供给 ⇒ 字面 `Residual218Supply`
（第三分量已无条件闭合）。 -/
theorem residual218Supply_of_median_binary
    (hmed : Residual218MedianSupply)
    (hbin : Residual218BinaryAxisSupply) :
    SquareBatch3B.Residual218Supply := by
  intro a b c _ _ _ ha hb hc hab hac hbc X Y hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  obtain ⟨hqmed, hrmed⟩ := hmed ha hb hc hab hac hbc hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  obtain ⟨hqbin, hrbin⟩ := hbin ha hb hc hab hac hbc hs hX hY hPure
    L R hL hR hdisj hunion hline hfree htop hRne
  obtain ⟨-, -, -, hp2dvd, -, -⟩ := residual218_pureTop_odd_axes
    ha hb hc hab hac hbc hs hX hY hPure hL hR hdisj hunion hline
    hfree htop hRne
  refine ⟨?_, ?_, ?_⟩
  · by_cases hb2 : b = 2
    · exact hqbin hb2
    · exact hqmed hb2
  · by_cases hc2 : c = 2
    · exact hrbin hc2
    · exact hrmed hc2
  · by_cases ha2 : a = 2
    · exact Or.inl ha2
    · exact Or.inr (Or.inr (hp2dvd ha2))

/-- **残余支铺砌（中位供给 + 公共补集核心）**：周期支走核心提回；
整除支按二元轴位置选共指标终端（`q=2` 时用 `p^2 r^2`、
`r=2` 时用 `p^2 q^2`，`p^2` 由上节无条件供给），绕开字面
residual218 的二元轴 `4 ∣ N`。 -/
theorem tiles_both_of_residual218_median_common
    (hmed : Residual218MedianSupply)
    (hcommon : CommonComplement122 p q r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y) (hPure : PureTopP X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ := hres
  have hXfull := hX
  obtain ⟨x, hx, -⟩ := hX
  by_cases hper : PeriodP X
  · exact tiles_both_of_periodP_common hcommon hp hs ⟨x, hx⟩ hper
  · obtain ⟨hqmed, hrmed⟩ := hmed hp hq hr hpq hpr hqr hs hXfull hY
      hPure L R hL hR hdisj hunion hline hfree htop hRne
    obtain ⟨-, -, -, hp2dvd, -, -⟩ := residual218_pureTop_odd_axes
      hp hq hr hpq hpr hqr hs hXfull hY hPure hL hR hdisj hunion hline
      hfree htop hRne
    by_cases hq2 : q = 2
    · -- p, r 奇：p^2 与 r^2 共指标
      have hp2 : p ≠ 2 := fun e => hpq (by rw [e, hq2])
      have hr2 : r ≠ 2 := fun e => hqr (by rw [hq2, e])
      have hpdvd : p ^ 2 ∣ X.card := hp2dvd hp2
      have hrdvd : r ^ 2 ∣ X.card := (hrmed hr2).resolve_left hper
      have hcop : Nat.Coprime (r ^ 2) (p ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.coprime_primes hr hp).mpr
          (fun e => hpr e.symm))
      exact SquareBatch3B.tiles_both_of_coindexQ hp hq hr hpq hqr hs
        ⟨x, hx⟩ (hcop.mul_dvd_of_dvd_of_dvd hrdvd hpdvd)
    · by_cases hr2 : r = 2
      · have hp2 : p ≠ 2 := fun e => hpr (by rw [e, hr2])
        have hpdvd : p ^ 2 ∣ X.card := hp2dvd hp2
        have hqdvd : q ^ 2 ∣ X.card := (hqmed hq2).resolve_left hper
        have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
          Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hq).mpr hpq)
        exact SquareBatch3B.tiles_both_of_coindexR hp hq hr hpr hqr hs
          ⟨x, hx⟩ (hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd)
      · have hqdvd : q ^ 2 ∣ X.card := (hqmed hq2).resolve_left hper
        have hrdvd : r ^ 2 ∣ X.card := (hrmed hr2).resolve_left hper
        have hcop : Nat.Coprime (q ^ 2) (r ^ 2) :=
          Nat.Coprime.pow 2 2 ((Nat.coprime_primes hq hr).mpr hqr)
        exact SquareBatch3B.tiles_both_of_coindexP hp hq hr hpq hpr hs
          ⟨x, hx⟩ (hcop.mul_dvd_of_dvd_of_dvd hqdvd hrdvd)

/-! ## 6. 220/221 组合核心与分案登记

220 §3/§4 的匹配表相等（差加性 + 匹配界 ⇒ 相等，经 3A 开关形）、
221 §3 二型公共最小轴算术否决真证；本体按纸面分案登记为更小
显式 Prop，并证分案 ⇒ 原字段。 -/

/-- **220 §3 匹配表相等引理**：两张 0/1 匹配表（行列和 ≤ 1）
差加性、边长为不同素数 ⇒ 两表相等。开关形下每侧行列界迫使
`|U|,|Uᶜ|,|V|,|Vᶜ| ≤ 1`，边长 ≤ 2，与不同素数矛盾。 -/
theorem eq_of_matching_additive_diff {E F : ℕ} (hE : E.Prime)
    (hF : F.Prime) (hEF : E ≠ F) {A B : Fin E → Fin F → ℤ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hArow : ∀ i, ∑ j, A i j ≤ 1) (hAcol : ∀ j, ∑ i, A i j ≤ 1)
    (hBrow : ∀ i, ∑ j, B i j ≤ 1) (hBcol : ∀ j, ∑ i, B i j ≤ 1)
    (hadd : ∃ α : Fin E → ℤ, ∃ β : Fin F → ℤ,
      ∀ i j, B i j - A i j = α i + β j) :
    A = B := by
  haveI : NeZero E := ⟨hE.pos.ne'⟩
  haveI : NeZero F := ⟨hF.pos.ne'⟩
  by_contra hne
  have hzero_row : ∀ M : Fin E → Fin F → ℤ,
      (∀ i j, M i j = 0 ∨ M i j = 1) → (∀ i, ∑ j, M i j ≤ 1) →
      ∀ i, ∃ j, M i j = 0 := by
    intro M hM hrow i
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ j, M i j = 1 := fun j => (hM i j).resolve_left (hcon j)
    have hsum : ∑ j, M i j = F := by
      rw [sum_congr rfl (fun j _ => h1 j)]
      simp
    have hle := hrow i
    have hF2 : (2 : ℤ) ≤ F := by exact_mod_cast hF.two_le
    omega
  have hzero_col : ∀ M : Fin E → Fin F → ℤ,
      (∀ i j, M i j = 0 ∨ M i j = 1) → (∀ j, ∑ i, M i j ≤ 1) →
      ∀ j, ∃ i, M i j = 0 := by
    intro M hM hcol j
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ i, M i j = 1 := fun i => (hM i j).resolve_left (hcon i)
    have hsum : ∑ i, M i j = E := by
      rw [sum_congr rfl (fun i _ => h1 i)]
      simp
    have hle := hcol j
    have hE2 : (2 : ℤ) ≤ E := by exact_mod_cast hE.two_le
    omega
  obtain ⟨U, V, hUne, hUne', hVne, hVne', hdiff⟩ :=
    SquareBatch3A.exists_switch_form_of_additive hA hB
      (hzero_row A hA hArow) (hzero_col A hA hAcol)
      (hzero_row B hB hBrow) (hzero_col B hB hBcol) hadd
      (fun e => hne e.symm)
  -- 开关形四块的取值
  have hB1 : ∀ i ∈ U, ∀ j ∈ V, B i j = 1 := by
    intro i hi j hj
    have h := hdiff i j
    rw [if_pos hi, if_pos hj] at h
    rcases hA i j with h1 | h1 <;> rcases hB i j with h2 | h2 <;>
      omega
  have hA1 : ∀ i ∉ U, ∀ j ∉ V, A i j = 1 := by
    intro i hi j hj
    have h := hdiff i j
    rw [if_neg hi, if_neg hj] at h
    rcases hA i j with h1 | h1 <;> rcases hB i j with h2 | h2 <;>
      omega
  have hexU : ∃ i, i ∉ U := by
    by_contra hcon
    push_neg at hcon
    exact hUne' (eq_univ_of_forall hcon)
  have hexV : ∃ j, j ∉ V := by
    by_contra hcon
    push_neg at hcon
    exact hVne' (eq_univ_of_forall hcon)
  -- 四个基数界
  have hVle : V.card ≤ 1 := by
    obtain ⟨i, hi⟩ := hUne
    have h1 : (V.card : ℤ) ≤ ∑ j, B i j := by
      calc (V.card : ℤ) = ∑ j ∈ V, B i j := by
            rw [sum_congr rfl (fun j hj => hB1 i hi j hj)]
            simp
        _ ≤ ∑ j, B i j :=
            sum_le_sum_of_subset_of_nonneg (subset_univ V)
              (fun j _ _ => by rcases hB i j with h | h <;> omega)
    have h2 := hBrow i
    exact_mod_cast (by omega : (V.card : ℤ) ≤ 1)
  have hVcle : Vᶜ.card ≤ 1 := by
    obtain ⟨i, hi⟩ := hexU
    have h1 : (Vᶜ.card : ℤ) ≤ ∑ j, A i j := by
      calc (Vᶜ.card : ℤ) = ∑ j ∈ Vᶜ, A i j := by
            rw [sum_congr rfl (fun j hj => hA1 i hi j (mem_compl.mp hj))]
            simp
        _ ≤ ∑ j, A i j :=
            sum_le_sum_of_subset_of_nonneg (subset_univ Vᶜ)
              (fun j _ _ => by rcases hA i j with h | h <;> omega)
    have h2 := hArow i
    exact_mod_cast (by omega : (Vᶜ.card : ℤ) ≤ 1)
  have hUle : U.card ≤ 1 := by
    obtain ⟨j, hj⟩ := hVne
    have h1 : (U.card : ℤ) ≤ ∑ i, B i j := by
      calc (U.card : ℤ) = ∑ i ∈ U, B i j := by
            rw [sum_congr rfl (fun i hi => hB1 i hi j hj)]
            simp
        _ ≤ ∑ i, B i j :=
            sum_le_sum_of_subset_of_nonneg (subset_univ U)
              (fun i _ _ => by rcases hB i j with h | h <;> omega)
    have h2 := hBcol j
    exact_mod_cast (by omega : (U.card : ℤ) ≤ 1)
  have hUcle : Uᶜ.card ≤ 1 := by
    obtain ⟨j, hj⟩ := hexV
    have h1 : (Uᶜ.card : ℤ) ≤ ∑ i, A i j := by
      calc (Uᶜ.card : ℤ) = ∑ i ∈ Uᶜ, A i j := by
            rw [sum_congr rfl (fun i hi => hA1 i (mem_compl.mp hi) j hj)]
            simp
        _ ≤ ∑ i, A i j :=
            sum_le_sum_of_subset_of_nonneg (subset_univ Uᶜ)
              (fun i _ _ => by rcases hA i j with h | h <;> omega)
    have h2 := hAcol j
    exact_mod_cast (by omega : (Uᶜ.card : ℤ) ≤ 1)
  have hEcard : U.card + Uᶜ.card = E := by
    rw [card_add_card_compl, Fintype.card_fin]
  have hFcard : V.card + Vᶜ.card = F := by
    rw [card_add_card_compl, Fintype.card_fin]
  have hE2 := hE.two_le
  have hF2 := hF.two_le
  omega

/-- **221 §3 二型公共最小轴算术否决**：`BC ∣ m - 1` 与
`2 ≤ m ≤ min B C`（B,C 不同素数）不相容。 -/
theorem two_type_common_smallest_veto {B C m : ℕ} (hB : B.Prime)
    (hC : C.Prime) (hm2 : 2 ≤ m) (hmB : m ≤ B) (hmC : m ≤ C)
    (hdvd : B * C ∣ m - 1) : False := by
  obtain ⟨t, ht⟩ := hdvd
  have hC2 := hC.two_le
  rcases t with _ | t
  · simp at ht
    omega
  · have h1 : B * C ≤ B * C * (t + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : B * 2 ≤ B * C := Nat.mul_le_mul_left B hC2
    omega

/-- 220 正则网格结论形（§1 输出）：每低位立方同基数 `k > 0`。 -/
def RegularGrid220 (p q r : ℕ) (X : Finset (Sq p q r)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ a < p, ∀ b < q, ∀ c < r,
    (cube X a b c).card = k

/-- **220 网格导出供给（§1 本体，未证）**：纯顶-free + 残余非空
⇒ 正则网格，或已由共指标支（`D^2 ∣ N`）铺砌。纸面内容 =
最大轴孔洞分流 + W 表等式（常数表引理已证）+ 二元例外
`N = D^2 F` 审计。 -/
def GridDerivation220Supply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    RegularGrid220 p q r X ∨
      (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y)

/-- **220 网格铺砌供给（§§2–5 本体，未证）**：正则网格 +
纯顶-free + 残余 ⇒ 双岸铺砌（product 图 / shear 补集；
匹配表相等引理已证）。 -/
def GridTiles220Supply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) →
    RegularGrid220 p q r X →
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-- 两分案供给 ⇒ 220 字段（pureFreeResidual 形）。 -/
theorem pureFreeResidual_of_grid_supplies
    (hder : GridDerivation220Supply) (htiles : GridTiles220Supply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  rcases hder hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres with
    hgrid | htiles'
  · exact htiles hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hgrid
  · exact htiles'

/-- 对型 `{0,1}` 出现（同低位真对顶差型）。 -/
def PairType01 (X : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
    lowR x = lowR x' ∧ SquareBatch2B.topDiffSet x x' = {0, 1}

/-- 对型 `{0,2}` 出现。 -/
def PairType02 (X : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
    lowR x = lowR x' ∧ SquareBatch2B.topDiffSet x x' = {0, 2}

/-- 对型 `{1,2}` 出现。 -/
def PairType12 (X : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
    lowR x = lowR x' ∧ SquareBatch2B.topDiffSet x x' = {1, 2}

/-- 三重顶型出现。 -/
def TripleType (X : Finset (Sq p q r)) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
    lowR x = lowR x' ∧ topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
    topR x ≠ topR x'

/-- **221 分案供给（本体，未证）**：全剥离正中心纯顶-free 下
按顶型分案——三重型排除（§1）、恰一对型显式铺砌（§2）、
恰二对型否决（§§3–5，算术核心已证）、三对型排除（§1）、
无对型排除（§1 单点立方投影）。 -/
def Peeled221CaseSupply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    LineUnion (centerCube Y) → 0 < (centerCube Y).card →
    (TripleType X → False) ∧
    (((PairType01 X ∧ ¬ PairType02 X ∧ ¬ PairType12 X) ∨
      (¬ PairType01 X ∧ PairType02 X ∧ ¬ PairType12 X) ∨
      (¬ PairType01 X ∧ ¬ PairType02 X ∧ PairType12 X)) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∧
    (((PairType01 X ∧ PairType02 X ∧ ¬ PairType12 X) ∨
      (PairType01 X ∧ ¬ PairType02 X ∧ PairType12 X) ∨
      (¬ PairType01 X ∧ PairType02 X ∧ PairType12 X)) → False) ∧
    ((PairType01 X ∧ PairType02 X ∧ PairType12 X) → False) ∧
    ((¬ PairType01 X ∧ ¬ PairType02 X ∧ ¬ PairType12 X) → False)

/-- 分案供给 ⇒ 221 字段（pureFreePeeled 形）。 -/
theorem pureFreePeeled_of_case_supply (hsup : Peeled221CaseSupply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    (hpeel : LineUnion (centerCube Y))
    (hcenter : 0 < (centerCube Y).card) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨htriple, hone, htwo, hthree, hnone⟩ :=
    hsup hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hpeel hcenter
  by_cases ht : TripleType X
  · exact absurd ht htriple
  by_cases h01 : PairType01 X <;> by_cases h02 : PairType02 X <;>
    by_cases h12 : PairType12 X
  · exact absurd ⟨h01, h02, h12⟩ hthree
  · exact absurd (Or.inl ⟨h01, h02, h12⟩) htwo
  · exact absurd (Or.inr (Or.inl ⟨h01, h02, h12⟩)) htwo
  · exact hone (Or.inl ⟨h01, h02, h12⟩)
  · exact absurd (Or.inr (Or.inr ⟨h01, h02, h12⟩)) htwo
  · exact hone (Or.inr (Or.inl ⟨h01, h02, h12⟩))
  · exact hone (Or.inr (Or.inr ⟨h01, h02, h12⟩))
  · exact absurd ⟨h01, h02, h12⟩ hnone

/-! ## 7. 219 平面匹配结构

219 §1：同低位对型恰二元、三对型不全出现 ⇒ 每立方平面匹配
（公共轴顶位单射、另一轴顶位恒定）。投影不可能（§2–3）登记为
`Planar219Supply`。 -/

/-- 平面匹配立方：某轴顶位单射，另两轴之一顶位恒定。 -/
def PlanarCube (C : Finset (Sq p q r)) : Prop :=
  ((∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → topP x ≠ topP x') ∧
    ((∀ x ∈ C, ∀ x' ∈ C, topQ x = topQ x') ∨
      (∀ x ∈ C, ∀ x' ∈ C, topR x = topR x'))) ∨
  ((∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → topQ x ≠ topQ x') ∧
    ((∀ x ∈ C, ∀ x' ∈ C, topP x = topP x') ∨
      (∀ x ∈ C, ∀ x' ∈ C, topR x = topR x'))) ∨
  ((∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → topR x ≠ topR x') ∧
    ((∀ x ∈ C, ∀ x' ∈ C, topP x = topP x') ∨
      (∀ x ∈ C, ∀ x' ∈ C, topQ x = topQ x')))

/-- 平面匹配组合核心：对型恰二元且 `{g,h}` 型缺席 ⇒ `f` 单射、
`g` 或 `h` 恒定。 -/
theorem planar_of_absent {ι : Type*} {C : Finset ι} {f g h : ι → ℕ}
    (htype : ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' →
      (f x ≠ f x' ∧ g x ≠ g x' ∧ h x = h x') ∨
      (f x ≠ f x' ∧ h x ≠ h x' ∧ g x = g x') ∨
      (g x ≠ g x' ∧ h x ≠ h x' ∧ f x = f x'))
    (habsent : ¬ ∃ x ∈ C, ∃ x' ∈ C,
      g x ≠ g x' ∧ h x ≠ h x' ∧ f x = f x') :
    (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → f x ≠ f x') ∧
      ((∀ x ∈ C, ∀ x' ∈ C, g x = g x') ∨
        (∀ x ∈ C, ∀ x' ∈ C, h x = h x')) := by
  constructor
  · intro x hx x' hx' hne
    rcases htype x hx x' hx' hne with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ |
      ⟨h1, h2, h3⟩
    · exact h1
    · exact h1
    · exact absurd ⟨x, hx, x', hx', h1, h2, h3⟩ habsent
  · by_cases hg : ∀ x ∈ C, ∀ x' ∈ C, g x = g x'
    · exact Or.inl hg
    · right
      push_neg at hg
      obtain ⟨x, hx, x', hx', hgxx⟩ := hg
      have hxx' : x ≠ x' := fun e => hgxx (by rw [e])
      have hheq : h x = h x' := by
        rcases htype x hx x' hx' hxx' with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ |
          ⟨h1, h2, h3⟩
        · exact h3
        · exact absurd h3 hgxx
        · exact absurd ⟨x, hx, x', hx', h1, h2, h3⟩ habsent
      have hconst : ∀ z ∈ C, h z = h x := by
        intro z hz
        by_contra hne
        have hgz : g z = g x := by
          have hzx : z ≠ x := fun e => hne (by rw [e])
          rcases htype z hz x hx hzx with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ |
            ⟨h1, h2, h3⟩
          · exact absurd h3 hne
          · exact h3
          · exact absurd ⟨z, hz, x, hx, h1, h2, h3⟩ habsent
        have hgz' : g z = g x' := by
          have hzx' : z ≠ x' := fun e => hne (by rw [e]; exact hheq.symm)
          rcases htype z hz x' hx' hzx' with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ |
            ⟨h1, h2, h3⟩
          · exact absurd (h3.trans hheq.symm) hne
          · exact h3
          · exact absurd ⟨z, hz, x', hx', h1, h2, h3⟩ habsent
        exact hgxx (hgz.symm.trans hgz')
      intro z hz z' hz'
      rw [hconst z hz, hconst z' hz']

/-- 顶差型基数二 ⇒ 恰两轴顶位不同。 -/
theorem topDiff_cases_of_card_two {x x' : Sq p q r}
    (h : (SquareBatch2B.topDiffSet x x').card = 2) :
    (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
    (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
    (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x') := by
  by_cases hP : topP x = topP x' <;> by_cases hQ : topQ x = topQ x' <;>
    by_cases hR : topR x = topR x'
  all_goals first
    | exact Or.inl ⟨hP, hQ, hR⟩
    | exact Or.inr (Or.inl ⟨hP, hR, hQ⟩)
    | exact Or.inr (Or.inr ⟨hQ, hR, hP⟩)
    | (exfalso
       have hset : SquareBatch2B.topDiffSet x x' = ∅ ∨
           SquareBatch2B.topDiffSet x x' = {0} ∨
           SquareBatch2B.topDiffSet x x' = {1} ∨
           SquareBatch2B.topDiffSet x x' = {2} ∨
           SquareBatch2B.topDiffSet x x' = {0, 1, 2} := by
         first
           | (left; solve | ext i; fin_cases i <;>
               simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
           | (right; left; solve | ext i; fin_cases i <;>
               simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
           | (right; right; left; solve | ext i; fin_cases i <;>
               simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
           | (right; right; right; left; solve | ext i; fin_cases i <;>
               simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
           | (right; right; right; right; solve | ext i; fin_cases i <;>
               simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR])
       rcases hset with hset | hset | hset | hset | hset <;>
         rw [hset] at h <;> simp at h)

/-- **219 §1 平面匹配导出**：同低位对型恰二元 + 三对型不全
⇒ 每保留立方平面匹配。 -/
theorem planarCube_cube_of_pair_types {X : Finset (Sq p q r)}
    (htype : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → lowP x = lowP x' →
      lowQ x = lowQ x' → lowR x = lowR x' →
      (SquareBatch2B.topDiffSet x x').card = 2)
    (hnotall : ¬ (PairType01 X ∧ PairType02 X ∧ PairType12 X))
    (a b c : ℕ) :
    PlanarCube (cube X a b c) := by
  have htypeC : ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
      (topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧ topR x = topR x') ∨
      (topP x ≠ topP x' ∧ topR x ≠ topR x' ∧ topQ x = topQ x') ∨
      (topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧ topP x = topP x') := by
    intro x hx x' hx' hne
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    exact topDiff_cases_of_card_two
      (htype x hxX x' hx'X hne (by rw [hx1, hx'1]) (by rw [hx2, hx'2])
        (by rw [hx3, hx'3]))
  have hPplanar : ¬ PairType12 X → PlanarCube (cube X a b c) := by
    intro habsent
    left
    apply planar_of_absent htypeC
    rintro ⟨x, hx, x', hx', hQ, hR, hP⟩
    apply habsent
    obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
    obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
    refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
      by rw [hx3, hx'3], ?_⟩
    ext i
    fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]
  have hQplanar : ¬ PairType02 X → PlanarCube (cube X a b c) := by
    intro habsent
    right; left
    apply planar_of_absent (f := topQ) (g := topP) (h := topR) _ _
    · intro x hx x' hx' hne
      rcases htypeC x hx x' hx' hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · rintro ⟨x, hx, x', hx', hP, hR, hQ⟩
      apply habsent
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]
  have hRplanar : ¬ PairType01 X → PlanarCube (cube X a b c) := by
    intro habsent
    right; right
    apply planar_of_absent (f := topR) (g := topP) (h := topQ) _ _
    · intro x hx x' hx' hne
      rcases htypeC x hx x' hx' hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h2, h1, h3⟩
      · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · rintro ⟨x, hx, x', hx', hP, hQ, hR⟩
      apply habsent
      obtain ⟨hxX, hx1, hx2, hx3⟩ := mem_filter.mp hx
      obtain ⟨hx'X, hx'1, hx'2, hx'3⟩ := mem_filter.mp hx'
      refine ⟨x, hxX, x', hx'X, by rw [hx1, hx'1], by rw [hx2, hx'2],
        by rw [hx3, hx'3], ?_⟩
      ext i
      fin_cases i <;> simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]
  by_cases h01 : PairType01 X <;> by_cases h02 : PairType02 X <;>
    by_cases h12 : PairType12 X
  · exact absurd ⟨h01, h02, h12⟩ hnotall
  · exact hPplanar h12
  · exact hQplanar h02
  · exact hPplanar h12
  · exact hRplanar h01
  · exact hPplanar h12
  · exact hQplanar h02
  · exact hPplanar h12

/-- **219 投影供给（§2–3 本体，未证）**：无中心纯顶-free +
每立方平面匹配（§1 已证导出）⇒ 不可能。纸面内容 = 臂投影
模态支撑、标量 Fourier 方程、单点立方耦合分量。 -/
def Planar219Supply : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)}, IsSpectralPair X Y →
    FullPrimPair X → FullLowStar Y → (centerCube Y).card = 0 →
    ¬ PureTopP X → ¬ PureTopQ X → ¬ PureTopR X →
    (∀ a b c : ℕ, PlanarCube (cube X a b c)) → False

/-- 平面供给 ⇒ 219 字段（pureFreeCenterless 形；型输入由 2B
已证引理供给，三重型与无中心矛盾）。 -/
theorem pureFreeCenterless_of_planar_supply (hsup : Planar219Supply)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hcenter : (centerCube Y).card = 0)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X) :
    False := by
  apply hsup hp hq hr hpq hpr hqr hs hX hY hcenter hnoP hnoQ hnoR
  intro a b c
  apply planarCube_cube_of_pair_types _ _ a b c
  · intro x hx x' hx' hne h1 h2 h3
    rcases SquareBatch2B.pureFree_card_two_or_triple hp hq hr hpq hpr
        hqr hs hY hnoP hnoQ hnoR hx hx' hne h1 h2 h3 with
      h | ⟨ht1, ht2, ht3⟩
    · exact h
    · exfalso
      obtain ⟨-, -, -, -, hcent⟩ := SquareBatch2B.triple_mask_data
        hp hq hr hpq hpr hqr hs hY hx hx' h1 h2 h3 ht1 ht2 ht3
      rw [SquareBatch2B.centerCount_image_ePt, hcenter] at hcent
      have hpos : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
        SquareBatch2B.aCount_pos_sq hp hq hr hY 0
      omega
  · rintro ⟨h01, h02, h12⟩
    exact SquareBatch2B.centerless_not_all_pair_types hp hq hr hpq hpr
      hqr hs hY hcenter h01 h02 h12

/-! ## 8. 含 2 真调用例与验收 -/

/-- 例一（含 2）：`Sq 2 3 5` 周期例商基数 1，真经无条件
整周期出口得两岸铺砌。 -/
theorem example_period_quot_card_one_235 :
    SquareMissing.TilesG exPerX ∧ SquareMissing.TilesG exPerY := by
  apply tiles_both_of_periodP_quot_card_eq_one (p := 2) (q := 3)
    (r := 5) (by decide) exPer_spectral exPer_nonempty exPer_period
  have himg : exPerX.image quotP =
      {(0 : ZMod 2 × ZMod (3 ^ 2) × ZMod (5 ^ 2))} := by
    apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    constructor
    · exact ⟨quotP ((0, 0, 0) : Sq 2 3 5),
        mem_image.mpr ⟨(0, 0, 0), by
          unfold exPerX
          exact mem_product.mpr ⟨mem_image.mpr ⟨0, by decide, by simp⟩,
            mem_product.mpr ⟨mem_singleton_self 0,
              mem_singleton_self 0⟩⟩,
          rfl⟩⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hy2, hylow⟩ := SquareBatch2A.exPerX_mem hy
      unfold quotP
      rw [hylow]
      simp [hy2]
  rw [himg]
  simp

/-- 例二：中位引理具体调用（`D = 3`，一表加性、余表为零，
不交且混合对比全同）。 -/
theorem example_median_3 :
    ∀ d : Fin 3, ∃ α : Fin 2 → ℤ, ∃ β : Fin 2 → ℤ,
      ∀ e f, (if d = 0 then (e.val : ℤ) + (f.val : ℤ) else 0) =
        α e + β f := by
  apply additive_of_disjoint_tables (D := 3) (E := 2) (F := 2)
    (by norm_num)
  · intro d e f
    by_cases hd : d = 0
    · rw [if_pos hd]
      positivity
    · rw [if_neg hd]
  · intro e f d d' hne
    by_cases hd : d = 0
    · right
      have hd' : d' ≠ 0 := fun e => hne (by rw [hd, e])
      simp [hd']
    · left
      simp [hd]
  · intro d d' e e' f f'
    by_cases hd : d = 0 <;> by_cases hd' : d' = 0 <;>
      simp [hd, hd'] <;> ring

/-- 例三（含 2）：商环境 `G122 2 3 5` 单点固定岸的公共补集
真经基数 1 子情形。 -/
theorem example_common122_card_one_235 :
    ∃ C' : Set (G122 2 3 5),
      ∀ Y' : Finset (G122 2 3 5),
        IsSpectralPair ({(0, 0, 0)} : Finset (G122 2 3 5)) Y' →
          SquareMissing.TilesWith Y' C' :=
  exists_common_complement122_of_card_eq_one (by simp)

#check @CommonComplement122
#check @tiles_both_of_periodP_common
#check @periodCarry_of_common
#check @periodExit216_of_common_family
#check @common122_of_oddSupply
#check @BinaryCommonComplementSupply'
#check @binaryEndpoint'_of_binaryCommon
#check @periodCarry_of_odd_binary_supplies
#check @periodExit216_of_odd_binary_supplies
#check @tiles_both_of_periodP_quot_card_eq_one
#check @additive_of_disjoint_tables
#check @constant_of_diff_constant
#check @residual218_pureTop_odd_axes
#check @Residual218MedianSupply
#check @residual218Supply_of_median_binary
#check @tiles_both_of_residual218_median_common
#check @planarCube_cube_of_pair_types
#check @Planar219Supply
#check @pureFreeCenterless_of_planar_supply
#check @eq_of_matching_additive_diff
#check @two_type_common_smallest_veto
#check @pureFreeResidual_of_grid_supplies
#check @pureFreePeeled_of_case_supply
#check @example_period_quot_card_one_235
#check @example_median_3
#check @example_common122_card_one_235

#print axioms tiles_both_of_periodP_common
#print axioms periodCarry_of_common
#print axioms periodExit216_of_common_family
#print axioms common122_of_oddSupply
#print axioms binaryEndpoint'_of_binaryCommon
#print axioms periodCarry_of_odd_binary_supplies
#print axioms periodExit216_of_odd_binary_supplies
#print axioms tiles_both_of_periodP_quot_card_eq_one
#print axioms tiles_both_of_periodP_quot_card_eq_group
#print axioms additive_of_disjoint_tables
#print axioms constant_of_diff_constant
#print axioms residual218_pureTop_odd_axes
#print axioms residual218Supply_of_median_binary
#print axioms tiles_both_of_residual218_median_common
#print axioms planarCube_cube_of_pair_types
#print axioms pureFreeCenterless_of_planar_supply
#print axioms eq_of_matching_additive_diff
#print axioms two_type_common_smallest_veto
#print axioms pureFreeResidual_of_grid_supplies
#print axioms pureFreePeeled_of_case_supply
#print axioms example_period_quot_card_one_235
#print axioms example_median_3
#print axioms example_common122_card_one_235

end PaqBRC.SquareBatch4C
