module

public import PaqBRC.SquareBatch72A1

@[expose] public section

/-!
# 三平方 batch73 项 A1：actual h45 之后五接口还真缺什么

派单 batch73 A1：note202/207 与 note222 forward
`h23/h32/hquota/horEven/horOdd` actual source/selector
supply，consume true common CM/OR bridge；无
aligned68 假设，不以假设 CM 代替缺失 weighted
source；判定 actual h45 后这些接口还真缺什么，
能证的真证、缺的给最小卡点。

## 判定（先行，逐条在下文真证或精确登记）

actual h45（B2–B4 线：`WeightedFamily45 m (q*r) Fam`
⇒ 每 member CM + common profile + common
`compD68 ε` OR/TilesWith；本文件以 original
`h45` 签名逐字为显式输入消费，不冒充已集成）
只消费**已供给的** weighted family。它不供给
family 本身。逐接口：

* `horEven`：h45 路线缺恰两件输入，且二者皆
  **必要**（§2 iff 真证）：(i) unit atom ⟺ `S`
  有 full binary fibre；无 full fibre 时一切
  lift atom `≤ 1/2`，平移造不出 unit（§1）。
  (ii) 每片基数 `qr` ⟺ `hquota`（§3 iff：
  quota 与片基数全等价，不是更弱的界）。
  两件齐备时 §4 真证 common ε + 每片
  OR/TilesWith/CM（h45 原签名 + quota 原签名
  消费，CM 经 TilesWith + 72A1 `cm_of_tilesH72`
  真得，非假设）。缺任一件，h45 无从启动：
  这是最小卡点，不是 aligned 问题。
* `horOdd`：缩放 weight `2 • liftWeight70` 后
  total 恰 `qr`，且 `qr` 奇 ⇒ singleton fibre
  **自动存在**（§1 奇基数真证），unit atom
  不再缺。真缺恰两件（§5 iff 真证）：
  (i) 每 mate 投影无碰撞 `(projH Y).card = qr`；
  (ii) cross-tag switch 方程（两片 Gram 各自
  为零，70B1 iff 真消费）。两件齐备 ⇒
  weighted family 真构造 ⇒ h45 给 common ε
  OR/TilesWith/CM。真谱只给两片 Gram 相等，
  不给各自为零——switch 是本体残余。
* `hquota`：与「每 mate 每片基数恰 `qr`」
  等价（§3），h45 不供给它（family member
  基数是 h45 的**输入**条款）。actual quota
  来源（binary quota 本体）仍缺；72A1 的
  actual-CM-source 子类以等号真证于子类。
* `h23/h32`：h45 完全不供给 fold 岸 `A₀`
  的存在。且基数 3 的 fold 岸**不可能**是
  `qr=6` weighted family 的 member（§6 真证），
  故 h45 路线对 `|A₀|=3` 分支原理上无话可说；
  `|A₀|=6` 分支亦需先有 actual source。
  72A1 已证：一旦 `A₀` 供给，common D/CM/
  reflected sel 全真。残余 = odd singleton
  common fold 来源本体（note202/207 的
  top-line/period/cut 三分供给），与 h45 无关。
* note202/207 selector：72A1 §3 已真证
  proper slice actual CM + cardinal + common
  reflected 包；207 §F 指出 p-once mixed
  terminal 只需 coindex、不需 h45。本文件
  §6 登记：202 三分（cut / top-line / period）
  的 actual 供给仍是上游缺失，h45 不替代它；
  period 分支一旦供给，common complement
  由 72A1 CM-source 桥真得（§6 period 形
  真证：全片相等 + 一片 actual CM 源 ⇒
  common ε 服务一切 mate 一切片）。

## 定义对照

`WeightedFamily45/liftWeight70/embedH70` 沿
70B1；`Red/sliceH/projH` 沿 64B1；
`OR68/compD68` 沿 68A1/68B1；`CM65/sel65`
沿 65A1；`horEven_of_cm_source72/
cm_of_tilesH72/note222_forward72` 沿 72A1；
`Hgram/binary_same_tag65/binary_cross_tag65`
沿 65B1。本文件新定义仅 §1 `fibreCard73`
（binary fibre 计数，显式集合定义）与 §5
缩放 weight 的内联表达式；无新 supply Prop，
一切缺失输入以定理签名显式假设呈现。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch73A1

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch65B1
open PaqBRC.SquareBatch67B1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch69A1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch72A1

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §1 binary fibre 计数与 unit atom 的精确来源 -/

/-- `S` 在横向标签 `ξ` 上的 binary fibre 基数
（0、1 或 2）。显式集合定义，非 supply 打包。 -/
noncomputable def fibreCard73 (S : Finset (Red q r 2))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) : ℕ :=
  (S.filter (fun s => (s.1, s.2.1) = ξ)).card

theorem fibreCard73_le_two (S : Finset (Red q r 2))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    fibreCard73 S ξ ≤ 2 := by
  classical
  unfold fibreCard73
  have hsub : S.filter (fun s => (s.1, s.2.1) = ξ) ⊆
      {(ξ.1, ξ.2, (0 : ZMod 2)), (ξ.1, ξ.2, (1 : ZMod 2))} := by
    intro s hs
    obtain ⟨-, hsH⟩ := Finset.mem_filter.mp hs
    have hs1 : s.1 = ξ.1 := congrArg Prod.fst hsH
    have hs2 : s.2.1 = ξ.2 := congrArg Prod.snd hsH
    have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases s.2.2 with h2 | h2
    · exact Or.inl (Prod.ext hs1 (Prod.ext hs2 h2))
    · exact Or.inr (Prod.ext hs1 (Prod.ext hs2 h2))
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  simp

/-- lift weight 即 fibre 计数 `/2`（70B1 原义展开）。 -/
theorem liftWeight70_eq_fibre73 (S : Finset (Red q r 2))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    liftWeight70 S ξ = (fibreCard73 S ξ : ℚ) / 2 := rfl

/-- **unit atom ⟺ full binary fibre**（必要且充分）：
lift atom 为 1 当且仅当两 tag 皆在 `S`。故
horEven 的 h45 路线中 unit atom 不是技术细节：
无 full fibre 则无 unit atom，平移亦然（平移
只是换标签，§2 消费）。 -/
theorem liftWeight70_eq_one_iff73 {S : Finset (Red q r 2)}
    {ξ : ZMod (q ^ 2) × ZMod (r ^ 2)} :
    liftWeight70 S ξ = 1 ↔
      (ξ.1, ξ.2, (0 : ZMod 2)) ∈ S ∧
        (ξ.1, ξ.2, (1 : ZMod 2)) ∈ S := by
  classical
  constructor
  · intro h
    have hcard : fibreCard73 S ξ = 2 := by
      rw [liftWeight70_eq_fibre73] at h
      have : (fibreCard73 S ξ : ℚ) = 2 := by linarith
      exact_mod_cast this
    have hsub : S.filter (fun s => (s.1, s.2.1) = ξ) ⊆
        {(ξ.1, ξ.2, (0 : ZMod 2)),
          (ξ.1, ξ.2, (1 : ZMod 2))} := by
      intro s hs
      obtain ⟨-, hsH⟩ := Finset.mem_filter.mp hs
      have hs1 : s.1 = ξ.1 := congrArg Prod.fst hsH
      have hs2 : s.2.1 = ξ.2 := congrArg Prod.snd hsH
      have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases s.2.2 with h2 | h2
      · exact Or.inl (Prod.ext hs1 (Prod.ext hs2 h2))
      · exact Or.inr (Prod.ext hs1 (Prod.ext hs2 h2))
    have hne : (ξ.1, ξ.2, (0 : ZMod 2)) ≠
        (ξ.1, ξ.2, (1 : ZMod 2)) := by
      intro hh
      have := congrArg (fun s : Red q r 2 => s.2.2) hh
      simp at this
    have hpaircard :
        ({(ξ.1, ξ.2, (0 : ZMod 2)),
          (ξ.1, ξ.2, (1 : ZMod 2))} :
          Finset (Red q r 2)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]),
        Finset.card_singleton]
    have heq : S.filter (fun s => (s.1, s.2.1) = ξ) =
        {(ξ.1, ξ.2, (0 : ZMod 2)),
          (ξ.1, ξ.2, (1 : ZMod 2))} :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [hpaircard]; exact le_of_eq hcard.symm)
    constructor
    · have : (ξ.1, ξ.2, (0 : ZMod 2)) ∈
          S.filter (fun s => (s.1, s.2.1) = ξ) := by
        rw [heq]; simp
      exact (Finset.mem_filter.mp this).1
    · have : (ξ.1, ξ.2, (1 : ZMod 2)) ∈
          S.filter (fun s => (s.1, s.2.1) = ξ) := by
        rw [heq]; simp
      exact (Finset.mem_filter.mp this).1
  · rintro ⟨h0, h1⟩
    exact liftWeight70_eq_one_of_full_fibre70 h0 h1

/-- 无 full fibre ⇒ 一切 lift atom `≤ 1/2`：
horEven 一般形（无 full fibre 假设）中
translated lift weight 永不满足
`WeightedFamily45` 的 unit-origin 条款。 -/
theorem liftWeight70_le_half_of_no_full73
    {S : Finset (Red q r 2)}
    (hno : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      ¬ ((ξ.1, ξ.2, (0 : ZMod 2)) ∈ S ∧
        (ξ.1, ξ.2, (1 : ZMod 2)) ∈ S))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    liftWeight70 S ξ ≤ 1 / 2 := by
  have hle := fibreCard73_le_two S ξ
  have hne : fibreCard73 S ξ ≠ 2 := by
    intro h2
    have h1 : liftWeight70 S ξ = 1 := by
      rw [liftWeight70_eq_fibre73, h2]; norm_num
    exact hno ξ (liftWeight70_eq_one_iff73.mp h1)
  have h1 : fibreCard73 S ξ ≤ 1 := by omega
  rw [liftWeight70_eq_fibre73]
  have : (fibreCard73 S ξ : ℚ) ≤ 1 := by exact_mod_cast h1
  linarith

/-- fibre 计数总和 = `|S|`。 -/
theorem sum_fibreCard73 (S : Finset (Red q r 2)) :
    ∑ ξ, fibreCard73 S ξ = S.card := by
  classical
  unfold fibreCard73
  exact (Finset.card_eq_sum_card_fiberwise
    (s := S) (t := Finset.univ)
    (f := fun s => (s.1, s.2.1))
    (fun s _ => Finset.mem_univ _)).symm

/-- **奇基数 ⇒ singleton fibre 自动存在**：
`|S|` 奇时某 fibre 恰 1 点（否则每 fibre
0 或 2、总和偶）。这是 horOdd 缩放 weight
unit atom 的 actual 来源——与 horEven 不同，
不需额外假设（§5 消费）。 -/
theorem exists_singleton_fibre73 {S : Finset (Red q r 2)}
    (hodd : Odd S.card) :
    ∃ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      fibreCard73 S ξ = 1 := by
  classical
  by_contra hno
  have hne : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      fibreCard73 S ξ ≠ 1 :=
    fun ξ h => hno ⟨ξ, h⟩
  have hmod : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      fibreCard73 S ξ % 2 = 0 := by
    intro ξ
    have hle := fibreCard73_le_two S ξ
    have h1 := hne ξ
    omega
  have hsum_mod : (∑ ξ, fibreCard73 S ξ) % 2 = 0 := by
    rw [Finset.sum_nat_mod]
    simp [hmod]
  rw [sum_fibreCard73] at hsum_mod
  obtain ⟨k, hk⟩ := hodd
  omega

/-- singleton fibre ⇒ 缩放 weight 在该标签为
unit atom：`2 • liftWeight70` 在 fibre 1 处
恰为 1。 -/
theorem two_mul_liftWeight70_eq_one73
    {S : Finset (Red q r 2)}
    {ξ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (h : fibreCard73 S ξ = 1) :
    2 * liftWeight70 S ξ = 1 := by
  rw [liftWeight70_eq_fibre73, h]; norm_num

/-! ## §2 horEven 的 h45 路线：缺失输入恰两件（iff） -/

/-- **horEven weighted family 供给 iff**：translated
lift weight 在一切 mate 一切片上构成 exact
`WeightedFamily45 (q*r)` **当且仅当**
(i) `h₀` 处 full binary fibre（unit atom 来源），且
(ii) 每 mate 每片基数恰 `q*r`（quota 等价形，§3）。
故 actual h45 之后 horEven 真缺的恰是这两件
actual 输入；h45 本身一件都不供给（member 基数
与 unit origin 都是它的输入条款）。无 mate 时
(ii) 空真、family 空，iff 仍逐字成立。 -/
theorem weightedFamily45_slices_iff73
    {S : Finset (Red q r 2)} (hScard : S.card = 2 * q * r)
    {h₀ : ZMod (q ^ 2) × ZMod (r ^ 2)} :
    WeightedFamily45 (fun ξ => liftWeight70 S (ξ + h₀))
        (q * r)
        {Z | ∃ Y : Finset (Red q r 2), IsSpectralPair S Y ∧
          ∃ j : ZMod 2, Z = sliceH Y j} ↔
      ((h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) ∧
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  constructor
  · intro hFam
    constructor
    · have hunit : liftWeight70 S h₀ = 1 := by
        have h := hFam.2.1
        simpa using h
      exact liftWeight70_eq_one_iff73.mp hunit
    · intro Y hY j
      exact (hFam.2.2.2 _ ⟨Y, hY, j, rfl⟩).1
  · rintro ⟨⟨h0, h1⟩, hcard⟩
    exact weightedFamily45_all_slices70 hScard h0 h1
      (fun Y hY j => le_of_eq (hcard Y hY j))

/-- **无 full fibre ⇒ horEven 的 lift-weight family
不存在**（任一平移标签）：`S` 无 full binary
fibre 时，对一切 `h₀`，translated lift weight
不满足 unit-origin 条款，故不是
`WeightedFamily45`。这是 horEven 一般形在
h45 路线上的最小卡点（actual source 须另行
供给，如 72A1 CM-source 子类或 202 period/cut
分支），不以假设 CM 代替。 -/
theorem not_weightedFamily45_slices_of_no_full73
    {S : Finset (Red q r 2)}
    (hno : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      ¬ ((ξ.1, ξ.2, (0 : ZMod 2)) ∈ S ∧
        (ξ.1, ξ.2, (1 : ZMod 2)) ∈ S))
    (h₀ : ZMod (q ^ 2) × ZMod (r ^ 2))
    (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))) :
    ¬ WeightedFamily45 (fun ξ => liftWeight70 S (ξ + h₀))
        (q * r) Fam := by
  intro hFam
  have hunit : liftWeight70 S h₀ = 1 := by
    have h := hFam.2.1
    simpa using h
  exact hno h₀ (liftWeight70_eq_one_iff73.mp hunit)

/-! ## §3 hquota ⟺ 片基数全等（quota 不是弱界） -/

/-- **`hquota` 等价形**：固定 even `S`，mate 岸
quota（每片 `≤ q*r`）当且仅当每 mate 每片基数
恰 `q*r`。故 h45 路线所需的 member 基数条款
与 quota 同强；actual h45 不供给它。 -/
theorem quota_iff_slice_card_eq73
    {S : Finset (Red q r 2)} (hScard : S.card = 2 * q * r) :
    (∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r) ↔
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  constructor
  · intro hquota Y hY j
    exact slice_card_eq_qr_of_quotaY67 hY hScard
      (hquota Y hY) j
  · intro hcard Y hY j
    exact le_of_eq (hcard Y hY j)

/-- original `hquota` 签名（逐字）⇒ 每 even `S`
每 mate 每片基数恰 `q*r`：quota 的实际内容
即片基数全等，登记于此供 §4/§7 消费。 -/
theorem slice_card_eq_of_hquota73
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hScard : S.card = 2 * q * r)
    {Y : Finset (Red q r 2)} (hY : IsSpectralPair S Y)
    (j : ZMod 2) :
    (sliceH Y j).card = q * r :=
  slice_card_eq_qr_of_quotaY67 hY hScard
    (hquota S hS hScard Y hY) j

/-! ## §4 horEven full-fibre 子类：h45 + quota 真消费升级 -/

/-- **horEven full-fibre 子类（batch73 升级形）**：
original `h45` + original `hquota`（逐字保留）
⇒ 有 full binary fibre 的 even `S` 存在 common
`ε`（只依赖 `S` 的 actual weighted family），
一切 mate 一切片 OR + TilesWith 于同一
`compD68 ε`、每片 actual CM（TilesWith 经
72A1 `cm_of_tilesH72` 真得，非假设）、片基数
恰 `q*r`。无 full fibre / 无 quota 时本定理
不启动——§2/§3 已证二者对 h45 路线必要。 -/
theorem horEven_fullFibre73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    (h45 : ∀ (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
      (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))),
      WeightedFamily45 m (q * r) Fam →
      ∃ εq εr : Bool, ∀ Z ∈ Fam,
        OR68 Z (compD68 (q := q) (r := r) εq εr))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ h₀ : ZMod (q ^ 2) × ZMod (r ^ 2),
        (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
              (compD68 (q := q) (r := r) εq εr) ∧
            TilesWith (sliceH Y j)
              ↑(compD68 (q := q) (r := r) εq εr) ∧
            CM65 ((sliceH Y j).image embedH70) ∧
            (sliceH Y j).card = q * r := by
  intro S hS hScard hfull
  obtain ⟨εq, εr, hε⟩ :=
    horEven_fullFibre70 h45 hquota S hS hScard hfull
  refine ⟨εq, εr, fun Y hY j => ?_⟩
  have hOR := hε Y hY j
  have hcard : (sliceH Y j).card = q * r :=
    slice_card_eq_of_hquota73 hquota hS hScard hY j
  have htiles : TilesWith (sliceH Y j)
      ↑(compD68 (q := q) (r := r) εq εr) :=
    tilesWith_compD68_of_or69 hcard hOR
  exact ⟨hOR, htiles,
    cm_of_tilesH72 hq hr hqr htiles, hcard⟩

/-! ## §5 horOdd 的 h45 路线：unit 自动，switch + 无碰撞恰缺 -/

/-- 平移 weight 的 `m̂` 只多单位模相位（70B1
translate 步的消失等价形，逐字复用其相位计算）。 -/
theorem mhat_translate73
    (w : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
    (h₀ d : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    (∑ ξ, ((w (ξ + h₀) : ℚ) : ℂ) *
        CRTBridge.productChar₂ ξ d) =
      star (CRTBridge.productChar₂ h₀ d) *
        ∑ η, ((w η : ℚ) : ℂ) *
          CRTBridge.productChar₂ η d := by
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight h₀)
    (fun η => star (CRTBridge.productChar₂ h₀ d) *
      (((w η : ℚ) : ℂ) * CRTBridge.productChar₂ η d))]
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [Equiv.coe_addRight]
  have hχ : CRTBridge.productChar₂ (ξ + h₀) d =
      CRTBridge.productChar₂ ξ d *
        CRTBridge.productChar₂ h₀ d := by
    unfold CRTBridge.productChar₂
    simp only [Prod.fst_add, Prod.snd_add, add_mul,
      AddChar.map_add_eq_mul]
    ring
  rw [hχ]
  have hnorm :
      star (CRTBridge.productChar₂ h₀ d) *
        CRTBridge.productChar₂ h₀ d = 1 := by
    apply star_mul_self_of_norm_one
    unfold CRTBridge.productChar₂
    rw [norm_mul]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hterm : star (CRTBridge.productChar₂ h₀ d) *
        (((w (ξ + h₀) : ℚ) : ℂ) *
          (CRTBridge.productChar₂ ξ d *
            CRTBridge.productChar₂ h₀ d)) =
      ((w (ξ + h₀) : ℚ) : ℂ) *
        CRTBridge.productChar₂ ξ d := by
    have hrw : star (CRTBridge.productChar₂ h₀ d) *
          (((w (ξ + h₀) : ℚ) : ℂ) *
            (CRTBridge.productChar₂ ξ d *
              CRTBridge.productChar₂ h₀ d)) =
        (((w (ξ + h₀) : ℚ) : ℂ) *
          CRTBridge.productChar₂ ξ d) *
          (star (CRTBridge.productChar₂ h₀ d) *
            CRTBridge.productChar₂ h₀ d) := by ring
    rw [hrw, hnorm, mul_one]
  exact hterm.symm

/-- 缩放 weight 的 `m̂` = lift `m̂` 的两倍。 -/
theorem mhat_two_mul_lift73 (S : Finset (Red q r 2))
    (d : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    (∑ ξ, ((2 * liftWeight70 S ξ : ℚ) : ℂ) *
        CRTBridge.productChar₂ ξ d) =
      2 * ∑ ξ, (liftWeight70 S ξ : ℂ) *
        CRTBridge.productChar₂ ξ d := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  push_cast
  ring

/-- **horOdd weighted family 供给 iff**：缩放
translated lift weight 在一切 mate 投影像上构成
exact `WeightedFamily45 (q*r)` **当且仅当**
(i) `h₀` 处 singleton fibre（unit atom；`q*r`
奇时 §1 保证某 `h₀` 自动满足），且
(ii) 每 mate 投影无碰撞 `(projH Y).card = q*r`，且
(iii) cross-tag switch 方程：异 tag 两点两片
Gram 各自为零。真谱只给两片 Gram **相等**
（65B1），(iii) 是 horOdd 本体残余；actual
h45 一件都不供给 (ii)/(iii)。 -/
theorem weightedFamily45_proj_iff73
    {S : Finset (Red q r 2)} (hScard : S.card = q * r)
    {h₀ : ZMod (q ^ 2) × ZMod (r ^ 2)} :
    WeightedFamily45
        (fun ξ => 2 * liftWeight70 S (ξ + h₀)) (q * r)
        {Z | ∃ Y : Finset (Red q r 2),
          IsSpectralPair S Y ∧ Z = projH Y} ↔
      fibreCard73 S h₀ = 1 ∧
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        (projH Y).card = q * r ∧
        ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → z.2.2 ≠ y.2.2 →
          Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1) = 0 ∧
            Hgram (sliceH S 1) (y.1, y.2.1)
              (z.1, z.2.1) = 0 := by
  constructor
  · intro hFam
    refine ⟨?_, fun Y hY => ⟨?_, ?_⟩⟩
    · have hunit : 2 * liftWeight70 S h₀ = 1 := by
        have h := hFam.2.1
        simpa using h
      rw [liftWeight70_eq_fibre73] at hunit
      have : (fibreCard73 S h₀ : ℚ) = 1 := by linarith
      exact_mod_cast this
    · exact (hFam.2.2.2 _ ⟨Y, hY, rfl⟩).1
    · intro y hy z hz hyz htag
      have hprojcard : (projH Y).card = q * r :=
        (hFam.2.2.2 _ ⟨Y, hY, rfl⟩).1
      have hYcard : Y.card = q * r := by
        rw [← hY.card_eq, hScard]
      have hinj := injOn_proj_of_card
        (Y := Y) (by rw [hprojcard, hYcard])
      have hHne : (z.1, z.2.1) ≠ (y.1, y.2.1) := by
        intro hH
        exact hyz (hinj hy hz hH.symm)
      have hvan := (hFam.2.2.2 _ ⟨Y, hY, rfl⟩).2
        (z.1, z.2.1)
        (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
        (y.1, y.2.1)
        (Finset.mem_image.mpr ⟨y, hy, rfl⟩) hHne
      beta_reduce at hvan
      have htr := mhat_translate73
        (fun ξ => 2 * liftWeight70 S ξ) h₀
        ((z.1, z.2.1) - (y.1, y.2.1))
      beta_reduce at htr
      rw [htr] at hvan
      have hχne : star (CRTBridge.productChar₂ h₀
          ((z.1, z.2.1) - (y.1, y.2.1))) ≠ 0 := by
        have hnorm : ‖CRTBridge.productChar₂ h₀
            ((z.1, z.2.1) - (y.1, y.2.1))‖ = 1 := by
          unfold CRTBridge.productChar₂
          rw [norm_mul]
          simp [ZMod.stdAddChar_apply, Circle.norm_coe]
        intro hstar
        have hzero : CRTBridge.productChar₂ h₀
            ((z.1, z.2.1) - (y.1, y.2.1)) = 0 := by
          simpa using hstar
        rw [hzero] at hnorm
        simp at hnorm
      have hvan2 : (∑ ξ,
            ((2 * liftWeight70 S ξ : ℚ) : ℂ) *
              CRTBridge.productChar₂ ξ
                ((z.1, z.2.1) - (y.1, y.2.1))) = 0 :=
        (mul_eq_zero.mp hvan).resolve_left hχne
      rw [mhat_two_mul_lift73] at hvan2
      have hvan3 : (∑ ξ, (liftWeight70 S ξ : ℂ) *
            CRTBridge.productChar₂ ξ
              ((z.1, z.2.1) - (y.1, y.2.1))) = 0 :=
        (mul_eq_zero.mp hvan2).resolve_left (by norm_num)
      exact (mhat_liftWeight70_cross_tag70 hY hy hz hyz
        htag).mp hvan3
  · rintro ⟨hfibre, hmate⟩
    apply weightedFamily45_translate70 h₀
      (m := fun ξ => 2 * liftWeight70 S ξ)
    · show 2 * liftWeight70 S h₀ = 1
      exact two_mul_liftWeight70_eq_one73 hfibre
    refine ⟨fun ξ => by
        have := liftWeight70_nonneg S ξ; positivity, ?_,
      fun Z hZ => ?_⟩
    · rw [← Finset.mul_sum, sum_liftWeight70, hScard]
      push_cast
      ring
    · obtain ⟨Y, hY, rfl⟩ := hZ
      obtain ⟨hprojcard, hswitch⟩ := hmate Y hY
      refine ⟨hprojcard, fun a ha a' ha' hne => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha'
      have hyz : y ≠ z := fun h => hne (by rw [h])
      rw [mhat_two_mul_lift73]
      have hvan : (∑ ξ, (liftWeight70 S ξ : ℂ) *
            CRTBridge.productChar₂ ξ
              ((y.1, y.2.1) - (z.1, z.2.1))) = 0 := by
        by_cases htag : y.2.2 = z.2.2
        · exact mhat_liftWeight70_same_tag70 hY hz hy
            (Ne.symm hyz) htag
        · exact (mhat_liftWeight70_cross_tag70 hY hz hy
            (Ne.symm hyz) htag).mpr
            (hswitch z hz y hy (Ne.symm hyz) htag)
      rw [hvan, mul_zero]

/-- **horOdd switch 子类（batch73 形）**：original
`h45`（逐字）+ 每 mate 投影无碰撞 + switch 方程
⇒ common `ε` 使每 mate 投影像 OR/TilesWith/CM、
基数 `q*r`。unit atom 由奇基数 singleton fibre
自动供给（§1），不需 full fibre 假设；缺的恰
是无碰撞与 switch 本体（§5 iff）。 -/
theorem horOdd_of_switch73 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h45 : ∀ (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
      (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))),
      WeightedFamily45 m (q * r) Fam →
      ∃ εq εr : Bool, ∀ Z ∈ Fam,
        OR68 Z (compD68 (q := q) (r := r) εq εr))
    {S : Finset (Red q r 2)} (hScard : S.card = q * r)
    (hmate : ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      (projH Y).card = q * r ∧
      ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → z.2.2 ≠ y.2.2 →
        Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1) = 0 ∧
          Hgram (sliceH S 1) (y.1, y.2.1)
            (z.1, z.2.1) = 0) :
    ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
      IsSpectralPair S Y →
        OR68 (projH Y)
            (compD68 (q := q) (r := r) εq εr) ∧
          TilesWith (projH Y)
            ↑(compD68 (q := q) (r := r) εq εr) ∧
          CM65 ((projH Y).image embedH70) ∧
          (projH Y).card = q * r := by
  have hodd : Odd S.card := by
    rw [hScard]
    exact (hq.odd_of_ne_two hq2).mul (hr.odd_of_ne_two hr2)
  obtain ⟨h₀, hfibre⟩ := exists_singleton_fibre73 hodd
  have hFam : WeightedFamily45
      (fun ξ => 2 * liftWeight70 S (ξ + h₀)) (q * r)
      {Z | ∃ Y : Finset (Red q r 2),
        IsSpectralPair S Y ∧ Z = projH Y} :=
    (weightedFamily45_proj_iff73 hScard).mpr
      ⟨hfibre, hmate⟩
  obtain ⟨εq, εr, hε⟩ := h45 _ _ hFam
  refine ⟨εq, εr, fun Y hY => ?_⟩
  have hOR := hε _ ⟨Y, hY, rfl⟩
  have hcard : (projH Y).card = q * r := (hmate Y hY).1
  have htiles : TilesWith (projH Y)
      ↑(compD68 (q := q) (r := r) εq εr) :=
    tilesWith_compD68_of_or69 hcard hOR
  exact ⟨hOR, htiles, cm_of_tilesH72 hq hr hqr htiles,
    hcard⟩

/-! ## §6 h23/h32 与 note202/207：h45 不供给 fold/三分来源 -/

/-- **基数不符 ⇒ 不是 weighted family member**：
member 基数是 `WeightedFamily45` 的输入条款，
故基数 `3` 的 fold 岸/片不可能进入 `q*r = 6`
的 h45 family。h45 路线对 `h23/h32` 的
`|A₀| = 3` 分支原理上无话可说。 -/
theorem not_mem_weightedFamily45_of_card_ne73
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} {n : ℕ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m n Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card ≠ n) :
    A ∉ Fam :=
  fun hA => hcard (hFam.2.2.2 A hA).1

/-- **`h23` 基数 3 fold 片不在任何 `6`-family 中**：
fold 输入供给后（72A1 common D 全真），若
`|A₀| = 3` 则每片基数 3、永不为 `2*3` weighted
family member。残余恰是 fold 岸 `A₀` 的 actual
存在（odd singleton common fold / note202
top-line-period-cut 三分供给），actual h45
不供给它，`h32` 镜像同理。 -/
theorem h23_slice_not_mem_family73
    {p : ℕ} [NeZero p]
    {Y : Finset (Red 2 3 p)}
    {A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))}
    (hspec : ∀ j : ZMod p,
      SquareBatch4D.IsSpectralPair₂₂ A₀ (sliceH Y j))
    (hAcard : A₀.card = 3) (j : ZMod p)
    {m : ZMod (2 ^ 2) × ZMod (3 ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)))}
    (hFam : WeightedFamily45 (q := 2) (r := 3) m (2 * 3)
      Fam) :
    sliceH Y j ∉ Fam := by
  apply not_mem_weightedFamily45_of_card_ne73 hFam
  rw [slice_card_of_fold hspec j, hAcard]
  norm_num

/-- **note202 period 分支的 common complement
消费**：mate `Y` 两片字面相等（literal period
形 `sliceH Y j = T`）且 `T` 是 actual CM 源
`A`（`|A| = q*r`）的真谱 mate ⇒ common `ε`
服务一切片 OR/TilesWith/CM、片基数 `q*r`
（72A1 `mate_common_square72` 真消费，无
aligned）。period/cut/top-line 三分本身的
actual 供给仍是上游缺失（文末登记），本定理
只闭 period 供给后的消费一支。 -/
theorem period_common73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A T : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r)
    (hspec : SquareBatch4D.IsSpectralPair₂₂ A T)
    {Y : Finset (Red q r 2)}
    (hperiod : ∀ j : ZMod 2, sliceH Y j = T) :
    ∃ εq εr : Bool, ∀ j : ZMod 2,
      OR68 (sliceH Y j)
          (compD68 (q := q) (r := r) εq εr) ∧
        TilesWith (sliceH Y j)
          ↑(compD68 (q := q) (r := r) εq εr) ∧
        CM65 ((sliceH Y j).image embedH70) ∧
        (sliceH Y j).card = q * r := by
  obtain ⟨εq, εr, hε⟩ :=
    mate_common_square72 hq hr hqr hCM hcard
  obtain ⟨hOR, htiles, hCMT, -, -, hcardT, -, -⟩ :=
    hε T hspec
  refine ⟨εq, εr, fun j => ?_⟩
  rw [hperiod j]
  exact ⟨hOR, htiles, hCMT, hcardT⟩

/-! ## §7 note222 组装（batch73 A1 版，保原五接口 + h45） -/

/-- **note222 正向组装（batch73 A1 版）**：original
五接口 `h23/h32/hquota/horEven/horOdd` 与 `h45`
逐字保留（`note222_forward72` 真消费）；结论新增
§4 horEven full-fibre 子类升级形（common ε +
OR/TilesWith/CM/片基数）与 §5 horOdd switch
子类（无碰撞 + switch ⇒ common ε +
OR/TilesWith/CM/投影基数，unit atom 自动）。
五接口本体未闭合：§2/§3/§5 iff 已证 h45 路线
缺失输入恰为 full fibre + quota（even）、
无碰撞 + switch（odd）；§6 已证 h45 不供给
`h23/h32` fold 来源。顶层正向仍 conditional，
不标双向全过。 -/
theorem note222_forward73 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    (hquota : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ q * r)
    (horEven : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr))
    (horOdd : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := q) (r := r) εq εr))
    (h45 : ∀ (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
      (Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))),
      WeightedFamily45 m (q * r) Fam →
      ∃ εq εr : Bool, ∀ Z ∈ Fam,
        OR68 Z (compD68 (q := q) (r := r) εq εr)) :
    (((SquareBatch52A.FKMSOdd23 ∧
    (∀ S : Finset (Red q r 2), S.Nonempty →
        ∃ C : Set (Red q r 2),
          ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
            TilesWith Y C) ∧
    (∀ (X B : Finset (CRTBox.Crt q r 2 2 2 1)),
        SquareBatch65A1.CM65 X → IsSpectralPair X B →
        SquareBatch65A1.MateCover65 X B →
        TilesWith B ↑(SquareBatch65A1.dBox65 X)) ∧
    ∀ (εq εr : Bool)
        {X : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))},
        X.card = q * r →
        OR68 X (compD68 (q := q) (r := r) εq εr) →
        TilesWith X ↑(compD68 (q := q) (r := r) εq εr)) ∧
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ h₀ : ZMod (q ^ 2) × ZMod (r ^ 2),
        (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr)) ∧
    (∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
      ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        (∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∃ D : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
            (A₀.card = 3 ∨ A₀.card = 6) ∧
              CM65 (A₀.image embedH70) ∧
              ∀ Y : Finset (Red 2 3 p),
                IsSpectralPair S Y → ∀ j : ZMod p,
                OR68 (sliceH Y j) D ∧
                  TilesWith (sliceH Y j) ↑D) ∧
    (∀ S : Finset (Red q r 2),
      (∃ A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        CM65 (A.image embedH70) ∧ A.card = q * r ∧
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          SquareBatch4D.IsSpectralPair₂₂ A (sliceH Y j)) →
      ∃ εq εr : Bool,
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr))) ∧
    (∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∃ h₀ : ZMod (q ^ 2) × ZMod (r ^ 2),
        (h₀.1, h₀.2, (0 : ZMod 2)) ∈ S ∧
        (h₀.1, h₀.2, (1 : ZMod 2)) ∈ S) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
              (compD68 (q := q) (r := r) εq εr) ∧
            TilesWith (sliceH Y j)
              ↑(compD68 (q := q) (r := r) εq εr) ∧
            CM65 ((sliceH Y j).image embedH70) ∧
            (sliceH Y j).card = q * r) ∧
    ∀ S : Finset (Red q r 2), S.card = q * r →
      (∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        (projH Y).card = q * r ∧
        ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → z.2.2 ≠ y.2.2 →
          Hgram (sliceH S 0) (y.1, y.2.1) (z.1, z.2.1)
              = 0 ∧
            Hgram (sliceH S 1) (y.1, y.2.1)
              (z.1, z.2.1) = 0) →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
          OR68 (projH Y)
              (compD68 (q := q) (r := r) εq εr) ∧
            TilesWith (projH Y)
              ↑(compD68 (q := q) (r := r) εq εr) ∧
            CM65 ((projH Y).image embedH70) ∧
            (projH Y).card = q * r := by
  refine ⟨note222_forward72 hq hr hq2 hr2 hqr h23 h32
      hquota horEven horOdd h45,
    horEven_fullFibre73 hq hr hqr h45 hquota,
    fun S hScard hmate =>
      horOdd_of_switch73 hq hr hq2 hr2 hqr h45 hScard
        hmate⟩

/-! ## §8 回归真调用（非空具体，非 decide 绕过） -/

/-- 回归：foil even 真谱对（`q=3, r=5`，full fibre
在 origin）真调用 §4 升级形（`h45/hquota` 显式
输入）得具体片 OR/TilesWith/CM/基数；singleton
fibre 与 unit-atom iff 真调用 §1。 -/
theorem example73
    (h45 : ∀ (m : ZMod (3 ^ 2) × ZMod (5 ^ 2) → ℚ)
      (Fam : Set (Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2)))),
      WeightedFamily45 m (3 * 5) Fam →
      ∃ εq εr : Bool, ∀ Z ∈ Fam,
        OR68 Z (compD68 (q := 3) (r := 5) εq εr))
    (hquota : ∀ S : Finset (Red 3 5 2), S.Nonempty →
      S.card = 2 * 3 * 5 →
      ∀ Y : Finset (Red 3 5 2), IsSpectralPair S Y →
      ∀ j : ZMod 2, (sliceH Y j).card ≤ 3 * 5) :
    (∃ εq εr : Bool,
      OR68 (sliceH (foilY2_68 3 5) 0)
          (compD68 (q := 3) (r := 5) εq εr) ∧
        TilesWith (sliceH (foilY2_68 3 5) 0)
          ↑(compD68 (q := 3) (r := 5) εq εr) ∧
        CM65 ((sliceH (foilY2_68 3 5) 0).image
          embedH70) ∧
        (sliceH (foilY2_68 3 5) 0).card = 3 * 5) ∧
    (∃ ξ : ZMod (3 ^ 2) × ZMod (5 ^ 2),
      fibreCard73 ({(0, 0, 0)} : Finset (Red 3 5 2)) ξ
        = 1) ∧
    liftWeight70 (foilS2_68 3 5) (0, 0) = 1 := by
  classical
  have hmemS : ∀ j : ZMod 2,
      ((0 : ZMod (3 ^ 2)), (0 : ZMod (5 ^ 2)), j) ∈
        foilS2_68 3 5 := by
    intro j
    unfold foilS2_68
    exact Finset.mem_product.mpr ⟨zero_mem_lowSet68 3,
      Finset.mem_product.mpr ⟨zero_mem_lowSet68 5,
        Finset.mem_univ j⟩⟩
  obtain ⟨εq, εr, hε⟩ := horEven_fullFibre73
    (by norm_num) (by norm_num) (by norm_num) h45 hquota
    (foilS2_68 3 5) foilS2_68_nonempty foilS2_68_card
    ⟨(0, 0), hmemS 0, hmemS 1⟩
  refine ⟨⟨εq, εr, hε (foilY2_68 3 5)
      (foil2_68_spectral (by norm_num) (by norm_num)) 0⟩,
    ?_, ?_⟩
  · apply exists_singleton_fibre73
    simp
  · exact liftWeight70_eq_one_iff73.mpr
      ⟨hmemS 0, hmemS 1⟩

#check @fibreCard73_le_two
#check @liftWeight70_eq_one_iff73
#check @liftWeight70_le_half_of_no_full73
#check @exists_singleton_fibre73
#check @weightedFamily45_slices_iff73
#check @not_weightedFamily45_slices_of_no_full73
#check @quota_iff_slice_card_eq73
#check @slice_card_eq_of_hquota73
#check @horEven_fullFibre73
#check @mhat_translate73
#check @weightedFamily45_proj_iff73
#check @horOdd_of_switch73
#check @not_mem_weightedFamily45_of_card_ne73
#check @h23_slice_not_mem_family73
#check @period_common73
#check @note222_forward73
#check @example73

#print axioms fibreCard73_le_two
#print axioms liftWeight70_eq_one_iff73
#print axioms liftWeight70_le_half_of_no_full73
#print axioms exists_singleton_fibre73
#print axioms weightedFamily45_slices_iff73
#print axioms not_weightedFamily45_slices_of_no_full73
#print axioms quota_iff_slice_card_eq73
#print axioms slice_card_eq_of_hquota73
#print axioms horEven_fullFibre73
#print axioms mhat_translate73
#print axioms weightedFamily45_proj_iff73
#print axioms horOdd_of_switch73
#print axioms not_mem_weightedFamily45_of_card_ne73
#print axioms h23_slice_not_mem_family73
#print axioms period_common73
#print axioms note222_forward73
#print axioms example73

/-!
## 残余登记（actual h45 后五接口还真缺什么）

真证（本文件）：unit atom ⟺ full fibre、无
full fibre 时 atom ≤1/2、奇基数 singleton
fibre 自动存在；horEven family 供给 iff
（full fibre + 片基数全等）、quota ⟺ 片基数
全等；horOdd family 供给 iff（singleton fibre
+ 投影无碰撞 + switch 方程）；h45+quota 下
horEven full-fibre 子类 common ε
OR/TilesWith/CM、h45+无碰撞+switch 下 horOdd
子类 common ε OR/TilesWith/CM；基数 3 fold
片不在 6-family；period 供给后 common
complement 消费；note222 组装 73 版。

仍缺（最小卡点，逐接口）：
* `horEven` 一般形：full binary fibre 的
  actual 来源（或替代 actual source，如
  CM-source/period/cut 分支供给）+ `hquota`
  本体。二者对 lift-weight h45 路线已证必要。
* `hquota` 本体：binary actual quota 来源；
  与片基数全等同强，h45 不供给。
* `horOdd` 一般形：投影无碰撞 + cross-tag
  switch 方程本体（真谱只给 Gram 相等）。
* `h23/h32` 本体：odd singleton common fold
  岸 `A₀` 的 actual 存在；h45 对基数 3 分支
  原理上无话可说，基数 6 分支亦需先有源。
* note202/207：cut/top-line/period 三分的
  actual 供给与 207 coindex terminal 本体
  不在本文件；period 消费一支已闭，selector
  proper-slice 桥在 72A1 已闭。
五接口与顶层正向仍 conditional，不标双向全过；
reverse 自 batch62 无条件。
-/

end PaqBRC.SquareBatch73A1
