module

public import PaqBRC.SquareBatch75A2
public import PaqBRC.SquareBatch75A3
public import PaqBRC.SquareBatch75A4

@[expose] public section

/-!
# 三平方 batch75 项 A7：horEven 原签名组装

派单 batch75 A7。组装 A2（`mate_and_shore_slices75`：
actual 谱对 ⇒ 固定岸 `S` 两片 CM65 嵌入形、common
selected lists `sel 0 = {α}` / `sel 1 = {β}` / `sel 2 = ∅`、
每片基数 `qr`）+ A3（`hcond75`：actual common-CM layers
的 73A2 `hcond` 本体）+ A4（`horEven_receiver75`：
固定岸数据 + `hcond` ⇒ 跨 mate 共同 `compD68 εq εr`），
得 `horEven` 原签名（与 `SquareBatch72B4.note222_forward73`
的 `horEven` 假设逐字一致）无条件定理 `horEven75`。

## 无 mate 情形（关键核查）

A2 `shore_slices75` 需 `TilesG S` 输入，而 `S` 非空、
`|S| = 2qr` 本身不蕴含铺砌（任意子集不必铺砌），故
不能对一切 `S` 无条件供给 A2/A3/A4 数据（A4
`horEven75_of_actual` 的 `hactual` 假设因此不能直接
无条件实例化）。但 `horEven` 结论的量词结构是
`∃ εq εr, ∀ Y, IsSpectralPair S Y → …`：`ε` 须在 `Y`
之前给出，而结论只对 actual mate `Y` 有内容。经典
分情形：

* 有 mate `Y₀`：`mate_and_shore_slices75`（smallpack
  `tilesG_of_mate`）给固定岸 `S` 的 shore 包，A3
  `hcond75` 在 `layers75 S`、`Eq/Er = sel65 (embed
  (sliceH S 0)) 0/1` 处实例化，A4 receiver 给跨一切
  mate 共同的 `ε`。
* 无 mate：`εq = εr = false` 任取，结论对一切 `Y`
  空真（`IsSpectralPair S Y` 与无 mate 假设矛盾）。

两情形皆不加假设、不打包新 supply Prop。顶层三平方
正向仍 conditional（其余残余不在本线）；reverse 自
batch62 无条件。本文件不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch75A7

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch75A2
open PaqBRC.SquareBatch75A3
open PaqBRC.SquareBatch75A4

variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **`horEven` 原签名无条件组装**（batch72B4
`note222_forward73` 的 `horEven` 假设逐字形）：
`q r` 奇不同素数，`S` 非空、`|S| = 2qr` ⇒ 存在跨
一切 mate `Y` 与片 `j` 共同的 `(εq, εr)` 使每片
`OR68 (sliceH Y j) (compD68 εq εr)`。

证明：对 `∃ Y, IsSpectralPair S Y` 经典分情形。
有 mate 时 A2 shore 包（固定岸 `S` 两片 CM / common
lists / 每片 `qr`）+ A3 `hcond75`（`layers75 S` 处）
喂 A4 `horEven_receiver75`；无 mate 时 `ε` 任取
`false`、结论空真。无新 supply Prop、无附加假设。 -/
theorem horEven75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr) := by
  intro S hSne hScard
  classical
  by_cases hmate : ∃ Y : Finset (Red q r 2),
      IsSpectralPair S Y
  · -- 有 mate：A2 shore 包 + A3 hcond + A4 receiver
    obtain ⟨Y₀, hs₀⟩ := hmate
    obtain ⟨⟨α, β, -, -, -, -, -, hsl⟩, -⟩ :=
      mate_and_shore_slices75 hq hr hq2 hr2 hqr hSne
        hScard hs₀
    -- A2 数据（固定岸 S 两片）
    have hScm : ∀ j : ZMod 2,
        CM65 ((sliceH S j).image embedH70) :=
      fun j => (hsl j).1
    have hScardSlice : ∀ j : ZMod 2,
        (sliceH S j).card = q * r :=
      fun j => (hsl j).2.2.2.2
    have hSsel0 : ∀ j : ZMod 2,
        sel65 ((sliceH S j).image embedH70) 0 =
          sel65 ((sliceH S 0).image embedH70) 0 :=
      fun j => (hsl j).2.1.trans (hsl 0).2.1.symm
    have hSsel1 : ∀ j : ZMod 2,
        sel65 ((sliceH S j).image embedH70) 1 =
          sel65 ((sliceH S 0).image embedH70) 1 :=
      fun j => (hsl j).2.2.1.trans (hsl 0).2.2.1.symm
    -- A3 hcond 在 layers75 S、Eq/Er = sel65 (embed S₀) 0/1
    have hcond := hcond75 hq hr hqr
      (X := layers75 S)
      (Eq := sel65 ((sliceH S 0).image embedH70) 0)
      (Er := sel65 ((sliceH S 0).image embedH70) 1)
      (Fin.forall_fin_two.mpr ⟨hSsel0 0, hSsel0 1⟩)
      (Fin.forall_fin_two.mpr ⟨hSsel1 0, hSsel1 1⟩)
      (by rw [(hsl 0).2.1]; exact Finset.card_singleton α)
      (by rw [(hsl 0).2.2.1]; exact Finset.card_singleton β)
      (Fin.forall_fin_two.mpr ⟨hScm 0, hScm 1⟩)
    obtain ⟨εq, εr, -, -, hε⟩ :=
      horEven_receiver75 hq hr hq2 hr2 hqr hSne hScard
        hScm hScardSlice hSsel0 hSsel1 hcond
    exact ⟨εq, εr, fun Y hY j => (hε Y hY j).1⟩
  · -- 无 mate：ε 任取，结论对一切 Y 空真
    exact ⟨false, false, fun Y hY =>
      absurd ⟨Y, hY⟩ hmate⟩

/-! ## 回归例真调用 -/

/-- 回归 1（签名槽 ascription）：`horEven75` 结论与
72B4 `note222_forward73` 的 `horEven` 假设逐字同形，
可直接填入该槽位。 -/
example (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr) :=
  horEven75 hq hr hq2 hr2 hqr

/-- 回归 2（真调用）：foil even 真谱对 `q = 3, r = 5`
经 `horEven75` 得跨片共同 `compD68` 的 OR。 -/
theorem example75_a7 :
    ∃ εq εr : Bool, ∀ j : ZMod 2,
      OR68 (sliceH (foilY2_68 3 5) j)
        (compD68 (q := 3) (r := 5) εq εr) := by
  obtain ⟨εq, εr, hε⟩ :=
    horEven75 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (foilS2_68 3 5)
      foilS2_68_nonempty foilS2_68_card
  exact ⟨εq, εr, fun j =>
    hε (foilY2_68 3 5)
      (foil2_68_spectral (by norm_num) (by norm_num)) j⟩

#check @horEven75
#check @example75_a7

#print axioms horEven75
#print axioms example75_a7

/-! ## 残余登记

* 本线闭合：`horEven` 原签名无条件（`horEven75`，
  与 72B4 `note222_forward73` 的 `horEven` 假设逐字
  一致），无新 supply Prop、无附加假设。依赖链：
  A2 `mate_and_shore_slices75`（smallpack
  `tilesG_of_mate` ⇒ 双岸铺砌 ⇒ shore 两片 CM /
  common lists / 每片 `qr`）+ A3 `hcond75`（actual
  common-CM layers 的 hcond 本体，实例于 `layers75 S`、
  `Eq/Er = sel65 (embed (sliceH S 0)) 0/1`）+ A4
  `horEven_receiver75`（common `compD68 εq εr`）。
* 无 mate 情形：`S` 非空 + `|S| = 2qr` 不蕴含
  `TilesG S`，故 A2 数据不能对一切 `S` 无条件供给
  （A4 `horEven75_of_actual` 的 `hactual` 不可直接
  实例化）；本组装对 `∃ Y, IsSpectralPair S Y` 经典
  分情形——有 mate 才取 shore 包定 `ε`，无 mate 时
  `ε = (false, false)` 结论空真。`ε` 在有 mate 时只
  依赖固定岸 `S₀ = sliceH S 0` 的 sel（A4 receiver
  结论），跨 mate 共同。
* 未在本线：`h23/h32/hquota/horOdd` 与顶层
  `note222_forward73` 组装（协调消费 `horEven75`
  填 `horEven` 槽）。顶层三平方正向仍 conditional
  于其余残余；reverse 自 batch62 无条件。不标
  双向全过。无最小卡点。 -/

end PaqBRC.SquareBatch75A7
