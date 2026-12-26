module

public import PaqBRC.SquareBatch71A1
public import PaqBRC.SquareBatch71B1

@[expose] public section

/-!
# 三平方 batch72 项 A1：common reflected CM 接入 original
# proper-slice CM consumers（无 fixed alignment）

派单 batch72 A1。batch71 已真证
`mate_reflected_cm71`（一般指数两素数、第三轴指数 0：
CM 源的一切真谱 mate 共用 canonical complement
`dBox65 X`、自身 CM、`sel65` 逐轴恰为源的反射像、
reflected selected 纯/混合频率消失）与
`exists_common_compD71`（square `qr`、无 `hNoBoth`：
一切 mate 共用同一 `compD68 εq εr` 的 OR/TilesWith）。
本文件把二者接入 ORIGINAL proper-slice CM consumers，
目标是真 CM/common pure profiles，再 OR/TilesWith，
**不**用已反驳的 universal `aligned68`/`hsel` 谓词：
batch71B1 `h45_of_common_profile71` 只是 aligned 条件
consumer（translated TOP mates 可使 aligned 失败而同一
OR 与 complement 成立，§5 以平移不变性 + aligned
反例登记此分界），不是普遍目标。

## 原陈述与分界（真证 / 条件）

* §1 **一般指数 common profile across every mate**
  （真证）：固定 CM 源 `X ⊆ Crt p q r a b 0`，一切
  mate `B` 共用同一 `dBox65 X`（OR + TilesWith）、
  同一 reflected selected list、同一 pure profile
  （`PureZero B i v` 的充要刻画只依赖源 list）、
  同一基数；两 mate 之间 list/profile 逐字相等。
  反射是对合：由 mate list 可恢复源 list。
* §2 **square `qr` common ε + reflected list**
  （真证）：`exists_common_compD71` 的 `ε` 只依赖源，
  与 `mate_reflected_cm_square71` 的 reflected list /
  CM / 基数合成为单一 every-mate 包；pure profile
  刻画同 §1。无 aligned 假设。
* §3 **202/207 smaller CM slice 桥**（真证部分）：
  actual source/selector 与 cardinal 假设真证而非
  假设——65A1 `slice65`（固定 selected digit 标签的
  proper slice）由 `slice65_cm` 是 actual CM、
  `slice65_card` 给精确基数；其一切 mate 由 §1 共用
  reflected list/OR/TilesWith。square 形：CM 源
  `|A| = qr` 的每轴 sel 恰一 mark（`sel_card_eq_one70`
  真消费）、sel ∈ {{1},{2}}、mate sel 为反射单点。
  **未证**：202 结构定理本体（top-line / period /
  cut 三分）与 207 归纳本体不在本文件；本节只证
  「smaller CM slice 一旦 actual 供给 ⇒ common
  reflected list/OR across every mate」这一桥，
  slice 的来源（202 的 cut/period 分支供给）仍是
  上游缺失输入，文末精确登记。
* §4 **h23/h32 common fold 桥**（条件真证，保原
  签名）：original `h23`/`h32`（`TilesG S` 形，与
  note222 逐字）作为显式输入保留、不降前提；在此
  输入下真证：fold 岸 `A₀` 基数 ∈ {3,6}（mate 存在
  时，64B1 `fold_A0_card` 真消费）、`A₀` 自身铺砌
  故 actual CM（63B1 已证 two-prime canonical supply
  + 谱对称 + `cm65_of_tiles`）、于是 §1/§2 给出
  **同一**横向补集 `D_H`（只依赖 `A₀`）使一切 mate
  的每一片 OR/TilesWith 于 `D_H`、每片 CM 且 sel
  恰为 `A₀` sel 的反射像——common fold，不对 mate
  或片逐个选补集、不假设 aligned。`h23/h32` 本体
  （odd singleton common fold 的来源）未证，登记
  文末；只闭此桥一支，不标全证。
* §5 **hquota / horEven / horOdd 的 actual-CM-source
  子类**（条件真证，保原签名）：若 actual smaller
  CM 源 `A`（`|A| = qr`）供给且一切 mate 每片
  （even）/ 投影像（odd）是 `A` 的真谱 mate，则
  §2 的 common `ε` 直接给 `horEven`/`horOdd` 形
  结论，且片基数恰 `qr`（`hquota` 形界以等号
  成立）。actual source 的存在（weighted family /
  switch-pair 方程供给）未证——这正是
  `h45`/`horEven`/`horOdd`/`hquota` 本体的残余，
  不以新造 supply Prop 打包，只以定理签名中的
  显式 actual-source 假设呈现。平移登记：OR 与
  TilesWith 平移不变而 `aligned68 false false`
  平移可破，故 aligned 不能作普遍目标。
* §6 **note222 组装（batch72 A1 版）**：original
  五接口 `h23/h32/hquota/horEven/horOdd` 与 `h45`
  full-fibre corollary 逐字保留（`note222_forward70`
  真消费），结论新增 §4 的 h23/h32 common-D 片包
  与 §5 的 CM-source 子类 OR。五接口未闭合前不
  宣称闭合；顶层三平方正向仍 conditional，
  reverse 自 batch62 无条件，本文件不标双向全过。

## 定义对照

`CM65/sel65/unsel65/dBox65/MateCover65/slice65/
axisBox65` 沿 65A1 原义；`OR68/compD68/chart68/
aligned68` 沿 68A1/68B1 原义（aligned 仅在 §5
反例登记出现，不作目标）；`Red/sliceH/projH/
FoldInput64` 沿 SquareMissing/64B1 原义；
`embedH70/WeightedFamily45` 沿 70B1 原义；
`embedS71/mate_reflected_cm71/exists_common_compD71/
mate_reflected_cm_square71` 沿 71A1 原义；
`h45_of_common_profile71` 沿 71B1 原义（仅登记
分界，未消费为普遍目标）；`TilesWith/TilesG` 沿
SquareMissing；`IsSpectralPair` 沿 ReverseDirection；
`IsSpectralPair₂₂` 沿 SquareBatch4D。本文件新定义
仅 §4 的横向补集 `compH72`（`dBox65` 在横向群的
原像，显式集合定义、非 supply 打包，§4 证其
OR/TilesWith/cardinal 性质）；无新 supply Prop。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch72A1

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.ReverseT1
open PaqBRC.ReverseT2
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch63B1
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch69A1
open PaqBRC.SquareBatch70A1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch71A1
open PaqBRC.SquareBatch71B1

variable {p q r a b : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 一般指数 common profile across every mate -/

/-- 第一轴 pure profile 刻画：`1 ≤ v ≤ a` 时
`PureZero X 0 v ↔ v ∈ sel65 X 0`（`mem_sel65`
原义展开，轴指数 `axes a b 0 0 = a`）。 -/
theorem pureZero_fst_iff72
    {X : Finset (CRTBox.Crt p q r a b 0)} {v : ℕ}
    (hv1 : 1 ≤ v) (hva : v ≤ a) :
    CRTBox.PureZero X 0 v ↔ v ∈ sel65 X 0 := by
  rw [mem_sel65]
  simp only [CRTBox.axes]
  exact ⟨fun h => ⟨hv1, hva, h⟩, fun h => h.2.2⟩

/-- 第二轴 pure profile 刻画（同上，轴指数 `b`）。 -/
theorem pureZero_snd_iff72
    {X : Finset (CRTBox.Crt p q r a b 0)} {v : ℕ}
    (hv1 : 1 ≤ v) (hvb : v ≤ b) :
    CRTBox.PureZero X 1 v ↔ v ∈ sel65 X 1 := by
  rw [mem_sel65]
  simp only [CRTBox.axes]
  exact ⟨fun h => ⟨hv1, hvb, h⟩, fun h => h.2.2⟩

/-- selected list 的界（第一轴，`sel65_bounds` 展开）。 -/
theorem sel_bounds_fst72
    (X : Finset (CRTBox.Crt p q r a b 0)) {α : ℕ}
    (hα : α ∈ sel65 X 0) : 1 ≤ α ∧ α ≤ a := by
  have h := sel65_bounds X 0 α hα
  simpa [CRTBox.axes] using h

/-- selected list 的界（第二轴）。 -/
theorem sel_bounds_snd72
    (X : Finset (CRTBox.Crt p q r a b 0)) {β : ℕ}
    (hβ : β ∈ sel65 X 1) : 1 ≤ β ∧ β ≤ b := by
  have h := sel65_bounds X 1 β hβ
  simpa [CRTBox.axes] using h

/-- 反射像基数不变（反射在 selected 界内单射）。 -/
theorem reflect_card72 {e : ℕ} {L : Finset ℕ}
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) :
    (L.image (fun α => e + 1 - α)).card = L.card := by
  apply Finset.card_image_of_injOn
  intro α hα α' hα' h
  simp only at h
  have hαb := hL α hα
  have hα'b := hL α' hα'
  omega

/-- 反射是对合：反射像再反射恢复原 list
（mate list 决定源 list，无信息丢失）。 -/
theorem reflect_reflect72 {e : ℕ} {L : Finset ℕ}
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) :
    (L.image (fun α => e + 1 - α)).image
        (fun α => e + 1 - α) = L := by
  ext γ
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨δ, ⟨α, hα, rfl⟩, hγ⟩
    have hαb := hL α hα
    have : γ = α := by omega
    rw [this]; exact hα
  · intro hγ
    have hγb := hL γ hγ
    exact ⟨e + 1 - γ, ⟨γ, hγ, rfl⟩, by omega⟩

/-- **common profile across every mate（一般指数）**：
固定 CM 源 `X`（两素数任意指数 `a b`、第三轴
指数 0），一切真谱 mate `B` 共用同一 canonical
complement `dBox65 X`（OR + TilesWith）、同一
reflected selected list、同一 pure profile
（充要刻画只依赖源 list）、同一基数，且 `B`
自身 CM、在一切 reflected selected 纯/混合频率
消失。无 aligned chart、无旧假 hsel。 -/
theorem mate_common_profile72 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b 0)} (hCM : CM65 X) :
    ∀ B : Finset (CRTBox.Crt p q r a b 0),
      IsSpectralPair X B →
      MateCover65 X B ∧
        TilesWith B ↑(dBox65 X) ∧
        OR68 B (dBox65 X) ∧
        CM65 B ∧
        sel65 B 0 = (sel65 X 0).image (fun α => a + 1 - α) ∧
        sel65 B 1 = (sel65 X 1).image (fun β => b + 1 - β) ∧
        sel65 B 2 = ∅ ∧
        B.card = p ^ (sel65 X 0).card
          * q ^ (sel65 X 1).card ∧
        (∀ v : ℕ, 1 ≤ v → v ≤ a →
          (CRTBox.PureZero B 0 v ↔
            ∃ α ∈ sel65 X 0, v = a + 1 - α)) ∧
        (∀ v : ℕ, 1 ≤ v → v ≤ b →
          (CRTBox.PureZero B 1 v ↔
            ∃ β ∈ sel65 X 1, v = b + 1 - β)) ∧
        ∀ ξ : CRTBox.Crt p q r a b 0, ξ ≠ 0 →
          (addOrderOf ξ.1 = 1 ∨
            ∃ α ∈ sel65 X 0,
              addOrderOf ξ.1 = p ^ (a + 1 - α)) →
          (addOrderOf ξ.2.1 = 1 ∨
            ∃ β ∈ sel65 X 1,
              addOrderOf ξ.2.1 = q ^ (b + 1 - β)) →
          fourier B ξ = 0 := by
  intro B hspec
  obtain ⟨hcover, htiles, hCMB, hsel0, hsel1, hsel2,
    hmixed⟩ :=
    mate_reflected_cm71 hp hq hr hpq hpr hqr hCM hspec
  have hOR : OR68 B (dBox65 X) :=
    (or68_card_of_tilesWith htiles).1
  have hcard : B.card = p ^ (sel65 X 0).card
      * q ^ (sel65 X 1).card := by
    have h := card_mate65 hCM hspec
    rw [sel65_third_empty71 X] at h
    simpa using h
  refine ⟨hcover, htiles, hOR, hCMB, hsel0, hsel1, hsel2,
    hcard, ?_, ?_, hmixed⟩
  · intro v hv1 hva
    rw [pureZero_fst_iff72 hv1 hva, hsel0]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨α, hα, h⟩ => ⟨α, hα, h.symm⟩,
      fun ⟨α, hα, h⟩ => ⟨α, hα, h.symm⟩⟩
  · intro v hv1 hvb
    rw [pureZero_snd_iff72 hv1 hvb, hsel1]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.symm⟩,
      fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.symm⟩⟩

/-- **两 mate common**：同一 CM 源的两 mate selected
list、pure profile、基数逐字相等，共用同一
complement 的 OR/TilesWith；源 list 可由任一 mate
list 反射恢复。 -/
theorem two_mates_common72 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X B₁ B₂ : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hs₁ : IsSpectralPair X B₁)
    (hs₂ : IsSpectralPair X B₂) :
    sel65 B₁ 0 = sel65 B₂ 0 ∧
      sel65 B₁ 1 = sel65 B₂ 1 ∧
      B₁.card = B₂.card ∧
      CM65 B₁ ∧ CM65 B₂ ∧
      OR68 B₁ (dBox65 X) ∧ OR68 B₂ (dBox65 X) ∧
      TilesWith B₁ ↑(dBox65 X) ∧
      TilesWith B₂ ↑(dBox65 X) ∧
      (sel65 B₁ 0).image (fun α => a + 1 - α) = sel65 X 0 ∧
      (sel65 B₁ 1).image (fun β => b + 1 - β) = sel65 X 1 ∧
      (∀ v : ℕ, 1 ≤ v → v ≤ a →
        (CRTBox.PureZero B₁ 0 v ↔ CRTBox.PureZero B₂ 0 v)) ∧
      ∀ v : ℕ, 1 ≤ v → v ≤ b →
        (CRTBox.PureZero B₁ 1 v ↔
          CRTBox.PureZero B₂ 1 v) := by
  obtain ⟨-, ht₁, hOR₁, hCM₁, hs10, hs11, -, hc₁,
    hprof₁, hprof₁', -⟩ :=
    mate_common_profile72 hp hq hr hpq hpr hqr hCM B₁ hs₁
  obtain ⟨-, ht₂, hOR₂, hCM₂, hs20, hs21, -, hc₂,
    hprof₂, hprof₂', -⟩ :=
    mate_common_profile72 hp hq hr hpq hpr hqr hCM B₂ hs₂
  refine ⟨hs10.trans hs20.symm, hs11.trans hs21.symm,
    hc₁.trans hc₂.symm, hCM₁, hCM₂, hOR₁, hOR₂, ht₁, ht₂,
    ?_, ?_, ?_, ?_⟩
  · rw [hs10]
    exact reflect_reflect72
      (fun α hα => sel_bounds_fst72 X hα)
  · rw [hs11]
    exact reflect_reflect72
      (fun β hβ => sel_bounds_snd72 X hβ)
  · intro v hv1 hva
    rw [hprof₁ v hv1 hva, hprof₂ v hv1 hva]
  · intro v hv1 hvb
    rw [hprof₁' v hv1 hvb, hprof₂' v hv1 hvb]

/-- mate selected 基数 = 源 selected 基数（逐轴）。 -/
theorem mate_sel_card72 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X B : Finset (CRTBox.Crt p q r a b 0)}
    (hCM : CM65 X) (hspec : IsSpectralPair X B) :
    (sel65 B 0).card = (sel65 X 0).card ∧
      (sel65 B 1).card = (sel65 X 1).card := by
  obtain ⟨-, -, -, -, hsel0, hsel1, -, -, -, -, -⟩ :=
    mate_common_profile72 hp hq hr hpq hpr hqr hCM B hspec
  refine ⟨?_, ?_⟩
  · rw [hsel0]
    exact reflect_card72 (fun α hα => sel_bounds_fst72 X hα)
  · rw [hsel1]
    exact reflect_card72 (fun β hβ => sel_bounds_snd72 X hβ)

/-! ## §2 square `qr` common ε + reflected list -/

section Square72
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- square CM 源每轴 sel 恰为单点 `{1}` 或 `{2}`
（`sel_card_eq_one70` + selected 界，actual list
的精确形状；`ε` 由此决定但本文件不需 aligned）。 -/
theorem sel_singleton_cases72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r) :
    (sel65 (A.image embedH70) 0 = {1} ∨
      sel65 (A.image embedH70) 0 = {2}) ∧
    (sel65 (A.image embedH70) 1 = {1} ∨
      sel65 (A.image embedH70) 1 = {2}) ∧
    sel65 (A.image embedH70) 2 = ∅ := by
  obtain ⟨hu1, hv1, hsel2⟩ :=
    sel_card_eq_one70 hq hr hqr hCM hcard
  have hcases : ∀ (i : Fin 3),
      (sel65 (A.image embedH70) i).card = 1 →
      (∀ α ∈ sel65 (A.image embedH70) i, 1 ≤ α ∧ α ≤ 2) →
      sel65 (A.image embedH70) i = {1} ∨
        sel65 (A.image embedH70) i = {2} := by
    intro i hcard1 hb
    obtain ⟨α, hα⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨hα1, hα2⟩ := hb α (by rw [hα]; simp)
    interval_cases α
    · exact Or.inl hα
    · exact Or.inr hα
  have hb0 : ∀ α ∈ sel65 (A.image embedH70) 0,
      1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have h := sel65_bounds (A.image embedH70) 0 α hα
    simpa [CRTBox.axes] using h
  have hb1 : ∀ α ∈ sel65 (A.image embedH70) 1,
      1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have h := sel65_bounds (A.image embedH70) 1 α hα
    simpa [CRTBox.axes] using h
  exact ⟨hcases 0 hu1 hb0, hcases 1 hv1 hb1, hsel2⟩

/-- **square common ε + reflected list across every
mate**：`ε` 只依赖源 `A` 的 actual selected list
（`exists_common_compD71`，无 `hNoBoth`），一切
mate `B` 共用同一 `compD68 εq εr` 的 OR/TilesWith、
同一 reflected list（`α ↦ 3 - α`）、同一 pure
profile、基数 `qr`，且 `B` 自身 CM（嵌入形）。
无 aligned 假设：translated mate 同样成立（§5）。 -/
theorem mate_common_square72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r) :
    ∃ εq εr : Bool,
      ∀ B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        SquareBatch4D.IsSpectralPair₂₂ A B →
        OR68 B (compD68 (q := q) (r := r) εq εr) ∧
          TilesWith B ↑(compD68 (q := q) (r := r) εq εr) ∧
          CM65 (B.image embedH70) ∧
          sel65 (B.image embedH70) 0 =
            (sel65 (A.image embedH70) 0).image
              (fun α => 3 - α) ∧
          sel65 (B.image embedH70) 1 =
            (sel65 (A.image embedH70) 1).image
              (fun β => 3 - β) ∧
          B.card = q * r ∧
          (∀ v : ℕ, 1 ≤ v → v ≤ 2 →
            (CRTBox.PureZero (B.image embedH70) 0 v ↔
              ∃ α ∈ sel65 (A.image embedH70) 0,
                v = 3 - α)) ∧
          ∀ v : ℕ, 1 ≤ v → v ≤ 2 →
            (CRTBox.PureZero (B.image embedH70) 1 v ↔
              ∃ β ∈ sel65 (A.image embedH70) 1,
                v = 3 - β) := by
  classical
  obtain ⟨εq, εr, hε⟩ :=
    exists_common_compD71 hq hr hqr hCM hcard
  refine ⟨εq, εr, fun B hsB => ?_⟩
  obtain ⟨hOR, htiles⟩ := hε B hsB
  obtain ⟨-, hCMB, hsel0, hsel1, hcardB⟩ :=
    mate_reflected_cm_square71 hq hr hqr hCM hcard hsB
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  refine ⟨hOR, htiles, hCMB, hsel0, hsel1, hcardB, ?_, ?_⟩
  · intro v hv1 hv2
    rw [pureZero_fst_iff72 (p := q) (q := r) (r := 2)
      (a := 2) (b := 2) hv1 hv2, hsel0]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨α, hα, h⟩ => ⟨α, hα, h.symm⟩,
      fun ⟨α, hα, h⟩ => ⟨α, hα, h.symm⟩⟩
  · intro v hv1 hv2
    rw [pureZero_snd_iff72 (p := q) (q := r) (r := 2)
      (a := 2) (b := 2) hv1 hv2, hsel1]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.symm⟩,
      fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.symm⟩⟩

/-- mate sel 单点翻转：源 sel `{1}` ⇒ mate sel
`{2}`，源 `{2}` ⇒ mate `{1}`（逐轴，common
profile 的 square 显式形）。 -/
theorem mate_sel_singleton72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r)
    (hsB : SquareBatch4D.IsSpectralPair₂₂ A B) :
    (sel65 (B.image embedH70) 0 = {2} ∨
      sel65 (B.image embedH70) 0 = {1}) ∧
    (sel65 (B.image embedH70) 1 = {2} ∨
      sel65 (B.image embedH70) 1 = {1}) := by
  obtain ⟨hcase0, hcase1, -⟩ :=
    sel_singleton_cases72 hq hr hqr hCM hcard
  obtain ⟨-, hCMB, hsel0, hsel1, -⟩ :=
    mate_reflected_cm_square71 hq hr hqr hCM hcard hsB
  constructor
  · rcases hcase0 with h | h
    · left; rw [hsel0, h]; decide
    · right; rw [hsel0, h]; decide
  · rcases hcase1 with h | h
    · left; rw [hsel1, h]; decide
    · right; rw [hsel1, h]; decide

end Square72

/-! ## §3 202/207 smaller CM slice 桥 -/

/-- **proper-slice CM 桥（一般指数）**：actual
source/selector 与 cardinal 真证——CM 源 `X` 固定
selected digit 标签的 proper slice `slice65`
（65A1 原义）自身 actual CM、基数精确
`p^(#sel₀-#F₀) q^(#sel₁-#F₁)`，且其一切真谱 mate
共用同一 reflected list / OR / TilesWith / pure
profile（§1 消费）。202 的 cut/period 分支供给
smaller slice 的来源不在此假设内冒充：本定理的
输入是 actual CM 源与 actual selector，输出是
common reflected 包。 -/
theorem slice_mate_common72 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b 0)} (hCM : CM65 X)
    {F0 F1 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q)
    (t2 : (∅ : Finset ℕ) → Fin r) :
    CM65 (slice65 X F0 F1 ∅ t0 t1 t2) ∧
      (slice65 X F0 F1 ∅ t0 t1 t2).card
        = p ^ ((sel65 X 0).card - F0.card)
          * q ^ ((sel65 X 1).card - F1.card) ∧
      ∀ B : Finset (CRTBox.Crt p q r a b 0),
        IsSpectralPair (slice65 X F0 F1 ∅ t0 t1 t2) B →
        TilesWith B ↑(dBox65 (slice65 X F0 F1 ∅ t0 t1 t2)) ∧
          OR68 B (dBox65 (slice65 X F0 F1 ∅ t0 t1 t2)) ∧
          CM65 B ∧
          sel65 B 0 = (sel65 (slice65 X F0 F1 ∅ t0 t1 t2) 0).image
            (fun α => a + 1 - α) ∧
          sel65 B 1 = (sel65 (slice65 X F0 F1 ∅ t0 t1 t2) 1).image
            (fun β => b + 1 - β) ∧
          B.card = p ^ (sel65 (slice65 X F0 F1 ∅ t0 t1 t2) 0).card
            * q ^ (sel65 (slice65 X F0 F1 ∅ t0 t1 t2) 1).card := by
  have hCMslice : CM65 (slice65 X F0 F1 ∅ t0 t1 t2) :=
    slice65_cm hp hq hr hpq hpr hqr hCM hF0 hF1
      (Finset.empty_subset _) t0 t1 t2
  have hcard : (slice65 X F0 F1 ∅ t0 t1 t2).card
      = p ^ ((sel65 X 0).card - F0.card)
        * q ^ ((sel65 X 1).card - F1.card) := by
    have h := slice65_card hp hq hr hCM hF0 hF1
      (Finset.empty_subset _) t0 t1 t2
    rw [sel65_third_empty71 X] at h
    simpa using h
  refine ⟨hCMslice, hcard, fun B hsB => ?_⟩
  obtain ⟨-, htiles, hOR, hCMB, hsel0, hsel1, -, hcardB,
    -, -, -⟩ :=
    mate_common_profile72 hp hq hr hpq hpr hqr hCMslice
      B hsB
  exact ⟨htiles, hOR, hCMB, hsel0, hsel1, hcardB⟩

/-- slice 非空 + canonical mate 非空真调用：
proper slice 的 `lambda65` 是真谱 mate 且满足
common 包（非空真、非 decide 绕过）。 -/
theorem slice_lambda_common72 (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (CRTBox.Crt p q r a b 0)} (hCM : CM65 X)
    {F0 F1 : Finset ℕ} (hF0 : F0 ⊆ sel65 X 0)
    (hF1 : F1 ⊆ sel65 X 1)
    (t0 : F0 → Fin p) (t1 : F1 → Fin q)
    (t2 : (∅ : Finset ℕ) → Fin r) :
    (slice65 X F0 F1 ∅ t0 t1 t2).Nonempty ∧
      IsSpectralPair (slice65 X F0 F1 ∅ t0 t1 t2)
        (lambda65 (slice65 X F0 F1 ∅ t0 t1 t2)) ∧
      TilesWith (lambda65 (slice65 X F0 F1 ∅ t0 t1 t2))
        ↑(dBox65 (slice65 X F0 F1 ∅ t0 t1 t2)) ∧
      OR68 (lambda65 (slice65 X F0 F1 ∅ t0 t1 t2))
        (dBox65 (slice65 X F0 F1 ∅ t0 t1 t2)) := by
  obtain ⟨hCMslice, hcard, hcommon⟩ :=
    slice_mate_common72 hp hq hr hpq hpr hqr hCM hF0 hF1
      t0 t1 t2
  have hne : (slice65 X F0 F1 ∅ t0 t1 t2).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hspec : IsSpectralPair (slice65 X F0 F1 ∅ t0 t1 t2)
      (lambda65 (slice65 X F0 F1 ∅ t0 t1 t2)) :=
    isSpectralPair_lambda65 hp hq hr hCMslice
  obtain ⟨htiles, hOR, -, -, -, -⟩ := hcommon _ hspec
  exact ⟨hne, hspec, htiles, hOR⟩

/-! ## §4 h23/h32 common fold 桥（保原签名） -/

section Fold72
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- 横向补集：`dBox65`（dummy `s` 嵌入形）在横向群
`C_{q²}×C_{r²}` 的原像。显式集合定义，非 supply
打包；下证其 cardinal 与 OR/TilesWith 性质。 -/
noncomputable def compH72 (s : ℕ) [NeZero s]
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    Finset (ZMod (q ^ 2) × ZMod (r ^ 2)) :=
  Finset.univ.filter (fun y =>
    embedS71 (p := q) (q := r) (a := 2) (b := 2) s y ∈
      dBox65 (A.image
        (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)))

theorem mem_compH72 {s : ℕ} [NeZero s]
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {y : ZMod (q ^ 2) × ZMod (r ^ 2)} :
    y ∈ compH72 s A ↔
      embedS71 (p := q) (q := r) (a := 2) (b := 2) s y ∈
        dBox65 (A.image
          (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) := by
  simp [compH72]

/-- `compH72` 基数 = `dBox65` 基数（第三轴平凡，
`dBox65` 恰为横向原像的嵌入像）。 -/
theorem compH72_card (s : ℕ) [NeZero s]
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    (compH72 s A).card =
      (dBox65 (A.image
        (embedS71 (p := q) (q := r) (a := 2) (b := 2) s))).card := by
  classical
  have himg : (compH72 s A).image
        (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)
      = dBox65 (A.image
          (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact mem_compH72.mp hy
    · intro hz
      obtain ⟨x, y, w⟩ := z
      haveI : Subsingleton (ZMod (s ^ 0)) :=
        inferInstanceAs (Subsingleton (ZMod 1))
      have hw : w = 0 := Subsingleton.elim w 0
      subst hw
      refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
      rw [mem_compH72]
      exact hz
  rw [← himg,
    Finset.card_image_of_injective _
      (embedS71_injective s)]

/-- **一般 CM 源 common D（无 `qr` 基数要求）**：
square 横向群中 actual CM 源 `A`（嵌入形 CM，
基数任意）存在只依赖 `A` 的横向补集 `D`，一切
真谱 mate `B` 共用 `D` 的 OR/TilesWith、自身 CM、
sel 恰反射、基数 = `A` 基数。这是
`exists_common_compD71` 向任意基数 CM 源的推广
（`h23/h32` 的 `A₀` 基数 3 情形在此列），
dummy 素数避开 `q = 2`/`r = 2` 重合。 -/
theorem cm_source_common72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) :
    ∃ D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        SquareBatch4D.IsSpectralPair₂₂ A B →
        OR68 B D ∧ TilesWith B ↑D ∧
          CM65 (B.image embedH70) ∧
          sel65 (B.image embedH70) 0 =
            (sel65 (A.image embedH70) 0).image
              (fun α => 3 - α) ∧
          sel65 (B.image embedH70) 1 =
            (sel65 (A.image embedH70) 1).image
              (fun β => 3 - β) ∧
          B.card = A.card := by
  classical
  obtain ⟨s, hsge, hsprime⟩ :=
    Nat.exists_infinite_primes (max q r + 1)
  haveI : NeZero s := ⟨hsprime.ne_zero⟩
  have hsq : q ≠ s := by
    have h1 : q ≤ max q r := le_max_left q r
    omega
  have hsr : r ≠ s := by
    have h1 : r ≤ max q r := le_max_right q r
    omega
  have hCMs : CM65 (A.image
      (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) :=
    (cm_embedS71 (s := s) (t := 2)).mpr hCM
  refine ⟨compH72 s A, fun B hsB => ?_⟩
  have hspecs : IsSpectralPair
      (A.image (embedS71 (p := q) (q := r) (a := 2) (b := 2) s))
      (B.image (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) :=
    (spectralPair_embedS71 s).mpr hsB
  obtain ⟨-, htiles, hORembed, hCMB, hsel0, hsel1, -,
    -, -, -, -⟩ :=
    mate_common_profile72 hq hr hsprime hqr hsq hsr hCMs
      _ hspecs
  -- OR 拉回横向群
  have hOR : OR68 B (compH72 s A) := by
    intro x hx x' hx' y hy y' hy' hsum
    have hsum_embed :
        embedS71 (p := q) (q := r) (a := 2) (b := 2) s x +
          embedS71 (p := q) (q := r) (a := 2) (b := 2) s y =
        embedS71 (p := q) (q := r) (a := 2) (b := 2) s x' +
          embedS71 (p := q) (q := r) (a := 2) (b := 2) s y' := by
      have h1 : x.1 + y.1 = x'.1 + y'.1 :=
        congrArg Prod.fst hsum
      have h2 : x.2 + y.2 = x'.2 + y'.2 :=
        congrArg Prod.snd hsum
      exact Prod.ext h1 (Prod.ext h2 rfl)
    obtain ⟨hxx, hyy⟩ := hORembed _
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩) _
      (Finset.mem_image.mpr ⟨x', hx', rfl⟩) _
      (mem_compH72.mp hy) _ (mem_compH72.mp hy')
      hsum_embed
    exact ⟨embedS71_injective s hxx,
      embedS71_injective s hyy⟩
  -- TilesWith 由 OR + 基数
  have hcardprod : B.card * (compH72 s A).card
      = Fintype.card (ZMod (q ^ 2) × ZMod (r ^ 2)) := by
    have h := (or68_card_of_tilesWith htiles).2
    rw [Finset.card_image_of_injective _
      (embedS71_injective s), ← compH72_card s A] at h
    rw [h]
    simp [CRTBox.Crt, Fintype.card_prod, ZMod.card]
  have htilesH : TilesWith B ↑(compH72 s A) :=
    tilesWith_of_or68_card hOR hcardprod
  have hCMB70 : CM65 (B.image embedH70) :=
    (cm_embedS71 (s := 2) (t := s)).mpr hCMB
  refine ⟨hOR, htilesH, hCMB70, ?_, ?_, hsB.card_eq.symm⟩
  · calc sel65 (B.image embedH70) 0
        = sel65 (B.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 0 :=
          sel_embedS71_fst (s := 2) (t := s)
      _ = (sel65 (A.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 0).image
            (fun α => 2 + 1 - α) := hsel0
      _ = (sel65 (A.image embedH70) 0).image
            (fun α => 3 - α) := by
          rw [sel_embedS71_fst (s := s) (t := 2)]
          rfl
  · calc sel65 (B.image embedH70) 1
        = sel65 (B.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 1 :=
          sel_embedS71_snd (s := 2) (t := s)
      _ = (sel65 (A.image
            (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) 1).image
            (fun β => 2 + 1 - β) := hsel1
      _ = (sel65 (A.image embedH70) 1).image
            (fun β => 3 - β) := by
          rw [sel_embedS71_snd (s := s) (t := 2)]
          rfl

/-- 横向铺砌 ⇒ actual CM（嵌入形）：补集提升为
第三坐标平凡的集合，`cm65_of_tiles`（dummy 素数
避开重合）+ dummy 转移。 -/
theorem cm_of_tilesH72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {D : Set (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (htiles : TilesWith A D) :
    CM65 (A.image embedH70) := by
  classical
  obtain ⟨s, hsge, hsprime⟩ :=
    Nat.exists_infinite_primes (max q r + 1)
  haveI : NeZero s := ⟨hsprime.ne_zero⟩
  have hsq : q ≠ s := by
    have h1 : q ≤ max q r := le_max_left q r
    omega
  have hsr : r ≠ s := by
    have h1 : r ≤ max q r := le_max_right q r
    omega
  have htiles_embed : CRTBox.Tiles
      (A.image (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) := by
    refine ⟨{z | (z.1, z.2.1) ∈ D}, fun z => ?_⟩
    obtain ⟨⟨⟨x, hx⟩, ⟨d, hd⟩⟩, hsum, huniq⟩ :=
      htiles (z.1, z.2.1)
    haveI : Subsingleton (ZMod (s ^ 0)) :=
      inferInstanceAs (Subsingleton (ZMod 1))
    refine ⟨(⟨embedS71 (p := q) (q := r) (a := 2) (b := 2) s x,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩,
      ⟨(d.1, d.2, 0), by show (d.1, d.2) ∈ D; rw [Prod.eta]; exact hd⟩), ?_, ?_⟩
    · apply Prod.ext
      · show x.1 + d.1 = z.1
        exact congrArg Prod.fst hsum
      · apply Prod.ext
        · show x.2 + d.2 = z.2.1
          exact congrArg Prod.snd hsum
        · exact Subsingleton.elim _ _
    · rintro ⟨⟨u, hu⟩, ⟨c, hc⟩⟩ hsum'
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hu
      have hsum'' :
          embedS71 (p := q) (q := r) (a := 2) (b := 2) s x'
            + c = z := hsum'
      have hpair : x' + (c.1, c.2.1) = (z.1, z.2.1) := by
        refine Prod.ext ?_ ?_
        · show x'.1 + c.1 = z.1
          exact congrArg Prod.fst hsum''
        · show x'.2 + c.2.1 = z.2.1
          exact congrArg (fun w => w.2.1) hsum''
      have hred := huniq (⟨x', hx'⟩, ⟨(c.1, c.2.1), hc⟩)
        hpair
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hred
      obtain ⟨hxx, hcc⟩ := hred
      have hc_eq : c = (d.1, d.2, 0) := by
        apply Prod.ext
        · show c.1 = d.1
          exact congrArg Prod.fst hcc
        · apply Prod.ext
          · show c.2.1 = d.2
            exact congrArg Prod.snd hcc
          · exact Subsingleton.elim _ _
      simp [hxx, hc_eq]
  have hCMs : CM65 (A.image
      (embedS71 (p := q) (q := r) (a := 2) (b := 2) s)) :=
    cm65_of_tiles hq hr hsprime hqr hsq hsr htiles_embed
  exact (cm_embedS71 (s := 2) (t := s)).mpr hCMs

/-- fold 横向岸基数（一般 `a b`）：mate 存在 +
`S.card = 3p ∨ 6p` + 每片与同一 `A₀` 谱对 ⇒
`A₀.card = 3 ∨ 6`（片基数求和，actual cardinal
真证非假设）。 -/
theorem fold_card72 {a b p : ℕ} [NeZero a] [NeZero b]
    [NeZero p] {S Y : Finset (Red a b p)}
    {A₀ : Finset (ZMod (a ^ 2) × ZMod (b ^ 2))}
    (hs : IsSpectralPair S Y)
    (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hspec : ∀ j : ZMod p,
      SquareBatch4D.IsSpectralPair₂₂ A₀ (sliceH Y j)) :
    A₀.card = 3 ∨ A₀.card = 6 := by
  have hsum := sum_sliceH_card Y
  rw [Finset.sum_congr rfl
    (fun j _ => slice_card_of_fold hspec j)] at hsum
  simp only [Finset.sum_const, Finset.card_univ,
    ZMod.card p, smul_eq_mul] at hsum
  have hY : Y.card = S.card := hs.card_eq.symm
  have hp : 0 < p := NeZero.pos p
  rcases hcard with h | h
  · refine Or.inl (Nat.eq_of_mul_eq_mul_left hp ?_)
    rw [hsum, hY, h]; ring
  · refine Or.inr (Nat.eq_of_mul_eq_mul_left hp ?_)
    rw [hsum, hY, h]; ring

end Fold72

/-- **`h23` common fold 桥**（original 签名逐字
保留为显式输入）：在此输入 + mate 存在下，fold
岸 `A₀` 基数 ∈ {3,6}、自身 actual CM，且存在
只依赖 `A₀` 的同一横向补集 `D` 使一切 mate 的
每一片 OR/TilesWith 于 `D`、每片 CM、sel 恰反射。
`h23` 本体未证（文末登记），不标全证。 -/
theorem h23_common72
    (h23 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 2 3 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {S : Finset (Red 2 3 p)}
    (hS : TilesG S) (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hmate : ∃ Y : Finset (Red 2 3 p), IsSpectralPair S Y) :
    ∃ A₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∃ D : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        (A₀.card = 3 ∨ A₀.card = 6) ∧
          CM65 (A₀.image embedH70) ∧
          ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            OR68 (sliceH Y j) D ∧
              TilesWith (sliceH Y j) ↑D ∧
              CM65 ((sliceH Y j).image embedH70) ∧
              sel65 ((sliceH Y j).image embedH70) 0 =
                (sel65 (A₀.image embedH70) 0).image
                  (fun α => 3 - α) ∧
              sel65 ((sliceH Y j).image embedH70) 1 =
                (sel65 (A₀.image embedH70) 1).image
                  (fun β => 3 - β) ∧
              (sliceH Y j).card = A₀.card := by
  obtain ⟨A₀, hspec⟩ := h23 p hp hp2 hp3 S hS hcard
  obtain ⟨Y₀, hs₀⟩ := hmate
  have hAcard : A₀.card = 3 ∨ A₀.card = 6 :=
    fold_card72 hs₀ hcard (hspec Y₀ hs₀)
  have hAne : A₀.Nonempty := by
    rw [← Finset.card_pos]
    rcases hAcard with h | h <;> omega
  have hslicene : (sliceH Y₀ 0).Nonempty := by
    rw [← Finset.card_pos,
      slice_card_of_fold (hspec Y₀ hs₀) 0]
    exact Finset.card_pos.mpr hAne
  obtain ⟨C₀, hC₀⟩ := twoPrimeCanonicalSupply22_23
    (by norm_num) (by norm_num) (by norm_num)
    (sliceH Y₀ 0) hslicene
  have hAtiles : TilesWith A₀ C₀ :=
    hC₀ A₀ (SquareBatch4D.spectralPair₂₂_symm
      (hspec Y₀ hs₀ 0))
  have hACM : CM65 (A₀.image embedH70) :=
    cm_of_tilesH72 (by norm_num) (by norm_num)
      (by norm_num) hAtiles
  obtain ⟨D, hD⟩ := cm_source_common72 (by norm_num)
    (by norm_num) (by norm_num) hACM
  exact ⟨A₀, D, hAcard, hACM,
    fun Y hY j => hD (sliceH Y j) (hspec Y hY j)⟩

/-- **`h32` common fold 桥**（镜像，original 签名
逐字保留）。 -/
theorem h32_common72
    (h32 : ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 →
      p ≠ 3 → ∀ S : Finset (Red 3 2 p), TilesG S →
        (S.card = 3 * p ∨ S.card = 6 * p) →
        ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            SquareBatch4D.IsSpectralPair₂₂ A₀
              (sliceH Y j))
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {S : Finset (Red 3 2 p)}
    (hS : TilesG S) (hcard : S.card = 3 * p ∨ S.card = 6 * p)
    (hmate : ∃ Y : Finset (Red 3 2 p), IsSpectralPair S Y) :
    ∃ A₀ : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
      ∃ D : Finset (ZMod (3 ^ 2) × ZMod (2 ^ 2)),
        (A₀.card = 3 ∨ A₀.card = 6) ∧
          CM65 (A₀.image embedH70) ∧
          ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
          ∀ j : ZMod p,
            OR68 (sliceH Y j) D ∧
              TilesWith (sliceH Y j) ↑D ∧
              CM65 ((sliceH Y j).image embedH70) ∧
              sel65 ((sliceH Y j).image embedH70) 0 =
                (sel65 (A₀.image embedH70) 0).image
                  (fun α => 3 - α) ∧
              sel65 ((sliceH Y j).image embedH70) 1 =
                (sel65 (A₀.image embedH70) 1).image
                  (fun β => 3 - β) ∧
              (sliceH Y j).card = A₀.card := by
  obtain ⟨A₀, hspec⟩ := h32 p hp hp2 hp3 S hS hcard
  obtain ⟨Y₀, hs₀⟩ := hmate
  have hAcard : A₀.card = 3 ∨ A₀.card = 6 :=
    fold_card72 hs₀ hcard (hspec Y₀ hs₀)
  have hAne : A₀.Nonempty := by
    rw [← Finset.card_pos]
    rcases hAcard with h | h <;> omega
  have hslicene : (sliceH Y₀ 0).Nonempty := by
    rw [← Finset.card_pos,
      slice_card_of_fold (hspec Y₀ hs₀) 0]
    exact Finset.card_pos.mpr hAne
  obtain ⟨C₀, hC₀⟩ := twoPrimeCanonicalSupply22_32
    (by norm_num) (by norm_num) (by norm_num)
    (sliceH Y₀ 0) hslicene
  have hAtiles : TilesWith A₀ C₀ :=
    hC₀ A₀ (SquareBatch4D.spectralPair₂₂_symm
      (hspec Y₀ hs₀ 0))
  have hACM : CM65 (A₀.image embedH70) :=
    cm_of_tilesH72 (by norm_num) (by norm_num)
      (by norm_num) hAtiles
  obtain ⟨D, hD⟩ := cm_source_common72 (by norm_num)
    (by norm_num) (by norm_num) hACM
  exact ⟨A₀, D, hAcard, hACM,
    fun Y hY j => hD (sliceH Y j) (hspec Y hY j)⟩

/-! ## §5 hquota / horEven / horOdd 的 actual-CM-source 子类 -/

section Binary72
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **`horEven` 的 actual-CM-source 子类**：actual
smaller CM 源 `A`（`|A| = qr`）供给且一切 mate
每片是 `A` 的真谱 mate ⇒ common `ε`（只依赖
`A`）使每片 OR/TilesWith 于同一 `compD68 ε`、
每片 CM、sel 反射、片基数恰 `qr`。actual source
的存在是 `horEven` 本体残余，此处显式呈现、
不打包为 supply Prop。 -/
theorem horEven_of_cm_source72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {S : Finset (Red q r 2)}
    (hsource : ∃ A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      CM65 (A.image embedH70) ∧ A.card = q * r ∧
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2,
        SquareBatch4D.IsSpectralPair₂₂ A (sliceH Y j)) :
    ∃ εq εr : Bool,
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2,
        OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr) ∧
          TilesWith (sliceH Y j)
            ↑(compD68 (q := q) (r := r) εq εr) ∧
          CM65 ((sliceH Y j).image embedH70) ∧
          (sliceH Y j).card = q * r := by
  obtain ⟨A, hCM, hcard, hspec⟩ := hsource
  obtain ⟨εq, εr, hε⟩ :=
    mate_common_square72 hq hr hqr hCM hcard
  refine ⟨εq, εr, fun Y hY j => ?_⟩
  obtain ⟨hOR, htiles, hCMB, -, -, hcardB, -, -⟩ :=
    hε (sliceH Y j) (hspec Y hY j)
  exact ⟨hOR, htiles, hCMB, hcardB⟩

/-- **`horOdd` 的 actual-CM-source 子类**（投影像
形，镜像）。 -/
theorem horOdd_of_cm_source72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {S : Finset (Red q r 2)}
    (hsource : ∃ A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      CM65 (A.image embedH70) ∧ A.card = q * r ∧
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        SquareBatch4D.IsSpectralPair₂₂ A (projH Y)) :
    ∃ εq εr : Bool,
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        OR68 (projH Y)
            (compD68 (q := q) (r := r) εq εr) ∧
          TilesWith (projH Y)
            ↑(compD68 (q := q) (r := r) εq εr) ∧
          CM65 ((projH Y).image embedH70) ∧
          (projH Y).card = q * r := by
  obtain ⟨A, hCM, hcard, hspec⟩ := hsource
  obtain ⟨εq, εr, hε⟩ :=
    mate_common_square72 hq hr hqr hCM hcard
  refine ⟨εq, εr, fun Y hY => ?_⟩
  obtain ⟨hOR, htiles, hCMB, -, -, hcardB, -, -⟩ :=
    hε (projH Y) (hspec Y hY)
  exact ⟨hOR, htiles, hCMB, hcardB⟩

/-- **`hquota` 的 actual-CM-source 子类**：同上
actual source 供给 ⇒ 每片基数恰 `qr`（`hquota`
形界以等号成立，actual quota 真证于此子类；
一般 `hquota` 本体未证，文末登记）。 -/
theorem hquota_of_cm_source72 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {S : Finset (Red q r 2)}
    (hsource : ∃ A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      CM65 (A.image embedH70) ∧ A.card = q * r ∧
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
      ∀ j : ZMod 2,
        SquareBatch4D.IsSpectralPair₂₂ A (sliceH Y j)) :
    ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
    ∀ j : ZMod 2, (sliceH Y j).card = q * r := by
  obtain ⟨A, hCM, hcard, hspec⟩ := hsource
  intro Y hY j
  rw [← (hspec Y hY j).card_eq, hcard]

/-- **aligned 不是普遍目标（分界登记）**：OR 与
TilesWith 平移不变（69A1 真消费），但含 `0` 的
`B` 平移 `(1, 0)` 后 `aligned68 false false`
必破（TOP chart 要求 low digit 为 0）。故
translated TOP mates 可使 aligned 失败而同一
OR/complement 成立；`h45_of_common_profile71`
的 aligned 条件只能作条件 consumer。 -/
theorem aligned_not_universal72 (hq : q.Prime)
    {B D : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h0 : (0 : ZMod (q ^ 2) × ZMod (r ^ 2)) ∈ B)
    (hOR : OR68 B D) (htiles : TilesWith B ↑D) :
    OR68 (B.image (· + (1, 0))) D ∧
      TilesWith (B.image (· + (1, 0))) ↑D ∧
      ¬ aligned68 (q := q) (r := r) false false
        (B.image (· + (1, 0))) := by
  refine ⟨(or68_image_add_left69 (1, 0)).mpr hOR,
    (tilesWith_image_add_left69 (1, 0)).mpr htiles, ?_⟩
  intro hal
  have hmem : (1, 0) ∈ B.image (· + (1, 0)) :=
    Finset.mem_image.mpr ⟨0, h0, by simp⟩
  obtain ⟨haxis, -⟩ := hal (1, 0) hmem
  unfold alignedAxis68 at haxis
  simp only [Bool.false_eq_true, false_or] at haxis
  have hval : (1 : ZMod (q ^ 2)).val = 1 := by
    haveI : Fact (1 < q ^ 2) := ⟨by nlinarith [hq.one_lt]⟩
    exact ZMod.val_one (q ^ 2)
  rw [hval, Nat.mod_eq_of_lt hq.one_lt] at haxis
  exact one_ne_zero haxis

end Binary72

/-! ## §6 note222 组装（batch72 A1 版，保原五接口） -/

/-- **note222 正向组装（batch72 A1 版）**：original
五接口 `h23/h32/hquota/horEven/horOdd` 与 `h45`
full-fibre corollary 逐字保留（`note222_forward70`
真消费）；结论新增 §4 的 h23/h32 common-D 片包
（mate 存在时）与 §5 的 actual-CM-source 子类
`horEven`/`horOdd`/`hquota`。五接口本体未闭合，
不宣称闭合、不标双向全过。 -/
theorem note222_forward72 (hq : q.Prime) (hr : r.Prime)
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
    ((SquareBatch52A.FKMSOdd23 ∧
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
            (compD68 (q := q) (r := r) εq εr)) := by
  refine ⟨note222_forward70 hq hr hq2 hr2 hqr h23 h32
      hquota horEven horOdd h45, ?_, ?_⟩
  · intro p _ hp hp2 hp3 S hS hcard hmate
    obtain ⟨A₀, D, hAcard, hACM, hcommon⟩ :=
      h23_common72 h23 hp hp2 hp3 hS hcard hmate
    exact ⟨A₀, D, hAcard, hACM,
      fun Y hY j => ⟨(hcommon Y hY j).1,
        (hcommon Y hY j).2.1⟩⟩
  · intro S hsource
    obtain ⟨εq, εr, hε⟩ :=
      horEven_of_cm_source72 hq hr hqr hsource
    exact ⟨εq, εr,
      fun Y hY j => (hε Y hY j).1⟩

/-! ## §7 回归真调用（非空具体，非 decide 绕过） -/

/-- 回归：70A1 `example70` 的 CM 源 `D`
（`Crt 2 3 5 2 2 0`、非空）与真谱 mate `lambda65 D`
真调用 `mate_common_profile72` / `two_mates_common72`
/ `slice_lambda_common72`：common complement OR/
TilesWith、mate CM、reflected list、pure profile、
proper slice 非空真调用。 -/
theorem example72 :
    ∃ D : Finset (CRTBox.Crt 2 3 5 2 2 0),
      CM65 D ∧ D.Nonempty ∧
        TilesWith (lambda65 D) ↑(dBox65 D) ∧
        OR68 (lambda65 D) (dBox65 D) ∧
        CM65 (lambda65 D) ∧
        sel65 (lambda65 D) 0 =
          (sel65 D 0).image (fun α => 2 + 1 - α) ∧
        (∀ v : ℕ, 1 ≤ v → v ≤ 2 →
          (CRTBox.PureZero (lambda65 D) 0 v ↔
            ∃ α ∈ sel65 D 0, v = 2 + 1 - α)) ∧
        (sel65 (lambda65 D) 0).image
            (fun α => 2 + 1 - α) = sel65 D 0 := by
  obtain ⟨D, hCMD, hDne, -, -⟩ := example70
  have hspec : IsSpectralPair D (lambda65 D) :=
    isSpectralPair_lambda65 (by norm_num) (by norm_num)
      (by norm_num) hCMD
  obtain ⟨-, htiles, hOR, hCMB, hsel0, -, -, -, hprof,
    -, -⟩ :=
    mate_common_profile72 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hCMD (lambda65 D) hspec
  obtain ⟨-, -, -, -, -, -, -, -, -, hrefl, -, -, -⟩ :=
    two_mates_common72 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hCMD hspec hspec
  exact ⟨D, hCMD, hDne, htiles, hOR, hCMB, hsel0, hprof,
    hrefl⟩

/-- 回归 square：`q=3, r=5`，LOW×LOW 源铺砌
TOP×TOP 故 actual CM（`cm_of_tilesH72` 真调用），
`mate_common_square72` 给 common `ε` 包，
`aligned_not_universal72` 登记平移分界。 -/
theorem example_square72 :
    CM65 ((lowSet68 3 ×ˢ lowSet68 5).image embedH70) ∧
      (∃ εq εr : Bool,
        ∀ B : Finset (ZMod (3 ^ 2) × ZMod (5 ^ 2)),
          SquareBatch4D.IsSpectralPair₂₂
              (lowSet68 3 ×ˢ lowSet68 5) B →
            OR68 B (compD68 (q := 3) (r := 5) εq εr) ∧
              TilesWith B
                ↑(compD68 (q := 3) (r := 5) εq εr) ∧
              B.card = 3 * 5) ∧
      ¬ aligned68 (q := 3) (r := 5) false false
        ((lowSet68 3 ×ˢ lowSet68 5).image (· + (1, 0))) := by
  classical
  have hcard : (lowSet68 3 ×ˢ lowSet68 5).card = 3 * 5 := by
    rw [Finset.card_product, lowSet68_card, lowSet68_card]
  have htiles : TilesWith (lowSet68 3 ×ˢ lowSet68 5)
      ↑(compD68 (q := 3) (r := 5) true true) := by
    apply tilesWith_compD68 hcard
    · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      obtain ⟨i, hi, rfl⟩ := mem_lowSet68.mp hx1
      obtain ⟨j, hj, rfl⟩ := mem_lowSet68.mp hx2
      obtain ⟨i', hi', rfl⟩ := mem_lowSet68.mp hy1
      obtain ⟨j', hj', rfl⟩ := mem_lowSet68.mp hy2
      simp only [chart68, axisChart68_true] at hxy
      have h1 : (i : ZMod 3) = (i' : ZMod 3) := by
        simpa using congrArg Prod.fst hxy
      have h2 : (j : ZMod 5) = (j' : ZMod 5) := by
        simpa using congrArg Prod.snd hxy
      have hii : i = i' := by
        have h := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt hi,
          ZMod.val_natCast_of_lt hi'] at h
      have hjj : j = j' := by
        have h := congrArg ZMod.val h2
        rwa [ZMod.val_natCast_of_lt hj,
          ZMod.val_natCast_of_lt hj'] at h
      simp [hii, hjj]
    · intro x _
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hCM : CM65 ((lowSet68 3 ×ˢ lowSet68 5).image
      embedH70) :=
    cm_of_tilesH72 (by norm_num) (by norm_num)
      (by norm_num) htiles
  obtain ⟨εq, εr, hε⟩ := mate_common_square72
    (by norm_num) (by norm_num) (by norm_num) hCM hcard
  have h0 : (0 : ZMod (3 ^ 2) × ZMod (5 ^ 2)) ∈
      lowSet68 3 ×ˢ lowSet68 5 :=
    Finset.mem_product.mpr
      ⟨mem_lowSet68.mpr ⟨0, by norm_num, by simp⟩,
        mem_lowSet68.mpr ⟨0, by norm_num, by simp⟩⟩
  have hOR : OR68 (lowSet68 3 ×ˢ lowSet68 5)
      (compD68 (q := 3) (r := 5) true true) :=
    (or68_card_of_tilesWith htiles).1
  obtain ⟨-, -, hnotaligned⟩ :=
    aligned_not_universal72 (by norm_num) h0 hOR htiles
  exact ⟨hCM, ⟨εq, εr, fun B hsB =>
    ⟨(hε B hsB).1, (hε B hsB).2.1,
      (hε B hsB).2.2.2.2.2.1⟩⟩, hnotaligned⟩

#check @mate_common_profile72
#check @two_mates_common72
#check @mate_sel_card72
#check @sel_singleton_cases72
#check @mate_common_square72
#check @mate_sel_singleton72
#check @slice_mate_common72
#check @slice_lambda_common72
#check @compH72_card
#check @cm_source_common72
#check @cm_of_tilesH72
#check @fold_card72
#check @h23_common72
#check @h32_common72
#check @horEven_of_cm_source72
#check @horOdd_of_cm_source72
#check @hquota_of_cm_source72
#check @aligned_not_universal72
#check @note222_forward72
#check @example72
#check @example_square72

#print axioms mate_common_profile72
#print axioms two_mates_common72
#print axioms mate_sel_card72
#print axioms sel_singleton_cases72
#print axioms mate_common_square72
#print axioms mate_sel_singleton72
#print axioms slice_mate_common72
#print axioms slice_lambda_common72
#print axioms compH72_card
#print axioms cm_source_common72
#print axioms cm_of_tilesH72
#print axioms fold_card72
#print axioms h23_common72
#print axioms h32_common72
#print axioms horEven_of_cm_source72
#print axioms horOdd_of_cm_source72
#print axioms hquota_of_cm_source72
#print axioms aligned_not_universal72
#print axioms note222_forward72
#print axioms example72
#print axioms example_square72

/-!
## 残余（精确登记）

* 本线 A1 已真证：一般指数 common reflected
  profile/OR/TilesWith across every mate（§1）、
  square common `ε` + reflected list（§2）、
  proper-slice CM 桥（actual source/selector +
  cardinal 真证，§3）、一般基数 CM 源 common
  横向补集 `compH72`（§4，推广
  `exists_common_compD71` 至基数 3 等情形）、
  `h23/h32` 输入下 fold 岸 `A₀` 基数/CM/common-D
  片包（§4）、`hquota/horEven/horOdd` 的
  actual-CM-source 子类（§5）、aligned 非普遍
  目标分界（§5）。`hNoBoth` 已由 batch71 闭合，
  本文件未再假设。
* 未证（上游缺失输入，不冒充）：202 结构定理
  本体（cut / top-line / period 三分）与 207
  归纳本体——smaller CM slice 的来源供给；
  `h23/h32` 本体（odd singleton common fold
  来源）；`hquota` 一般形（binary actual quota
  来源）；`horEven` 一般形（无 actual CM source
  时的 weighted family / `h45` 本体）与 `horOdd`
  一般形（switch-pair 方程）。note222 original
  五接口保持，`h45` full-fibre corollary 分开
  登记；只闭上述桥/子类，不标全证。顶层三平方
  正向仍 conditional，reverse 自 batch62 无条件，
  不标双向全过。
-/

end PaqBRC.SquareBatch72A1
