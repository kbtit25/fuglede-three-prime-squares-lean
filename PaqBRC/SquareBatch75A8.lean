module

public import PaqBRC.SquareBatch75A4
public import PaqBRC.SquareBatch75A5
public import PaqBRC.SquareBatch75A6

@[expose] public section

/-!
# 三平方 batch75 项 A8：horOdd 原签名组装

派单 batch75 A8。组装 A5（`horOdd_common_profile75`：
固定 `S` 标记 `eq er ∈ {1,2}` 跨 mate 固定、每 mate
`Y` 投影 CM / sel 单点 / `projH` 基数 `qr` / 单射，且
标记二分 reflected `(fq = 3-eq ∧ fr = 3-er)` ∨
both-mismatch `(fq = eq ∧ fr = er)`）+ A6
（`bothLow75/bothTop75/mixed75/mixedSwap75`：actual
数据下两岸标记相同三形 ⇒ False）+ A4
（`exists_eps_dBox65_embed75` / `or68_compD68_of_mem75`：
`dBox65 (embed (projH S))` 横向投影识别为
`compD68 εq εr`，`ε` 只依赖固定岸 `S`），得
`horOdd` 原签名（与 `SquareBatch72B4.note222_forward73`
的 `horOdd` 假设逐字一致）无条件定理 `horOdd75`。

## 路线

* 无 mate：`εq = εr = false` 任取，结论空真
  （同 A7 `horEven75` 的 `by_cases` 处理；`S` 非空、
  `|S| = qr` 本身不蕴含铺砌，A5 的 `S` 侧数据以
  存在 mate 为前提条件化）。
* 有 mate：A5 common 版给固定 `eq er` 与每 mate 二分；
  `f = e` 形按 `(eq, er) ∈ {1,2}²` 四案喂 A6 三形
  排除（actual 数据：真谱对、`|S| = |Y| = qr`、双岸
  `projH` 基数 `qr`、双岸投影 CM、两岸 sel 单点相同），
  故每 mate 必 reflected profile。
* reflected ⇒ OR：本文件
  `or68_embed_dBox65_of_reflected75`——`B = projH Y`
  投影 CM 的 `self_cover65` 给两不同点某轴差阶
  `s^(3-f) = s^e`（`f = 3-e`），而
  `dBox65 (embed (projH S))` 该轴差阶 `s^β`、
  `β ∈ {0} ∪ unsel = {0, 3-e}`，`e ∈ {1,2}` 故
  `β ≠ e`，差阶分离得嵌入形 OR；再经 A4 识别转移为
  `OR68 (projH Y) (compD68 εq εr)`，`ε` 在 `Y` 之前
  由固定岸 `S` 定死、跨 mate 共同。

无新 supply Prop、无附加假设。顶层三平方正向仍
conditional 于其余残余；reverse 自 batch62 无条件。
本文件不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch75A8

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch75A4
open PaqBRC.SquareBatch75A5
open PaqBRC.SquareBatch75A6

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §1 reflected profile ⇒ 嵌入形 digitbox OR -/

/-- **reflected sel 的 digitbox OR（嵌入形）**：
`B` 投影 CM（`|B| = qr`）、sel 单点 `{fq} / {fr}`
恰为固定源 `A` sel `{eq} / {er}`（`eq er ∈ {1,2}`）
的反射 `fq = 3 - eq`、`fr = 3 - er` ⇒
`OR68 (B.image embedH70) (dBox65 (A.image embedH70))`。
`self_cover65` 差阶 `s^e` 与 dBox 未选差阶
`s^β`（`β ∈ {0, 3-e}`）分离；第三轴 sel 空
（`sel65_third_empty70`）。不要求 `A B` 谱关系——
投影之间本无谱性，分离只用 CM + reflected sel。 -/
theorem or68_embed_dBox65_of_reflected75 (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCMB : CM65 (B.image embedH70))
    (hcardB : B.card = q * r)
    {eq er fq fr : ℕ}
    (heq : eq = 1 ∨ eq = 2) (her : er = 1 ∨ er = 2)
    (hselA0 : sel65 (A.image embedH70) 0 = {eq})
    (hselA1 : sel65 (A.image embedH70) 1 = {er})
    (hselB0 : sel65 (B.image embedH70) 0 = {fq})
    (hselB1 : sel65 (B.image embedH70) 1 = {fr})
    (hfq : fq = 3 - eq) (hfr : fr = 3 - er) :
    OR68 (B.image embedH70) (dBox65 (A.image embedH70)) := by
  intro x hx x' hx' d hd d' hd' hsum
  by_cases hxx : x = x'
  · subst hxx
    exact ⟨rfl, add_left_cancel hsum⟩
  exfalso
  -- 数值分离核：e ∈ {1,2}、β ∈ {0} ∪ (Icc 1 2 \ {e})
  -- ⇒ s^e ≠ s^β
  have key : ∀ {s β e : ℕ}, s.Prime → (e = 1 ∨ e = 2) →
      (β = 0 ∨ β ∈ Finset.Icc 1 2 \ {e}) → s ^ e ≠ s ^ β := by
    intro s β e hs he hβ hpow
    have hβe : e = β := Nat.pow_right_injective hs.two_le hpow
    rcases hβ with rfl | hβ
    · rcases he with rfl | rfl <;> omega
    · exact (Finset.mem_sdiff.mp hβ).2
        (Finset.mem_singleton.mpr hβe.symm)
  -- dBox 未选集形
  have hunsel0 : unsel65 (A.image embedH70) 0 =
      Finset.Icc 1 2 \ {eq} := by
    simp [unsel65, CRTBox.axes, hselA0]
  have hunsel1 : unsel65 (A.image embedH70) 1 =
      Finset.Icc 1 2 \ {er} := by
    simp [unsel65, CRTBox.axes, hselA1]
  have hL0 : ∀ α ∈ unsel65 (A.image embedH70) 0,
      1 ≤ α ∧ α ≤ 2 := by
    rw [hunsel0]
    intro α hα
    exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hα).1
  have hL1 : ∀ α ∈ unsel65 (A.image embedH70) 1,
      1 ≤ α ∧ α ≤ 2 := by
    rw [hunsel1]
    intro α hα
    exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hα).1
  -- d / d' 分量
  have hd1 : d.1 ∈ axisBox65 q 2 (unsel65 (A.image embedH70) 0) :=
    (Finset.mem_product.mp hd).1
  have hd'1 : d'.1 ∈
      axisBox65 q 2 (unsel65 (A.image embedH70) 0) :=
    (Finset.mem_product.mp hd').1
  have hd2 : d.2.1 ∈
      axisBox65 r 2 (unsel65 (A.image embedH70) 1) :=
    (Finset.mem_product.mp (Finset.mem_product.mp hd).2).1
  have hd'2 : d'.2.1 ∈
      axisBox65 r 2 (unsel65 (A.image embedH70) 1) :=
    (Finset.mem_product.mp (Finset.mem_product.mp hd').2).1
  -- B 两点 self-cover 三轴
  rcases self_cover65 hq hr (by norm_num) hCMB hx hx' hxx with
    ⟨α, hα, hord⟩ | ⟨β, hβ, hord⟩ | ⟨γ, hγ, -⟩
  · -- q 轴：差阶 q^(2+1-fq) = q^eq，dBox 差阶 q^β 分离
    have hαfq : α = fq := by
      rw [hselB0] at hα
      exact Finset.mem_singleton.mp hα
    have hordB : addOrderOf (x'.1 - x.1) = q ^ eq := by
      rw [hord, hαfq, hfq]
      congr 1
      rcases heq with rfl | rfl <;> norm_num
    obtain ⟨β, hβ, hordD⟩ :=
      axisBox65_sub_addOrderOf hq hL0 hd1 hd'1
    have hdiff : x'.1 - x.1 = d.1 - d'.1 := by
      have h1 : x.1 + d.1 = x'.1 + d'.1 :=
        congrArg Prod.fst hsum
      linear_combination -h1
    rw [hdiff, hordD] at hordB
    exact key hq heq (hβ.elim Or.inl
      (fun h => Or.inr (hunsel0 ▸ h))) hordB.symm
  · -- r 轴：同理
    have hβfr : β = fr := by
      rw [hselB1] at hβ
      exact Finset.mem_singleton.mp hβ
    have hordB : addOrderOf (x'.2.1 - x.2.1) = r ^ er := by
      rw [hord, hβfr, hfr]
      congr 1
      rcases her with rfl | rfl <;> norm_num
    obtain ⟨β', hβ', hordD⟩ :=
      axisBox65_sub_addOrderOf hr hL1 hd2 hd'2
    have hdiff : x'.2.1 - x.2.1 = d.2.1 - d'.2.1 := by
      have h2 : x.2.1 + d.2.1 = x'.2.1 + d'.2.1 :=
        congrArg (fun z => z.2.1) hsum
      linear_combination -h2
    rw [hdiff, hordD] at hordB
    exact key hr her (hβ'.elim Or.inl
      (fun h => Or.inr (hunsel1 ▸ h))) hordB.symm
  · -- 第三轴 sel 空，矛盾
    rw [sel65_third_empty70] at hγ
    exact Finset.notMem_empty γ hγ

/-! ## §2 horOdd 原签名组装 -/

/-- **`horOdd` 原签名无条件组装**（batch72B4
`note222_forward73` 的 `horOdd` 假设逐字形）：
`q r` 奇不同素数，`S` 非空、`|S| = qr` ⇒ 存在跨
一切 mate `Y` 共同的 `(εq, εr)` 使
`OR68 (projH Y) (compD68 εq εr)`。

证明：对 `∃ Y, IsSpectralPair S Y` 经典分情形。
有 mate 时 A5 common profile 定固定 `eq er`，
A4 `exists_eps_dBox65_embed75` 在 `A = projH S` 处
定 `ε`（只依赖固定岸）；每 mate 二分中 `f = e` 形
按 `(eq, er) ∈ {1,2}²` 四案由 A6 三形排除，
reflected 形经 §1 digitbox OR + A4
`or68_compD68_of_mem75` 转移。无 mate 时 `ε` 任取
`false`、结论空真。无新 supply Prop、无附加假设。 -/
theorem horOdd75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := q) (r := r) εq εr) := by
  intro S hSne hScard
  classical
  by_cases hmate : ∃ Y : Finset (Red q r 2),
      IsSpectralPair S Y
  · -- 有 mate：A5 common profile + A4 定 ε
    obtain ⟨eq, er, heq, her, hSside, hYside⟩ :=
      horOdd_common_profile75 hq hr hq2 hr2 hqr hSne hScard
    obtain ⟨-, -, -, -, hCMprojS, hselS0, hselS1,
      hcardprojS, -⟩ := hSside hmate
    obtain ⟨εq, εr, -, -, hmem⟩ :=
      exists_eps_dBox65_embed75 hq hr hqr hCMprojS
        hcardprojS
    refine ⟨εq, εr, fun Y hY => ?_⟩
    obtain ⟨fq, fr, -, -, -, -, -, -, hCMprojY, hselY0,
      hselY1, hcardprojY, -, hdich⟩ := hYside Y hY
    -- f = e 形由 A6 四案排除，得 reflected
    have hrefl : fq = 3 - eq ∧ fr = 3 - er := by
      rcases hdich with h | h
      · exact h
      · exfalso
        have hYcard : Y.card = q * r := by
          rw [← hY.card_eq]; exact hScard
        rcases heq with rfl | rfl <;>
          rcases her with rfl | rfl
        · exact bothLow75 hq hr hq2 hr2 hqr hY hScard
            hYcard hcardprojS hcardprojY hCMprojS
            hCMprojY hselS0 hselS1
            (by rw [hselY0, h.1]) (by rw [hselY1, h.2])
        · exact mixed75 hq hr hq2 hr2 hqr hY hScard
            hYcard hcardprojS hcardprojY hCMprojS
            hCMprojY hselS0 hselS1
            (by rw [hselY0, h.1]) (by rw [hselY1, h.2])
        · exact mixedSwap75 hq hr hq2 hr2 hqr hY hScard
            hYcard hcardprojS hcardprojY hCMprojS
            hCMprojY hselS0 hselS1
            (by rw [hselY0, h.1]) (by rw [hselY1, h.2])
        · exact bothTop75 hq hr hq2 hr2 hqr hY hScard
            hYcard hcardprojS hcardprojY hCMprojS
            hCMprojY hselS0 hselS1
            (by rw [hselY0, h.1]) (by rw [hselY1, h.2])
    -- reflected digitbox OR + A4 转移
    exact or68_compD68_of_mem75 hmem
      (or68_embed_dBox65_of_reflected75 hq hr hqr
        hCMprojY hcardprojY heq her hselS0 hselS1
        hselY0 hselY1 hrefl.1 hrefl.2)
  · -- 无 mate：ε 任取，结论对一切 Y 空真
    exact ⟨false, false, fun Y hY =>
      absurd ⟨Y, hY⟩ hmate⟩

/-! ## 回归例真调用 -/

/-- 回归 1（签名槽 ascription）：`horOdd75` 结论与
72B4 `note222_forward73` 的 `horOdd` 假设逐字同形，
可直接填入该槽位。 -/
example (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y →
        OR68 (projH Y)
          (compD68 (q := q) (r := r) εq εr) :=
  horOdd75 hq hr hq2 hr2 hqr

/-- 回归 2（真调用）：foil odd 真谱对 `q = 3, r = 5`
经 `horOdd75` 得共同 `compD68` 的投影 OR。 -/
theorem example75_a8 :
    ∃ εq εr : Bool,
      OR68 (projH (foilY68 3 5))
        (compD68 (q := 3) (r := 5) εq εr) := by
  obtain ⟨εq, εr, hε⟩ :=
    horOdd75 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (foilS68 3 5)
      foilS68_nonempty foilS68_card
  exact ⟨εq, εr, hε (foilY68 3 5)
    (foil68_spectral (by norm_num) (by norm_num))⟩

#check @or68_embed_dBox65_of_reflected75
#check @horOdd75
#check @example75_a8

#print axioms or68_embed_dBox65_of_reflected75
#print axioms horOdd75
#print axioms example75_a8

/-! ## 残余登记

* 本线闭合：`horOdd` 原签名无条件（`horOdd75`，
  与 72B4 `note222_forward73` 的 `horOdd` 假设逐字
  一致），无新 supply Prop、无附加假设。依赖链：
  A5 `horOdd_common_profile75`（固定 `eq er`、每 mate
  投影 CM/sel/基数/单射、二分）+ A6 三形排除
  （`f = e` 四案）+ 本文件 §1 reflected digitbox OR
  （`self_cover65` 差阶分离，不要求投影谱性）+ A4
  `exists_eps_dBox65_embed75` / `or68_compD68_of_mem75`
  （`ε` 由固定岸 `projH S` 定死、跨 mate 共同）。
* 无 mate 情形：`S` 非空 + `|S| = qr` 不蕴含
  `TilesG S`，A5 `S` 侧数据以存在 mate 条件化；
  本组装对 `∃ Y, IsSpectralPair S Y` 经典分情形——
  有 mate 才定 `ε`，无 mate 时 `ε = (false, false)`
  结论空真。
* 未在本线：其余残余与顶层 `note222_forward73`
  组装（协调消费 `horOdd75` 填 `horOdd` 槽）。顶层
  三平方正向仍 conditional 于其余残余；reverse 自
  batch62 无条件。不标双向全过。无最小卡点。 -/

end PaqBRC.SquareBatch75A8
