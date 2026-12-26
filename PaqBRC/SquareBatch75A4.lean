module

public import PaqBRC.SquareBatch73A2

@[expose] public section

/-!
# 三平方 batch75 项 A4：horEven receiver
# （S0 固定 ⇒ common compD68）

派单 batch75 A2（horEven 本体）：纸稿
`coordination/papers/square-even-quota-common-OR-from-smallpack-layers.md`。
本文件是 receiver 段，不重证 A2 的 hquota+CM 切片共同标记、
不重证 A3 的 73A2 `hcond` 本体；二者以显式 actual 数据假设
呈现（逐条见主定理签名与文末供给清单），不打包新 supply Prop。

## 路线（与纸稿等价的对偶取向）

纸稿固定 `S₀`、以 `Y` 两片为 layers、`S₀` 行为 orthogonal
rows，得 `S₀` profile 为 `Y` common list 的反射，故 `Y` 片
profile 跨 mate 固定。本文件取对偶：以固定岸 `S` 两片为
layers（A2 供给：两片 CM、common lists、每片 `qr`），
mate `Y` 每片为 orthogonal rows（由 `IsSpectralPair S Y`
在本文件真证：同片两点差的二元相位为 1，`μ̂` 即 `S` 的
横向 Fourier），消费 73A2 `binary_exhausted_slices73`
（`hcond` 为 A3 供给的显式输入），得每片
`OR68 (embed (sliceH Y j)) (dBox65 (embed (sliceH S 0)))`
+ TilesWith + CM + 基数 `qr`。`dBox65 (embed (sliceH S 0))`
只依赖固定的 `S₀`，§1 识别其横向投影为
`compD68 εq εr`（`ε` 由 `sel65 (embed S₀)` 决定：
sel `{1}` ↦ `ε = false`，sel `{2}` ↦ `ε = true`），
即 horEven 原签名结论形，`ε` 跨一切 mate 与片共同。
§3 另证 reflected profile：每片 `sel65` 恰为 `S₀` sel 的
反射像 `α ↦ 3 - α`（TilesWith + dBox Fourier 非零，
71A1 机制的 square 特化）。

## 定义对照

`Red/sliceH` 沿 SquareMissing/64B1；`CM65/sel65/unsel65/
dBox65/MateCover65/axisBox65/axisFourier65` 沿 65A1；
`OR68` 沿 68A1；`compD68/axisD68` 沿 68B1；
`embedH70/sel_card_eq_one70/axisBox65_two_singleton_*70`
沿 70B1；`fourier_eq_zero_of_tilesWith71/
fourier_dBox65_eq_prod71/axisFourier65_ne_zero_reflected71/
pureZero_*_of_fourier71/addOrderOf_pow_cast71` 沿 71A1；
`muFourier73/binary_exhausted_slices73` 沿 73A2；
`IsSpectralPair/fourier/productChar` 沿 ReverseDirection；
`TilesWith` 沿 SquareMissing。本文件无新定义、无新
supply Prop；`hcond` 与 A2 数据皆为定理签名中的显式假设。

顶层三平方正向仍 conditional（h23/hquota/horOdd 与
A2/A3 输入未在本文件闭合）；reverse 自 batch62 无条件。
本文件不标双向全过。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch75A4

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch64B1
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch68A1
open PaqBRC.SquareBatch68B1
open PaqBRC.SquareBatch69A1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch71A1
open PaqBRC.SquareBatch72A1
open PaqBRC.SquareBatch73A2

/-! ## §1 dBox65（嵌入形）⇒ compD68 识别 -/

section Ident75
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- sel 单点情形：CM + 基数 `qr` ⇒ 每轴 sel 为 `{1}` 或
`{2}`（70B1 `sel_card_eq_one70` + 界）。 -/
theorem sel_singleton_cases75 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r) :
    (sel65 (A.image embedH70) 0 = {1} ∨
      sel65 (A.image embedH70) 0 = {2}) ∧
    (sel65 (A.image embedH70) 1 = {1} ∨
      sel65 (A.image embedH70) 1 = {2}) := by
  obtain ⟨hu1, hv1, -⟩ := sel_card_eq_one70 hq hr hqr hCM hcard
  have hcase : ∀ i : Fin 3, CRTBox.axes 2 2 0 i = 2 →
      (sel65 (A.image embedH70) i).card = 1 →
      sel65 (A.image embedH70) i = {1} ∨
        sel65 (A.image embedH70) i = {2} := by
    intro i hax hi
    obtain ⟨α, hα⟩ := Finset.card_eq_one.mp hi
    obtain ⟨hα1, hα2⟩ := sel65_bounds (A.image embedH70) i α
      (by rw [hα]; simp)
    rw [hax] at hα2
    interval_cases α
    · exact Or.inl hα
    · exact Or.inr hα
  exact ⟨hcase 0 rfl hu1, hcase 1 rfl hv1⟩

/-- **dBox65 嵌入形识别**：CM 源 `A`（`|A| = qr`）的
canonical complement `dBox65 (embed A)` 横向投影恰为
`compD68 εq εr`，`ε` 由 `A` 的 actual sel 决定
（sel `{1}` ↦ `false`，sel `{2}` ↦ `true`，即未选反射位）。
70B1 `exists_common_compD70` 证明内的识别步抽出为独立
receiver 引理：只依赖源 `A`，不对 mate 逐个选 `ε`。 -/
theorem exists_eps_dBox65_embed75 (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r) :
    ∃ εq εr : Bool,
      (sel65 (A.image embedH70) 0 = {1} ∧ εq = false ∨
        sel65 (A.image embedH70) 0 = {2} ∧ εq = true) ∧
      (sel65 (A.image embedH70) 1 = {1} ∧ εr = false ∨
        sel65 (A.image embedH70) 1 = {2} ∧ εr = true) ∧
      ∀ y : ZMod (q ^ 2) × ZMod (r ^ 2),
        embedH70 y ∈ dBox65 (A.image embedH70) ↔
          y ∈ compD68 (q := q) (r := r) εq εr := by
  classical
  obtain ⟨hu1, hv1, hsel2⟩ :=
    sel_card_eq_one70 hq hr hqr hCM hcard
  obtain ⟨hcase0, hcase1⟩ :=
    sel_singleton_cases75 hq hr hqr hCM hcard
  have haxis : ∀ (s : ℕ) (L : Finset ℕ),
      L = {1} ∨ L = {2} →
      ∃ ε : Bool, (L = {1} ∧ ε = false ∨ L = {2} ∧ ε = true) ∧
        axisBox65 s 2 (Finset.Icc 1 2 \ L) = axisD68 ε s := by
    intro s L hL
    rcases hL with rfl | rfl
    · refine ⟨false, Or.inl ⟨rfl, rfl⟩, ?_⟩
      have h : Finset.Icc 1 2 \ ({1} : Finset ℕ) = {2} := by
        decide
      rw [h, axisBox65_two_singleton_two70]
      rfl
    · refine ⟨true, Or.inr ⟨rfl, rfl⟩, ?_⟩
      have h : Finset.Icc 1 2 \ ({2} : Finset ℕ) = {1} := by
        decide
      rw [h, axisBox65_two_singleton_one70]
      rfl
  obtain ⟨εq, hεqsel, hεq⟩ := haxis q _ hcase0
  obtain ⟨εr, hεrsel, hεr⟩ := haxis r _ hcase1
  refine ⟨εq, εr, hεqsel, hεrsel, fun y => ?_⟩
  have hunsel0 : unsel65 (A.image embedH70) 0 =
      Finset.Icc 1 2 \ sel65 (A.image embedH70) 0 := by
    simp [unsel65, CRTBox.axes]
  have hunsel1 : unsel65 (A.image embedH70) 1 =
      Finset.Icc 1 2 \ sel65 (A.image embedH70) 1 := by
    simp [unsel65, CRTBox.axes]
  have hthird : axisBox65 2 0
      (unsel65 (A.image embedH70) 2) = {0} := by
    have hunsel2 : unsel65 (A.image embedH70) 2 = ∅ := by
      unfold unsel65
      rw [hsel2]
      decide
    rw [hunsel2]
    haveI : Subsingleton (ZMod (2 ^ 0)) :=
      inferInstanceAs (Subsingleton (ZMod 1))
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro _
      exact Subsingleton.elim x 0
    · intro _
      refine mem_axisBox65.mpr
        ⟨fun α => (Finset.notMem_empty α.val α.property).elim,
          Subsingleton.elim _ _⟩
  constructor
  · intro hy
    have hy' : (y.1, y.2, (0 : ZMod (2 ^ 0))) ∈
        dBox65 (A.image embedH70) := hy
    simp only [dBox65, Finset.mem_product] at hy'
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · have h := hy'.1
      rw [hunsel0, hεq] at h
      exact h
    · have h := hy'.2.1
      rw [hunsel1, hεr] at h
      exact h
  · intro hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
    show (y.1, y.2, (0 : ZMod (2 ^ 0))) ∈
      dBox65 (A.image embedH70)
    unfold dBox65
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
      ⟨?_, ?_⟩⟩
    · rw [hunsel0, hεq]; exact hy1
    · rw [hunsel1, hεr]; exact hy2
    · rw [hthird]; exact Finset.mem_singleton_self 0

/-- **OR 转移（mem 形）**：固定 `ε` 的识别
`embed y ∈ dBox65 (embed A) ↔ y ∈ compD68 εq εr` 下，
嵌入形 OR ⇒ 横向 OR。`ε` 在调用前已由源 `A` 固定，
故对一切 `B` 共用同一 `compD68`。 -/
theorem or68_compD68_of_mem75 {εq εr : Bool}
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hmem : ∀ y : ZMod (q ^ 2) × ZMod (r ^ 2),
      embedH70 y ∈ dBox65 (A.image embedH70) ↔
        y ∈ compD68 (q := q) (r := r) εq εr)
    (hOR : OR68 (B.image embedH70)
      (dBox65 (A.image embedH70))) :
    OR68 B (compD68 (q := q) (r := r) εq εr) := by
  intro x hx x' hx' y hy y' hy' hsum
  have hsum_embed : embedH70 x + embedH70 y =
      embedH70 x' + embedH70 y' := by
    have h1 : x.1 + y.1 = x'.1 + y'.1 :=
      congrArg Prod.fst hsum
    have h2 : x.2 + y.2 = x'.2 + y'.2 :=
      congrArg Prod.snd hsum
    exact Prod.ext h1 (Prod.ext h2 rfl)
  obtain ⟨hxx, hyy⟩ := hOR _ (Finset.mem_image.mpr
    ⟨x, hx, rfl⟩) _ (Finset.mem_image.mpr ⟨x', hx', rfl⟩)
    _ ((hmem y).mpr hy) _ ((hmem y').mpr hy') hsum_embed
  exact ⟨embedH70_injective hxx, embedH70_injective hyy⟩

/-- **OR 转移**：`B` 嵌入形与 `dBox65 (embed A)`
difference-avoiding ⇒ `B` 与同一 `compD68 εq εr`（只依赖
`A`）difference-avoiding。73A2
`binary_exhausted_slices73` 输出形的直接 receiver。 -/
theorem or68_compD68_of_dBox65_embed75 (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcard : A.card = q * r)
    (hOR : OR68 (B.image embedH70) (dBox65 (A.image embedH70))) :
    ∃ εq εr : Bool,
      (sel65 (A.image embedH70) 0 = {1} ∧ εq = false ∨
        sel65 (A.image embedH70) 0 = {2} ∧ εq = true) ∧
      (sel65 (A.image embedH70) 1 = {1} ∧ εr = false ∨
        sel65 (A.image embedH70) 1 = {2} ∧ εr = true) ∧
      OR68 B (compD68 (q := q) (r := r) εq εr) := by
  obtain ⟨εq, εr, hεq, hεr, hmem⟩ :=
    exists_eps_dBox65_embed75 hq hr hqr hCM hcard
  exact ⟨εq, εr, hεq, hεr,
    or68_compD68_of_mem75 hmem hOR⟩

/-- **TilesWith 转移**：嵌入形 TilesWith + `|B| = qr` ⇒
`B` 以同一 `compD68 εq εr` 铺砌（OR 转移 + 基数，
69A1 `tilesWith_compD68_of_or69` 真消费）。 -/
theorem tilesWith_compD68_of_dBox65_embed75 (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCM : CM65 (A.image embedH70)) (hcardA : A.card = q * r)
    (hcardB : B.card = q * r)
    (htiles : TilesWith (B.image embedH70)
      ↑(dBox65 (A.image embedH70))) :
    ∃ εq εr : Bool,
      OR68 B (compD68 (q := q) (r := r) εq εr) ∧
        TilesWith B ↑(compD68 (q := q) (r := r) εq εr) := by
  obtain ⟨εq, εr, -, -, hOR⟩ :=
    or68_compD68_of_dBox65_embed75 hq hr hqr hCM hcardA
      (or68_card_of_tilesWith htiles).1
  exact ⟨εq, εr, hOR, tilesWith_compD68_of_or69 hcardB hOR⟩

end Ident75

/-! ## §2 固定岸 layers 与 orthogonality（真证） -/

section Orth75
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- 固定岸 `S` 的两层（73A2 `X : Fin 2 → Crt q r 2 2 2 0`
的 actual 形）：两片横向切片嵌入。显式集合定义，
非 supply 打包。 -/
def layers75 (S : Finset (Red q r 2)) :
    Fin 2 → Finset (CRTBox.Crt q r 2 2 2 0) :=
  ![(sliceH S 0).image embedH70, (sliceH S 1).image embedH70]

theorem layers75_zero (S : Finset (Red q r 2)) :
    layers75 S 0 = (sliceH S 0).image embedH70 := rfl

theorem layers75_one (S : Finset (Red q r 2)) :
    layers75 S 1 = (sliceH S 1).image embedH70 := rfl

/-- 切片基数和：两片恰分 `Y`（64B1 `sum_sliceH_card`
的二元展开）。 -/
theorem sliceH_card_add75 (Y : Finset (Red q r 2)) :
    (sliceH Y 0).card + (sliceH Y 1).card = Y.card := by
  have h := sum_sliceH_card (a := q) (b := r) (t := 2) Y
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    decide
  rw [huniv] at h
  simpa [Finset.sum_insert, Finset.sum_singleton] using h

/-- **`μ̂` = 固定岸横向 Fourier**：`S` 两层 projected
sum 在横向频率 `ξ`（二元分量 0）处等于 `S` 在
`(ξ.1, ξ.2, 0)` 处的 Fourier——两片求和恰还原 `S`，
二元 tag 相位为 1。 -/
theorem muFourier73_layers75 (S : Finset (Red q r 2))
    (ξ : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    muFourier73 (layers75 S) (embedH70 ξ) =
      fourier S (ξ.1, ξ.2, 0) := by
  classical
  have hlayer : ∀ j : ZMod 2,
      fourier ((sliceH S j).image embedH70) (embedH70 ξ) =
        ∑ a ∈ sliceH S j,
          ZMod.stdAddChar (a.1 * ξ.1) *
            ZMod.stdAddChar (a.2 * ξ.2) := by
    intro j
    have h := fourier_embedS71 (p := q) (q := r) (a := 2)
      (b := 2) (s := 2) (A := sliceH S j) (embedH70 ξ)
    exact h
  have hslice : ∀ j : ZMod 2,
      (∑ a ∈ sliceH S j,
        ZMod.stdAddChar (a.1 * ξ.1) *
          ZMod.stdAddChar (a.2 * ξ.2)) =
      ∑ s ∈ S.filter (fun s => s.2.2 = j),
        ZMod.stdAddChar (s.1 * ξ.1) *
          ZMod.stdAddChar (s.2.1 * ξ.2) := by
    intro j
    unfold sliceH
    rw [Finset.sum_image]
    intro y hy y' hy' he
    obtain ⟨-, hyj⟩ := Finset.mem_filter.mp hy
    obtain ⟨-, hy'j⟩ := Finset.mem_filter.mp hy'
    have he' : (y.1, y.2.1) = (y'.1, y'.2.1) := he
    have h1 : y.1 = y'.1 :=
      congrArg (fun z : ZMod (q ^ 2) × ZMod (r ^ 2) => z.1) he'
    have h2 : y.2.1 = y'.2.1 :=
      congrArg (fun z : ZMod (q ^ 2) × ZMod (r ^ 2) => z.2) he'
    exact Prod.ext h1 (Prod.ext h2 (hyj.trans hy'j.symm))
  have hpart : (∑ s ∈ S,
        ZMod.stdAddChar (s.1 * ξ.1) *
          ZMod.stdAddChar (s.2.1 * ξ.2)) =
      (∑ s ∈ S.filter (fun s => s.2.2 = 0),
        ZMod.stdAddChar (s.1 * ξ.1) *
          ZMod.stdAddChar (s.2.1 * ξ.2)) +
      ∑ s ∈ S.filter (fun s => s.2.2 = 1),
        ZMod.stdAddChar (s.1 * ξ.1) *
          ZMod.stdAddChar (s.2.1 * ξ.2) := by
    have h := Finset.sum_filter_add_sum_filter_not S
      (fun s => s.2.2 = 0)
      (fun s => ZMod.stdAddChar (s.1 * ξ.1) *
        ZMod.stdAddChar (s.2.1 * ξ.2))
    have hnot : S.filter (fun s => ¬ s.2.2 = 0) =
        S.filter (fun s => s.2.2 = 1) := by
      apply Finset.filter_congr
      intro s _
      have hj : s.2.2 = 0 ∨ s.2.2 = 1 := by
        have hdec : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
        exact hdec _
      constructor
      · intro h
        rcases hj with h0 | h1
        · exact absurd h0 h
        · exact h1
      · intro h1 h0
        rw [h1] at h0
        exact (by decide : (1 : ZMod 2) ≠ 0) h0
    rw [hnot] at h
    exact h.symm
  unfold muFourier73
  rw [Fin.sum_univ_two, layers75_zero, layers75_one,
    hlayer 0, hlayer 1, hslice 0, hslice 1, ← hpart]
  unfold ReverseDirection.fourier
  apply Finset.sum_congr rfl
  intro s _
  simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
    mul_one]

/-- **orthogonality（真谱对供给）**：`IsSpectralPair S Y`
⇒ `Y` 同片两点差是固定岸 layers 的 `μ̂` 零点
（73A2 `binary_exhausted_slices73` 的 `horth` 输入，
本文件真证，不需 A2/A3 供给）。 -/
theorem muFourier73_layers75_eq_zero_of_spectral75
    {S Y : Finset (Red q r 2)} (hSY : IsSpectralPair S Y)
    (j : ZMod 2)
    {x x' : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hx : x ∈ sliceH Y j) (hx' : x' ∈ sliceH Y j)
    (hne : x ≠ x') :
    muFourier73 (layers75 S) (embedH70 x' - embedH70 x) = 0 := by
  classical
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
  obtain ⟨hyY, hyj⟩ := Finset.mem_filter.mp hy
  obtain ⟨y', hy', hy'x'⟩ := Finset.mem_image.mp hx'
  obtain ⟨hy'Y, hy'j⟩ := Finset.mem_filter.mp hy'
  have hdiff_embed : embedH70 x' - embedH70 x =
      embedH70 (x' - x) := by
    exact Prod.ext rfl (Prod.ext rfl (sub_self _))
  rw [hdiff_embed, muFourier73_layers75]
  have hfreq : ((x' - x).1, (x' - x).2, (0 : ZMod 2)) =
      y' - y := by
    have h1 : y.1 = x.1 := congrArg Prod.fst hyx
    have h2 : y.2.1 = x.2 := congrArg Prod.snd hyx
    have h1' : y'.1 = x'.1 := congrArg Prod.fst hy'x'
    have h2' : y'.2.1 = x'.2 := congrArg Prod.snd hy'x'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show x'.1 - x.1 = y'.1 - y.1
      rw [h1, h1']
    · show x'.2 - x.2 = y'.2.1 - y.2.1
      rw [h2, h2']
    · show (0 : ZMod 2) = y'.2.2 - y.2.2
      rw [hyj, hy'j, sub_self]
  rw [hfreq]
  exact (isSpectralPair_iff_fourier.mp hSY).2 y hyY y' hy'Y
    (fun h => hne (by rw [← hyx, ← hy'x', h]))

end Orth75

/-! ## §3 reflected selected profile（TilesWith 迫使） -/

section Reflect75
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **reflected profile**：`B` 嵌入形以 `dBox65 (embed A)`
铺砌（73A2 binary 输出形）、`A, B` 皆 CM 且基数 `qr`
⇒ `B` 的 selected list 逐轴恰为 `A` 的反射像
`α ↦ 3 - α`。71A1 `mate_reflected_cm71` 的 sel 段
（dBox Fourier 在 reflected selected 频率非零 ⇒ `B`
纯零）抽出：不需要 `B` 是 `A` 的真谱 mate，只需
TilesWith——正是 binary receiver 的输出形。 -/
theorem sel_reflected_of_tilesWith_dBox75 (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r)
    {A B : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hCMA : CM65 (A.image embedH70)) (hcardA : A.card = q * r)
    (hCMB : CM65 (B.image embedH70)) (hcardB : B.card = q * r)
    (htiles : TilesWith (B.image embedH70)
      ↑(dBox65 (A.image embedH70))) :
    sel65 (B.image embedH70) 0 =
        (sel65 (A.image embedH70) 0).image (fun α => 3 - α) ∧
      sel65 (B.image embedH70) 1 =
        (sel65 (A.image embedH70) 1).image (fun β => 3 - β) := by
  classical
  set X := A.image embedH70 with hXdef
  set B' := B.image embedH70 with hBdef
  have h0 : ∀ α ∈ sel65 X 0, 1 ≤ α ∧ α ≤ 2 := by
    intro α hα
    have h := sel65_bounds X 0 α hα
    simpa [CRTBox.axes] using h
  have h1 : ∀ β ∈ sel65 X 1, 1 ≤ β ∧ β ≤ 2 := by
    intro β hβ
    have h := sel65_bounds X 1 β hβ
    simpa [CRTBox.axes] using h
  have hu : ∀ (i : Fin 3) (e : ℕ),
      CRTBox.axes 2 2 0 i = e →
      ∀ α ∈ unsel65 X i, 1 ≤ α ∧ α ≤ e := by
    intro i e he α hα
    have hmem := Finset.mem_sdiff.mp hα
    have h := Finset.mem_Icc.mp hmem.1
    rw [he] at h
    exact h
  -- reflected selected 频率处 dBox Fourier 非零 ⇒ B' 消失
  have hmixed : ∀ ξ : CRTBox.Crt q r 2 2 2 0, ξ ≠ 0 →
      (addOrderOf ξ.1 = 1 ∨
        ∃ α ∈ sel65 X 0, addOrderOf ξ.1 = q ^ (3 - α)) →
      (addOrderOf ξ.2.1 = 1 ∨
        ∃ β ∈ sel65 X 1, addOrderOf ξ.2.1 = r ^ (3 - β)) →
      fourier B' ξ = 0 := by
    intro ξ hξ hξ0 hξ1
    apply fourier_eq_zero_of_tilesWith71 htiles hξ
    rw [fourier_dBox65_eq_prod71 hq hr (by norm_num)]
    have hf0 : axisFourier65 q 2 (unsel65 X 0) ξ.1 ≠ 0 := by
      rcases hξ0 with h | ⟨α, hα, hord⟩
      · have hξ1' : ξ.1 = 0 :=
          AddMonoid.addOrderOf_eq_one_iff.mp h
        rw [hξ1', axisFourier65_zero hq (hu 0 2 rfl)]
        exact_mod_cast pow_ne_zero _ hq.ne_zero
      · have hunsel : unsel65 X 0 =
            Finset.Icc 1 2 \ sel65 X 0 := rfl
        rw [hunsel]
        exact axisFourier65_ne_zero_reflected71 hq h0 hα hord
    have hf1 : axisFourier65 r 2 (unsel65 X 1) ξ.2.1 ≠ 0 := by
      rcases hξ1 with h | ⟨β, hβ, hord⟩
      · have hξ2' : ξ.2.1 = 0 :=
          AddMonoid.addOrderOf_eq_one_iff.mp h
        rw [hξ2', axisFourier65_zero hr (hu 1 2 rfl)]
        exact_mod_cast pow_ne_zero _ hr.ne_zero
      · have hunsel : unsel65 X 1 =
            Finset.Icc 1 2 \ sel65 X 1 := rfl
        rw [hunsel]
        exact axisFourier65_ne_zero_reflected71 hr h1 hβ hord
    have hf2 : axisFourier65 2 0 (unsel65 X 2) ξ.2.2 ≠ 0 := by
      haveI : Subsingleton (ZMod (2 ^ 0)) :=
        inferInstanceAs (Subsingleton (ZMod 1))
      have hξ3 : ξ.2.2 = 0 := Subsingleton.elim _ _
      rw [hξ3, axisFourier65_zero (by norm_num) (hu 2 0 rfl)]
      exact_mod_cast pow_ne_zero _ (by norm_num : (2:ℕ) ≠ 0)
    exact mul_ne_zero (mul_ne_zero hf0 hf1) hf2
  have hsub0 : (sel65 X 0).image (fun α => 3 - α)
      ⊆ sel65 B' 0 := by
    intro γ hγ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
    have hαb := h0 α hα
    refine mem_sel65.mpr ⟨by omega, by
      simpa [CRTBox.axes] using (by omega : 3 - α ≤ 2), ?_⟩
    set w : ZMod (q ^ 2) := ((q ^ (α - 1) : ℕ) : ZMod (q ^ 2))
      with hw
    have hord : addOrderOf w = q ^ (3 - α) :=
      addOrderOf_pow_cast71 hq hαb
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, addOrderOf_zero] at hord
      have hlt : 1 < q ^ (3 - α) :=
        Nat.one_lt_pow (by omega) hq.one_lt
      omega
    have hfourier := hmixed (w, 0, 0)
      (fun h => hw0 (congrArg Prod.fst h))
      (Or.inr ⟨α, hα, hord⟩) (Or.inl (by simp))
    apply pureZero_fst_of_fourier71 hq (by omega) hord
    rw [← hfourier]
    unfold ReverseDirection.fourier
    apply Finset.sum_congr rfl
    intro y _
    haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
    simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
      mul_one]
  have hsub1 : (sel65 X 1).image (fun β => 3 - β)
      ⊆ sel65 B' 1 := by
    intro γ hγ
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    have hβb := h1 β hβ
    refine mem_sel65.mpr ⟨by omega, by
      simpa [CRTBox.axes] using (by omega : 3 - β ≤ 2), ?_⟩
    set w : ZMod (r ^ 2) := ((r ^ (β - 1) : ℕ) : ZMod (r ^ 2))
      with hw
    have hord : addOrderOf w = r ^ (3 - β) :=
      addOrderOf_pow_cast71 hr hβb
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, addOrderOf_zero] at hord
      have hlt : 1 < r ^ (3 - β) :=
        Nat.one_lt_pow (by omega) hr.one_lt
      omega
    have hfourier := hmixed (0, w, 0)
      (fun h => hw0 (congrArg (fun z => z.2.1) h))
      (Or.inl (by simp)) (Or.inr ⟨β, hβ, hord⟩)
    apply pureZero_snd_of_fourier71 hr (by omega) hord
    rw [← hfourier]
    unfold ReverseDirection.fourier
    apply Finset.sum_congr rfl
    intro y _
    simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
      one_mul, mul_one]
  obtain ⟨hA0, hA1, -⟩ := sel_card_eq_one70 hq hr hqr hCMA hcardA
  obtain ⟨hB0, hB1, -⟩ := sel_card_eq_one70 hq hr hqr hCMB hcardB
  have himg : ∀ (L : Finset ℕ),
      (∀ α ∈ L, 1 ≤ α ∧ α ≤ 2) → L.card = 1 →
      (L.image (fun α => 3 - α)).card = 1 := by
    intro L hL hLcard
    rw [Finset.card_image_of_injOn, hLcard]
    intro α hα α' hα' h
    simp only at h
    have hb := hL α hα
    have hb' := hL α' hα'
    omega
  exact ⟨(Finset.eq_of_subset_of_card_le hsub0
      (by rw [hB0, himg _ h0 hA0])).symm,
    (Finset.eq_of_subset_of_card_le hsub1
      (by rw [hB1, himg _ h1 hA1])).symm⟩

end Reflect75

/-! ## §4 horEven receiver 主定理（S0 固定 ⇒ common compD68） -/

section Receiver75
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- **horEven receiver**（batch75 A4 主定理）。

固定岸 `S`（`|S| = 2qr`），显式 actual 输入逐条：
* (A2) `hScm`：`S` 两片皆 CM（嵌入形）；
* (A2) `hScardSlice`：`S` 每片基数恰 `qr`；
* (A2) `hSsel0/hSsel1`：`S` 两片 common selected lists
  （等于固定片 `S₀ = sliceH S 0` 的 lists）；
* (A3) `hcond`：73A2 layer conditioning 本体在
  layers `layers75 S`、lists `sel65 (embed S₀) 0/1`
  处的实例（签名与 `binary_exhausted_slices73` 的
  `hcond` 逐字一致）。

orthogonality 与 mate 片总基数由 `IsSpectralPair S Y`
在本文件真证（§2），不需供给。结论：存在只依赖固定
`S₀` 的 `(εq, εr)`（sel `{1}` ↦ `false`、`{2}` ↦
`true`），一切 mate `Y` 每片与同一 `compD68 εq εr`
OR + TilesWith、自身 CM、基数 `qr`、sel 为 `S₀` sel
的反射像。`ε` 在 `Y` 量词之外：跨 mate 共同。 -/
theorem horEven_receiver75 (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hSne : S.Nonempty)
    (hScard : S.card = 2 * q * r)
    (hScm : ∀ j : ZMod 2,
      CM65 ((sliceH S j).image embedH70))
    (hScardSlice : ∀ j : ZMod 2, (sliceH S j).card = q * r)
    (hSsel0 : ∀ j : ZMod 2,
      sel65 ((sliceH S j).image embedH70) 0 =
        sel65 ((sliceH S 0).image embedH70) 0)
    (hSsel1 : ∀ j : ZMod 2,
      sel65 ((sliceH S j).image embedH70) 1 =
        sel65 ((sliceH S 0).image embedH70) 1)
    (hcond : ∀ (h k : ℕ) (ξ : CRTBox.Crt q r 2 2 2 0),
      1 ≤ h → 1 ≤ k →
      h ∉ sel65 ((sliceH S 0).image embedH70) 0 →
      k ∉ sel65 ((sliceH S 0).image embedH70) 1 →
      addOrderOf ξ.1 = q ^ h → addOrderOf ξ.2.1 = r ^ k →
      muFourier73 (layers75 S) ξ = 0 →
      ∃ (Aq Ar Tq Tr : ℕ)
        (M : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℤ)
        (U V : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℕ),
        0 < Tq ∧ 0 < Tr ∧ Nat.Coprime r Tq
          ∧ Nat.Coprime q Tr ∧ Nat.Coprime Tq Tr
          ∧ (∀ (α : Fin Aq) (β : Fin Ar) (u u' : Fin q)
              (v v' : Fin r),
              M (α, u) (β, v) + M (α, u') (β, v')
                = M (α, u) (β, v') + M (α, u') (β, v))
          ∧ (∀ i j, M i j = (Tq : ℤ) * (U i j : ℤ)
              + (Tr : ℤ) * (V i j : ℤ))
          ∧ (∀ i, (Tq : ℤ) ∣ rowTot73 M i)
          ∧ (∀ j, (Tr : ℤ) ∣ colTot73 M j)
          ∧ (∑ i, ∑ j, M i j = (2 : ℤ) * Tq * Tr)) :
    ∃ εq εr : Bool,
      (sel65 ((sliceH S 0).image embedH70) 0 = {1} ∧
          εq = false ∨
        sel65 ((sliceH S 0).image embedH70) 0 = {2} ∧
          εq = true) ∧
      (sel65 ((sliceH S 0).image embedH70) 1 = {1} ∧
          εr = false ∨
        sel65 ((sliceH S 0).image embedH70) 1 = {2} ∧
          εr = true) ∧
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        ∀ j : ZMod 2,
          OR68 (sliceH Y j)
              (compD68 (q := q) (r := r) εq εr) ∧
            TilesWith (sliceH Y j)
              ↑(compD68 (q := q) (r := r) εq εr) ∧
            CM65 ((sliceH Y j).image embedH70) ∧
            (sliceH Y j).card = q * r ∧
            sel65 ((sliceH Y j).image embedH70) 0 =
              (sel65 ((sliceH S 0).image embedH70) 0).image
                (fun α => 3 - α) ∧
            sel65 ((sliceH Y j).image embedH70) 1 =
              (sel65 ((sliceH S 0).image embedH70) 1).image
                (fun β => 3 - β) := by
  classical
  obtain ⟨εq, εr, hεq, hεr, hmem⟩ :=
    exists_eps_dBox65_embed75 hq hr hqr (hScm 0)
      (hScardSlice 0)
  obtain ⟨hEqcard, hErcard, -⟩ :=
    sel_card_eq_one70 hq hr hqr (hScm 0) (hScardSlice 0)
  refine ⟨εq, εr, hεq, hεr, fun Y hY j => ?_⟩
  have hsel0 : ∀ t : Fin 2, sel65 (layers75 S t) 0 =
      sel65 ((sliceH S 0).image embedH70) 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact hSsel0 0
    · exact hSsel0 1
  have hsel1 : ∀ t : Fin 2, sel65 (layers75 S t) 1 =
      sel65 ((sliceH S 0).image embedH70) 1 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact hSsel1 0
    · exact hSsel1 1
  have hcard : ∀ t : Fin 2, (layers75 S t).card = q * r := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [layers75_zero,
        Finset.card_image_of_injective _ embedH70_injective]
      exact hScardSlice 0
    · rw [layers75_one,
        Finset.card_image_of_injective _ embedH70_injective]
      exact hScardSlice 1
  have horth : ∀ j : ZMod 2,
      ∀ x ∈ (sliceH Y j).image embedH70,
      ∀ x' ∈ (sliceH Y j).image embedH70, x ≠ x' →
        muFourier73 (layers75 S) (x' - x) = 0 := by
    intro j x hx x' hx' hne
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x₀', hx₀', rfl⟩ := Finset.mem_image.mp hx'
    exact muFourier73_layers75_eq_zero_of_spectral75 hY j
      hx₀ hx₀' (fun h => hne (by rw [h]))
  have htotal : ((sliceH Y 0).image embedH70).card +
      ((sliceH Y 1).image embedH70).card = 2 * (q * r) := by
    rw [Finset.card_image_of_injective _ embedH70_injective,
      Finset.card_image_of_injective _ embedH70_injective,
      sliceH_card_add75, ← hY.card_eq, hScard]
    ring
  obtain ⟨hBcard, hBOR, hBtiles, hBCM⟩ :=
    binary_exhausted_slices73 hq hr hq2 hr2 hqr
      (X := layers75 S)
      (Eq := sel65 ((sliceH S 0).image embedH70) 0)
      (Er := sel65 ((sliceH S 0).image embedH70) 1)
      hsel0 hsel1 hEqcard hErcard hcard hcond
      (B := fun j => (sliceH Y j).image embedH70)
      horth htotal j
  have hslice_card : (sliceH Y j).card = q * r := by
    rwa [Finset.card_image_of_injective _
      embedH70_injective] at hBcard
  have hOR : OR68 (sliceH Y j)
      (compD68 (q := q) (r := r) εq εr) :=
    or68_compD68_of_mem75 hmem hBOR
  obtain ⟨hselY0, hselY1⟩ :=
    sel_reflected_of_tilesWith_dBox75 hq hr hqr (hScm 0)
      (hScardSlice 0) hBCM hslice_card hBtiles
  exact ⟨hOR, tilesWith_compD68_of_or69 hslice_card hOR,
    hBCM, hslice_card, hselY0, hselY1⟩

/-- **horEven 原签名组装**（72B4 `note222_forward73`
的 `horEven` 接口逐字形）：若每个 `S`（非空、基数
`2qr`）皆有 A2 数据（两片 CM / 每片 `qr` / common
lists）与 A3 `hcond`（layers `layers75 S` 处实例），
则 horEven 接口成立。假设为显式 actual 数据的合取，
非新 supply Prop；A2/A3 供给后协调直接消费。 -/
theorem horEven75_of_actual (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r)
    (hactual : ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      (∀ j : ZMod 2, CM65 ((sliceH S j).image embedH70)) ∧
      (∀ j : ZMod 2, (sliceH S j).card = q * r) ∧
      (∀ j : ZMod 2,
        sel65 ((sliceH S j).image embedH70) 0 =
          sel65 ((sliceH S 0).image embedH70) 0) ∧
      (∀ j : ZMod 2,
        sel65 ((sliceH S j).image embedH70) 1 =
          sel65 ((sliceH S 0).image embedH70) 1) ∧
      ∀ (h k : ℕ) (ξ : CRTBox.Crt q r 2 2 2 0),
        1 ≤ h → 1 ≤ k →
        h ∉ sel65 ((sliceH S 0).image embedH70) 0 →
        k ∉ sel65 ((sliceH S 0).image embedH70) 1 →
        addOrderOf ξ.1 = q ^ h → addOrderOf ξ.2.1 = r ^ k →
        muFourier73 (layers75 S) ξ = 0 →
        ∃ (Aq Ar Tq Tr : ℕ)
          (M : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℤ)
          (U V : (Fin Aq × Fin q) → (Fin Ar × Fin r) → ℕ),
          0 < Tq ∧ 0 < Tr ∧ Nat.Coprime r Tq
            ∧ Nat.Coprime q Tr ∧ Nat.Coprime Tq Tr
            ∧ (∀ (α : Fin Aq) (β : Fin Ar) (u u' : Fin q)
                (v v' : Fin r),
                M (α, u) (β, v) + M (α, u') (β, v')
                  = M (α, u) (β, v') + M (α, u') (β, v))
            ∧ (∀ i j, M i j = (Tq : ℤ) * (U i j : ℤ)
                + (Tr : ℤ) * (V i j : ℤ))
            ∧ (∀ i, (Tq : ℤ) ∣ rowTot73 M i)
            ∧ (∀ j, (Tr : ℤ) ∣ colTot73 M j)
            ∧ (∑ i, ∑ j, M i j = (2 : ℤ) * Tq * Tr)) :
    ∀ S : Finset (Red q r 2), S.Nonempty →
      S.card = 2 * q * r →
      ∃ εq εr : Bool, ∀ Y : Finset (Red q r 2),
        IsSpectralPair S Y → ∀ j : ZMod 2,
          OR68 (sliceH Y j)
            (compD68 (q := q) (r := r) εq εr) := by
  intro S hSne hScard
  obtain ⟨hScm, hScardSlice, hSsel0, hSsel1, hcond⟩ :=
    hactual S hSne hScard
  obtain ⟨εq, εr, -, -, hε⟩ :=
    horEven_receiver75 hq hr hq2 hr2 hqr hSne hScard hScm
      hScardSlice hSsel0 hSsel1 hcond
  exact ⟨εq, εr, fun Y hY j => (hε Y hY j).1⟩

end Receiver75

/-! ## §5 回归例真调用 -/

/-- 回归（无条件）：foil even 真谱对 `q=3, r=5` 的
orthogonality + 切片基数和真调用 §2。 -/
example :
    (∀ j : ZMod 2,
      ∀ x ∈ sliceH (foilY2_68 3 5) j,
      ∀ x' ∈ sliceH (foilY2_68 3 5) j, x ≠ x' →
        muFourier73 (layers75 (foilS2_68 3 5))
          (embedH70 x' - embedH70 x) = 0) ∧
    (sliceH (foilY2_68 3 5) 0).card +
      (sliceH (foilY2_68 3 5) 1).card = 30 := by
  refine ⟨fun j x hx x' hx' hne =>
    muFourier73_layers75_eq_zero_of_spectral75
      (foil2_68_spectral (by norm_num) (by norm_num)) j
      hx hx' hne, ?_⟩
  rw [sliceH_card_add75, foilY2_68_card]

/-- 回归：dBox65⇒compD68 识别真调用（`A = TOP×TOP`，
CM 显式假设形，同 70B1 回归风格）。 -/
example
    (hCM : CM65 ((topSet68 3 ×ˢ topSet68 5).image
      embedH70)) :
    ∃ εq εr : Bool,
      ∀ y : ZMod (3 ^ 2) × ZMod (5 ^ 2),
        embedH70 y ∈ dBox65
            ((topSet68 3 ×ˢ topSet68 5).image embedH70) ↔
          y ∈ compD68 (q := 3) (r := 5) εq εr := by
  obtain ⟨εq, εr, -, -, hmem⟩ :=
    exists_eps_dBox65_embed75 (by norm_num) (by norm_num)
      (by norm_num) hCM (by
        rw [Finset.card_product, topSet68_card, topSet68_card])
  exact ⟨εq, εr, hmem⟩

/-- 回归：horEven receiver 主定理真调用（foil 源岸
`q=3, r=5`，A2/A3 输入显式假设形；结论实例到 foil
mate 每片 common compD68 OR + reflected sel）。 -/
example
    (hScm : ∀ j : ZMod 2,
      CM65 ((sliceH (foilS2_68 3 5) j).image embedH70))
    (hScardSlice : ∀ j : ZMod 2,
      (sliceH (foilS2_68 3 5) j).card = 3 * 5)
    (hSsel0 : ∀ j : ZMod 2,
      sel65 ((sliceH (foilS2_68 3 5) j).image embedH70) 0 =
        sel65 ((sliceH (foilS2_68 3 5) 0).image embedH70) 0)
    (hSsel1 : ∀ j : ZMod 2,
      sel65 ((sliceH (foilS2_68 3 5) j).image embedH70) 1 =
        sel65 ((sliceH (foilS2_68 3 5) 0).image embedH70) 1)
    (hcond : ∀ (h k : ℕ) (ξ : CRTBox.Crt 3 5 2 2 2 0),
      1 ≤ h → 1 ≤ k →
      h ∉ sel65 ((sliceH (foilS2_68 3 5) 0).image
        embedH70) 0 →
      k ∉ sel65 ((sliceH (foilS2_68 3 5) 0).image
        embedH70) 1 →
      addOrderOf ξ.1 = 3 ^ h → addOrderOf ξ.2.1 = 5 ^ k →
      muFourier73 (layers75 (foilS2_68 3 5)) ξ = 0 →
      ∃ (Aq Ar Tq Tr : ℕ)
        (M : (Fin Aq × Fin 3) → (Fin Ar × Fin 5) → ℤ)
        (U V : (Fin Aq × Fin 3) → (Fin Ar × Fin 5) → ℕ),
        0 < Tq ∧ 0 < Tr ∧ Nat.Coprime 5 Tq
          ∧ Nat.Coprime 3 Tr ∧ Nat.Coprime Tq Tr
          ∧ (∀ (α : Fin Aq) (β : Fin Ar) (u u' : Fin 3)
              (v v' : Fin 5),
              M (α, u) (β, v) + M (α, u') (β, v')
                = M (α, u) (β, v') + M (α, u') (β, v))
          ∧ (∀ i j, M i j = (Tq : ℤ) * (U i j : ℤ)
              + (Tr : ℤ) * (V i j : ℤ))
          ∧ (∀ i, (Tq : ℤ) ∣ rowTot73 M i)
          ∧ (∀ j, (Tr : ℤ) ∣ colTot73 M j)
          ∧ (∑ i, ∑ j, M i j = (2 : ℤ) * Tq * Tr)) :
    ∃ εq εr : Bool, ∀ j : ZMod 2,
      OR68 (sliceH (foilY2_68 3 5) j)
          (compD68 (q := 3) (r := 5) εq εr) ∧
        (sliceH (foilY2_68 3 5) j).card = 3 * 5 := by
  obtain ⟨εq, εr, -, -, hε⟩ :=
    horEven_receiver75 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      foilS2_68_nonempty foilS2_68_card hScm hScardSlice
      hSsel0 hSsel1 hcond
  refine ⟨εq, εr, fun j => ?_⟩
  obtain ⟨hOR, -, -, hcard, -, -⟩ :=
    hε (foilY2_68 3 5)
      (foil2_68_spectral (by norm_num) (by norm_num)) j
  exact ⟨hOR, hcard⟩

/-! ## 文末残余登记（精确）

* **A2 供给清单**（`horEven_receiver75` 签名内逐条）：
  对固定岸 `S`（非空、`|S| = 2qr`、q r 奇不同素数）：
  `hScm`（两片 CM 嵌入形）、`hScardSlice`（每片恰
  `qr`）、`hSsel0/hSsel1`（两片 common lists，等于
  `S₀` lists）。注意取向：本 receiver 以 `S` 两片为
  layers，故需 `S` 岸数据（非 mate `Y` 岸）；纸稿
  smallpack 路线对任一岸同等供给，协调按此实例化。
  mate 岸数据（Y 两片 CM/common lists）本 receiver
  不需要——Y 片 CM/card/sel 反射是结论而非输入。
* **A3 供给清单**：`hcond` 在 layers `layers75 S`
  （`![embed (sliceH S 0), embed (sliceH S 1)]`）、
  lists `sel65 (embed (sliceH S 0)) 0/1` 处的实例，
  签名与 73A2 `binary_exhausted_slices73` 的 `hcond`
  逐字一致（总质量 `(2:ℤ)*Tq*Tr`）。若 A3 的 hcond
  本体对任意 common-CM layers 陈述，直接实例化；
  若只对 mate 岸 layers 陈述，需其对 `S` 岸同样成立
  （两岸同为 actual CM shore，供给时核对）。
* orthogonality（`horth`）与 mate 片总基数已在本文件
  由 `IsSpectralPair S Y` 真证，不在供给清单。
* horEven 本体闭合 = A2 + A3 输入供给后消费
  `horEven75_of_actual`（结论与 72B4
  `note222_forward73` 的 `horEven` 接口逐字一致）；
  本文件单独不宣称 horEven/hquota 本体无条件闭合，
  顶层三平方正向仍 conditional，reverse 自 batch62
  无条件，不标双向全过。
-/

#check @sel_singleton_cases75
#check @exists_eps_dBox65_embed75
#check @or68_compD68_of_mem75
#check @or68_compD68_of_dBox65_embed75
#check @tilesWith_compD68_of_dBox65_embed75
#check @layers75
#check @sliceH_card_add75
#check @muFourier73_layers75
#check @muFourier73_layers75_eq_zero_of_spectral75
#check @sel_reflected_of_tilesWith_dBox75
#check @horEven_receiver75
#check @horEven75_of_actual

#print axioms sel_singleton_cases75
#print axioms exists_eps_dBox65_embed75
#print axioms or68_compD68_of_mem75
#print axioms or68_compD68_of_dBox65_embed75
#print axioms tilesWith_compD68_of_dBox65_embed75
#print axioms sliceH_card_add75
#print axioms muFourier73_layers75
#print axioms muFourier73_layers75_eq_zero_of_spectral75
#print axioms sel_reflected_of_tilesWith_dBox75
#print axioms horEven_receiver75
#print axioms horEven75_of_actual

end PaqBRC.SquareBatch75A4
