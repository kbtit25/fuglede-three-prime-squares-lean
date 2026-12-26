module

public import PaqBRC.SquareBatch57B

@[expose] public section

/-!
# 三平方 batch58 项 58B 第一路：note-215 §6 S3 真比较供给

派单：batch58 58B 第一路。目标原签名
`ParallelS3.GraphAtlasUnitlessRow11` 与
`SquareBatch11A.AtlasCrossPeriodRow11`（note-215 §6）。
57B 已证：真实比较点对（`lowP` 异、`lowQ` 同、`lowR`
异）+ `q < r` + 质量 ⇒ `X` 岸 unitless 行非空（镜像
`r < q` ⇒ `Y` 岸行）。本批从原上下文供给该比较点对，
或给出纸稿的合法替代出口形状，不新造 supply `Prop`、
不假设行。

## 本批实际结果

**比较存在性二分真证**（纸稿 §6 第 2 段的取点步）：
原上下文中 `Y` 图册片 `Y_s`（`C` 低一元单位图）经
ParallelS3 `sliceLowRUnary_of_graph`（`¬CrossAnchor Y`
+ 两岸单位图）是正确一元片，再经 6A
`atlasSliceY_of_lowR_unary`（片质量 `qr` + `¬PureTopQ Y`）
成图册片，故 `Y_s` 含每个 `B` 低位。于是：

* 若有真点 `y' ∈ Y` 使 `lowR y' ≠ c₀`（`c₀` 为图册片
  的 `C` 低位），则 `lowP y' ≠ s`（否则一元性给
  `lowR y' = c₀`），在 `Y_s` 中取同 `B` 低位的 `y`，
  `(y, y')` 即 57B 所需真实比较点对：`lowP` 异、
  `lowQ` 同、`lowR` 异
  （`exists_comparisonY_or_globalLowR`）。
* 否则 `Y` 全局 `C` 低一元（`∃ c₀ < r, ∀ y ∈ Y,
  lowR y = c₀`）——纸稿 §6 此处走 `_207 §A` coindex
  出口。本批在此情形真证 `Y` 每片图册形
  （`atlasY_of_globalLowR`），故 `Y` 岸行无条件非空
  （`rowY_of_globalLowR`，与 `q, r` 大小无关）。

镜像 `X` 侧同理（`exists_comparisonX_or_globalLowQ`、
`atlasX_of_globalLowQ`、`rowX_of_globalLowQ`）。

**消费 57B 推进原签名**：非全局一元时，比较点对 +
57B `row_nonemptyX_of_mass_and_comparison` 给 `q < r`
时 `X` 岸 unitless 行（`rowX_or_globalLowR_of_lt`：
行非空 ∨ 全局 `C` 低一元）；镜像 `r < q` 时 `Y` 岸行
（`rowY_or_globalLowQ_of_lt`）。周期行同理：
`PeriodQ X` 的整顶平移封闭含 unitless 片的片内封闭，
故两岸图册 + `¬CrossAnchor` + 质量下
`periodRowX_or_globalLowR_of_lt` /
`periodRowY_or_globalLowQ_of_lt` 给
`AtlasCrossPeriodRow11` 周期行分量 ∨ 全局一元。

## 精确残余（未核销，不冒充）

* **全局一元 coindex 出口接回对岸行**：`Y` 全局 `C` 低
  一元时纸稿走 `_207 §A` prime-power coindex 直接闭
  两岸铺砌；原签名结论仍是 `X` 岸行非空、无出口形状。
  本批只证此情形 `Y` 本岸图册/行；`X` 岸行在此情形
  仍须 coindex 本体（或等价的全局一元 ⇒ 对岸图册）
  形式化，库内无现成引理。这是
  `rowX_or_globalLowR_of_lt` 右支未消去的唯一原因
  （镜像同理）。
* **大岸行**：`q < r` 时 `Y` 岸 unitless 行（镜像
  `r < q` 时 `X` 岸行）属纸稿 §6 后两段
  （`m_(s,b) = 1` 计数 + 全 `A²B²`/顶 `C` 比较存在
  与否两支）；57B 匹配缺失标签步需小岸序，本批比较
  供给不改变该序要求。全局本岸一元时该行已由本批
  图册关闭；非全局时仍残余。
* **`AtlasCrossPeriodRow11` 交叉侧与图册缺席情形**：
  本批周期行假设两岸单位图 + 对岸 `¬CrossAnchor`；
  原签名允许一岸以 `CrossAnchor` 代替单位图，且含
  `CrossAnchor ⇒ AtlasSlice` 两分量，均未在本批
  形式化（纸稿 §3 锚周期支）。
* **219/220/221**：本路未触（第二路），原签名本体
  仍未全证，顶层正反仍条件，不标过 Lean。

不改命题、不加实质假设；全局一元以显式析取支登记，
非条件别名供给。
-/

namespace PaqBRC.SquareBatch58B

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B
  PaqBRC.SquareBatch5A PaqBRC.SquareBatch6A
  PaqBRC.SquareBatch9A PaqBRC.SquareBatch57B
  PaqBRC.ParallelS3

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 比较点对供给二分（图册片取同 `B`/`C` 低位点） -/

/-- **`Y` 侧比较供给二分**（note-215 §6 第 2 段）：
两岸单位图 + `¬CrossAnchor Y` 使图册片 `Y_s` 正确
`C` 低一元且成图册（含每个 `B` 低位）；异 `C` 低真点
存在时与片内同 `B` 低点构成真实比较点对
（`lowP` 异、`lowQ` 同、`lowR` 异），否则 `Y` 全局
`C` 低一元（纸稿 coindex 出口情形）。 -/
theorem exists_comparisonY_or_globalLowR (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    (∃ y ∈ Y, ∃ y' ∈ Y, lowP y ≠ lowP y' ∧
      lowQ y = lowQ y' ∧ lowR y ≠ lowR y') ∨
    (∃ c₀ < r, ∀ y ∈ Y, lowR y = c₀) := by
  classical
  obtain ⟨u₁, hu₁, b₁, hb₁, c₁, hc₁, hgraphX₁⟩ := hgraphX
  obtain ⟨s, hslt, b₀, hb₀, c₀, hc₀, hgraphY₁⟩ := hgraphY
  have hunary : SliceLowRUnary Y s c₀ :=
    sliceLowRUnary_of_graph hp hq hr hqr hs hcard hncrossY
      hslt hb₀ hc₀ hgraphY₁ hu₁ hb₁ hc₁ hgraphX₁
  by_cases hex : ∃ y' ∈ Y, lowR y' ≠ c₀
  · obtain ⟨y', hy'Y, hy'ne⟩ := hex
    have hcardY : Y.card = p ^ 2 * q * r := by
      rw [← hs.card_eq, hcard]
    have hatlas : AtlasSliceY Y s :=
      atlasSliceY_of_lowR_unary hp.pos hq.pos hr.pos hnQY
        hslt hc₀ hunary
        (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt)
    obtain ⟨c', -, -, hex'⟩ :=
      hatlas 0 hp.pos (lowQ y') (lowQ_lt hq.pos y')
    obtain ⟨y, hy, -⟩ := hex' 0 hr.pos
    obtain ⟨hyY, hys, -, hyb, -, -⟩ := hy
    have hyR : lowR y = c₀ := hunary y hyY hys
    refine Or.inl ⟨y, hyY, y', hy'Y, ?_, hyb, ?_⟩
    · rw [hys]
      intro h
      exact hy'ne (hunary y' hy'Y h.symm)
    · rw [hyR]
      exact Ne.symm hy'ne
  · exact Or.inr ⟨c₀, hc₀, fun y hyY => by
      by_contra hne
      exact hex ⟨y, hyY, hne⟩⟩

/-- **`X` 侧比较供给二分（镜像）**：异 `B` 低真点存在
时与图册片 `X_u` 内同 `C` 低点构成真实比较点对
（`lowP` 异、`lowR` 同、`lowQ` 异），否则 `X` 全局
`B` 低一元。 -/
theorem exists_comparisonX_or_globalLowQ (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    (∃ x ∈ X, ∃ x' ∈ X, lowP x ≠ lowP x' ∧
      lowR x = lowR x' ∧ lowQ x ≠ lowQ x') ∨
    (∃ b₀ < q, ∀ x ∈ X, lowQ x = b₀) := by
  classical
  obtain ⟨u, hu, b₀, hb₀, c₀, hc₀, hgraphX₁⟩ := hgraphX
  obtain ⟨s₁, hs₁, b₁, hb₁, c₁, hc₁, hgraphY₁⟩ := hgraphY
  have hunary : SliceLowQUnary X u b₀ :=
    sliceLowQUnary_of_graph hp hq hr hqr hs hcard hncrossX
      hu hb₀ hc₀ hgraphX₁ hs₁ hb₁ hc₁ hgraphY₁
  by_cases hex : ∃ x' ∈ X, lowQ x' ≠ b₀
  · obtain ⟨x', hx'X, hx'ne⟩ := hex
    have hatlas : AtlasSliceX X u :=
      atlasSliceX_of_lowQ_unary hp.pos hq.pos hr.pos hnRX
        hu hb₀ hunary
        (slice_mass_eq_of_card hp hs hPY hcard hu)
    obtain ⟨b', -, -, hex'⟩ :=
      hatlas 0 hp.pos (lowR x') (lowR_lt hr.pos x')
    obtain ⟨x, hx, -⟩ := hex' 0 hq.pos
    obtain ⟨hxX, hxu, -, hxδ, -, -⟩ := hx
    have hxQ : lowQ x = b₀ := hunary x hxX hxu
    refine Or.inl ⟨x, hxX, x', hx'X, ?_, hxδ, ?_⟩
    · rw [hxu]
      intro h
      exact hx'ne (hunary x' hx'X h.symm)
    · rw [hxQ]
      exact Ne.symm hx'ne
  · exact Or.inr ⟨b₀, hb₀, fun x hxX => by
      by_contra hne
      exact hex ⟨x, hxX, hne⟩⟩

/-! ## 2. 全局一元情形：本岸图册与行（合法替代出口的本岸半边） -/

/-- **全局 `C` 低一元 ⇒ `Y` 每片图册形**：每片皆正确
一元片，6A 图册本体逐片适用。 -/
theorem atlasY_of_globalLowR (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hglobal : ∃ c₀ < r, ∀ y ∈ Y, lowR y = c₀) :
    ∀ s < p, AtlasSliceY Y s := by
  obtain ⟨c₀, hc₀, hglob⟩ := hglobal
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  intro s hslt
  exact atlasSliceY_of_lowR_unary hp.pos hq.pos hr.pos hnQY
    hslt hc₀ (fun y hyY _ => hglob y hyY)
    (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt)

/-- **全局 `B` 低一元 ⇒ `X` 每片图册形（镜像）**。 -/
theorem atlasX_of_globalLowQ (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    (hglobal : ∃ b₀ < q, ∀ x ∈ X, lowQ x = b₀) :
    ∀ u < p, AtlasSliceX X u := by
  obtain ⟨b₀, hb₀, hglob⟩ := hglobal
  intro u hu
  exact atlasSliceX_of_lowQ_unary hp.pos hq.pos hr.pos hnRX
    hu hb₀ (fun x hxX _ => hglob x hxX)
    (slice_mass_eq_of_card hp hs hPY hcard hu)

/-- **全局 `C` 低一元 ⇒ `Y` 岸每行非空**（与 `q, r`
大小无关；原签名 `Y` 行结论在此情形关闭）。 -/
theorem rowY_of_globalLowR (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hglobal : ∃ c₀ < r, ∀ y ∈ Y, lowR y = c₀) :
    ∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b := by
  intro s hslt i hi b hb
  obtain ⟨c₀, -, -, hex⟩ :=
    atlasY_of_globalLowR hp hq hr hs hPX hnQY hcard
      hglobal s hslt i hi b hb
  obtain ⟨y, hy, -⟩ := hex 0 hr.pos
  exact ⟨y, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩

/-- **全局 `B` 低一元 ⇒ `X` 岸每行非空（镜像）**。 -/
theorem rowX_of_globalLowQ (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    (hglobal : ∃ b₀ < q, ∀ x ∈ X, lowQ x = b₀) :
    ∀ u < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ := by
  intro u hu i hi δ hδ
  obtain ⟨b₀, -, -, hex⟩ :=
    atlasX_of_globalLowQ hp hq hr hs hPY hnRX hcard
      hglobal u hu i hi δ hδ
  obtain ⟨x, hx, -⟩ := hex 0 hq.pos
  exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

/-! ## 3. 消费 57B：unitless 行 ∨ 全局一元 -/

/-- **`X` 岸 unitless 行推进**（`q < r`）：原上下文
（两岸单位图、`¬CrossAnchor Y`、质量 `massLowR = q`、
片内 `B` 顶平移封闭）下行 `(i₀, δ)` 非空，或 `Y`
全局 `C` 低一元（coindex 残余支）。非全局时比较点对
由 §1 真供给并消费 57B
`row_nonemptyX_of_mass_and_comparison`。 -/
theorem rowX_or_globalLowR_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hqrlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (hmass : massLowR X u δ = q) :
    (∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ) ∨
    (∃ c₀ < r, ∀ y ∈ Y, lowR y = c₀) := by
  rcases exists_comparisonY_or_globalLowR hp hq hr hqr hs
      hPX hnQY hcard hncrossY hgraphX hgraphY with
    ⟨y, hy, y', hy', hP, hQ, hR⟩ | hglobal
  · exact Or.inl
      (row_nonemptyX_of_mass_and_comparison hp hq hr hpq
        hpr hqr hqrlt hs hQX hcard hu hδ hi₀ hnRX hshift
        hmass hy hy' hP hQ hR)
  · exact Or.inr hglobal

/-- **`Y` 岸 unitless 行推进（镜像，`r < q`）**：行
`(i₀, b)` 非空，或 `X` 全局 `B` 低一元。 -/
theorem rowY_or_globalLowQ_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hrqlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    (hmass : massLowQ Y s b = r) :
    (∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b) ∨
    (∃ b₀ < q, ∀ x ∈ X, lowQ x = b₀) := by
  rcases exists_comparisonX_or_globalLowQ hp hq hr hqr hs
      hPY hnRX hcard hncrossX hgraphX hgraphY with
    ⟨x, hx, x', hx', hP, hR, hQ⟩ | hglobal
  · exact Or.inl
      (row_nonemptyY_of_mass_and_comparison hp hq hr hpq
        hpr hqr hrqlt hs hRY hcard hslt hb hi₀ hnQY hshift
        hmass hx hx' hP hR hQ)
  · exact Or.inr hglobal

/-! ## 4. 消费 57B：周期行 ∨ 全局一元
（`AtlasCrossPeriodRow11` 周期分量，两岸图册情形） -/

/-- **`X` 周期行推进**（`q < r`）：`PeriodQ X` +
两岸单位图 + `¬CrossAnchor Y` + 质量均匀 ⇒ 每行非空，
或 `Y` 全局 `C` 低一元。 -/
theorem periodRowX_or_globalLowR_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hqrlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hper : PeriodQ X)
    (hmass : ∀ u < p, ∀ δ < r, massLowR X u δ = q) :
    (∀ u < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ) ∨
    (∃ c₀ < r, ∀ y ∈ Y, lowR y = c₀) := by
  rcases exists_comparisonY_or_globalLowR hp hq hr hqr hs
      hPX hnQY hcard hncrossY hgraphX hgraphY with
    ⟨y, hy, y', hy', hP, hQ, hR⟩ | hglobal
  · refine Or.inl fun u hu i hi δ hδ => ?_
    exact row_nonemptyX_of_mass_and_comparison hp hq hr hpq
      hpr hqr hqrlt hs hQX hcard hu hδ hi hnRX
      (fun x hxX _ j hj => hper x hxX j hj)
      (hmass u hu δ hδ) hy hy' hP hQ hR
  · exact Or.inr hglobal

/-- **`Y` 周期行推进（镜像，`r < q`）**。 -/
theorem periodRowY_or_globalLowQ_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hrqlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hper : PeriodR Y)
    (hmass : ∀ s < p, ∀ b < q, massLowQ Y s b = r) :
    (∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b) ∨
    (∃ b₀ < q, ∀ x ∈ X, lowQ x = b₀) := by
  rcases exists_comparisonX_or_globalLowQ hp hq hr hqr hs
      hPY hnRX hcard hncrossX hgraphX hgraphY with
    ⟨x, hx, x', hx', hP, hR, hQ⟩ | hglobal
  · refine Or.inl fun s hslt i hi b hb => ?_
    exact row_nonemptyY_of_mass_and_comparison hp hq hr hpq
      hpr hqr hrqlt hs hRY hcard hslt hb hi hnQY
      (fun y hyY _ t ht => hper y hyY t ht)
      (hmass s hslt b hb) hx hx' hP hR hQ
  · exact Or.inr hglobal

/-! ## 5. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2 < q = 3 < r = 5`）：比较供给二分在
具体素数真调用（假设为原上下文形状）。 -/
theorem example_comparisonY_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = 2 ^ 2 * 3 * 5)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < 2, ∃ b₀ < 3, ∃ c₀ < 5, ∀ j < 3,
      ∃ t < 5, foldWeight X u
        (((b₀ + 3 * j : ℕ) : ZMod (3 ^ 2)),
          ((c₀ + 5 * t : ℕ) : ZMod (5 ^ 2))) = 1)
    (hgraphY : ∃ s < 2, ∃ b₀ < 3, ∃ c₀ < 5, ∀ t < 5,
      ∃ j < 3, foldWeight Y s
        (((b₀ + 3 * j : ℕ) : ZMod (3 ^ 2)),
          ((c₀ + 5 * t : ℕ) : ZMod (5 ^ 2))) = 1) :
    (∃ y ∈ Y, ∃ y' ∈ Y, lowP y ≠ lowP y' ∧
      lowQ y = lowQ y' ∧ lowR y ≠ lowR y') ∨
    (∃ c₀ < 5, ∀ y ∈ Y, lowR y = c₀) :=
  exists_comparisonY_or_globalLowR (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hPX hnQY
    hcard hncrossY hgraphX hgraphY

/-- 例：54A/57B 路由真消费（原签名形状不改，顶层仍
条件；本批供给比较点对或全局一元析取支）。 -/
theorem example_routing58
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  example_routing57 hS3 hCross

#check @exists_comparisonY_or_globalLowR
#check @exists_comparisonX_or_globalLowQ
#check @atlasY_of_globalLowR
#check @atlasX_of_globalLowQ
#check @rowY_of_globalLowR
#check @rowX_of_globalLowQ
#check @rowX_or_globalLowR_of_lt
#check @rowY_or_globalLowQ_of_lt
#check @periodRowX_or_globalLowR_of_lt
#check @periodRowY_or_globalLowQ_of_lt
#check @example_comparisonY_235
#check @example_routing58

#print axioms exists_comparisonY_or_globalLowR
#print axioms exists_comparisonX_or_globalLowQ
#print axioms atlasY_of_globalLowR
#print axioms atlasX_of_globalLowQ
#print axioms rowY_of_globalLowR
#print axioms rowX_of_globalLowQ
#print axioms rowX_or_globalLowR_of_lt
#print axioms rowY_or_globalLowQ_of_lt
#print axioms periodRowX_or_globalLowR_of_lt
#print axioms periodRowY_or_globalLowQ_of_lt
#print axioms example_comparisonY_235
#print axioms example_routing58

end PaqBRC.SquareBatch58B
