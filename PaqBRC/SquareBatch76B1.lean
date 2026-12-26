module

public import PaqBRC.SquareBatch75B6
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.FieldTheory.Minpoly.Basic

@[expose] public section

/-!
# 三平方 batch76 线 B1：note-221 §2 One 前半

目标：与 B2 合闭 `SquareBatch11C.OneType221Core11`
（note-221 §2 一型）。本文件负责前半：75B6 PQ 平面几何
+ nonfull 精确算术消费、轴置换对齐 PR/QR（与 B3/B4
共用一次证明的接口在文末登记）、`hcase/hstruct` 一致、
`Q_E` 投影臂标签限制到真 `D` 线、Chebotarev prime
Fourier minor 秩 `= min(m_λ, d_s)`、迹
`m_λ·E·a_E/N` → 公共线长 `m` 与源标签数。

## 已有库核查（Chebotarev）

任意子集 prime Fourier 子式非零（Chebotarev）在库中
**未证**：只有连续指数 Vandermonde 版
`SquareBatch60D2.fourier_minor_ne_zero_consecutive` 与
转置朝向
`SquareBatch61D2.fourier_minor_ne_zero_consecutive_transpose`
（两文件头均登记任意子集 full-spark 残余）。真 `D` 线
行标签是 `ZMod D` 任意子集、源 `D` 顶标签任意子集，
连续版不够。故本文件自证所需子式非零（§5，系数
展开路线），不假设。

无 sorry/admit/custom axiom/新 supply Prop；不改历史
定义。残余登记见文末。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76B1

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch62B4 (CenterAbsorption)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 轴置换搬运（One/Two 共用一次证明）

`swap23 : Sq p q r → Sq p r q` 把 PR 对型搬到 PQ 位置
（inactive 轴 q 到第三轴）；`rotate : Sq p q r →
Sq q r p` 把 QR 对型搬到 PQ 位置（inactive 轴 p 到
第三轴）。谱对搬运已有 `spectralPair_swap23/rotate`
（SquareBranches）。本节补齐 `Peeled221Hyps`、对型、
平面结构、立方、吸收分拆的搬运，B3/B4 直接引用
文末登记名，勿重复造。 -/

/-- `swap23` 低/顶位读出（定义相等）。 -/
theorem lowP_swap23 (x : Sq p q r) : lowP (swap23 x) = lowP x :=
  rfl

theorem lowQ_swap23 (x : Sq p q r) : lowQ (swap23 x) = lowR x :=
  rfl

theorem lowR_swap23 (x : Sq p q r) : lowR (swap23 x) = lowQ x :=
  rfl

theorem topP_swap23 (x : Sq p q r) : topP (swap23 x) = topP x :=
  rfl

theorem topQ_swap23 (x : Sq p q r) : topQ (swap23 x) = topR x :=
  rfl

theorem topR_swap23 (x : Sq p q r) : topR (swap23 x) = topQ x :=
  rfl

/-- `rotate` 低/顶位读出（定义相等）。 -/
theorem lowP_rotate (x : Sq p q r) : lowP (rotate x) = lowQ x :=
  rfl

theorem lowQ_rotate (x : Sq p q r) : lowQ (rotate x) = lowR x :=
  rfl

theorem lowR_rotate (x : Sq p q r) : lowR (rotate x) = lowP x :=
  rfl

theorem topP_rotate (x : Sq p q r) : topP (rotate x) = topQ x :=
  rfl

theorem topQ_rotate (x : Sq p q r) : topQ (rotate x) = topR x :=
  rfl

theorem topR_rotate (x : Sq p q r) : topR (rotate x) = topP x :=
  rfl

/-- 立方沿 `swap23`：`cube (X.image swap23) a c b =
(cube X a b c).image swap23`。 -/
theorem cube_image_swap23 (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image swap23) a c b = (cube X a b c).image swap23 := by
  ext y
  constructor
  · intro hy
    unfold cube at hy
    have hy' := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'.1
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    unfold cube
    exact Finset.mem_filter.mpr
      ⟨hx, hy'.2.1, hy'.2.2.2, hy'.2.2.1⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    unfold cube at hx
    have hx' := Finset.mem_filter.mp hx
    show swap23 x ∈ cube (X.image swap23) a c b
    unfold cube
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩,
        hx'.2.1, hx'.2.2.2, hx'.2.2.1⟩

/-- 立方沿 `rotate`：`cube (X.image rotate) b c a =
(cube X a b c).image rotate`。 -/
theorem cube_image_rotate (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image rotate) b c a = (cube X a b c).image rotate := by
  ext y
  constructor
  · intro hy
    unfold cube at hy
    have hy' := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'.1
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    unfold cube
    exact Finset.mem_filter.mpr
      ⟨hx, hy'.2.2.2, hy'.2.1, hy'.2.2.1⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    unfold cube at hx
    have hx' := Finset.mem_filter.mp hx
    show rotate x ∈ cube (X.image rotate) b c a
    unfold cube
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩,
        hx'.2.2.1, hx'.2.2.2, hx'.2.1⟩

/-- `swap23` 对合、`rotate` 逆为 `rotate2`（定义相等）。 -/
theorem swap23_swap23 (x : Sq p q r) :
    swap23 (swap23 x) = x := rfl

theorem rotate2_rotate (x : Sq p q r) :
    rotate2 (rotate x) = x := rfl

theorem rotate_rotate2 (x : Sq r p q) :
    rotate (rotate2 x) = x := rfl

/-- 满原始对沿轴置换。 -/
theorem fullPrimPair_image_swap23 {X : Finset (Sq p q r)}
    (h : FullPrimPair X) : FullPrimPair (X.image swap23) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := h
  exact ⟨swap23 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    swap23 x', Finset.mem_image.mpr ⟨x', hx', rfl⟩, h1, h3, h2⟩

theorem fullPrimPair_image_rotate {X : Finset (Sq p q r)}
    (h : FullPrimPair X) : FullPrimPair (X.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := h
  exact ⟨rotate x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    rotate x', Finset.mem_image.mpr ⟨x', hx', rfl⟩, h2, h3, h1⟩

/-- 纯顶比较沿 `swap23` 拉回：像的 P/Q/R 纯顶分别给
原 P/R/Q 纯顶（故三轴无纯顶沿置换保持）。 -/
theorem pureTopP_of_image_swap23 {X : Finset (Sq p q r)}
    (h : PureTopP (X.image swap23)) : PureTopP X := by
  obtain ⟨y, hy, y', hy', h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  refine ⟨x, hx, x', hx', ?_, hlow, htop⟩
  have hfst : x.2.2 = x'.2.2 := congrArg Prod.fst h2
  have hsnd : x.2.1 = x'.2.1 := congrArg Prod.snd h2
  exact Prod.ext hsnd hfst

theorem pureTopR_of_image_swap23 {X : Finset (Sq p q r)}
    (h : PureTopQ (X.image swap23)) : PureTopR X := by
  obtain ⟨y, hy, y', hy', h1, h3, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨x, hx, x', hx', h1, h3, hlow, htop⟩

theorem pureTopQ_of_image_swap23 {X : Finset (Sq p q r)}
    (h : PureTopR (X.image swap23)) : PureTopQ X := by
  obtain ⟨y, hy, y', hy', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨x, hx, x', hx', h1, h2, hlow, htop⟩

/-- 纯顶比较沿 `rotate` 拉回：像的 P/Q/R 纯顶分别给
原 Q/R/P 纯顶。 -/
theorem pureTopQ_of_image_rotate {X : Finset (Sq p q r)}
    (h : PureTopP (X.image rotate)) : PureTopQ X := by
  obtain ⟨y, hy, y', hy', h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  refine ⟨x, hx, x', hx', ?_, ?_, hlow, htop⟩
  · exact congrArg Prod.snd h2
  · exact congrArg Prod.fst h2

theorem pureTopR_of_image_rotate {X : Finset (Sq p q r)}
    (h : PureTopQ (X.image rotate)) : PureTopR X := by
  obtain ⟨y, hy, y', hy', h1, h3, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨x, hx, x', hx', h3, h1, hlow, htop⟩

theorem pureTopP_of_image_rotate {X : Finset (Sq p q r)}
    (h : PureTopR (X.image rotate)) : PureTopP X := by
  obtain ⟨y, hy, y', hy', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨x, hx, x', hx', Prod.ext h1 h2, hlow, htop⟩

/-- 低星形沿轴置换。 -/
theorem lowStar_image_swap23 {Y : Finset (Sq p q r)}
    (hY : LowStar Y) : LowStar (Y.image swap23) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [lowP_swap23, lowQ_swap23, lowR_swap23]
  rcases hY x hx with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr (Or.inr ⟨h3, h2⟩)

theorem lowStar_image_rotate {Y : Finset (Sq p q r)}
    (hY : LowStar Y) : LowStar (Y.image rotate) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [lowP_rotate, lowQ_rotate, lowR_rotate]
  rcases hY x hx with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr ⟨h3, h1⟩)
  · exact Or.inl ⟨h2, h3⟩

/-- 满低星形沿轴置换。 -/
theorem fullLowStar_image_swap23 {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image swap23) := by
  obtain ⟨hstar, hP, hQ, hR⟩ := hY
  refine ⟨lowStar_image_swap23 hstar, ?_, ?_, ?_⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := hP a ha ha0
    exact ⟨swap23 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h1, h3, h2⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := hR c hc hc0
    exact ⟨swap23 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h1, h3, h2⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := hQ b hb hb0
    exact ⟨swap23 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h1, h3, h2⟩

theorem fullLowStar_image_rotate {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image rotate) := by
  obtain ⟨hstar, hP, hQ, hR⟩ := hY
  refine ⟨lowStar_image_rotate hstar, ?_, ?_, ?_⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := hQ b hb hb0
    exact ⟨rotate y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h2, h3, h1⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := hR c hc hc0
    exact ⟨rotate y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h2, h3, h1⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := hP a ha ha0
    exact ⟨rotate y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      h2, h3, h1⟩

/-- 中心立方沿轴置换。 -/
theorem centerCube_image_swap23 (Y : Finset (Sq p q r)) :
    centerCube (Y.image swap23) = (centerCube Y).image swap23 :=
  cube_image_swap23 Y 0 0 0

theorem centerCube_image_rotate (Y : Finset (Sq p q r)) :
    centerCube (Y.image rotate) = (centerCube Y).image rotate :=
  cube_image_rotate Y 0 0 0

/-- 顶线沿 `swap23`：P 线→P 线、R 线→Q 线、Q 线→R 线。 -/
theorem lineP_image_swap23 (x : Sq p q r) :
    (lineP x).image swap23 = lineP (swap23 x) := by
  unfold lineP
  rw [Finset.image_image]
  rfl

theorem lineR_image_swap23 (x : Sq p q r) :
    (lineR x).image swap23 = lineQ (swap23 x) := by
  unfold lineR lineQ
  rw [Finset.image_image]
  rfl

theorem lineQ_image_swap23 (x : Sq p q r) :
    (lineQ x).image swap23 = lineR (swap23 x) := by
  unfold lineQ lineR
  rw [Finset.image_image]
  rfl

/-- 顶线沿 `rotate`：Q 线→P 线、R 线→Q 线、P 线→R 线。 -/
theorem lineQ_image_rotate (x : Sq p q r) :
    (lineQ x).image rotate = lineP (rotate x) := by
  unfold lineQ lineP
  rw [Finset.image_image]
  rfl

theorem lineR_image_rotate (x : Sq p q r) :
    (lineR x).image rotate = lineQ (rotate x) := by
  unfold lineR lineQ
  rw [Finset.image_image]
  rfl

theorem lineP_image_rotate (x : Sq p q r) :
    (lineP x).image rotate = lineR (rotate x) := by
  unfold lineP lineR
  rw [Finset.image_image]
  rfl


/-- 线并沿单射坐标映射（行线保持时）：`LineUnion` 搬运
通用核，`swap23/rotate` 实例化。 -/
theorem lineUnion_image_swap23 {S : Finset (Sq p q r)}
    (h : LineUnion S) : LineUnion (S.image swap23) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := h
  refine ⟨lines.image (Finset.image swap23), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp hℓ
    rcases hline ℓ₀ hℓ₀ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨swap23 x, lineP_image_swap23 x⟩
    · exact Or.inr (Or.inr ⟨swap23 x, lineQ_image_swap23 x⟩)
    · exact Or.inr (Or.inl ⟨swap23 x, lineR_image_swap23 x⟩)
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hℓ)
    obtain ⟨ℓ₀', hℓ₀', rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hℓ')
    have hne₀ : ℓ₀ ≠ ℓ₀' := fun he => hne (by rw [he])
    have hd := hdisj (Finset.mem_coe.mpr hℓ₀)
      (Finset.mem_coe.mpr hℓ₀') hne₀
    simp only [Function.onFun, id] at hd ⊢
    rw [Finset.disjoint_iff_ne] at hd ⊢
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x', hx', hxx'⟩ := Finset.mem_image.mp hb
    exact hd x hx x' hx' (swap23_injective (hab.trans hxx'.symm))
  · rw [Finset.image_biUnion, Finset.biUnion_image]
    rfl

theorem lineUnion_image_rotate {S : Finset (Sq p q r)}
    (h : LineUnion S) : LineUnion (S.image rotate) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := h
  refine ⟨lines.image (Finset.image rotate), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp hℓ
    rcases hline ℓ₀ hℓ₀ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inr (Or.inr ⟨rotate x, lineP_image_rotate x⟩)
    · exact Or.inl ⟨rotate x, lineQ_image_rotate x⟩
    · exact Or.inr (Or.inl ⟨rotate x, lineR_image_rotate x⟩)
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hℓ)
    obtain ⟨ℓ₀', hℓ₀', rfl⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hℓ')
    have hne₀ : ℓ₀ ≠ ℓ₀' := fun he => hne (by rw [he])
    have hd := hdisj (Finset.mem_coe.mpr hℓ₀)
      (Finset.mem_coe.mpr hℓ₀') hne₀
    simp only [Function.onFun, id] at hd ⊢
    rw [Finset.disjoint_iff_ne] at hd ⊢
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x', hx', hxx'⟩ := Finset.mem_image.mp hb
    exact hd x hx x' hx' (rotate_injective (hab.trans hxx'.symm))
  · rw [Finset.image_biUnion, Finset.biUnion_image]
    rfl

/-- **`Peeled221Hyps` 沿 `swap23`**：PR 支对齐到
`(p,r,q)` 坐标的 PQ 支。B3/B4 共用，勿重复证。 -/
theorem peeled221Hyps_image_swap23 {X Y : Finset (Sq p q r)}
    (h : SquareBatch6C.Peeled221Hyps p q r X Y) :
    SquareBatch6C.Peeled221Hyps p r q (X.image swap23)
      (Y.image swap23) := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hline, hcenter⟩ := h
  refine ⟨hp, hr, hq, hpr, hpq, fun he => hqr he.symm,
    spectralPair_swap23 hs, fullPrimPair_image_swap23 hX,
    fullLowStar_image_swap23 hY,
    fun hh => hnoP (pureTopP_of_image_swap23 hh),
    fun hh => hnoR (pureTopR_of_image_swap23 hh),
    fun hh => hnoQ (pureTopQ_of_image_swap23 hh), ?_, ?_⟩
  · rw [centerCube_image_swap23]
    exact lineUnion_image_swap23 hline
  · rw [centerCube_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
    exact hcenter

/-- **`Peeled221Hyps` 沿 `rotate`**：QR 支对齐到
`(q,r,p)` 坐标的 PQ 支。B3/B4 共用，勿重复证。 -/
theorem peeled221Hyps_image_rotate {X Y : Finset (Sq p q r)}
    (h : SquareBatch6C.Peeled221Hyps p q r X Y) :
    SquareBatch6C.Peeled221Hyps q r p (X.image rotate)
      (Y.image rotate) := by
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, hX, hY, hnoP, hnoQ,
    hnoR, hline, hcenter⟩ := h
  refine ⟨hq, hr, hp, hqr, fun he => hpq he.symm,
    fun he => hpr he.symm,
    spectralPair_rotate hs, fullPrimPair_image_rotate hX,
    fullLowStar_image_rotate hY,
    fun hh => hnoQ (pureTopQ_of_image_rotate hh),
    fun hh => hnoR (pureTopR_of_image_rotate hh),
    fun hh => hnoP (pureTopP_of_image_rotate hh), ?_, ?_⟩
  · rw [centerCube_image_rotate]
    exact lineUnion_image_rotate hline
  · rw [centerCube_image_rotate,
      Finset.card_image_of_injective _ rotate_injective]
    exact hcenter

/-- 对型沿置换：PR 型（02）经 `swap23` 成 PQ 型（01）；
QR 型（12）经 `rotate` 成 PQ 型（01）。 -/
theorem pairType01_image_swap23_of_pair02
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType02 X) :
    SquareBatch4C.PairType01 (X.image swap23) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hP : topP x ≠ topP x' := by
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x ≠ topR x' := by
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hQ : topQ x = topQ x' := by
    by_contra hne
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  refine ⟨swap23 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    swap23 x', Finset.mem_image.mpr ⟨x', hx', rfl⟩,
    h1, h3, h2, ?_⟩
  ext i
  fin_cases i <;>
    simp [SquareBatch2B.mem_topDiffSet, topP_swap23, topQ_swap23,
      topR_swap23, hP, hQ, hR]

theorem pairType01_image_rotate_of_pair12
    {X : Finset (Sq p q r)} (h : SquareBatch4C.PairType12 X) :
    SquareBatch4C.PairType01 (X.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hQ : topQ x ≠ topQ x' := by
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x ≠ topR x' := by
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hP : topP x = topP x' := by
    by_contra hne
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  refine ⟨rotate x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    rotate x', Finset.mem_image.mpr ⟨x', hx', rfl⟩,
    h2, h3, h1, ?_⟩
  ext i
  fin_cases i <;>
    simp [SquareBatch2B.mem_topDiffSet, topP_rotate, topQ_rotate,
      topR_rotate, hP, hQ, hR]

/-- 平面结构沿置换：PR 平面（顶 P/R 异、顶 Q 同）经
`swap23` 成 PQ 平面；QR 平面经 `rotate` 成 PQ 平面。
立方基数界随之（`min p r`/`min q r`）。 -/
theorem planarPQ_image_swap23_of_planarPR
    {X : Finset (Sq p q r)}
    (h : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
          topQ x = topQ x') ∧
      (cube X a b c).card ≤ min p r) :
    ∀ a b c : ℕ,
      (∀ x ∈ cube (X.image swap23) a b c,
        ∀ x' ∈ cube (X.image swap23) a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube (X.image swap23) a b c).card ≤ min p r := by
  intro a b c
  rw [cube_image_swap23]
  constructor
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    have hne₀ : x ≠ x' := fun he => hne (by rw [he])
    have hh := (h a c b).1 x hx x' hx' hne₀
    exact ⟨hh.1, hh.2.1, hh.2.2⟩
  · rw [Finset.card_image_of_injective _ swap23_injective]
    exact (h a c b).2

theorem planarPQ_image_rotate_of_planarQR
    {X : Finset (Sq p q r)}
    (h : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
          topP x = topP x') ∧
      (cube X a b c).card ≤ min q r) :
    ∀ a b c : ℕ,
      (∀ x ∈ cube (X.image rotate) a b c,
        ∀ x' ∈ cube (X.image rotate) a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube (X.image rotate) a b c).card ≤ min q r := by
  intro a b c
  rw [show cube (X.image rotate) a b c =
      (cube X c a b).image rotate from cube_image_rotate X c a b]
  constructor
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    have hne₀ : x ≠ x' := fun he => hne (by rw [he])
    have hh := (h c a b).1 x hx x' hx' hne₀
    exact ⟨hh.1, hh.2.1, hh.2.2⟩
  · rw [Finset.card_image_of_injective _ rotate_injective]
    exact (h c a b).2


/-! ## §2 吸收分拆搬运与 PR/QR 几何（消费 75B6 PQ 包） -/

/-- 不交集沿单射像保持不交。 -/
theorem disjoint_image_of_injective76 {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f)
    {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_iff_ne] at h ⊢
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x', hx', hxx'⟩ := Finset.mem_image.mp hb
  exact h x hx x' hx' (hf (hab.trans hxx'.symm))

/-- 吸收分拆沿坐标映射的通用核：三块 `A B C` 的线型
分别经 `f` 映到 P/Q/R 线型。 -/
theorem centerAbsorption_image_gen {p' q' r' : ℕ}
    [NeZero p'] [NeZero q'] [NeZero r']
    {f : Sq p q r → Sq p' q' r'} (hf : Function.Injective f)
    {Y A B C : Finset (Sq p q r)}
    {LA LB LC : Sq p q r → Finset (Sq p q r)}
    (hsubA : A ⊆ centerCube Y) (hsubB : B ⊆ centerCube Y)
    (hsubC : C ⊆ centerCube Y)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C)
    (hdBC : Disjoint B C)
    (hunion : A ∪ B ∪ C = centerCube Y)
    (hlinesA : ∃ lines : Finset (Finset (Sq p q r)),
      (∀ ℓ ∈ lines, ∃ w, ℓ = LA w) ∧
      ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
      A = lines.biUnion id)
    (hlinesB : ∃ lines : Finset (Finset (Sq p q r)),
      (∀ ℓ ∈ lines, ∃ w, ℓ = LB w) ∧
      ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
      B = lines.biUnion id)
    (hlinesC : ∃ lines : Finset (Finset (Sq p q r)),
      (∀ ℓ ∈ lines, ∃ w, ℓ = LC w) ∧
      ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
      C = lines.biUnion id)
    (hcenter : (centerCube Y).image f = centerCube (Y.image f))
    (hlineA : ∀ x, (LA x).image f = lineP (f x))
    (hlineB : ∀ x, (LB x).image f = lineQ (f x))
    (hlineC : ∀ x, (LC x).image f = lineR (f x)) :
    CenterAbsorption (Y.image f) (A.image f) (B.image f)
      (C.image f) := by
  have hlines_image : ∀ (S : Finset (Sq p q r))
      (L : Sq p q r → Finset (Sq p q r))
      (L' : Sq p' q' r' → Finset (Sq p' q' r')),
      (∃ lines : Finset (Finset (Sq p q r)),
        (∀ ℓ ∈ lines, ∃ w, ℓ = L w) ∧
        ((lines : Set (Finset (Sq p q r))).PairwiseDisjoint id) ∧
        S = lines.biUnion id) →
      (∀ x, (L x).image f = L' (f x)) →
      ∃ lines : Finset (Finset (Sq p' q' r')),
        (∀ ℓ ∈ lines, ∃ w, ℓ = L' w) ∧
        ((lines : Set (Finset (Sq p' q' r'))).PairwiseDisjoint
          id) ∧
        S.image f = lines.biUnion id := by
    intro S L L' hlines hline
    obtain ⟨lines, hℓ, hdisj, rfl⟩ := hlines
    refine ⟨lines.image (Finset.image f), ?_, ?_, ?_⟩
    · intro ℓ hℓmem
      obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp hℓmem
      obtain ⟨w, rfl⟩ := hℓ ℓ₀ hℓ₀
      exact ⟨f w, hline w⟩
    · intro ℓ hℓmem ℓ' hℓ'mem hne
      obtain ⟨ℓ₀, hℓ₀, rfl⟩ := Finset.mem_image.mp
        (Finset.mem_coe.mp hℓmem)
      obtain ⟨ℓ₀', hℓ₀', rfl⟩ := Finset.mem_image.mp
        (Finset.mem_coe.mp hℓ'mem)
      have hne₀ : ℓ₀ ≠ ℓ₀' := fun he => hne (by rw [he])
      have hd := hdisj (Finset.mem_coe.mpr hℓ₀)
        (Finset.mem_coe.mpr hℓ₀') hne₀
      simp only [Function.onFun, id] at hd ⊢
      exact disjoint_image_of_injective76 hf hd
    · rw [Finset.image_biUnion, Finset.biUnion_image]
      rfl
  refine ⟨?_, ?_, ?_,
    disjoint_image_of_injective76 hf hdAB,
    disjoint_image_of_injective76 hf hdAC,
    disjoint_image_of_injective76 hf hdBC, ?_,
    hlines_image A LA lineP hlinesA hlineA,
    hlines_image B LB lineQ hlinesB hlineB,
    hlines_image C LC lineR hlinesC hlineC⟩
  · rw [← hcenter]
    exact Finset.image_subset_image hsubA
  · rw [← hcenter]
    exact Finset.image_subset_image hsubB
  · rw [← hcenter]
    exact Finset.image_subset_image hsubC
  · rw [← Finset.image_union, ← Finset.image_union, hunion,
      hcenter]

/-- 吸收分拆沿 `swap23`：`(cP,cQ,cR) ↦
(cP,cR,cQ)` 的像。 -/
theorem centerAbsorption_image_swap23 {Y cP cQ cR : Finset (Sq p q r)}
    (habs : CenterAbsorption Y cP cQ cR) :
    CenterAbsorption (Y.image swap23) (cP.image swap23)
      (cR.image swap23) (cQ.image swap23) :=
  centerAbsorption_image_gen swap23_injective
    habs.hsubP habs.hsubR habs.hsubQ
    habs.hdisjPR habs.hdisjPQ
    (Disjoint.symm habs.hdisjQR)
    (by rw [← habs.hunion]; ext x
        simp only [Finset.mem_union]; tauto)
    habs.hlinesP habs.hlinesR habs.hlinesQ
    (centerCube_image_swap23 Y).symm
    lineP_image_swap23 lineR_image_swap23 lineQ_image_swap23

/-- 顶线沿 `rotate2`：R 线→P 线、P 线→Q 线、Q 线→R 线。 -/
theorem lineR_image_rotate2 (x : Sq p q r) :
    (lineR x).image rotate2 = lineP (rotate2 x) := by
  unfold lineR lineP
  rw [Finset.image_image]
  rfl

theorem lineP_image_rotate2 (x : Sq p q r) :
    (lineP x).image rotate2 = lineQ (rotate2 x) := by
  unfold lineP lineQ
  rw [Finset.image_image]
  rfl

theorem lineQ_image_rotate2 (x : Sq p q r) :
    (lineQ x).image rotate2 = lineR (rotate2 x) := by
  unfold lineQ lineR
  rw [Finset.image_image]
  rfl

theorem lowP_rotate2 (x : Sq p q r) : lowP (rotate2 x) = lowR x :=
  rfl

theorem lowQ_rotate2 (x : Sq p q r) : lowQ (rotate2 x) = lowP x :=
  rfl

theorem lowR_rotate2 (x : Sq p q r) : lowR (rotate2 x) = lowQ x :=
  rfl

theorem topP_rotate2 (x : Sq p q r) : topP (rotate2 x) = topR x :=
  rfl

theorem topQ_rotate2 (x : Sq p q r) : topQ (rotate2 x) = topP x :=
  rfl

theorem topR_rotate2 (x : Sq p q r) : topR (rotate2 x) = topQ x :=
  rfl

theorem centerCube_image_rotate2 (Y : Finset (Sq p q r)) :
    centerCube (Y.image rotate2) = (centerCube Y).image rotate2 := by
  ext y
  constructor
  · intro hy
    unfold centerCube cube at hy
    have hy' := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'.1
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    unfold centerCube cube
    rw [lowP_rotate2, lowQ_rotate2, lowR_rotate2] at hy'
    exact Finset.mem_filter.mpr ⟨hx, hy'.2.2.1, hy'.2.2.2,
      hy'.2.1⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    unfold centerCube cube at hx
    have hx' := Finset.mem_filter.mp hx
    unfold centerCube cube
    simp only [Finset.mem_filter, lowP_rotate2, lowQ_rotate2,
      lowR_rotate2]
    exact ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩,
      hx'.2.2.2, hx'.2.1, hx'.2.2.1⟩

/-- 吸收分拆沿 `rotate2`：`(cP,cQ,cR) ↦
(cR,cP,cQ)` 的像（`rotate` 的逆向拉回用）。 -/
theorem centerAbsorption_image_rotate2
    {Y cP cQ cR : Finset (Sq p q r)}
    (habs : CenterAbsorption Y cP cQ cR) :
    CenterAbsorption (Y.image rotate2) (cR.image rotate2)
      (cP.image rotate2) (cQ.image rotate2) :=
  centerAbsorption_image_gen rotate2_injective
    habs.hsubR habs.hsubP habs.hsubQ
    (Disjoint.symm habs.hdisjPR) (Disjoint.symm habs.hdisjQR)
    habs.hdisjPQ
    (by rw [← habs.hunion]; ext x
        simp only [Finset.mem_union]; tauto)
    habs.hlinesR habs.hlinesP habs.hlinesQ
    (centerCube_image_rotate2 Y).symm
    lineR_image_rotate2 lineP_image_rotate2 lineQ_image_rotate2


/-- 低位三元组像基数沿 `swap23` 不变（`T` 计数搬运）。 -/
theorem lowTriple_card_image_swap23 (X : Finset (Sq p q r)) :
    ((X.image swap23).image
      (fun x => (lowP x, lowQ x, lowR x))).card =
    (X.image (fun x => (lowP x, lowQ x, lowR x))).card := by
  have h1 : (X.image swap23).image
        (fun x => (lowP x, lowQ x, lowR x)) =
      (X.image (fun x => (lowP x, lowQ x, lowR x))).image
        (fun t : ℕ × ℕ × ℕ => (t.1, t.2.2, t.2.1)) := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  rw [h1, Finset.card_image_of_injective]
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext hab.1 (Prod.ext hab.2.2 hab.2.1)

theorem lowTriple_card_image_rotate (X : Finset (Sq p q r)) :
    ((X.image rotate).image
      (fun x => (lowP x, lowQ x, lowR x))).card =
    (X.image (fun x => (lowP x, lowQ x, lowR x))).card := by
  have h1 : (X.image rotate).image
        (fun x => (lowP x, lowQ x, lowR x)) =
      (X.image (fun x => (lowP x, lowQ x, lowR x))).image
        (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2, t.1)) := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  rw [h1, Finset.card_image_of_injective]
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext hab.2.2 (Prod.ext hab.1 hab.2.1)

/-- **一型 PR 支几何包**（note-221 §2，`E = min p r`）：
75B6 PQ 包经 `swap23` 对齐搬运。`hmask` 为核心
`hstruct` 第二支的 mask 方程（原坐标，不经 aCount
搬运）；结论与 PQ 包同形（吸收、较小轴中心质量零、
每非空立方大小恰 `E` + 满顶像、`N = E·T`）。 -/
theorem oneType_pr_geometry76 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h02 : SquareBatch4C.PairType02 X)
    (hmask : X.card =
      p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
          topQ x = topQ x') ∧
      (cube X a b c).card ≤ min p r) :
    ∃ cP cQ cR : Finset (Sq p q r),
      CenterAbsorption Y cP cQ cR ∧
      X.card =
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      ((p < r ∧ cP.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = p ∧
          (cube X a b c).image topP = Finset.range p) ∧
        X.card = p * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card) ∨
       (r < p ∧ cR.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = r ∧
          (cube X a b c).image topR = Finset.range r) ∧
        X.card = r * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card)) := by
  obtain ⟨cP', cQ', cR', habs', -, hgeo⟩ :=
    SquareBatch75B6.oneType_pq_geometry75
      (peeled221Hyps_image_swap23 hhyps)
      (pairType01_image_swap23_of_pair02 h02)
      (planarPQ_image_swap23_of_planarPR hstruct)
  have habs : CenterAbsorption Y (cP'.image swap23)
      (cR'.image swap23) (cQ'.image swap23) := by
    have h := centerAbsorption_image_swap23 habs'
    rw [Finset.image_image] at h
    have hcomp : (swap23 ∘ swap23 : Sq p q r → Sq p q r) = id :=
      funext swap23_swap23
    rwa [hcomp, Finset.image_id] at h
  refine ⟨cP'.image swap23, cR'.image swap23,
    cQ'.image swap23, habs, hmask, ?_⟩
  have hcardX : (X.image swap23).card = X.card :=
    Finset.card_image_of_injective _ swap23_injective
  rcases hgeo with ⟨hlt, hcP, hcube, hN⟩ | ⟨hlt, hcQ, hcube, hN⟩
  · refine Or.inl ⟨hlt, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ swap23_injective]
      exact hcP
    · intro a b c hne
      have hne' : (cube (X.image swap23) a c b).Nonempty := by
        rw [cube_image_swap23]
        obtain ⟨x, hx⟩ := hne
        exact ⟨swap23 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      obtain ⟨hcard, himg⟩ := hcube a c b hne'
      rw [cube_image_swap23,
        Finset.card_image_of_injective _ swap23_injective] at hcard
      refine ⟨hcard, ?_⟩
      rw [cube_image_swap23, Finset.image_image] at himg
      exact himg
    · rw [← hcardX, hN, lowTriple_card_image_swap23]
  · refine Or.inr ⟨hlt, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ swap23_injective]
      exact hcQ
    · intro a b c hne
      have hne' : (cube (X.image swap23) a c b).Nonempty := by
        rw [cube_image_swap23]
        obtain ⟨x, hx⟩ := hne
        exact ⟨swap23 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      obtain ⟨hcard, himg⟩ := hcube a c b hne'
      rw [cube_image_swap23,
        Finset.card_image_of_injective _ swap23_injective] at hcard
      refine ⟨hcard, ?_⟩
      rw [cube_image_swap23, Finset.image_image] at himg
      exact himg
    · rw [← hcardX, hN, lowTriple_card_image_swap23]


/-- **一型 QR 支几何包**（note-221 §2，`E = min q r`）：
75B6 PQ 包经 `rotate` 对齐搬运，吸收经 `rotate2`
拉回。`hmask` 为核心 `hstruct` 第三支 mask 方程。 -/
theorem oneType_qr_geometry76 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h12 : SquareBatch4C.PairType12 X)
    (hmask : X.card =
      q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
      r * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
          topP x = topP x') ∧
      (cube X a b c).card ≤ min q r) :
    ∃ cP cQ cR : Finset (Sq p q r),
      CenterAbsorption Y cP cQ cR ∧
      X.card =
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      ((q < r ∧ cQ.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = q ∧
          (cube X a b c).image topQ = Finset.range q) ∧
        X.card = q * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card) ∨
       (r < q ∧ cR.card = 0 ∧
        (∀ a b c : ℕ, (cube X a b c).Nonempty →
          (cube X a b c).card = r ∧
          (cube X a b c).image topR = Finset.range r) ∧
        X.card = r * (X.image
          (fun x => (lowP x, lowQ x, lowR x))).card)) := by
  obtain ⟨cP', cQ', cR', habs', -, hgeo⟩ :=
    SquareBatch75B6.oneType_pq_geometry75
      (peeled221Hyps_image_rotate hhyps)
      (pairType01_image_rotate_of_pair12 h12)
      (planarPQ_image_rotate_of_planarQR hstruct)
  -- 吸收拉回：rotate2 (q,r,p 坐标) 是 rotate 的逆
  have habs : CenterAbsorption Y (cR'.image rotate2)
      (cP'.image rotate2) (cQ'.image rotate2) := by
    have h := centerAbsorption_image_rotate2 habs'
    rw [Finset.image_image] at h
    have hcomp : (rotate2 ∘ rotate : Sq p q r → Sq p q r) = id :=
      funext rotate2_rotate
    rwa [hcomp, Finset.image_id] at h
  refine ⟨cR'.image rotate2, cP'.image rotate2,
    cQ'.image rotate2, habs, hmask, ?_⟩
  have hcardX : (X.image rotate).card = X.card :=
    Finset.card_image_of_injective _ rotate_injective
  have hcube_eq : ∀ a b c : ℕ,
      cube (X.image rotate) b c a = (cube X a b c).image rotate :=
    fun a b c => cube_image_rotate X a b c
  rcases hgeo with ⟨hlt, hcP, hcube, hN⟩ | ⟨hlt, hcQ, hcube, hN⟩
  · refine Or.inl ⟨hlt, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ rotate2_injective]
      exact hcP
    · intro a b c hne
      have hne' : (cube (X.image rotate) b c a).Nonempty := by
        rw [hcube_eq]
        obtain ⟨x, hx⟩ := hne
        exact ⟨rotate x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      obtain ⟨hcard, himg⟩ := hcube b c a hne'
      rw [hcube_eq,
        Finset.card_image_of_injective _ rotate_injective] at hcard
      refine ⟨hcard, ?_⟩
      rw [hcube_eq, Finset.image_image] at himg
      exact himg
    · rw [← hcardX, hN, lowTriple_card_image_rotate]
  · refine Or.inr ⟨hlt, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ rotate2_injective]
      exact hcQ
    · intro a b c hne
      have hne' : (cube (X.image rotate) b c a).Nonempty := by
        rw [hcube_eq]
        obtain ⟨x, hx⟩ := hne
        exact ⟨rotate x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      obtain ⟨hcard, himg⟩ := hcube b c a hne'
      rw [hcube_eq,
        Finset.card_image_of_injective _ rotate_injective] at hcard
      refine ⟨hcard, ?_⟩
      rw [hcube_eq, Finset.image_image] at himg
      exact himg
    · rw [← hcardX, hN, lowTriple_card_image_rotate]


/-! ## §3 `hcase/hstruct` 一致与统一几何包 -/

/-- 对型见证顶位事实（01 型）。 -/
theorem pair01_top_facts76 {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType01 X) :
    ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧
      topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
      topR x = topR x' := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hP : topP x ≠ topP x' := by
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hQ : topQ x ≠ topQ x' := by
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x = topR x' := by
    by_contra hne
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  exact ⟨x, hx, x', hx', fun he => hP (by rw [he]),
    h1, h2, h3, hP, hQ, hR⟩

theorem pair02_top_facts76 {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType02 X) :
    ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧
      topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
      topQ x = topQ x' := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hP : topP x ≠ topP x' := by
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x ≠ topR x' := by
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hQ : topQ x = topQ x' := by
    by_contra hne
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  exact ⟨x, hx, x', hx', fun he => hP (by rw [he]),
    h1, h2, h3, hP, hR, hQ⟩

theorem pair12_top_facts76 {X : Finset (Sq p q r)}
    (h : SquareBatch4C.PairType12 X) :
    ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      lowP x = lowP x' ∧ lowQ x = lowQ x' ∧
      lowR x = lowR x' ∧
      topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
      topP x = topP x' := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, hS⟩ := h
  have hQ : topQ x ≠ topQ x' := by
    have hm : (1 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hR : topR x ≠ topR x' := by
    have hm : (2 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [hS]; simp
    rwa [SquareBatch2B.mem_topDiffSet] at hm
  have hP : topP x = topP x' := by
    by_contra hne
    have hm : (0 : Fin 3) ∈ SquareBatch2B.topDiffSet x x' := by
      rw [SquareBatch2B.mem_topDiffSet]
      exact hne
    rw [hS] at hm
    simp at hm
  exact ⟨x, hx, x', hx', fun he => hQ (by rw [he]),
    h1, h2, h3, hQ, hR, hP⟩

/-- 见证两点同属其低位立方。 -/
theorem mem_cube_self76 {X : Finset (Sq p q r)} {x : Sq p q r}
    (hx : x ∈ X) : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
  unfold cube
  exact Finset.mem_filter.mpr ⟨hx, rfl, rfl, rfl⟩

/-- **`hcase/hstruct` 一致**（核心原析取逐字）：对型支
与平面支必同指标。错位支的平面常数轴与见证顶差冲突。
结论保留每支完整内容（mask + 平面），B2 直接消费。 -/
theorem oneType_hcase_hstruct_align76 {X Y : Finset (Sq p q r)}
    (hcase :
      (SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
          ¬ SquareBatch4C.PairType12 X) ∨
       (¬ SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
          ¬ SquareBatch4C.PairType12 X) ∨
       (¬ SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
          SquareBatch4C.PairType12 X))
    (hstruct :
      (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
        ∀ a b c : ℕ,
          (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
            topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
              topR x = topR x') ∧
          (cube X a b c).card ≤ min p q) ∨
       (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
        ∀ a b c : ℕ,
          (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
            topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
              topQ x = topQ x') ∧
          (cube X a b c).card ≤ min p r) ∨
       (X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
        ∀ a b c : ℕ,
          (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
            topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
              topP x = topP x') ∧
          (cube X a b c).card ≤ min q r)) :
    ((SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∧
      (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
        ∀ a b c : ℕ,
          (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
            topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
              topR x = topR x') ∧
          (cube X a b c).card ≤ min p q)) ∨
    ((¬ SquareBatch4C.PairType01 X ∧ SquareBatch4C.PairType02 X ∧
        ¬ SquareBatch4C.PairType12 X) ∧
      (X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
          r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 < X.card ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
        ∀ a b c : ℕ,
          (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
            topP x ≠ topP x' ∧ topR x ≠ topR x' ∧
              topQ x = topQ x') ∧
          (cube X a b c).card ≤ min p r)) ∨
    ((¬ SquareBatch4C.PairType01 X ∧ ¬ SquareBatch4C.PairType02 X ∧
        SquareBatch4C.PairType12 X) ∧
      (X.card = q * SquareStar.aCount (Y.image SquareStar.ePt) 1 +
          r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 < X.card ∧
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 < X.card ∧
        ∀ a b c : ℕ,
          (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
            topQ x ≠ topQ x' ∧ topR x ≠ topR x' ∧
              topP x = topP x') ∧
          (cube X a b c).card ≤ min q r)) := by
  rcases hcase with hcase | hcase | hcase <;>
    rcases hstruct with hstruct | hstruct | hstruct
  · exact Or.inl ⟨hcase, hstruct⟩
  · -- 01 型 vs PR 平面：见证顶 Q 异，PR 平面顶 Q 同
    obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, hQ, -⟩ :=
      pair01_top_facts76 hcase.1
    have hh := (hstruct.2.2.2 (lowP x) (lowQ x) (lowR x)).1
      x (mem_cube_self76 hx) x'
      (by unfold cube
          exact Finset.mem_filter.mpr ⟨hx', h1.symm, h2.symm,
            h3.symm⟩) hne
    exact absurd hh.2.2 hQ
  · obtain ⟨x, hx, x', hx', hne, h1, h2, h3, hP, -, -⟩ :=
      pair01_top_facts76 hcase.1
    have hh := (hstruct.2.2.2 (lowP x) (lowQ x) (lowR x)).1
      x (mem_cube_self76 hx) x'
      (by unfold cube
          exact Finset.mem_filter.mpr ⟨hx', h1.symm, h2.symm,
            h3.symm⟩) hne
    exact absurd hh.2.2 hP
  · obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, hR, -⟩ :=
      pair02_top_facts76 hcase.2.1
    have hh := (hstruct.2.2.2 (lowP x) (lowQ x) (lowR x)).1
      x (mem_cube_self76 hx) x'
      (by unfold cube
          exact Finset.mem_filter.mpr ⟨hx', h1.symm, h2.symm,
            h3.symm⟩) hne
    exact absurd hh.2.2 hR
  · exact Or.inr (Or.inl ⟨hcase, hstruct⟩)
  · obtain ⟨x, hx, x', hx', hne, h1, h2, h3, hP, -, -⟩ :=
      pair02_top_facts76 hcase.2.1
    have hh := (hstruct.2.2.2 (lowP x) (lowQ x) (lowR x)).1
      x (mem_cube_self76 hx) x'
      (by unfold cube
          exact Finset.mem_filter.mpr ⟨hx', h1.symm, h2.symm,
            h3.symm⟩) hne
    exact absurd hh.2.2 hP
  · obtain ⟨x, hx, x', hx', hne, h1, h2, h3, -, hR, -⟩ :=
      pair12_top_facts76 hcase.2.2
    have hh := (hstruct.2.2.2 (lowP x) (lowQ x) (lowR x)).1
      x (mem_cube_self76 hx) x'
      (by unfold cube
          exact Finset.mem_filter.mpr ⟨hx', h1.symm, h2.symm,
            h3.symm⟩) hne
    exact absurd hh.2.2 hR
  · obtain ⟨x, hx, x', hx', hne, h1, h2, h3, hQ, -, -⟩ :=
      pair12_top_facts76 hcase.2.2
    have hh := (hstruct.2.2.2 (lowP x) (lowQ x) (lowR x)).1
      x (mem_cube_self76 hx) x'
      (by unfold cube
          exact Finset.mem_filter.mpr ⟨hx', h1.symm, h2.symm,
            h3.symm⟩) hne
    exact absurd hh.2.2 hQ
  · exact Or.inr (Or.inr ⟨hcase, hstruct⟩)

/-! ## §4 nonfull 精确算术消费（75B6 §5 组装） -/

/-- **nonfull 算术包**（note-221 §2 nonfull 支）：
`QMQ` 入口形 + `m ≥ E`（行总和）+ `L` 四情形 +
`F·a_F = 2(m-1)L` ⇒ `E = 2 ∧ m ∈ {2,3} ∧
L ∈ {F, 2F} ∧ ¬F ∣ a_F`，且 `L = 2F` 时奇旁观者
`¬D ∣ N`。真实 `M/QMQ` 导出与删除桥在 B2。 -/
theorem nonfull_arith76 {E F D m L aF N : ℕ}
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime)
    (hF2 : F ≠ 2) (hD2 : D ≠ 2) (hDF : D ≠ F)
    (hm : 2 ≤ m) (hmE : E ≤ m) (hmD : m < D)
    {M : Fin E → Fin E → ℤ}
    (hQMQ : ∀ i j : Fin E, ((m : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / E -
          (∑ k, (M k j : ℚ)) / E +
          (∑ k, ∑ l, (M k l : ℚ)) / (E : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (E : ℚ)))
    (hL : L = 1 ∨ L = 2 ∨ L = F ∨ L = 2 * F)
    (heq : F * aF = 2 * (m - 1) * L)
    (hN : N = 2 * m * L) :
    E = 2 ∧ (m = 2 ∨ m = 3) ∧ (L = F ∨ L = 2 * F) ∧
      ¬ F ∣ aF ∧ (L = 2 * F → ¬ D ∣ N) := by
  have hE2 : E = 2 := by
    by_contra hne
    have hE3 : 3 ≤ E := by
      have := hE.two_le
      omega
    exact SquareBatch75B6.nonfull_qmq_E_ge_three_impossible
      hE3 (le_trans hE3 hmE) hQMQ
  subst hE2
  have hm23 : m = 2 ∨ m = 3 :=
    SquareBatch75B6.nonfull_qmq_E_eq_two hm hQMQ
  obtain ⟨hL2, haF⟩ :=
    SquareBatch75B6.nonfull_L_eq_F_or_twoF hF hF2 hm23 hL heq
  refine ⟨rfl, hm23, hL2, haF, fun hL2F => ?_⟩
  exact (SquareBatch75B6.nonfull_spectator_input hD hF hD2 hDF
    hm23 hmD hL2F hN).1


/-! ## §5 Chebotarev prime Fourier 子式（自证）

路线：`P(T) = det[(1-T)^{a_i b_j}] ∈ ℤ[T]`，
`N = k(k-1)/2`。系数展开给 `P = T^N G`、
`G(0) = (-1)^N Vand(a)Vand(b)/∏_{s<k} s!`，故素数
`D ∤ G(0)`（`a_i,b_j` 为 `[0,D)` 内两两不同余数）。
若子式为零则 `G(1-ζ) = 0`，极小多项式 `Φ_D` 整除
`G(1-X) ∈ ℤ[X]`（`Φ_D` 首一，商在 `ℤ[X]`），在
`X = 1` 求值给 `D = Φ_D(1) ∣ G(0)`，矛盾。 -/

/-- 二项式多项式 `C(T, t) ∈ ℚ[T]`。 -/
noncomputable def binomPoly76 (t : ℕ) : Polynomial ℚ :=
  Polynomial.C (t.factorial : ℚ)⁻¹ *
    ∏ i ∈ Finset.range t, (Polynomial.X - Polynomial.C (i : ℚ))

theorem binomPoly76_natDegree_le (t : ℕ) :
    (binomPoly76 t).natDegree ≤ t := by
  unfold binomPoly76
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_prod (Finset.range t)
    (fun i => Polynomial.X - Polynomial.C (i : ℚ))
    (fun i _ => Polynomial.X_sub_C_ne_zero (i : ℚ))]
  apply le_of_eq
  calc ∑ i ∈ Finset.range t,
        (Polynomial.X - Polynomial.C (i : ℚ)).natDegree
      = ∑ _ ∈ Finset.range t, 1 :=
        Finset.sum_congr rfl
          (fun i _ => Polynomial.natDegree_X_sub_C (i : ℚ))
    _ = t := by simp

theorem binomPoly76_coeff_eq_zero_of_lt {t s : ℕ} (h : t < s) :
    (binomPoly76 t).coeff s = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (binomPoly76_natDegree_le t) h)

theorem binomPoly76_coeff_self (t : ℕ) :
    (binomPoly76 t).coeff t = (t.factorial : ℚ)⁻¹ := by
  unfold binomPoly76
  rw [Polynomial.coeff_C_mul]
  have hmonic : (∏ i ∈ Finset.range t,
      (Polynomial.X - Polynomial.C (i : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _
      (fun i _ => Polynomial.monic_X_sub_C (i : ℚ))
  have hdeg : (∏ i ∈ Finset.range t,
      (Polynomial.X - Polynomial.C (i : ℚ))).natDegree = t := by
    rw [Polynomial.natDegree_prod (Finset.range t)
      (fun i => Polynomial.X - Polynomial.C (i : ℚ))
      (fun i _ => Polynomial.X_sub_C_ne_zero (i : ℚ))]
    calc ∑ i ∈ Finset.range t,
          (Polynomial.X - Polynomial.C (i : ℚ)).natDegree
        = ∑ _ ∈ Finset.range t, 1 :=
          Finset.sum_congr rfl
            (fun i _ => Polynomial.natDegree_X_sub_C (i : ℚ))
      _ = t := by simp
  have hcoeff : (∏ i ∈ Finset.range t,
      (Polynomial.X - Polynomial.C (i : ℚ))).coeff t = 1 := by
    have h := hmonic.coeff_natDegree
    rwa [hdeg] at h
  rw [hcoeff, mul_one]

theorem binomPoly76_eval_nat (n t : ℕ) :
    (binomPoly76 t).eval (n : ℚ) = (n.choose t : ℚ) := by
  unfold binomPoly76
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]
  have hprod : ∏ i ∈ Finset.range t,
        Polynomial.eval (n : ℚ)
          (Polynomial.X - Polynomial.C (i : ℚ)) =
      (n.descFactorial t : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range]
    by_cases hnt : n < t
    · have hz1 : ∏ i ∈ Finset.range t,
            Polynomial.eval (n : ℚ)
              (Polynomial.X - Polynomial.C (i : ℚ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hnt) (by simp)
      have hz2 : ∏ i ∈ Finset.range t, ((n - i : ℕ) : ℚ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hnt) (by simp)
      rw [hz1]
      push_cast
      exact hz2.symm
    · push_cast
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hin : i ≤ n := le_trans (le_of_lt hi) (not_lt.mp hnt)
      simp [Nat.cast_sub hin]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- `φ_s(T) = Σ_{t≤N} c_{t,s} (-T)^t`，`c_{t,s}` 为
`C(Y,t)` 的 `Y^s` 系数。`φ_s = (-T)^s/s! + O(T^{s+1})`。 -/
noncomputable def phi76 (N s : ℕ) : Polynomial ℚ :=
  ∑ t ∈ Finset.range (N + 1),
    Polynomial.C ((binomPoly76 t).coeff s * (-1 : ℚ) ^ t) *
      Polynomial.X ^ t

theorem phi76_coeff (N s u : ℕ) :
    (phi76 N s).coeff u =
      if u ≤ N then (binomPoly76 u).coeff s * (-1) ^ u else 0 := by
  unfold phi76
  rw [Polynomial.finset_sum_coeff]
  by_cases hu : u ≤ N
  · rw [if_pos hu]
    rw [Finset.sum_eq_single u]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro t ht htu
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm htu)]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ.mpr hu)) hmem
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_range] at ht
    have htu : u ≠ t := by omega
    rw [Polynomial.coeff_C_mul_X_pow, if_neg htu]

theorem phi76_coeff_eq_zero_of_lt {N s u : ℕ} (h : u < s)
    (hu : u ≤ N) : (phi76 N s).coeff u = 0 := by
  rw [phi76_coeff, if_pos hu,
    binomPoly76_coeff_eq_zero_of_lt h, zero_mul]

theorem phi76_coeff_self {N s : ℕ} (hs : s ≤ N) :
    (phi76 N s).coeff s = (-1) ^ s / (s.factorial : ℚ) := by
  rw [phi76_coeff, if_pos hs, binomPoly76_coeff_self]
  rw [div_eq_mul_inv, mul_comm]

/-- 入口展开：`(1-T)^{ab}` 的 `t ≤ N` 系数经 `φ_s`
分解（`Σ_s (ab)^s c_{t,s} = C(ab,t)`）。 -/
theorem coeff_one_sub_X_pow_eq_sum_phi {N a b t : ℕ}
    (ht : t ≤ N) :
    ((1 - Polynomial.X : Polynomial ℚ) ^ (a * b)).coeff t =
      ∑ s ∈ Finset.range (N + 1),
        ((a * b : ℕ) : ℚ) ^ s * (phi76 N s).coeff t := by
  have hleft : ((1 - Polynomial.X : Polynomial ℚ) ^ (a * b)).coeff t =
      (-1) ^ t * ((a * b).choose t : ℚ) := by
    have hnegX : ∀ u : ℕ, (-Polynomial.X : Polynomial ℚ) ^ u =
        Polynomial.C ((-1 : ℚ) ^ u) * Polynomial.X ^ u := by
      intro u
      rw [neg_pow]
      simp [← Polynomial.C_pow]
    have h : (1 - Polynomial.X : Polynomial ℚ) =
        -Polynomial.X + 1 := by ring
    rw [h, add_pow, Polynomial.finset_sum_coeff,
      Finset.sum_eq_single t]
    · rw [hnegX t, one_pow, mul_one, ← map_natCast Polynomial.C,
        mul_comm (Polynomial.C ((-1 : ℚ) ^ t) * Polynomial.X ^ t),
        ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, if_pos rfl, mul_comm]
    · intro u _ hut
      rw [hnegX u, one_pow, mul_one, ← map_natCast Polynomial.C,
        mul_comm (Polynomial.C ((-1 : ℚ) ^ u) * Polynomial.X ^ u),
        ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hut)]
    · intro hmem
      rw [Finset.mem_range] at hmem
      push Not at hmem
      have hc : (a * b).choose t = 0 :=
        Nat.choose_eq_zero_of_lt hmem
      simp [hc]
  rw [hleft]
  have heval : ((a * b).choose t : ℚ) =
      ∑ s ∈ Finset.range (N + 1),
        (binomPoly76 t).coeff s * ((a * b : ℕ) : ℚ) ^ s := by
    rw [← binomPoly76_eval_nat (a * b) t,
      Polynomial.eval_eq_sum_range]
    apply Finset.sum_subset
    · intro s hs
      rw [Finset.mem_range] at hs ⊢
      have hdeg := binomPoly76_natDegree_le t
      omega
    · intro s _ hs
      rw [Finset.mem_range] at hs
      push_neg at hs
      have hdeg := binomPoly76_natDegree_le t
      have : (binomPoly76 t).coeff s = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  rw [heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [phi76_coeff, if_pos ht]
  ring


/-- 乘积系数消失：每因子系数在 `m i` 以下为零，
总次数 `< Σ m i` 时乘积系数为零。 -/
theorem coeff_prod_eq_zero_of_lt_sum76 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℚ) (m : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ u < m i, (f i).coeff u = 0)
    {t : ℕ} (ht : t < ∑ i ∈ s, m i) :
    (∏ i ∈ s, f i).coeff t = 0 := by
  induction s using Finset.induction generalizing t with
  | empty => simp at ht
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    by_cases hu : u < m a
    · rw [hf a (Finset.mem_insert_self a s) u hu, zero_mul]
    · have hv : v < ∑ i ∈ s, m i := by
        rw [Finset.sum_insert ha] at ht
        omega
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hv,
        mul_zero]

/-- 乘积系数在总次数处：恰为各因子 `m i` 系数之积。 -/
theorem coeff_prod_eq_prod_coeff76 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℚ) (m : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ u < m i, (f i).coeff u = 0)
    {t : ℕ} (ht : t = ∑ i ∈ s, m i) :
    (∏ i ∈ s, f i).coeff t = ∏ i ∈ s, (f i).coeff (m i) := by
  induction s using Finset.induction generalizing t with
  | empty =>
    simp at ht ⊢
    rw [ht]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul]
    rw [Finset.sum_insert ha] at ht
    rw [Finset.sum_eq_single (m a, ∑ i ∈ s, m i)]
    · show (f a).coeff (m a) *
          (∏ x ∈ s, f x).coeff (∑ i ∈ s, m i) = _
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        rfl]
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      by_cases hu : u < m a
      · rw [hf a (Finset.mem_insert_self a s) u hu, zero_mul]
      · have hua : m a < u := by
          by_contra hle
          push Not at hle
          have : u = m a := le_antisymm hle (not_lt.mp hu)
          apply hne
          ext <;> simp [this]
          omega
        have hv : v < ∑ i ∈ s, m i := by omega
        rw [coeff_prod_eq_zero_of_lt_sum76 s f m
          (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hv,
          mul_zero]
    · intro hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      exact absurd ht.symm hmem

/-- 单射 `s : Fin k → ℕ` 的和下界 `Σ s i ≥ k(k-1)/2`，
等号时每 `s i < k`（像恰为 `range k`）。 -/
theorem sum_ge_of_injective76 {k : ℕ} {s : Fin k → ℕ}
    (hinj : Function.Injective s) :
    k * (k - 1) / 2 ≤ ∑ i, s i ∧
    (∑ i, s i = k * (k - 1) / 2 → ∀ i, s i < k) := by
  classical
  set t := Finset.univ.image s with htdef
  have hcard : t.card = k := by
    rw [htdef, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  set e := t.orderEmbOfFin hcard with hedef
  have he_inj : Function.Injective e := e.injective
  have he_image : Finset.univ.image e = t := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem t hcard i
    · intro hv
      have hrange := Finset.range_orderEmbOfFin t hcard
      have : v ∈ Set.range e := by
        rw [hrange]
        exact hv
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
  have hsum_e : ∑ i, e i = ∑ i, s i := by
    have h1 : ∑ i, e i = ∑ v ∈ t, v := by
      rw [← he_image,
        Finset.sum_image (fun i _ j _ h => he_inj h)]
    have h2 : ∑ v ∈ t, v = ∑ i, s i := by
      rw [htdef, Finset.sum_image (fun i _ j _ h => hinj h)]
    rw [h1, h2]
  have hle : ∀ i : Fin k, i.val ≤ e i := by
    intro i
    have hsub : (Finset.univ.filter (fun j : Fin k => j < i)).image e ⊆
        Finset.range (e i) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      exact e.strictMono hj.2
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ he_inj,
      Finset.card_range] at hcard_le
    have hfilter_card :
        (Finset.univ.filter (fun j : Fin k => j < i)).card =
          i.val := by
      have hset : Finset.univ.filter (fun j : Fin k => j < i) =
          Finset.Iio i := by
        ext j
        simp
      rw [hset]
      exact Fin.card_Iio i
    omega
  have hsum_id : ∑ i : Fin k, i.val = k * (k - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) k,
      Finset.sum_range_id]
  have hge : k * (k - 1) / 2 ≤ ∑ i, s i := by
    rw [← hsum_id, ← hsum_e]
    exact Finset.sum_le_sum (fun i _ => hle i)
  refine ⟨hge, fun heq i => ?_⟩
  have heq_e : ∑ j, e j = ∑ j : Fin k, j.val := by
    rw [hsum_e, heq, hsum_id]
  have he_eq : ∀ j : Fin k, e j = j.val := by
    have h := (Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ) (f := fun j : Fin k => j.val)
      (g := fun j => e j) (fun j _ => hle j)).mp heq_e.symm
    intro j
    exact (h j (Finset.mem_univ j)).symm
  have hmem : s i ∈ t :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← he_image] at hmem
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  rw [← hj, he_eq j]
  exact j.isLt

/-- 乘积系数只依赖因子低系数：因子系数 `≤ N` 全等则
乘积系数 `t ≤ N` 相等。 -/
theorem coeff_prod_eq_of_coeff_eq76 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → Polynomial ℚ) {N : ℕ}
    (h : ∀ i ∈ s, ∀ t ≤ N, (f i).coeff t = (g i).coeff t)
    {t : ℕ} (ht : t ≤ N) :
    (∏ i ∈ s, f i).coeff t = (∏ i ∈ s, g i).coeff t := by
  induction s using Finset.induction generalizing t with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hu : u ≤ N := le_trans (by omega) ht
    have hv : v ≤ N := le_trans (by omega) ht
    rw [h a (Finset.mem_insert_self a s) u hu,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hv]

/-- 置换符号和 = 行列式（列置换朝向）。 -/
theorem sum_sign_prod76 {k : ℕ} (M : Fin k → Fin k → ℚ) :
    ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, M i (σ i) =
      (Matrix.of M).det := by
  rw [Matrix.det_apply]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℚ) *
      ∏ i, M i (σ i))]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  exact Fintype.prod_equiv σ.symm _ _ (fun x => by simp)

/-- **行列式系数展开**：`det[(1-T)^{a_i b_j}]` 的
`t ≤ N` 系数 = `Σ_s (coeff_t ∏ φ_{s_i}) (∏ b_i^{s_i})
det[a_j^{s_i}]`，`s` 跑遍 `piFinset (range (N+1))`。 -/
theorem det_coeff_expand76 {k N : ℕ} {a b : Fin k → ℕ}
    {t : ℕ} (ht : t ≤ N) :
    ((Matrix.of fun i j =>
        (1 - Polynomial.X : Polynomial ℚ) ^ (a i * b j)).det).coeff t =
      ∑ s ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (N + 1)),
        (∏ i, phi76 N (s i)).coeff t *
          (∏ i, (b i : ℚ) ^ s i) *
          (Matrix.of fun i j => (a j : ℚ) ^ s i).det := by
  classical
  -- 近似入口矩阵
  set A : Fin k → Fin k → Polynomial ℚ := fun i j =>
    ∑ s ∈ Finset.range (N + 1),
      Polynomial.C (((a i * b j : ℕ) : ℚ) ^ s) * phi76 N s with hA
  have hcoeffA : ∀ i j, ∀ u ≤ N,
      ((1 - Polynomial.X : Polynomial ℚ) ^ (a i * b j)).coeff u =
        (A i j).coeff u := by
    intro i j u hu
    rw [coeff_one_sub_X_pow_eq_sum_phi hu]
    simp only [hA, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul]
  have hdet : ((Matrix.of fun i j =>
        (1 - Polynomial.X : Polynomial ℚ) ^ (a i * b j)).det).coeff t =
      ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          (∏ i, A (σ i) i).coeff t := by
    rw [Matrix.det_apply, Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    have hprod_eq : (∏ i, (1 - Polynomial.X : Polynomial ℚ) ^
          (a (σ i) * b i)).coeff t =
        (∏ i, A (σ i) i).coeff t :=
      coeff_prod_eq_of_coeff_eq76 Finset.univ
        (fun i => (1 - Polynomial.X : Polynomial ℚ) ^
          (a (σ i) * b i))
        (fun i => A (σ i) i)
        (fun i _ u hu => hcoeffA (σ i) i u hu) ht
    simp only [Matrix.of_apply, Polynomial.coeff_smul]
    rw [hprod_eq]
    simp [Units.smul_def]
  rw [hdet]
  -- 展开每个乘积
  have hexpand : ∀ σ : Equiv.Perm (Fin k),
      (∏ i, A (σ i) i).coeff t =
        ∑ s ∈ Fintype.piFinset
            (fun _ : Fin k => Finset.range (N + 1)),
          (∏ i, ((a (σ i) * b i : ℕ) : ℚ) ^ s i) *
            (∏ i, phi76 N (s i)).coeff t := by
    intro σ
    have hprod : ∏ i, A (σ i) i =
        ∑ s ∈ Fintype.piFinset
            (fun _ : Fin k => Finset.range (N + 1)),
          Polynomial.C (∏ i, ((a (σ i) * b i : ℕ) : ℚ) ^ s i) *
            ∏ i, phi76 N (s i) := by
      simp only [hA]
      rw [Finset.prod_univ_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, ← map_prod]
    rw [hprod, Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro s _
    rw [Polynomial.coeff_C_mul]
  rw [Finset.sum_congr rfl (fun σ _ => by rw [hexpand σ])]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.mul_sum ..)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_congr rfl (fun σ _ => by ring :
    ∀ σ ∈ Finset.univ, ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ((∏ i, ((a (σ i) * b i : ℕ) : ℚ) ^ s i) *
          (∏ i, phi76 N (s i)).coeff t) =
      (∏ i, phi76 N (s i)).coeff t *
        (((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ i, ((a (σ i) * b i : ℕ) : ℚ) ^ s i))]
  rw [← Finset.mul_sum]
  have hinner : ∀ σ : Equiv.Perm (Fin k),
      (∏ i, ((a (σ i) * b i : ℕ) : ℚ) ^ s i) =
        (∏ i, (b i : ℚ) ^ s i) * ∏ i, (a (σ i) : ℚ) ^ s i := by
    intro σ
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    push_cast
    ring
  have hdet2 : (Matrix.of fun i j => (a j : ℚ) ^ s i).det =
      ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ i, (a (σ i) : ℚ) ^ s i := by
    rw [Matrix.det_apply]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
      (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ∏ i, (a (σ i) : ℚ) ^ s i)]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
    congr 1
    exact Fintype.prod_equiv σ _ _ (fun x => by simp)
  have hsumσ : ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ i, ((a (σ i) * b i : ℕ) : ℚ) ^ s i =
      (∏ i, (b i : ℚ) ^ s i) *
        (Matrix.of fun i j => (a j : ℚ) ^ s i).det := by
    rw [hdet2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hinner σ]
    ring
  rw [hsumσ]
  ring

/-- 单射 `s : Fin k → ℕ` 且值 `< k` 时的对应置换。 -/
noncomputable def permOf76 {k : ℕ} {s : Fin k → ℕ}
    (hs : ∀ i, s i < k) (hinj : Function.Injective s) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun i => ⟨s i, hs i⟩)
    (Finite.injective_iff_bijective.mp
      (fun i j h => hinj (Fin.ext_iff.mp h)))

theorem permOf76_apply_val {k : ℕ} {s : Fin k → ℕ}
    (hs : ∀ i, s i < k) (hinj : Function.Injective s) (i : Fin k) :
    ((permOf76 hs hinj) i).val = s i := rfl

/-- `det[(1-T)^{a_i b_j}]` 系数在 `t < N` 处为零。 -/
theorem det_coeff_eq_zero_of_lt76 {k : ℕ} {a b : Fin k → ℕ}
    {t : ℕ} (ht : t < k * (k - 1) / 2) :
    ((Matrix.of fun i j =>
        (1 - Polynomial.X : Polynomial ℚ) ^ (a i * b j)).det).coeff t =
      0 := by
  classical
  set N := k * (k - 1) / 2 with hN
  rw [det_coeff_expand76 (le_of_lt ht)]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hinj : Function.Injective s
  · have hsum := (sum_ge_of_injective76 hinj).1
    have hcoeff : (∏ i, phi76 N (s i)).coeff t = 0 := by
      apply coeff_prod_eq_zero_of_lt_sum76 Finset.univ
        (fun i => phi76 N (s i)) s
      · intro i _ u hu
        by_cases huN : u ≤ N
        · exact phi76_coeff_eq_zero_of_lt hu huN
        · rw [phi76_coeff, if_neg huN]
      · omega
    rw [hcoeff, zero_mul, zero_mul]
  · -- s 非单射 ⇒ det[a_j^{s_i}] 两行相等
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
      by_contra hcon
      apply hinj
      intro i j h
      by_contra hne
      exact hcon ⟨i, j, h, hne⟩
    have hdet : (Matrix.of fun i j => (a j : ℚ) ^ s i).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext l
      simp [hij]
    rw [hdet, mul_zero]

/-- **`det[(1-T)^{a_i b_j}]` 的 `N` 系数**
`= (-1)^N Vand(a)Vand(b)/∏_{s<k} s!`。 -/
theorem det_coeff_N76 {k : ℕ} {a b : Fin k → ℕ} :
    ((Matrix.of fun i j =>
        (1 - Polynomial.X : Polynomial ℚ) ^ (a i * b j)).det).coeff
        (k * (k - 1) / 2) =
      (-1) ^ (k * (k - 1) / 2) *
        (∏ i, ∏ j ∈ Finset.Ioi i, ((a j : ℚ) - a i)) *
        (∏ i, ∏ j ∈ Finset.Ioi i, ((b j : ℚ) - b i)) /
        ∏ s ∈ Finset.range k, (s.factorial : ℚ) := by
  classical
  set N := k * (k - 1) / 2 with hN
  rw [det_coeff_expand76 le_rfl]
  -- 非 (单射 ∧ 和=N) 项为零
  have hterm_zero : ∀ s ∈ Fintype.piFinset
        (fun _ : Fin k => Finset.range (N + 1)),
      ¬ (Function.Injective s ∧ ∑ i, s i = N) →
      (∏ i, phi76 N (s i)).coeff N *
          (∏ i, (b i : ℚ) ^ s i) *
          (Matrix.of fun i j => (a j : ℚ) ^ s i).det = 0 := by
    intro s _ hP
    by_cases hinj : Function.Injective s
    · have hsum_ne : ∑ i, s i ≠ N :=
        fun h => hP ⟨hinj, h⟩
      have hsum_ge := (sum_ge_of_injective76 hinj).1
      have hcoeff : (∏ i, phi76 N (s i)).coeff N = 0 := by
        apply coeff_prod_eq_zero_of_lt_sum76 Finset.univ
          (fun i => phi76 N (s i)) s
        · intro i _ u hu
          by_cases huN : u ≤ N
          · exact phi76_coeff_eq_zero_of_lt hu huN
          · rw [phi76_coeff, if_neg huN]
        · omega
      rw [hcoeff, zero_mul, zero_mul]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
        by_contra hcon
        apply hinj
        intro i j h
        by_contra hne
        exact hcon ⟨i, j, h, hne⟩
      have hdet : (Matrix.of fun i j => (a j : ℚ) ^ s i).det =
          0 := by
        apply Matrix.det_zero_of_row_eq hne
        funext l
        simp [hij]
      rw [hdet, mul_zero]
  rw [← Finset.sum_filter_of_ne (fun s hs hne =>
    by_contra fun hP => hne (hterm_zero s hs hP))]
  have hval_sum : ∀ τ : Equiv.Perm (Fin k),
      ∑ i, (τ i).val = N := by
    intro τ
    rw [Equiv.sum_comp τ (fun i : Fin k => i.val),
      Fin.sum_univ_eq_sum_range (fun i => i) k,
      Finset.sum_range_id]
  have hval_le : ∀ (τ : Equiv.Perm (Fin k)) (i : Fin k),
      (τ i).val ≤ N := by
    intro τ i
    rw [← hval_sum τ]
    exact Finset.single_le_sum (f := fun j => (τ j).val)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  -- 与置换求和双射
  have hbij : ∑ s ∈ (Fintype.piFinset
        (fun _ : Fin k => Finset.range (N + 1))).filter
        (fun s => Function.Injective s ∧ ∑ i, s i = N),
        (∏ i, phi76 N (s i)).coeff N *
          (∏ i, (b i : ℚ) ^ s i) *
          (Matrix.of fun i j => (a j : ℚ) ^ s i).det =
      ∑ τ : Equiv.Perm (Fin k),
        (∏ i, phi76 N ((τ i).val)).coeff N *
          (∏ i, (b i : ℚ) ^ (τ i).val) *
          (Matrix.of fun i j => (a j : ℚ) ^ (τ i).val).det := by
    refine Finset.sum_bij'
      (fun s hs => permOf76
        ((sum_ge_of_injective76
          (Finset.mem_filter.mp hs).2.1).2
          (Finset.mem_filter.mp hs).2.2)
        (Finset.mem_filter.mp hs).2.1)
      (fun τ _ => fun i => (τ i).val) ?_ ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_univ _
    · intro τ _
      refine Finset.mem_filter.mpr ⟨?_, ?_, hval_sum τ⟩
      · rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_range.mpr
          (Nat.lt_succ.mpr (hval_le τ i))
      · intro i j h
        exact τ.injective (Fin.ext h)
    · intro s _
      funext i
      exact permOf76_apply_val _ _ i
    · intro τ _
      apply Equiv.ext
      intro i
      apply Fin.ext
      exact permOf76_apply_val _ _ i
    · intro s hs
      simp only [permOf76_apply_val]
  rw [hbij]
  -- 逐置换求值
  have hterm : ∀ τ : Equiv.Perm (Fin k),
      (∏ i, phi76 N ((τ i).val)).coeff N *
          (∏ i, (b i : ℚ) ^ (τ i).val) *
          (Matrix.of fun i j => (a j : ℚ) ^ (τ i).val).det =
        ((-1) ^ N * (∏ i, ∏ j ∈ Finset.Ioi i, ((a j : ℚ) - a i)) /
          ∏ s ∈ Finset.range k, (s.factorial : ℚ)) *
          (((Equiv.Perm.sign τ : ℤ) : ℚ) *
            ∏ i, (b i : ℚ) ^ (τ i).val) := by
    intro τ
    have hcoeff : (∏ i, phi76 N ((τ i).val)).coeff N =
        (-1) ^ N / ∏ s ∈ Finset.range k, (s.factorial : ℚ) := by
      rw [coeff_prod_eq_prod_coeff76 Finset.univ
        (fun i => phi76 N ((τ i).val)) (fun i => (τ i).val)
        (fun i _ u hu => by
          by_cases huN : u ≤ N
          · exact phi76_coeff_eq_zero_of_lt hu huN
          · rw [phi76_coeff, if_neg huN])
        (hval_sum τ).symm]
      rw [Finset.prod_congr rfl (fun i _ =>
        phi76_coeff_self (hval_le τ i))]
      rw [Finset.prod_div_distrib]
      congr 1
      · rw [Finset.prod_pow_eq_pow_sum, hval_sum τ]
      · rw [Equiv.prod_comp τ
          (fun i : Fin k => (i.val.factorial : ℚ)),
          Fin.prod_univ_eq_prod_range
            (fun s => (s.factorial : ℚ)) k]
    have hdet : (Matrix.of fun i j => (a j : ℚ) ^ (τ i).val).det =
        ((Equiv.Perm.sign τ : ℤ) : ℚ) *
          ∏ i, ∏ j ∈ Finset.Ioi i, ((a j : ℚ) - a i) := by
      have hmat : (Matrix.of fun i j => (a j : ℚ) ^ (τ i).val) =
          ((Matrix.vandermonde fun i => (a i : ℚ)).transpose).submatrix
            τ id := by
        ext i j
        simp [Matrix.submatrix, Matrix.transpose,
          Matrix.vandermonde_apply]
      rw [hmat, Matrix.det_permute, Matrix.det_transpose,
        Matrix.det_vandermonde]
    rw [hcoeff, hdet]
    ring
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ),
    ← Finset.mul_sum]
  have hsign_sum : ∑ τ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign τ : ℤ) : ℚ) *
          ∏ i, (b i : ℚ) ^ (τ i).val =
      ∏ i, ∏ j ∈ Finset.Ioi i, ((b j : ℚ) - b i) := by
    have h := sum_sign_prod76 (fun i j : Fin k => (b i : ℚ) ^ j.val)
    rw [h]
    have hmat : (Matrix.of fun i j : Fin k => (b i : ℚ) ^ j.val) =
        Matrix.vandermonde (fun i => (b i : ℚ)) := by
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [hmat, Matrix.det_vandermonde]
  rw [hsign_sum]
  ring

/-- **Chebotarev prime Fourier minor 非零**：`D` 素数、
`ζ` 本原 `D` 次根、`a b : Fin k → Fin D` 单射 ⇒
`det[ζ^{a_i b_j}] ≠ 0`（任意子集，非仅连续指数）。 -/
theorem fourier_minor_ne_zero76 {D k : ℕ} (hD : D.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ D)
    {a b : Fin k → Fin D} (ha : Function.Injective a)
    (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ ((a i).val * (b j).val)).det ≠ 0 := by
  classical
  haveI : Fact D.Prime := ⟨hD⟩
  haveI : NeZero D := ⟨hD.pos.ne'⟩
  set N := k * (k - 1) / 2 with hN
  set P : Polynomial ℤ := (Matrix.of fun i j =>
    (1 - Polynomial.X : Polynomial ℤ) ^
      ((a i).val * (b j).val)).det with hP
  -- P 的 ℚ 系数 = det[(1-T)^{a_i b_j}] 系数
  have hPmap : P.map (Int.castRingHom ℚ) =
      (Matrix.of fun i j =>
        (1 - Polynomial.X : Polynomial ℚ) ^
          ((a i).val * (b j).val)).det := by
    rw [hP, show Polynomial.map (Int.castRingHom ℚ)
        (Matrix.of fun i j =>
          (1 - Polynomial.X : Polynomial ℤ) ^
            ((a i).val * (b j).val)).det =
        Polynomial.mapRingHom (Int.castRingHom ℚ)
        (Matrix.of fun i j =>
          (1 - Polynomial.X : Polynomial ℤ) ^
            ((a i).val * (b j).val)).det from rfl,
      RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply]
  have hcoeff_cast : ∀ t : ℕ, ((P.coeff t : ℤ) : ℚ) =
      ((Matrix.of fun i j =>
        (1 - Polynomial.X : Polynomial ℚ) ^
          ((a i).val * (b j).val)).det).coeff t := by
    intro t
    rw [← hPmap, Polynomial.coeff_map]
    simp
  -- X^N ∣ P
  have hPcoeff_lt : ∀ t < N, P.coeff t = 0 := by
    intro t ht
    have h := det_coeff_eq_zero_of_lt76 (a := fun i => (a i).val)
      (b := fun j => (b j).val) ht
    have h2 : ((P.coeff t : ℤ) : ℚ) = 0 := by
      rw [hcoeff_cast t]
      exact h
    exact_mod_cast h2
  obtain ⟨G, hPG⟩ : Polynomial.X ^ N ∣ P :=
    Polynomial.X_pow_dvd_iff.mpr hPcoeff_lt
  -- (∏ s!)·G(0) = (-1)^N Vand(a)Vand(b) 在 ℤ 中
  have hGN : (∏ s ∈ Finset.range k, (s.factorial : ℤ)) *
        G.coeff 0 =
      (-1) ^ N *
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (((a j).val : ℤ) - ((a i).val : ℤ))) *
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (((b j).val : ℤ) - ((b i).val : ℤ))) := by
    have hcoeffN : P.coeff N = G.coeff 0 := by
      rw [hPG, Polynomial.coeff_X_pow_mul' G N N]
      simp
    have h := det_coeff_N76 (a := fun i => (a i).val)
      (b := fun j => (b j).val)
    rw [← hcoeff_cast N, hcoeffN] at h
    have hfact_ne : (∏ s ∈ Finset.range k,
        (s.factorial : ℚ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro s _
      positivity
    have hmul : ((∏ s ∈ Finset.range k, (s.factorial : ℤ)) *
          G.coeff 0 : ℤ) =
        ((-1) ^ N *
          (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (((a j).val : ℤ) - ((a i).val : ℤ))) *
          (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
            (((b j).val : ℤ) - ((b i).val : ℤ))) : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [h]
      field_simp
      ring
    exact hmul
  -- D ∤ G(0)
  have hDprime : Prime (D : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    simpa using hD
  have hnatAbs_le : ∀ {x y : ℤ}, x ∣ y → y ≠ 0 →
      x.natAbs ≤ y.natAbs := by
    intro x y h hy
    obtain ⟨c, hc⟩ := h
    rw [hc, Int.natAbs_mul]
    have hc0 : 0 < c.natAbs := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      apply hy
      rw [hc, Int.natAbs_eq_zero.mp h0, mul_zero]
    exact Nat.le_mul_of_pos_right _ hc0
  have hVand : ∀ v : Fin k → Fin D, Function.Injective v →
      ¬ (D : ℤ) ∣ ∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
        (((v j).val : ℤ) - ((v i).val : ℤ)) := by
    intro v hv hdvd
    rw [Prime.dvd_finsetProd_iff hDprime] at hdvd
    obtain ⟨i, _, hdvd⟩ := hdvd
    rw [Prime.dvd_finsetProd_iff hDprime] at hdvd
    obtain ⟨j, hj, hdvd⟩ := hdvd
    rw [Finset.mem_Ioi] at hj
    have hne : (((v j).val : ℤ) - ((v i).val : ℤ)) ≠ 0 := by
      have h1 : v j ≠ v i := by
        intro hcon
        have : j = i := hv hcon
        omega
      have h2 : (v j).val ≠ (v i).val :=
        fun h => h1 (Fin.ext h)
      intro hcon
      apply h2
      have : ((v j).val : ℤ) = (v i).val := by linarith
      exact_mod_cast this
    have hjD : ((v j).val : ℤ) < D := by
      exact_mod_cast (v j).isLt
    have hiD : ((v i).val : ℤ) < D := by
      exact_mod_cast (v i).isLt
    have h1 : (0 : ℤ) ≤ ((v j).val : ℤ) := by positivity
    have h2 : (0 : ℤ) ≤ ((v i).val : ℤ) := by positivity
    have habs : |(((v j).val : ℤ) - ((v i).val : ℤ))| < D :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hle := hnatAbs_le hdvd hne
    simp only [Int.natAbs_cast] at hle
    have hcast : (D : ℤ) ≤ |(((v j).val : ℤ) - ((v i).val : ℤ))| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hle
    linarith
  have hD_not_dvd : ¬ (D : ℤ) ∣ G.coeff 0 := by
    intro hdvd
    have hdvd2 : (D : ℤ) ∣ (-1) ^ N *
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (((a j).val : ℤ) - ((a i).val : ℤ))) *
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (((b j).val : ℤ) - ((b i).val : ℤ))) := by
      rw [← hGN]
      exact Dvd.dvd.mul_left hdvd _
    rcases (Prime.dvd_mul hDprime).mp hdvd2 with h1 | h1
    · rcases (Prime.dvd_mul hDprime).mp h1 with h2 | h2
      · have hone : (D : ℤ) ∣ (1 : ℤ) :=
          dvd_trans h2 ⟨(-1) ^ N, by
            rw [← mul_pow]; norm_num⟩
        have hle := hnatAbs_le hone
          one_ne_zero
        simp only [Int.natAbs_cast, Int.natAbs_one] at hle
        have := hD.two_le
        omega
      · exact hVand a ha h2
    · exact hVand b hb h1
  -- 若子式为零则 G(1-ζ)=0
  intro hdet0
  have hevalP : Polynomial.eval₂ (Int.castRingHom ℂ) (1 - ζ) P =
      0 := by
    have h := RingHom.map_det
      (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (1 - ζ))
      (Matrix.of fun i j =>
        (1 - Polynomial.X : Polynomial ℤ) ^
          ((a i).val * (b j).val))
    rw [← hP] at h
    rw [show Polynomial.eval₂ (Int.castRingHom ℂ) (1 - ζ) P =
        Polynomial.eval₂RingHom (Int.castRingHom ℂ) (1 - ζ) P
        from rfl, h]
    have hmat : (Polynomial.eval₂RingHom (Int.castRingHom ℂ)
        (1 - ζ)).mapMatrix (Matrix.of fun i j =>
          (1 - Polynomial.X : Polynomial ℤ) ^
            ((a i).val * (b j).val)) =
        Matrix.of fun i j => ζ ^ ((a i).val * (b j).val) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply]
      rw [map_pow, map_sub, map_one]
      simp
    rw [hmat, hdet0]
  have hG0 : Polynomial.eval₂ (Int.castRingHom ℂ) (1 - ζ) G =
      0 := by
    have h : Polynomial.eval₂ (Int.castRingHom ℂ) (1 - ζ) P =
        (1 - ζ) ^ N *
          Polynomial.eval₂ (Int.castRingHom ℂ) (1 - ζ) G := by
      rw [hPG]
      simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
    rw [hevalP] at h
    have hne : (1 - ζ) ^ N ≠ 0 := by
      apply pow_ne_zero
      intro hcon
      have hζ1 : ζ = 1 := by linear_combination -hcon
      exact hζ.ne_one hD.one_lt hζ1
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  -- H = G∘(1-X) ∈ ℤ[X]，Φ_D ∣ H
  set H : Polynomial ℤ := G.comp (1 - Polynomial.X) with hH
  have haeval : Polynomial.aeval ζ
      (H.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) =
        Int.castRingHom ℂ := by
      ext n
      simp
    rw [hcomp, hH]
    have h1 : Polynomial.eval₂ (Int.castRingHom ℂ) ζ
          (G.comp (1 - Polynomial.X)) =
        Polynomial.eval₂ (Int.castRingHom ℂ) (1 - ζ) G := by
      rw [← Polynomial.eval_map, Polynomial.map_comp]
      simp [Polynomial.eval_comp, Polynomial.eval_map]
    rw [h1, hG0]
  have hdvdQ : Polynomial.cyclotomic D ℚ ∣
      H.map (Int.castRingHom ℚ) := by
    have hmin := minpoly.dvd ℚ ζ haeval
    rwa [← hζ.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hD.pos)] at hmin
  -- 单项式除法 ⇒ ℤ 中整除
  set Φ : Polynomial ℤ := Polynomial.cyclotomic D ℤ with hΦ
  have hΦmonic : Φ.Monic := Polynomial.cyclotomic.monic D ℤ
  have hΦne1 : Φ ≠ 1 := by
    intro hcon
    have hdeg : Φ.natDegree = Nat.totient D :=
      Polynomial.natDegree_cyclotomic D ℤ
    rw [hcon] at hdeg
    simp at hdeg
    have hpos : 0 < Nat.totient D := Nat.totient_pos.mpr hD.pos
    omega
  have hdiv := Polynomial.modByMonic_add_div H Φ
  have hrem0 : H %ₘ Φ = 0 := by
    have hmap : (H %ₘ Φ).map (Int.castRingHom ℚ) +
          Polynomial.cyclotomic D ℚ *
            ((H /ₘ Φ).map (Int.castRingHom ℚ)) =
        H.map (Int.castRingHom ℚ) := by
      have h := congrArg (Polynomial.map (Int.castRingHom ℚ))
        hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul] at h
      rwa [hΦ, Polynomial.map_cyclotomic] at h
    have hdvd_rem : Polynomial.cyclotomic D ℚ ∣
        (H %ₘ Φ).map (Int.castRingHom ℚ) := by
      have h2 : Polynomial.cyclotomic D ℚ ∣
          H.map (Int.castRingHom ℚ) -
            Polynomial.cyclotomic D ℚ *
              ((H /ₘ Φ).map (Int.castRingHom ℚ)) :=
        dvd_sub hdvdQ (dvd_mul_right _ _)
      rwa [← hmap, add_sub_cancel_right] at h2
    have hrem_map0 : (H %ₘ Φ).map (Int.castRingHom ℚ) = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
      have hlt1 := Polynomial.natDegree_modByMonic_lt H
        hΦmonic hΦne1
      have hlt2 := Polynomial.natDegree_map_le
        (f := Int.castRingHom ℚ) (p := H %ₘ Φ)
      have hdegΦ : Φ.natDegree =
          (Polynomial.cyclotomic D ℚ).natDegree := by
        rw [hΦ, Polynomial.natDegree_cyclotomic,
          Polynomial.natDegree_cyclotomic]
      omega
    ext n
    have h := congrArg (fun p : Polynomial ℚ => p.coeff n)
      hrem_map0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h
    simp only [Polynomial.coeff_zero]
    have h2 : (((H %ₘ Φ).coeff n : ℤ) : ℚ) = 0 := h
    exact_mod_cast h2
  have hHΦ : H = Φ * (H /ₘ Φ) := by
    rw [hrem0, zero_add] at hdiv
    exact hdiv.symm
  -- X=1 求值：G(0) = D·Q(1)，与 D∤G(0) 矛盾
  apply hD_not_dvd
  have heval1 : H.eval 1 = Φ.eval 1 * (H /ₘ Φ).eval 1 := by
    nth_rewrite 1 [hHΦ]
    rw [Polynomial.eval_mul]
  have hH1 : H.eval 1 = G.coeff 0 := by
    rw [hH, Polynomial.eval_comp]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have hΦ1 : Φ.eval 1 = D := by
    rw [hΦ, Polynomial.cyclotomic_prime ℤ D]
    simp [Polynomial.eval_finset_sum]
  rw [hH1, hΦ1] at heval1
  exact ⟨(H /ₘ Φ).eval 1, heval1⟩


/-- 方阵 `det ≠ 0 ⇒ rank = 阶数`。 -/
theorem rank_eq_card_of_det_ne_zero76 {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.det ≠ 0) :
    M.rank = k := by
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hM
  have hcard := (linearIndependent_iff_card_eq_finrank_span).mp hli
  rw [Fintype.card_fin] at hcard
  rw [Matrix.rank_eq_finrank_span_row]
  exact hcard.symm

/-- **Chebotarev prime Fourier minor 秩**：
`rank[ζ^{δ_i τ_j}] = min m d`（`δ τ` 单射标签）。 -/
theorem fourier_rank76 {D m d : ℕ} (hD : D.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ D)
    {δ : Fin m → Fin D} {τ : Fin d → Fin D}
    (hδ : Function.Injective δ) (hτ : Function.Injective τ) :
    (Matrix.of fun i j =>
      ζ ^ ((δ i).val * (τ j).val)).rank = min m d := by
  classical
  set F : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun i j =>
    ζ ^ ((δ i).val * (τ j).val) with hF
  apply le_antisymm
  · apply le_min
    · calc F.rank ≤ Fintype.card (Fin m) :=
          Matrix.rank_le_card_height F
        _ = m := Fintype.card_fin m
    · calc F.rank ≤ Fintype.card (Fin d) :=
          Matrix.rank_le_card_width F
        _ = d := Fintype.card_fin d
  · rcases le_total m d with hmd | hdm
    · rw [min_eq_left hmd]
      have hsub : (F.submatrix id (Fin.castLE hmd)).rank ≤
          F.rank := Matrix.rank_submatrix_le F id _
      have hdet : (F.submatrix id (Fin.castLE hmd)).det ≠ 0 := by
        have h := fourier_minor_ne_zero76 hD hζ hδ
          (hτ.comp (Fin.castLE_injective hmd))
        have hmat : F.submatrix id (Fin.castLE hmd) =
            Matrix.of fun i j =>
              ζ ^ ((δ i).val * (τ (Fin.castLE hmd j)).val) := by
          ext i j
          rfl
        rwa [hmat]
      rw [rank_eq_card_of_det_ne_zero76 hdet] at hsub
      exact hsub
    · rw [min_eq_right hdm]
      have hsub : (F.submatrix (Fin.castLE hdm) id).rank ≤
          F.rank := Matrix.rank_submatrix_le F _ id
      have hdet : (F.submatrix (Fin.castLE hdm) id).det ≠ 0 := by
        have h := fourier_minor_ne_zero76 hD hζ
          (hδ.comp (Fin.castLE_injective hdm)) hτ
        have hmat : F.submatrix (Fin.castLE hdm) id =
            Matrix.of fun i j =>
              ζ ^ ((δ (Fin.castLE hdm i)).val * (τ j).val) := by
          ext i j
          rfl
        rwa [hmat]
      rw [rank_eq_card_of_det_ne_zero76 hdet] at hsub
      exact hsub


/-- `rank(AᴴA) = rank A`（自证，ker 相等）。 -/
theorem rank_conjTranspose_mul_self76 {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    (A.conjTranspose * A).rank = A.rank := by
  have htoLin : ∀ {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ),
      Matrix.toLin (Pi.basisFun ℂ (Fin q))
          (Pi.basisFun ℂ (Fin p)) B = B.mulVecLin := by
    intro p q B
    apply LinearMap.ext
    intro x
    funext i
    have hrepr : ⇑((Pi.basisFun ℂ (Fin q)).repr x) = x := rfl
    simp [Matrix.toLin_apply, hrepr, Matrix.mulVec,
      Pi.single_apply, Finset.sum_ite_eq]
  rw [Matrix.rank_eq_finrank_range_toLin _
      (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin n)),
    Matrix.rank_eq_finrank_range_toLin _
      (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)),
    htoLin, htoLin]
  have hker : LinearMap.ker (A.conjTranspose * A).mulVecLin =
      LinearMap.ker A.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      -- star x ⬝ᵥ Aᴴ(Ax) = Σ normSq (Ax)ᵢ = 0
      have hdot : star x ⬝ᵥ
            A.conjTranspose.mulVec (A.mulVec x) =
          ∑ i, (Complex.normSq (A.mulVec x i) : ℂ) := by
        rw [Matrix.dotProduct_mulVec,
          Matrix.vecMul_conjTranspose, star_star]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.star_apply, Complex.star_def]
        rw [mul_comm, Complex.mul_conj]
      rw [h] at hdot
      simp at hdot
      have hsum : ∑ i, Complex.normSq (A.mulVec x i) = 0 := by
        have h2 : ((∑ i, Complex.normSq (A.mulVec x i) : ℝ) :
            ℂ) = 0 := by
          rw [Complex.ofReal_sum]
          exact hdot.symm
        exact_mod_cast h2
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Complex.normSq_nonneg _)).mp hsum i
        (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp hi
    · intro h
      rw [h, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (A.conjTranspose * A).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker
    A.mulVecLin
  rw [hker] at h1
  omega

/-- **带权重 Chebotarev 秩**：`w > 0` 时
`rank(F diag(w) Fᴴ) = min m d`。 -/
theorem fourier_weighted_rank76 {D m d : ℕ} (hD : D.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ D)
    {δ : Fin m → Fin D} {τ : Fin d → Fin D}
    (hδ : Function.Injective δ) (hτ : Function.Injective τ)
    {w : Fin d → ℝ} (hw : ∀ j, 0 < w j) :
    ((Matrix.of fun i j => ζ ^ ((δ i).val * (τ j).val)) *
      Matrix.diagonal (fun j => (w j : ℂ)) *
      (Matrix.of fun i j =>
        ζ ^ ((δ i).val * (τ j).val)).conjTranspose).rank =
      min m d := by
  classical
  set F : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun i j =>
    ζ ^ ((δ i).val * (τ j).val) with hF
  set c : Fin d → ℂ := fun j => (Real.sqrt (w j) : ℂ) with hc
  have hc_ne : ∀ j, c j ≠ 0 := by
    intro j
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (hw j)).ne'
  set A : Matrix (Fin d) (Fin m) ℂ :=
    Matrix.diagonal c * F.conjTranspose with hA
  have hAA : A.conjTranspose * A =
      F * Matrix.diagonal (fun j => (w j : ℂ)) *
        F.conjTranspose := by
    have hdiagH : (Matrix.diagonal c).conjTranspose =
        Matrix.diagonal c := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.conjTranspose, Matrix.diagonal, hc]
      · simp [Matrix.conjTranspose, Matrix.diagonal, hij,
          Ne.symm hij]
    have hcc : Matrix.diagonal c * Matrix.diagonal c =
        Matrix.diagonal (fun j => (w j : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      simp [hc, Pi.mul_apply, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hw j).le]
    calc A.conjTranspose * A
        = (F * Matrix.diagonal c) *
            (Matrix.diagonal c * F.conjTranspose) := by
          rw [hA, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hdiagH]
      _ = F * (Matrix.diagonal c * Matrix.diagonal c) *
            F.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = F * Matrix.diagonal (fun j => (w j : ℂ)) *
            F.conjTranspose := by rw [hcc]
  have hrankA : A.rank = min m d := by
    apply le_antisymm
    · apply le_min
      · calc A.rank ≤ Fintype.card (Fin m) :=
            Matrix.rank_le_card_width A
          _ = m := Fintype.card_fin m
      · calc A.rank ≤ Fintype.card (Fin d) :=
            Matrix.rank_le_card_height A
          _ = d := Fintype.card_fin d
    · rcases le_total m d with hmd | hdm
      · rw [min_eq_left hmd]
        have hsub : (A.submatrix (Fin.castLE hmd) id).rank ≤
            A.rank := Matrix.rank_submatrix_le A _ id
        have hdet : (A.submatrix (Fin.castLE hmd) id).det ≠ 0 := by
          have hmat : A.submatrix (Fin.castLE hmd) id =
              Matrix.diagonal (fun i => c (Fin.castLE hmd i)) *
                (F.submatrix id (Fin.castLE hmd)).conjTranspose := by
            ext i j
            simp [hA, Matrix.mul_apply, Matrix.diagonal,
              Finset.sum_ite_eq, Finset.sum_ite_eq']
          rw [hmat, Matrix.det_mul, Matrix.det_diagonal,
            Matrix.det_conjTranspose]
          apply mul_ne_zero
          · exact Finset.prod_ne_zero_iff.mpr
              (fun i _ => hc_ne _)
          · have h := fourier_minor_ne_zero76 hD hζ hδ
              (hτ.comp (Fin.castLE_injective hmd))
            have hmat2 : F.submatrix id (Fin.castLE hmd) =
                Matrix.of fun i j =>
                  ζ ^ ((δ i).val * (τ (Fin.castLE hmd j)).val) := by
              ext i j
              rfl
            rw [hmat2]
            exact star_ne_zero.mpr h
        rw [rank_eq_card_of_det_ne_zero76 hdet] at hsub
        exact hsub
      · rw [min_eq_right hdm]
        have hsub : (A.submatrix id (Fin.castLE hdm)).rank ≤
            A.rank := Matrix.rank_submatrix_le A id _
        have hdet : (A.submatrix id (Fin.castLE hdm)).det ≠ 0 := by
          have hmat : A.submatrix id (Fin.castLE hdm) =
              Matrix.diagonal c *
                (F.submatrix (Fin.castLE hdm) id).conjTranspose := by
            ext i j
            simp [hA, Matrix.mul_apply, Matrix.diagonal,
              Finset.sum_ite_eq, Finset.sum_ite_eq']
          rw [hmat, Matrix.det_mul, Matrix.det_diagonal,
            Matrix.det_conjTranspose]
          apply mul_ne_zero
          · exact Finset.prod_ne_zero_iff.mpr
              (fun i _ => hc_ne _)
          · have h := fourier_minor_ne_zero76 hD hζ
              (hδ.comp (Fin.castLE_injective hdm)) hτ
            have hmat2 : F.submatrix (Fin.castLE hdm) id =
                Matrix.of fun i j =>
                  ζ ^ ((δ (Fin.castLE hdm i)).val * (τ j).val) := by
              ext i j
              rfl
            rw [hmat2]
            exact star_ne_zero.mpr h
        rw [rank_eq_card_of_det_ne_zero76 hdet] at hsub
        exact hsub
  rw [← hAA, rank_conjTranspose_mul_self76, hrankA]


/-! ## 6. `Q_E` 投影臂标签限制到真 `D` 线（PQ 支）

`E=p<F=q`，`D=r`：`s` 非中心 `lowP` 源标签，
`armP_s = (armP Y).filter (lowP · = s)`。真 `D` 线 =
固定 `(lowP, lowQ)`、变 `lowR = δ` 的立方列。 -/

/-- `ζ_D^{(u-v).val % D} = ζ_D^{u.val%D}·conj(ζ_D^{v.val%D})`。 -/
theorem zeta_pow_sub_val_mod76 {D : ℕ} [NeZero D]
    (u v : ZMod (D ^ 2)) :
    (ZMod.stdAddChar (1 : ZMod D)) ^ ((u - v).val % D) =
      (ZMod.stdAddChar (1 : ZMod D)) ^ (u.val % D) *
        star ((ZMod.stdAddChar (1 : ZMod D)) ^ (v.val % D)) := by
  have h1 : ∀ w : ZMod (D ^ 2),
      (ZMod.stdAddChar (1 : ZMod D)) ^ (w.val % D) =
        ZMod.stdAddChar (((D : ℕ) : ZMod (D ^ 2)) * w) := by
    intro w
    have h := stdAddChar_top_mul D 1 w
    simpa using h.symm
  rw [h1 (u - v), h1 u, h1 v, mul_comm _ (star _),
    star_stdAddChar_mul]
  congr 1
  ring

/-- 低位相同两坐标差乘低位标签的相位 =
`ζ_D^{top u · s}·conj(ζ_D^{top v · s})`。 -/
theorem stdAddChar_sub_mul_low76 {D : ℕ} [NeZero D]
    (u v : ZMod (D ^ 2)) (s : ℕ) (hs : u.val % D = v.val % D) :
    ZMod.stdAddChar ((u - v) * ((s : ℕ) : ZMod (D ^ 2))) =
      (ZMod.stdAddChar (1 : ZMod D)) ^ ((u.val / D) * s) *
        star ((ZMod.stdAddChar (1 : ZMod D)) ^ ((v.val / D) * s)) := by
  have hu : u = ((D * (u.val / D) : ℕ) : ZMod (D ^ 2)) +
      ((u.val % D : ℕ) : ZMod (D ^ 2)) := by
    rw [← Nat.cast_add, Nat.div_add_mod]
    exact (ZMod.natCast_zmod_val u).symm
  have hv : v = ((D * (v.val / D) : ℕ) : ZMod (D ^ 2)) +
      ((v.val % D : ℕ) : ZMod (D ^ 2)) := by
    rw [← Nat.cast_add, Nat.div_add_mod]
    exact (ZMod.natCast_zmod_val v).symm
  have hsub : (u - v) * ((s : ℕ) : ZMod (D ^ 2)) =
      ((D * ((u.val / D) * s) : ℕ) : ZMod (D ^ 2)) -
        ((D * ((v.val / D) * s) : ℕ) : ZMod (D ^ 2)) := by
    conv_lhs => rw [hu, hv, hs]
    push_cast
    ring
  rw [hsub, AddChar.map_sub_eq_div, stdAddChar_natCast_pow,
    stdAddChar_natCast_pow, div_eq_mul_inv]
  have e1 : (ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^
        (D * ((u.val / D) * s)) =
      (ZMod.stdAddChar (1 : ZMod D)) ^ ((u.val / D) * s) := by
    rw [pow_mul, zeta_sq_pow]
  have e2 : (ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^
        (D * ((v.val / D) * s)) =
      (ZMod.stdAddChar (1 : ZMod D)) ^ ((v.val / D) * s) := by
    rw [pow_mul, zeta_sq_pow]
  rw [e1, e2]
  congr 1
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← stdAddChar_natCast_pow]
  exact star_stdAddChar_mul_self _

/-- 低位相同 ⇒ 差的低位为零。 -/
theorem sub_val_mod_eq_zero76 {D : ℕ} [NeZero D]
    {u v : ZMod (D ^ 2)} (h : u.val % D = v.val % D) :
    (u - v).val % D = 0 := by
  have hadd := ZMod.val_add (u - v) v
  rw [sub_add_cancel] at hadd
  have heq : u.val % D = ((u - v).val + v.val) % D := by
    have h2 := congrArg (· % D) hadd
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self D
      (by norm_num : (2 : ℕ) ≠ 0))] at h2
  rw [Nat.add_mod, h] at heq
  have hA : (u - v).val % D < D :=
    Nat.mod_lt _ (NeZero.pos D)
  have hB : v.val % D < D := Nat.mod_lt _ (NeZero.pos D)
  by_cases hsum : (u - v).val % D + v.val % D < D
  · rw [Nat.mod_eq_of_lt hsum] at heq
    omega
  · have hmod : ((u - v).val % D + v.val % D) % D =
        (u - v).val % D + v.val % D - D := by
      rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at heq
    omega

/-- **`Q_E` 臂标签入口限制到真 `D` 线**（代表元层）：
`x z` 同 `(lowP, lowQ)` 时
`entry X armP_s x z = ζ_p^{topP x·s}conj(ζ_p^{topP z·s}) ·
N⁻¹∑_{y∈armP_s} (ζ_r^{lowR x}conj(ζ_r^{lowR z}))^{topR y}`。
即入口只经 `topP` 相位与 `D` 线标签 `(lowR x, lowR z)`
依赖 `x z`，源侧只经 `topR` 标签。 -/
theorem entry_armP_filter_lowP76 {X Y : Finset (Sq p q r)}
    {x z : Sq p q r} (hz : z ∈ X) (s : ℕ)
    (hlowP : lowP x = lowP z) (hlowQ : lowQ x = lowQ z) :
    SquareBatch58B2.entry X
        ((armP Y).filter fun y => lowP y = s) x z =
      ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) *
        star ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP z * s))) *
      ((X.card : ℂ)⁻¹ *
        ∑ y ∈ (armP Y).filter (fun y => lowP y = s),
          ((ZMod.stdAddChar (1 : ZMod r)) ^ lowR x *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^ lowR z)) ^
            topR y) := by
  rw [SquareBatch58B2.entry_formula hz, Finset.mul_sum]
  rw [Finset.sum_congr rfl (g := fun y =>
    ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) *
      star ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP z * s))) *
    ((X.card : ℂ)⁻¹ *
      ((ZMod.stdAddChar (1 : ZMod r)) ^ lowR x *
        star ((ZMod.stdAddChar (1 : ZMod r)) ^ lowR z)) ^
        topR y))]
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
  · intro y hy
    obtain ⟨hyarm, hys⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyY, hyQ, hyR, hyP⟩ := Finset.mem_filter.mp hyarm
    -- 相位比 = productChar (x-z) y
    have hratio : productChar x y * star (productChar z y) =
        productChar (x - z) y := by
      rw [mul_comm]
      exact star_productChar_mul z x y
    rw [hratio]
    unfold productChar
    -- p 轴
    have hp_axis : ZMod.stdAddChar ((x - z).1 * y.1) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP z * s)) := by
      have h := stdAddChar_mul_cube (x.1 - z.1) y.1
        (a := s) hys
      have hlow : (x.1 - z.1).val % p = 0 :=
        sub_val_mod_eq_zero76 hlowP
      rw [show (x - z).1 = x.1 - z.1 from rfl, h, hlow]
      simp only [pow_zero, one_pow, mul_one]
      exact stdAddChar_sub_mul_low76 x.1 z.1 s hlowP
    -- q 轴
    have hq_axis : ZMod.stdAddChar ((x - z).2.1 * y.2.1) = 1 := by
      have h := stdAddChar_mul_cube (x.2.1 - z.2.1) y.2.1
        (a := 0) hyQ
      have hlow : (x.2.1 - z.2.1).val % q = 0 :=
        sub_val_mod_eq_zero76 hlowQ
      rw [show (x - z).2.1 = x.2.1 - z.2.1 from rfl, h, hlow]
      simp
    -- r 轴
    have hr_axis : ZMod.stdAddChar ((x - z).2.2 * y.2.2) =
        ((ZMod.stdAddChar (1 : ZMod r)) ^ lowR x *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^ lowR z)) ^
          topR y := by
      have h := stdAddChar_mul_cube (x.2.2 - z.2.2) y.2.2
        (a := 0) hyR
      rw [show (x - z).2.2 = x.2.2 - z.2.2 from rfl, h]
      simp only [Nat.cast_zero, mul_zero, AddChar.map_zero_eq_one,
        one_mul]
      rw [zeta_pow_sub_val_mod76]
      rfl
    rw [hp_axis, hq_axis, hr_axis]
    ring


/-- 源侧求和按 `topR` 标签分组：权重 = 每标签源列数
（重复列权重），标签集 = `A.image topR`，其基数即
`d_s`。 -/
theorem armP_source_sum_grouped76 (A : Finset (Sq p q r))
    (a b : ℕ) :
    ∑ y ∈ A, ((ZMod.stdAddChar (1 : ZMod r)) ^ a *
        star ((ZMod.stdAddChar (1 : ZMod r)) ^ b)) ^ topR y =
      ∑ τ ∈ A.image topR,
        ((A.filter fun y => topR y = τ).card : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^ a *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^ b)) ^ τ := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := topR) (t := A.image topR)
    (f := fun y => ((ZMod.stdAddChar (1 : ZMod r)) ^ a *
      star ((ZMod.stdAddChar (1 : ZMod r)) ^ b)) ^ topR y)
    (fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩)]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_congr rfl (g := fun _ =>
    ((ZMod.stdAddChar (1 : ZMod r)) ^ a *
      star ((ZMod.stdAddChar (1 : ZMod r)) ^ b)) ^ τ)
    (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- **真 `D` 线 mode 压缩矩阵的 rank 与 trace**：
`C_{ij} = c·∑_l w_l (ζ_r^{δ_i}conj(ζ_r^{δ_j}))^{τ_l}`
（`δ` 线标签单射、`τ` 源 `D`-top 标签单射、`w > 0`
重复列权重、`c ≠ 0`）⇒ `rank C = min m d` 且
`trace C = c·m·∑ w`。PQ 支实例化 `c = p/N`、
`∑ w = |armP_s| = a_E` 给 `trace = m_λ·p·a_E/N`。 -/
theorem mode_matrix_rank_trace76 {r m d : ℕ} [NeZero r] (hr : r.Prime)
    {δ : Fin m → Fin r} {τ : Fin d → Fin r}
    (hδ : Function.Injective δ) (hτ : Function.Injective τ)
    {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    {c : ℂ} (hc : c ≠ 0) :
    (Matrix.of fun i j => c * ∑ l, (w l : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^ (δ i).val *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            (δ j).val)) ^ (τ l).val).rank = min m d ∧
    (Matrix.of fun i j => c * ∑ l, (w l : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^ (δ i).val *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            (δ j).val)) ^ (τ l).val).trace =
      c * m * (∑ l, (w l : ℂ)) := by
  classical
  set F : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun i j =>
    (ZMod.stdAddChar (1 : ZMod r)) ^ ((δ i).val * (τ j).val)
    with hF
  have hmat : (Matrix.of fun i j => c * ∑ l, (w l : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^ (δ i).val *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            (δ j).val)) ^ (τ l).val) =
      c • (F * Matrix.diagonal (fun j => (w j : ℂ)) *
        F.conjTranspose) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Matrix.mul_apply, Matrix.diagonal,
      Matrix.conjTranspose, Matrix.transpose_apply,
      Matrix.map_apply, hF, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_pow,
      star_pow, ← pow_mul, mul_comm (δ i).val (τ l).val,
      mul_comm (δ j).val (τ l).val]
    ring
  have hrank_smul : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      (c • M).rank = M.rank := by
    intro M
    have h1 : c • M = Matrix.diagonal (fun _ => c) * M := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal,
        Finset.sum_ite_eq, Finset.sum_ite_eq']
    have h2 : M = Matrix.diagonal (fun _ => c⁻¹) * (c • M) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal,
        Finset.sum_ite_eq, Finset.sum_ite_eq', hc]
    apply le_antisymm
    · rw [h1]
      exact Matrix.rank_mul_le_right _ _
    · nth_rewrite 1 [h2]
      exact Matrix.rank_mul_le_right _ _
  constructor
  · rw [hmat, hrank_smul]
    exact fourier_weighted_rank76 hr
      (CoarseChar.prim r) hδ hτ hw
  · rw [hmat, Matrix.trace_smul, smul_eq_mul, mul_assoc]
    congr 1
    have htrace : (F * Matrix.diagonal (fun j => (w j : ℂ)) *
        F.conjTranspose).trace =
        ∑ i, (F * Matrix.diagonal (fun j => (w j : ℂ)) *
          F.conjTranspose) i i := rfl
    rw [htrace]
    rw [Finset.sum_congr rfl (g := fun _ => ∑ l, (w l : ℂ))]
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin]
    · intro i _
      rw [Matrix.mul_apply]
      rw [Finset.sum_congr rfl (g := fun l => (w l : ℂ))]
      · intro l _
        simp only [Matrix.mul_apply, Matrix.diagonal,
          Matrix.conjTranspose, Matrix.transpose_apply,
          Matrix.map_apply, hF, Matrix.of_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have h1 : (ZMod.stdAddChar (1 : ZMod r)) ^
              ((δ i).val * (τ l).val) *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              ((δ i).val * (τ l).val)) = 1 := by
          rw [mul_comm, ← stdAddChar_natCast_pow]
          exact star_stdAddChar_mul_self _
        calc (ZMod.stdAddChar (1 : ZMod r)) ^
                ((δ i).val * (τ l).val) * (w l : ℂ) *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^
                ((δ i).val * (τ l).val))
            = (w l : ℂ) * ((ZMod.stdAddChar (1 : ZMod r)) ^
                ((δ i).val * (τ l).val) *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^
                ((δ i).val * (τ l).val))) := by ring
          _ = (w l : ℂ) := by rw [h1, mul_one]

/-- **迹 → 公共线长 + 源标签数**：每条真 `D` 线
`rank = min(m_λ, d)`、`trace = m_λ·α`（`0<α<1`）、
投影性 `rank = trace` ⇒ `d < m_λ` 且 `m_λ·α = d`
（与 B2 `common_line_length_of_trace` 的输入形对齐：
由此所有 `m_λ` 相等）。 -/
theorem common_line_of_rank_trace76 {ι : Type*}
    {m : ι → ℕ} {d : ℕ} {α : ℚ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hm : ∀ lam, 0 < m lam)
    (hrank_trace : ∀ lam,
      ((min (m lam) d : ℕ) : ℚ) = (m lam : ℚ) * α) :
    ∀ lam, (m lam : ℚ) * α = d ∧ d < m lam := by
  intro lam
  have hmQ : (0 : ℚ) < m lam := by exact_mod_cast hm lam
  have hdm : d < m lam := by
    by_contra hcon
    push_neg at hcon
    have h := hrank_trace lam
    rw [min_eq_left hcon] at h
    have hα : α = 1 := by
      field_simp at h
      linarith [h]
    linarith
  refine ⟨?_, hdm⟩
  have h := hrank_trace lam
  rw [min_eq_right hdm.le] at h
  exact h.symm



/-! ## §7 回归例（真调用） -/

/-- Chebotarev 小例：`D=5` 非连续行 `{0,2,4}`、列
`{1,3,4}` 子式非零（连续版 Vandermonde 覆盖不了）。 -/
example :
    (Matrix.of fun i j : Fin 3 =>
      (ZMod.stdAddChar (1 : ZMod 5)) ^
        ((![0, 2, 4] i : Fin 5).val *
          (![1, 3, 4] j : Fin 5).val)).det ≠ 0 :=
  fourier_minor_ne_zero76 (by norm_num) (CoarseChar.prim 5)
    (by decide) (by decide)

/-- Fourier 秩小例：`m=2, d=3` 秩 `= min 2 3 = 2`。 -/
example :
    (Matrix.of fun (i : Fin 2) (j : Fin 3) =>
      (ZMod.stdAddChar (1 : ZMod 5)) ^
        ((![0, 3] i : Fin 5).val *
          (![1, 2, 4] j : Fin 5).val)).rank = 2 :=
  fourier_rank76 (by norm_num) (CoarseChar.prim 5)
    (by decide) (by decide)

/-- mode 矩阵小例：`r=5, m=3, d=2`，秩 `=2` 且迹公式。 -/
example :
    (Matrix.of fun (i j : Fin 3) => (2 : ℂ) * ∑ l : Fin 2,
        ((![1, 3] l : ℝ) : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod 5)) ^
            (![0, 2, 4] i : Fin 5).val *
          star ((ZMod.stdAddChar (1 : ZMod 5)) ^
            (![0, 2, 4] j : Fin 5).val)) ^
          (![1, 3] l : Fin 5).val).rank = min 3 2 ∧
      (Matrix.of fun (i j : Fin 3) => (2 : ℂ) * ∑ l : Fin 2,
        ((![1, 3] l : ℝ) : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod 5)) ^
            (![0, 2, 4] i : Fin 5).val *
          star ((ZMod.stdAddChar (1 : ZMod 5)) ^
            (![0, 2, 4] j : Fin 5).val)) ^
          (![1, 3] l : Fin 5).val).trace =
        2 * 3 * ∑ l : Fin 2, ((![1, 3] l : ℝ) : ℂ) :=
  mode_matrix_rank_trace76 (by norm_num) (by decide) (by decide)
    (by intro j; fin_cases j <;> norm_num) (by norm_num)

/-- 迹 → 公共线小例：`α=1/2, d=2`，每 `m_λ` 必 `=4`。 -/
example (m : Fin 2 → ℕ) (hm : ∀ lam, 0 < m lam)
    (h : ∀ lam, ((min (m lam) 2 : ℕ) : ℚ) =
      (m lam : ℚ) * (1 / 2)) :
    ∀ lam, (m lam : ℚ) * (1 / 2) = 2 ∧ 2 < m lam :=
  common_line_of_rank_trace76 (by norm_num) (by norm_num) hm h

/-- nonfull 算术小例：`E=2,F=3,D=5,m=2,L=3,aF=2,N=12`，
`M=J-I` 满足 `QMQ` 入口 ⇒ 结论支全真。 -/
example :
    (2 : ℕ) = 2 ∧ ((2 : ℕ) = 2 ∨ (2 : ℕ) = 3) ∧
      ((3 : ℕ) = 3 ∨ (3 : ℕ) = 2 * 3) ∧ ¬ (3 : ℕ) ∣ 2 ∧
      ((3 : ℕ) = 2 * 3 → ¬ (5 : ℕ) ∣ 12) := by
  refine nonfull_arith76 (E := 2) (F := 3) (D := 5) (m := 2)
    (L := 3) (aF := 2) (N := 12)
    (M := fun i j => if i = j then 0 else 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

/-! ## §8 接口登记（供 B2/B3/B4/集成引用，勿重复造）

### 轴置换共用一次证明（B3/B4 直接引用本文件名字）
- 搬运映射：`swap23 : Sq p q r → Sq p r q`（PR→PQ 位置）、
  `rotate : Sq p q r → Sq q r p`（QR→PQ）、`rotate2`（逆向
  拉回）。谱对搬运已有 `SquareBranches.spectralPair_swap23/
  rotate`，本文件补：low/top 读出、cube 像、involution/
  rotate 逆、fullPrimPair 像、纯顶拉回六引理、lowStar/
  fullLowStar 像、centerCube 像、顶线像六引理 + rotate2
  版、lineUnion 像、**`peeled221Hyps_image_swap23`**、
  **`peeled221Hyps_image_rotate`**、pairType01 像、
  planarPQ 像、吸收像（`centerAbsorption_image_gen` 通用
  核 + swap23/rotate2 版）、lowTriple 计数不变。
- PR/QR 几何包：**`oneType_pr_geometry76`**、
  **`oneType_qr_geometry76`**（与 75B6 `oneType_pq_geometry75`
  同形：吸收 + mask 原坐标方程 + 较小轴中心质量零 + 每非空
  立方大小恰 `E` + 满顶像 + `N=E·T`）。
- 与 B4 对齐杀引理关系：B4 `pair01_top_facts` 等在其命名
  空间内为 Two 后半专用；本文件 §3
  **`oneType_hcase_hstruct_align76`** 是 One 专用组装形
  （核心原析取逐字复制、对型支与平面支同指标、保留每支
  完整 mask+平面内容），名字带 `76` 后缀无冲突；B3/B4
  需要对齐时引用此名，不要再造同名。

### 与 B2 的 rank/trace 接口
- **`mode_matrix_rank_trace76`**：抽象 `δ:Fin m→Fin r`、
  `τ:Fin d→Fin r` 单射、`w>0`、`c≠0` ⇒ mode 矩阵
  `C_{ij}=c·∑_l w_l·(ζ^{δ_i}·conj ζ^{δ_j})^{τ_l}` 满足
  `rank C = min m d ∧ trace C = c·m·∑w`。PQ 支实例化：
  `c=p/N`、`δ` = 真 D 线行标签枚举（`m=m_λ`）、`τ` =
  `armP_s.image topR` 枚举（`d=d_s`）、`w_τ` = 每标签源
  列数（`armP_source_sum_grouped76` 分组，`∑w=|armP_s|`）。
- **`common_line_of_rank_trace76`**：`∀lam, ((min (m lam) d
  : ℕ):ℚ) = (m lam:ℚ)·α`、`0<α<1`、`m_λ>0` ⇒
  `∀lam, (m lam:ℚ)·α = d ∧ d < m lam`。输出形与 B2
  `common_line_length_of_trace` 输入 `∀lam, (m lam:ℚ)·α=d`
  对齐（`α=E·a_E/N`）；源标签数 `d=d_s` 即公共线长。
- **entry 限制**：**`entry_armP_filter_lowP76`**（PQ 支，
  `E=p`）：同 `(lowP,lowQ)` 的 `x,z`（`z∈X`）处
  `entry X armP_s x z = (ζ_p^{topP x·s}·conj ζ_p^{topP z·s})
  ·(N⁻¹·∑_{y∈armP_s}(ζ_r^{lowR x}·conj ζ_r^{lowR z})^{topR y})`，
  即真 D 线标签只经 `(ζ_r^{δ}·conj ζ_r^{δ'})^{topR y}`
  进入。PR/QR 支经 §1 置换同理，不重复证。

### Chebotarev minor 状态：已自证闭合
- **`fourier_minor_ne_zero76`**：`D` 素数、`ζ` 本原 `D` 次
  根、`a b:Fin k→Fin D` 单射 ⇒ `det[ζ^{a_i b_j}]≠0`
  （任意子集，非仅连续）。库内此前只有连续版
  `SquareBatch60D2.fourier_minor_ne_zero_consecutive` /
  `SquareBatch61D2.fourier_minor_ne_zero_consecutive_transpose`。
- **`fourier_rank76`**：`rank[ζ^{δ_iτ_j}]=min m d`；
  **`fourier_weighted_rank76`**：`w>0 ⇒
  rank(F·diag w·Fᴴ)=min m d`（自证 `rank_conjTranspose_
  mul_self76`，因本构建 Mathlib 缺 `StarOrderedRing ℂ`
  实例模块，库版 `Matrix.rank_conjTranspose*` 不可用）。

### 最小卡点 / 精确残余（不冒充闭合）
1. mode 子空间压缩矩阵 `C` 与实际投影的等同未形式化：
   entry 限制已证（代表元层），但 `C_{δδ'}` 作为 s-mode
   归一向量压缩的组装（立方 `topP` 完备求和）未做；
   rank=trace 的投影性/幂等性输入在
   `common_line_of_rank_trace76` 中以显式假设
   `hrank_trace` 留给 B2/集成。纸稿论证：`Q_E=Σ_s P_s`、
   不同 mode offblock 为零、零和立方向量只沿 inactive 轴
   耦合（63B4 `cubeVec_eq_zero_outside_planar` 是常数向量
   版，非 mode 版，不能直接消费）。
2. `|armP_s|=a_E` 逐标签均匀计数（65C2
   `pair01_mask_package` 只给 `armP.card=(p-1)·aCount0`
   总量 + Uniform）与 `d_s=(armP_s.image topR).card` 的
   `τ:Fin d_s→Fin r` 单射枚举实例化未接；
   `mode_matrix_rank_trace76` 是抽象版，实例化参数见上。
3. `OneType221Core11` 本体待 B1 前半（本文件）+ B2 后半
   + 集成接线，不标闭合。
-/

#check @peeled221Hyps_image_swap23
#check @peeled221Hyps_image_rotate
#check @oneType_pr_geometry76
#check @oneType_qr_geometry76
#check @oneType_hcase_hstruct_align76
#check @nonfull_arith76
#check @fourier_minor_ne_zero76
#check @fourier_rank76
#check @fourier_weighted_rank76
#check @entry_armP_filter_lowP76
#check @armP_source_sum_grouped76
#check @mode_matrix_rank_trace76
#check @common_line_of_rank_trace76

#print axioms peeled221Hyps_image_swap23
#print axioms peeled221Hyps_image_rotate
#print axioms oneType_pr_geometry76
#print axioms oneType_qr_geometry76
#print axioms oneType_hcase_hstruct_align76
#print axioms nonfull_arith76
#print axioms fourier_minor_ne_zero76
#print axioms fourier_rank76
#print axioms fourier_weighted_rank76
#print axioms entry_armP_filter_lowP76
#print axioms armP_source_sum_grouped76
#print axioms mode_matrix_rank_trace76
#print axioms common_line_of_rank_trace76

end PaqBRC.SquareBatch76B1
