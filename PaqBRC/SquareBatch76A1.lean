module

public import PaqBRC.SquareBatch75B10

@[expose] public section

/-!
# 三平方 batch76 线 A1：note-220 §1 largest-axis regular-grid 本体

派单 batch76 A 节 A1/A2 分工：本文件做 §1 regular-grid 本体
+ comparer palette disjointness/mass bound 真比较导出；
§2–3 injective-layer 归 A2，不在此重做。batch75 五接口/
bothFull/221 Triple/None/Three 已无条件，不重做。

背景与路线（原稿 note-220 §1，E<F<D 排序记号）：
`TilesOfBigCube22011`（`SquareBatch11C` 原签名）的大立方支中
q 不是最大奇轴（`¬(5≤q∧p<q∧r<q)` 且 q=2/3 或 5≤q<max p r），
故最大轴 D ∈ {p, r} 且 D>q、D≥5。纸稿 §1 的 W_d 表论证
（generic hole 比较点 / 例外孔洞 / interior 标签三分支）在
q 轴形已由 64C1/65C1/66C1 真证为二分
`q²∣N ∨ RegularGrid220`（66C1
`sq_dvd_or_regularGrid220_of_original'`，含 p=2 二元例外并入，
不用 median）。本文件不把 largest-odd D 标签误用到非最大 q：
用轴置换把真最大轴 D 搬到 q 位（D=r 用 `swap23`：
(p,q,r)→(p,r,q)；D=p 用 `rotate2`：(p,q,r)→(r,p,q)），
搬运谱对/FullPrimPair/FullLowStar/残余分解/立方基数，
消费 66C1 二分，再搬回。结论二分（§1 本体精确形）：

* 正则网格支：`RegularGrid220 p q r X`，每立方恰 k 点，
  q≤k<D（大立方见证 + K<D）、N=k·pqr——喂 A2/A3 的
  §2–4 product/shear（75B4 k=1/p/r direct X tiles、
  75B10 comparer rectangles 在其上消费）；
* 二元例外支：D²∣N 且全奇情形被质量界
  N≤cubeBound·pqr、cubeBound<D 排除，只剩一轴为 2、
  中间奇素数 F<D、D²F∣N、D≤2·cubeBound（纸稿 §1 末
  「N=D²F、D≤2K」审计形；§5 入射/shear 归 A5）。

palette 部分：66C1 q 臂 palette 二分
（`sq_dvd_or_mass_le_of_armPalettes`，相交⇒纯满比较⇒q²∣N
为真比较导出）经同一置换搬到最大轴 D 的臂 palette：
¬D²∣N ⇒ 不同非中心 D-low 标签 palette 两两不交，
等基数 a 时 (D-1)·a≤(横向两素数之积)（64C1 palette mass）。
无新 supply Prop、无 sorry/axiom、不改历史定义。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76A1

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 轴置换搬运（swap23：D=r 入 q 位；rotate2：D=p 入 q 位） -/

/-- swap23 低/顶位方程（p 轴不变，q/r 互换）。 -/
theorem low_top_swap23 (x : Sq p q r) :
    lowP (swap23 x) = lowP x ∧ lowQ (swap23 x) = lowR x ∧
    lowR (swap23 x) = lowQ x ∧ topP (swap23 x) = topP x ∧
    topQ (swap23 x) = topR x ∧ topR (swap23 x) = topQ x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- rotate2 低/顶位方程（(p,q,r)→(r,p,q)）。 -/
theorem low_top_rotate2 (x : Sq p q r) :
    lowP (rotate2 x) = lowR x ∧ lowQ (rotate2 x) = lowP x ∧
    lowR (rotate2 x) = lowQ x ∧ topP (rotate2 x) = topR x ∧
    topQ (rotate2 x) = topP x ∧ topR (rotate2 x) = topQ x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- FullPrimPair 沿 swap23 搬运。 -/
theorem fullPrimPair_image_swap23 {X : Finset (Sq p q r)}
    (hX : FullPrimPair X) : FullPrimPair (X.image swap23) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
    swap23 x', mem_image.mpr ⟨x', hx', rfl⟩, h1, h3, h2⟩

/-- FullPrimPair 沿 rotate2 搬运。 -/
theorem fullPrimPair_image_rotate2 {X : Finset (Sq p q r)}
    (hX : FullPrimPair X) : FullPrimPair (X.image rotate2) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  exact ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩,
    rotate2 x', mem_image.mpr ⟨x', hx', rfl⟩, h3, h1, h2⟩

/-- FullLowStar 沿 swap23 搬运（三臂重排）。 -/
theorem fullLowStar_image_swap23 {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image swap23) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
    rcases hstar y0 hy0 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inl ⟨a, b⟩)
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr (Or.inr ⟨b, a⟩)
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩, h1, h3, h2⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR c hc hc0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩, h1, h3, h2⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ b hb hb0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩, h1, h3, h2⟩

/-- FullLowStar 沿 rotate2 搬运（三臂轮换）。 -/
theorem fullLowStar_image_rotate2 {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image rotate2) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
    rcases hstar y0 hy0 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inr ⟨a, b⟩)
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr (Or.inl ⟨b, a⟩)
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR c hc hc0
    exact ⟨rotate2 y, mem_image.mpr ⟨y, hy, rfl⟩, h3, h1, h2⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨rotate2 y, mem_image.mpr ⟨y, hy, rfl⟩, h3, h1, h2⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ b hb hb0
    exact ⟨rotate2 y, mem_image.mpr ⟨y, hy, rfl⟩, h3, h1, h2⟩

/-- 立方沿 swap23：cube (X.image swap23) a c b = (cube X a b c).image swap23。 -/
theorem cube_image_swap23 (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image swap23) a c b = (cube X a b c).image swap23 := by
  ext y
  simp only [cube, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1, h2, h3⟩
    exact ⟨x, ⟨hx, h1, h3, h2⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h1, h3, h2⟩

/-- 立方沿 rotate2：cube (X.image rotate2) c a b = (cube X a b c).image rotate2。 -/
theorem cube_image_rotate2 (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image rotate2) c a b = (cube X a b c).image rotate2 := by
  ext y
  simp only [cube, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1, h2, h3⟩
    exact ⟨x, ⟨hx, h2, h3, h1⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h1, h2, h3⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h3, h1, h2⟩

/-- 中心立方沿 swap23 搬运。 -/
theorem centerCube_image_swap23 (Y : Finset (Sq p q r)) :
    centerCube (Y.image swap23) = (centerCube Y).image swap23 :=
  cube_image_swap23 Y 0 0 0

/-- 中心立方沿 rotate2 搬运。 -/
theorem centerCube_image_rotate2 (Y : Finset (Sq p q r)) :
    centerCube (Y.image rotate2) = (centerCube Y).image rotate2 :=
  cube_image_rotate2 Y 0 0 0

/-- 顶线沿 swap23：p 线→p 线，q 线→r 线，r 线→q 线。 -/
theorem line_image_swap23 (x : Sq p q r) :
    (lineP x).image swap23 = lineP (swap23 x) ∧
    (lineQ x).image swap23 = lineR (swap23 x) ∧
    (lineR x).image swap23 = lineQ (swap23 x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext y
      simp only [lineP, lineQ, lineR, mem_image, mem_range,
        shiftTopP, shiftTopQ, shiftTopR, swap23, lowP, lowQ, lowR]
      constructor
      · rintro ⟨z, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

/-- 顶线沿 rotate2：p 线→q 线，q 线→r 线，r 线→p 线。 -/
theorem line_image_rotate2 (x : Sq p q r) :
    (lineP x).image rotate2 = lineQ (rotate2 x) ∧
    (lineQ x).image rotate2 = lineR (rotate2 x) ∧
    (lineR x).image rotate2 = lineP (rotate2 x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext y
      simp only [lineP, lineQ, lineR, mem_image, mem_range,
        shiftTopP, shiftTopQ, shiftTopR, rotate2, lowP, lowQ, lowR]
      constructor
      · rintro ⟨z, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

/-- IsTopLine 沿 swap23 像保持。 -/
theorem isTopLine_image_swap23 {ℓ : Finset (Sq p q r)}
    (hℓ : IsTopLine ℓ) : IsTopLine (ℓ.image swap23) := by
  rcases hℓ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inl ⟨swap23 x, (line_image_swap23 x).1⟩
  · exact Or.inr (Or.inr ⟨swap23 x, (line_image_swap23 x).2.1⟩)
  · exact Or.inr (Or.inl ⟨swap23 x, (line_image_swap23 x).2.2⟩)

/-- IsTopLine 沿 rotate2 像保持。 -/
theorem isTopLine_image_rotate2 {ℓ : Finset (Sq p q r)}
    (hℓ : IsTopLine ℓ) : IsTopLine (ℓ.image rotate2) := by
  rcases hℓ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inr (Or.inl ⟨rotate2 x, (line_image_rotate2 x).1⟩)
  · exact Or.inr (Or.inr ⟨rotate2 x, (line_image_rotate2 x).2.1⟩)
  · exact Or.inl ⟨rotate2 x, (line_image_rotate2 x).2.2⟩

/-- LineUnion 沿 swap23 像保持。 -/
theorem lineUnion_image_swap23 {S : Finset (Sq p q r)}
    (hS : LineUnion S) : LineUnion (S.image swap23) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := hS
  refine ⟨lines.image (fun ℓ => ℓ.image swap23), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ0, hℓ0, rfl⟩ := mem_image.mp hℓ
    exact isTopLine_image_swap23 (hline ℓ0 hℓ0)
  · intro ℓ hℓ ℓ' hℓ' hne
    simp only [coe_image, Set.mem_image, mem_coe] at hℓ hℓ'
    obtain ⟨ℓ0, hℓ0, rfl⟩ := hℓ
    obtain ⟨ℓ0', hℓ0', rfl⟩ := hℓ'
    have hne0 : ℓ0 ≠ ℓ0' := fun h => hne (by rw [h])
    have hd := hdisj hℓ0 hℓ0' hne0
    simp only [Function.onFun, id] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    rintro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
    have hxx : x' = x := swap23_injective hxx'
    subst hxx
    exact hd hx hx'
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨ℓ.image swap23,
        mem_image.mpr ⟨ℓ, hℓ, rfl⟩, mem_image.mpr ⟨x, hxℓ, rfl⟩⟩
    · intro hy
      obtain ⟨ℓ', hℓ', hyℓ'⟩ := mem_biUnion.mp hy
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
      obtain ⟨x, hxℓ, rfl⟩ := mem_image.mp hyℓ'
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨ℓ, hℓ, hxℓ⟩, rfl⟩

/-- LineUnion 沿 rotate2 像保持。 -/
theorem lineUnion_image_rotate2 {S : Finset (Sq p q r)}
    (hS : LineUnion S) : LineUnion (S.image rotate2) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := hS
  refine ⟨lines.image (fun ℓ => ℓ.image rotate2), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ0, hℓ0, rfl⟩ := mem_image.mp hℓ
    exact isTopLine_image_rotate2 (hline ℓ0 hℓ0)
  · intro ℓ hℓ ℓ' hℓ' hne
    simp only [coe_image, Set.mem_image, mem_coe] at hℓ hℓ'
    obtain ⟨ℓ0, hℓ0, rfl⟩ := hℓ
    obtain ⟨ℓ0', hℓ0', rfl⟩ := hℓ'
    have hne0 : ℓ0 ≠ ℓ0' := fun h => hne (by rw [h])
    have hd := hdisj hℓ0 hℓ0' hne0
    simp only [Function.onFun, id] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    rintro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
    have hxx : x' = x := rotate2_injective hxx'
    subst hxx
    exact hd hx hx'
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨ℓ.image rotate2,
        mem_image.mpr ⟨ℓ, hℓ, rfl⟩, mem_image.mpr ⟨x, hxℓ, rfl⟩⟩
    · intro hy
      obtain ⟨ℓ', hℓ', hyℓ'⟩ := mem_biUnion.mp hy
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
      obtain ⟨x, hxℓ, rfl⟩ := mem_image.mp hyℓ'
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨ℓ, hℓ, hxℓ⟩, rfl⟩

/-- 无顶线含于 R 沿 swap23 搬运（逆像用 swap23 自身，
参数互换）。 -/
theorem noTopLine_image_swap23 {R : Finset (Sq p q r)}
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) :
    ∀ ℓ : Finset (Sq p r q), IsTopLine ℓ → ¬ ℓ ⊆ R.image swap23 := by
  intro ℓ hℓ hsub
  -- ℓ 的 swap23 逆像（swap23 在 Sq p r q 上）是顶线且含于 R
  have hℓ' : IsTopLine (ℓ.image (swap23 (p := p) (q := r) (r := q))) :=
    isTopLine_image_swap23 hℓ
  apply hfree _ hℓ'
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  have hzR := hsub hz
  obtain ⟨w, hw, hwz⟩ := mem_image.mp hzR
  have : (swap23 (p := p) (q := r) (r := q)) z = w := by
    rw [← hwz]
    rfl
  rwa [this]

/-- 无顶线含于 R 沿 rotate2 搬运（逆像用 rotate）。 -/
theorem noTopLine_image_rotate2 {R : Finset (Sq p q r)}
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) :
    ∀ ℓ : Finset (Sq r p q), IsTopLine ℓ → ¬ ℓ ⊆ R.image rotate2 := by
  intro ℓ hℓ hsub
  have hℓ' : IsTopLine (ℓ.image (rotate (p := r) (q := p) (r := q))) := by
    rcases hℓ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine Or.inr (Or.inr ⟨rotate x, ?_⟩)
      ext y
      simp only [lineP, lineR, mem_image, mem_range,
        shiftTopP, shiftTopR, rotate, lowP, lowR]
      constructor
      · rintro ⟨z, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    · refine Or.inl ⟨rotate x, ?_⟩
      ext y
      simp only [lineQ, lineP, mem_image, mem_range,
        shiftTopQ, shiftTopP, rotate, lowQ, lowP]
      constructor
      · rintro ⟨z, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    · refine Or.inr (Or.inl ⟨rotate x, ?_⟩)
      ext y
      simp only [lineR, lineQ, mem_image, mem_range,
        shiftTopR, shiftTopQ, rotate, lowR, lowQ]
      constructor
      · rintro ⟨z, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  apply hfree _ hℓ'
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  have hzR := hsub hz
  obtain ⟨w, hw, hwz⟩ := mem_image.mp hzR
  have : (rotate (p := r) (q := p) (r := q)) z = w := by
    rw [← hwz]
    rfl
  rwa [this]

/-! ## 2. §1 二分搬运：最大轴 D 入 q 位消费 66C1 -/

/-- **§1 二分（D=r 形）**：r 为最大轴（p<r、3≤r）、每立方
`< r`（K<D）+ 原残余分解 ⇒ `r²∣N ∨ RegularGrid220`。
swap23 把 r 搬到 q 位消费 66C1
`sq_dvd_or_regularGrid220_of_original'`，再搬回；
generic hole/例外/interior 三分支在 66C1 内已真证，
二元例外不单独排除（q 位横向轴 p 可为 2）。 -/
theorem sqDvd_or_regularGrid_of_largestR
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpr' : p < r) (hr3 : 3 ≤ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < r) :
    r ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X := by
  have hXne : X.Nonempty := by
    obtain ⟨x0, hx0, -⟩ := hX
    exact ⟨x0, hx0⟩
  rcases SquareBatch66C1.sq_dvd_or_regularGrid220_of_original'
      hp hr hq hpr hpq ((fun e => hqr e.symm)) hpr'
      (spectralPair_swap23 hs) (fullPrimPair_image_swap23 hX)
      (fullLowStar_image_swap23 hY)
      (hXne.image swap23)
      (R := R.image swap23)
      (by rw [centerCube_image_swap23]
          exact image_subset_image hR)
      (by rw [Finset.disjoint_left] at hdisj ⊢
          rintro y hy hy'
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
          have hxx : x' = x := swap23_injective hxx'
          subst hxx
          exact hdisj hx hx')
      (by rw [centerCube_image_swap23, ← hunion, image_union])
      (lineUnion_image_swap23 hline)
      (noTopLine_image_swap23 hfree)
      (hRne.image swap23)
      (fun a c b => by
        rw [cube_image_swap23,
          card_image_of_injective _ swap23_injective]
        exact hcube a b c) with hsq | hgrid
  · left
    rwa [card_image_of_injective _ swap23_injective] at hsq
  · right
    obtain ⟨k, hk, hgrid⟩ := hgrid
    refine ⟨k, hk, fun a ha b hb c hc => ?_⟩
    have h := hgrid a ha c hc b hb
    rwa [cube_image_swap23,
      card_image_of_injective _ swap23_injective] at h

/-- **§1 二分（D=p 形）**：p 为最大轴（r<p、3≤p）、每立方
`< p` + 原残余分解 ⇒ `p²∣N ∨ RegularGrid220`。
rotate2 把 p 搬到 q 位（槽位 (r,p,q)）消费 66C1 再搬回。 -/
theorem sqDvd_or_regularGrid_of_largestP
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp' : r < p) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    {L R : Finset (Sq p q r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < p) :
    p ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X := by
  have hXne : X.Nonempty := by
    obtain ⟨x0, hx0, -⟩ := hX
    exact ⟨x0, hx0⟩
  rcases SquareBatch66C1.sq_dvd_or_regularGrid220_of_original'
      hr hp hq ((fun e => hpr e.symm)) ((fun e => hqr e.symm)) hpq hrp'
      (spectralPair_rotate2 hs) (fullPrimPair_image_rotate2 hX)
      (fullLowStar_image_rotate2 hY)
      (hXne.image rotate2)
      (R := R.image rotate2)
      (by rw [centerCube_image_rotate2]
          exact image_subset_image hR)
      (by rw [Finset.disjoint_left] at hdisj ⊢
          rintro y hy hy'
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
          have hxx : x' = x := rotate2_injective hxx'
          subst hxx
          exact hdisj hx hx')
      (by rw [centerCube_image_rotate2, ← hunion, image_union])
      (lineUnion_image_rotate2 hline)
      (noTopLine_image_rotate2 hfree)
      (hRne.image rotate2)
      (fun c a b => by
        rw [cube_image_rotate2,
          card_image_of_injective _ rotate2_injective]
        exact hcube a b c) with hsq | hgrid
  · left
    rwa [card_image_of_injective _ rotate2_injective] at hsq
  · right
    obtain ⟨k, hk, hgrid⟩ := hgrid
    refine ⟨k, hk, fun a ha b hb c hc => ?_⟩
    have h := hgrid c hc a ha b hb
    rwa [cube_image_rotate2,
      card_image_of_injective _ rotate2_injective] at h

/-! ## 3. 大立方核心 §1 本体：正则网格或二元例外 -/

/-- **大立方 §1 二分（原核心假设形）**：假设逐字取
`SquareBatch11C.TilesOfBigCube22011` 的全部输入
（含见证立方/ResidualData/Extra11 数据，本证明只消费
其中 §1 所需者），结论为 note-220 §1 本体二分：
正则网格支（每立方恰 k、q≤k<D、N=k·pqr，D=max p r 为
真最大轴）或二元例外支（一轴为 2、中间奇素数 F<D、
D²F∣N、D≤2·cubeBound）。全奇 D²∣N 支被质量界排除
（残余奇轴整除 + cubeBound<D，纸稿 §1「N≥D²EF>K EFD」）。
正则网格支喂 A2/A3 §§2–4；二元例外支喂 A5 §5。
不声称 `TilesOfBigCube22011` 本体（铺砌结论）已闭合。 -/
theorem bigCube220_regularGrid_or_binary76
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty)
    (hbig : ¬ (∀ a b c, (cube X a b c).card < q))
    (hnotlarge : ¬ (5 ≤ q ∧ p < q ∧ r < q))
    (hbound : X.card ≤ SquareBatch7C.cubeBound p q r * (p * q * r))
    (hqcase : q = 2 ∨ q = 3 ∨ (5 ≤ q ∧ (q < p ∨ q < r)))
    (hwit : ∃ a b c : ℕ, q ≤ (cube X a b c).card ∧
      (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
      (5 ≤ q → SquareBatch4C.PlanarCube (cube X a b c) ∨
        SquareBatch4C.TripleType X))
    (hdata9 : SquareBatch9C.ResidualData p q r X Y ∧
     ∀ a b c : ℕ, (cube X a b c).card ≤ p ∨ (cube X a b c).card ≤ q ∨
       (cube X a b c).card ≤ r ∨ (cube X a b c).card ≤ 4)
    (hextra : SquareBatch11C.TilesOfBigCube220Extra11 p q r X Y) :
    (∃ k D : ℕ, (D = p ∨ D = r) ∧ 0 < k ∧ q ≤ k ∧ k < D ∧
      (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) ∧
      X.card = k * (p * q * r)) ∨
    (∃ D F : ℕ, (D = p ∨ D = r) ∧ F.Prime ∧ F ≠ 2 ∧ F < D ∧
      (p = 2 ∨ q = 2 ∨ r = 2) ∧ D ^ 2 * F ∣ X.card ∧
      D ≤ 2 * SquareBatch7C.cubeBound p q r) := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, -, hRne⟩ := hres
  -- 真最大轴 D = max p r：D > q、D ≥ 5、cubeBound < D
  set D := max p r with hDdef
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hDcase : D = p ∨ D = r := by
    rcases le_total p r with hle | hle
    · exact Or.inr (max_eq_right hle)
    · exact Or.inl (max_eq_left hle)
  have hDprime : D.Prime := by
    rcases hDcase with h | h
    · rw [h]; exact hp
    · rw [h]; exact hr
  have hDmax : D = max p r := rfl
  have hDq : q < D := by
    rcases hqcase with h | h | ⟨h5, hlt | hlt⟩
    · have hp3 : 3 ≤ p := by omega
      have hr3 : 3 ≤ r := by omega
      omega
    · have hD3 : D ≠ 3 := by
        rcases hDcase with hD | hD
        · rw [hD]; exact fun e => hpq (by rw [e, h])
        · rw [hD]; exact fun e => hqr (by rw [h, e])
      omega
    · exact lt_of_lt_of_le hlt (le_max_left p r)
    · exact lt_of_lt_of_le hlt (le_max_right p r)
  have hD5 : 5 ≤ D := by
    have hDodd : Odd D := hDprime.odd_of_ne_two (by
      rcases hqcase with h | h | ⟨h5, -⟩ <;> omega)
    obtain ⟨m, hm⟩ := hDodd
    rcases hqcase with h | h | ⟨h5, -⟩ <;> omega
  have hcubeBoundlt : SquareBatch7C.cubeBound p q r < D := by
    unfold SquareBatch7C.cubeBound
    have h1 : min p q < D := lt_of_le_of_lt (min_le_right p q) hDq
    have h2 : min p r < D := by
      rcases le_total p r with hle | hle
      · rw [hDdef, max_eq_right hle]
        exact lt_of_le_of_lt (min_le_left p r)
          (lt_of_le_of_ne hle hpr)
      · rw [hDdef, max_eq_left hle]
        exact lt_of_le_of_lt (min_le_right p r)
          (lt_of_le_of_ne hle (fun e => hpr e.symm))
    have h3 : min q r < D := lt_of_le_of_lt (min_le_left q r) hDq
    omega
  have hcubeD : ∀ a b c, (cube X a b c).card < D := fun a b c =>
    lt_of_le_of_lt
      (SquareBatch7C.cube_card_le_cubeBound hp hq hr hpq hpr hqr
        hs hY hnoP hnoQ hnoR a b c)
      hcubeBoundlt
  -- §1 二分（按 D 所在轴搬运）
  have hdich : D ^ 2 ∣ X.card ∨
      SquareBatch4C.RegularGrid220 p q r X := by
    rcases hDcase with hDp | hDr
    · have hrp : r < p := by
        have hle : r ≤ p := by
          rw [← hDp]
          exact le_max_right p r
        exact lt_of_le_of_ne hle (fun e => hpr e.symm)
      rw [hDp]
      exact sqDvd_or_regularGrid_of_largestP hp hq hr hpq hpr hqr
        hrp (by omega) hs hX hY hR hdisj hunion hline hfree hRne
        (fun a b c => by
          have h := hcubeD a b c
          rwa [hDp] at h)
    · have hpr' : p < r := by
        have hle : p ≤ r := by
          rw [← hDr]
          exact le_max_left p r
        exact lt_of_le_of_ne hle hpr
      rw [hDr]
      exact sqDvd_or_regularGrid_of_largestR hp hq hr hpq hpr hqr
        hpr' (by omega) hs hX hY hR hdisj hunion hline hfree hRne
        (fun a b c => by
          have h := hcubeD a b c
          rwa [hDr] at h)
  rcases hdich with hsq | hgrid
  · -- D²∣N 支：全奇被质量界排除，只剩二元例外
    obtain ⟨x0, hx0, -⟩ := hX
    have hNpos : 0 < X.card := card_pos.mpr ⟨x0, hx0⟩
    obtain ⟨hdP, hdQ, hdR⟩ := hdata9.1
    by_cases hbin : p = 2 ∨ q = 2 ∨ r = 2
    · right
      -- 中间奇素数 F 与 p*q*r = 2*F*D
      obtain ⟨F, hFprime, hF2, hFD, hFdvd, hprod⟩ :
          ∃ F : ℕ, F.Prime ∧ F ≠ 2 ∧ F < D ∧ F ∣ X.card ∧
            p * q * r = 2 * F * D := by
        rcases hbin with rfl | rfl | rfl
        · -- p=2：D=r（r>q≥3），F=q
          have hDr : D = r := by
            rcases hDcase with h | h
            · omega
            · exact h
          refine ⟨q, hq, fun e => hpq e.symm, by rw [hDr]; omega,
            (hdQ (fun e => hpq e.symm)).2, by rw [hDr]⟩
        · -- q=2：F=min p r，D=max p r
          refine ⟨min p r, ?_, ?_, ?_, ?_, ?_⟩
          · rcases le_total p r with hle | hle
            · rw [min_eq_left hle]; exact hp
            · rw [min_eq_right hle]; exact hr
          · rcases le_total p r with hle | hle
            · rw [min_eq_left hle]; exact fun e => hpq e
            · rw [min_eq_right hle]; exact fun e => hqr (by rw [e])
          · rcases le_total p r with hle | hle
            · rw [min_eq_left hle, hDdef, max_eq_right hle]
              exact lt_of_le_of_ne hle hpr
            · rw [min_eq_right hle, hDdef, max_eq_left hle]
              exact lt_of_le_of_ne hle ((fun e => hpr e.symm))
          · rcases le_total p r with hle | hle
            · rw [min_eq_left hle]
              exact (hdP (fun e => hpq e)).2
            · rw [min_eq_right hle]
              exact (hdR (fun e => hqr (by rw [e]))).2
          · rcases le_total p r with hle | hle
            · rw [min_eq_left hle, hDdef, max_eq_right hle]; ring
            · rw [min_eq_right hle, hDdef, max_eq_left hle]; ring
        · -- r=2：D=p（p>q≥3），F=q
          have hDp : D = p := by
            rcases hDcase with h | h
            · exact h
            · omega
          refine ⟨q, hq, fun e => hqr (by rw [e]), by rw [hDp]; omega,
            (hdQ (fun e => hqr (by rw [e]))).2, by rw [hDp]; ring⟩
      have hcop : Nat.Coprime (D ^ 2) F :=
        Nat.Coprime.pow_left 2
          ((Nat.coprime_primes hDprime hFprime).mpr
            (fun e => by rw [e] at hFD; exact lt_irrefl _ hFD))
      have hdvd : D ^ 2 * F ∣ X.card :=
        hcop.mul_dvd_of_dvd_of_dvd hsq hFdvd
      refine ⟨D, F, hDcase, hFprime, hF2, hFD, hbin, hdvd, ?_⟩
      -- D²F ≤ N ≤ cubeBound·2FD ⇒ D ≤ 2·cubeBound
      have hge : D ^ 2 * F ≤ X.card := Nat.le_of_dvd hNpos hdvd
      have hFDpos : 0 < F * D := Nat.mul_pos hFprime.pos (by omega)
      have hle : (F * D) * D ≤ (F * D) * (2 * SquareBatch7C.cubeBound p q r) := by
        have e1 : D ^ 2 * F = (F * D) * D := by ring
        have e2 : SquareBatch7C.cubeBound p q r * (p * q * r) =
            (F * D) * (2 * SquareBatch7C.cubeBound p q r) := by
          rw [hprod]; ring
        omega
      exact Nat.le_of_mul_le_mul_left hle hFDpos
    · -- 全奇：p*q*r*D ∣ N 与质量界矛盾
      exfalso
      push_neg at hbin
      obtain ⟨hp2', hq2', hr2'⟩ := hbin
      have hdvd : p * q * r * D ∣ X.card := by
        rcases hDcase with hDp | hDr
        · have h1 : p ^ 2 * q ∣ X.card :=
            (Nat.Coprime.pow_left 2
              ((Nat.coprime_primes hp hq).mpr hpq)).mul_dvd_of_dvd_of_dvd
              (by rwa [hDp] at hsq) (hdQ hq2').2
          have h2 : p ^ 2 * q * r ∣ X.card :=
            (Nat.Coprime.mul_left
              (((Nat.coprime_primes hp hr).mpr hpr).pow_left 2)
              ((Nat.coprime_primes hq hr).mpr hqr)).mul_dvd_of_dvd_of_dvd
              h1 (hdR hr2').2
          have e : p * q * r * D = p ^ 2 * q * r := by rw [hDp]; ring
          rwa [e]
        · have h1 : r ^ 2 * p ∣ X.card :=
            (Nat.Coprime.pow_left 2
              ((Nat.coprime_primes hr hp).mpr ((fun e => hpr e.symm)))).mul_dvd_of_dvd_of_dvd
              (by rwa [hDr] at hsq) (hdP hp2').2
          have h2 : r ^ 2 * p * q ∣ X.card :=
            (Nat.Coprime.mul_left
              (((Nat.coprime_primes hr hq).mpr ((fun e => hqr e.symm))).pow_left 2)
              ((Nat.coprime_primes hp hq).mpr hpq)).mul_dvd_of_dvd_of_dvd
              h1 (hdQ hq2').2
          have e : p * q * r * D = r ^ 2 * p * q := by rw [hDr]; ring
          rwa [e]
      have hge : p * q * r * D ≤ X.card := Nat.le_of_dvd hNpos hdvd
      have hpos : 0 < p * q * r :=
        Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
      have hlt : SquareBatch7C.cubeBound p q r * (p * q * r) <
          p * q * r * D := by
        have e : p * q * r * D = D * (p * q * r) := by ring
        rw [e]
        exact (Nat.mul_lt_mul_right hpos).mpr hcubeBoundlt
      omega
  · -- 正则网格支：k ≥ q（见证立方）、k < D、N = k·pqr
    left
    obtain ⟨k, hk, hgrid⟩ := hgrid
    obtain ⟨a, b, c, hwitq, -, -⟩ := hwit
    have hkq : q ≤ k := by
      have hne : (cube X a b c).Nonempty :=
        card_pos.mp (lt_of_lt_of_le hq.pos hwitq)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
      have ha : a < p := h1 ▸ lowP_lt hp.pos x
      have hb : b < q := h2 ▸ lowQ_lt hq.pos x
      have hc : c < r := h3 ▸ lowR_lt hr.pos x
      rw [hgrid a ha b hb c hc] at hwitq
      exact hwitq
    have hkD : k < D := by
      have h := hcubeD 0 0 0
      rw [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h
      exact h
    exact ⟨k, D, hDcase, hk, hkq, hkD, hgrid,
      SquareBatch75B4.card_of_cube_card_const hgrid⟩

/-! ## 4. comparer palette disjointness / mass bound（最大轴臂）

纸稿 §2 末/§3 无比较支：不同非中心 D-low 标签的 exact H
palette 若相交，两真实 Y_D 点同 exact H 标签、低 D 不同，
与纯顶 D 合成纯满 D² 比较 ⇒ D²∣N（真比较导出，非假设
disjointness）。故 ¬D²∣N 时 palette 两两不交，等基数 a
时 (D-1)·a ≤ 横向顶标签槽数（64C1 palette mass）。
q 臂形已由 66C1 真证；此处经 swap23/rotate2 搬到
最大轴 D=r / D=p 的臂。 -/

/-- r 臂 exact H palette：lowR=c 的真实 Y 点顶标签
(topP, topQ) 集 ⊆ Fin p × Fin q。 -/
def armPaletteR76 (Y : Finset (Sq p q r)) (c : ℕ) :
    Finset (Fin p × Fin q) :=
  (Y.filter fun y => lowP y = 0 ∧ lowQ y = 0 ∧ lowR y = c).image
    fun y => (⟨topP y, topP_lt (NeZero.pos p) y⟩,
      ⟨topQ y, topQ_lt (NeZero.pos q) y⟩)

/-- p 臂 exact H palette：lowP=a 的真实 Y 点顶标签
(topR, topQ) 集 ⊆ Fin r × Fin q。 -/
def armPaletteP76 (Y : Finset (Sq p q r)) (a : ℕ) :
    Finset (Fin r × Fin q) :=
  (Y.filter fun y => lowP y = a ∧ lowQ y = 0 ∧ lowR y = 0).image
    fun y => (⟨topR y, topR_lt (NeZero.pos r) y⟩,
      ⟨topQ y, topQ_lt (NeZero.pos q) y⟩)

/-- armPaletteR76 = 66C1 q 臂 palette 沿 swap23 的像形。 -/
theorem armPaletteR76_eq (Y : Finset (Sq p q r)) (c : ℕ) :
    armPaletteR76 Y c =
      SquareBatch66C1.armPalette (Y.image swap23) c := by
  ext ⟨i, j⟩
  simp only [armPaletteR76, SquareBatch66C1.armPalette,
    mem_image, mem_filter, Prod.mk.injEq, Fin.mk.injEq]
  constructor
  · rintro ⟨y, ⟨hy, h1, h2, h3⟩, hi, hj⟩
    exact ⟨swap23 y, ⟨⟨y, hy, rfl⟩, h1, h3, h2⟩, hi, hj⟩
  · rintro ⟨y', ⟨⟨y, hy, rfl⟩, h1, h2, h3⟩, hi, hj⟩
    exact ⟨y, ⟨hy, h1, h3, h2⟩, hi, hj⟩

/-- armPaletteP76 = 66C1 q 臂 palette 沿 rotate2 的像形。 -/
theorem armPaletteP76_eq (Y : Finset (Sq p q r)) (a : ℕ) :
    armPaletteP76 Y a =
      SquareBatch66C1.armPalette (Y.image rotate2) a := by
  ext ⟨i, j⟩
  simp only [armPaletteP76, SquareBatch66C1.armPalette,
    mem_image, mem_filter, Prod.mk.injEq, Fin.mk.injEq]
  constructor
  · rintro ⟨y, ⟨hy, h1, h2, h3⟩, hi, hj⟩
    exact ⟨rotate2 y, ⟨⟨y, hy, rfl⟩, h3, h1, h2⟩, hi, hj⟩
  · rintro ⟨y', ⟨⟨y, hy, rfl⟩, h1, h2, h3⟩, hi, hj⟩
    exact ⟨y, ⟨hy, h2, h3, h1⟩, hi, hj⟩

/-- PureTopR 沿 swap23 变 PureTopQ（像集）。 -/
theorem pureTopQ_image_swap23 {Y : Finset (Sq p q r)}
    (h : PureTopR Y) : PureTopQ (Y.image swap23) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := h
  exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
    swap23 x', mem_image.mpr ⟨x', hx', rfl⟩, h1, h2, h3, h4⟩

/-- PureTopP 沿 rotate2 变 PureTopQ（像集）。 -/
theorem pureTopQ_image_rotate2 {Y : Finset (Sq p q r)}
    (h : PureTopP Y) : PureTopQ (Y.image rotate2) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := h
  exact ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩,
    rotate2 x', mem_image.mpr ⟨x', hx', rfl⟩,
    congrArg Prod.snd h1, congrArg Prod.fst h1, h2, h3⟩

/-- **r 臂 palette 相交 ⇒ r²∣N**（真比较导出，66C1 搬运）。 -/
theorem sqDvd_of_armPaletteR76_inter (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopR Y) {c c' : ℕ} (hcc : c ≠ c')
    (hinter : (armPaletteR76 Y c ∩ armPaletteR76 Y c').Nonempty) :
    r ^ 2 ∣ X.card := by
  rw [armPaletteR76_eq, armPaletteR76_eq] at hinter
  have h := SquareBatch66C1.sq_dvd_of_armPalette_inter hr
    (spectralPair_swap23 hs) (pureTopQ_image_swap23 hPure)
    hcc hinter
  rwa [card_image_of_injective _ swap23_injective] at h

/-- **p 臂 palette 相交 ⇒ p²∣N**（真比较导出，66C1 搬运）。 -/
theorem sqDvd_of_armPaletteP76_inter (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopP Y) {a a' : ℕ} (haa : a ≠ a')
    (hinter : (armPaletteP76 Y a ∩ armPaletteP76 Y a').Nonempty) :
    p ^ 2 ∣ X.card := by
  rw [armPaletteP76_eq, armPaletteP76_eq] at hinter
  have h := SquareBatch66C1.sq_dvd_of_armPalette_inter hp
    (spectralPair_rotate2 hs) (pureTopQ_image_rotate2 hPure)
    haa hinter
  rwa [card_image_of_injective _ rotate2_injective] at h

/-- **r 臂 palette disjointness**：¬r²∣N ⇒ 不同非中心
lowR 标签 palette 两两不交（相交支由真比较排除）。 -/
theorem armPaletteR76_pairwise_disjoint (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopR Y) (hnot : ¬ r ^ 2 ∣ X.card) :
    Pairwise fun i j : Fin (r - 1) =>
      Disjoint (armPaletteR76 Y (i.val + 1))
        (armPaletteR76 Y (j.val + 1)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro z hzi hzj
  exact hnot (sqDvd_of_armPaletteR76_inter hr hs hPure
    (fun e => hij (Fin.ext (by omega)))
    ⟨z, mem_inter.mpr ⟨hzi, hzj⟩⟩)

/-- **p 臂 palette disjointness**：¬p²∣N ⇒ 不同非中心
lowP 标签 palette 两两不交。 -/
theorem armPaletteP76_pairwise_disjoint (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopP Y) (hnot : ¬ p ^ 2 ∣ X.card) :
    Pairwise fun i j : Fin (p - 1) =>
      Disjoint (armPaletteP76 Y (i.val + 1))
        (armPaletteP76 Y (j.val + 1)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro z hzi hzj
  exact hnot (sqDvd_of_armPaletteP76_inter hp hs hPure
    (fun e => hij (Fin.ext (by omega)))
    ⟨z, mem_inter.mpr ⟨hzi, hzj⟩⟩)

/-- **r 臂 palette mass bound 二分**：等基数 a ⇒
`r²∣N ∨ (r-1)·a ≤ p·q`（66C1 二分搬运，hinter 已导出）。 -/
theorem sqDvd_or_mass_le_armPaletteR76 (hr : r.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopR Y) {a : ℕ}
    (hcard : ∀ i : Fin (r - 1), (armPaletteR76 Y (i.val + 1)).card = a) :
    r ^ 2 ∣ X.card ∨ (r - 1) * a ≤ p * q := by
  have hcard' : ∀ i : Fin (r - 1),
      (SquareBatch66C1.armPalette (Y.image swap23) (i.val + 1)).card = a := by
    intro i
    rw [← armPaletteR76_eq]
    exact hcard i
  rcases SquareBatch66C1.sq_dvd_or_mass_le_of_armPalettes hr
      (spectralPair_swap23 hs) (pureTopQ_image_swap23 hPure)
      hcard' with h | h
  · left
    rwa [card_image_of_injective _ swap23_injective] at h
  · exact Or.inr h

/-- **p 臂 palette mass bound 二分**：等基数 a ⇒
`p²∣N ∨ (p-1)·a ≤ r·q`。 -/
theorem sqDvd_or_mass_le_armPaletteP76 (hp : p.Prime)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPure : PureTopP Y) {a : ℕ}
    (hcard : ∀ i : Fin (p - 1), (armPaletteP76 Y (i.val + 1)).card = a) :
    p ^ 2 ∣ X.card ∨ (p - 1) * a ≤ r * q := by
  have hcard' : ∀ i : Fin (p - 1),
      (SquareBatch66C1.armPalette (Y.image rotate2) (i.val + 1)).card = a := by
    intro i
    rw [← armPaletteP76_eq]
    exact hcard i
  rcases SquareBatch66C1.sq_dvd_or_mass_le_of_armPalettes hp
      (spectralPair_rotate2 hs) (pureTopQ_image_rotate2 hPure)
      hcard' with h | h
  · left
    rwa [card_image_of_injective _ rotate2_injective] at h
  · exact Or.inr h

/-! ## 5. 回归例（真调用） -/

/-- 回归例：(p,q,r)=(2,3,5) 大立方 §1 二分真调用
（D=r=5 支；核心假设显式保留）。 -/
theorem example76a1_bigCube_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 2 3 5), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty)
    (hbig : ¬ (∀ a b c, (cube X a b c).card < 3))
    (hbound : X.card ≤ SquareBatch7C.cubeBound 2 3 5 * (2 * 3 * 5))
    (hwit : ∃ a b c : ℕ, 3 ≤ (cube X a b c).card ∧
      (cube X a b c).card ≤ SquareBatch7C.cubeBound 2 3 5 ∧
      (5 ≤ 3 → SquareBatch4C.PlanarCube (cube X a b c) ∨
        SquareBatch4C.TripleType X))
    (hdata9 : SquareBatch9C.ResidualData 2 3 5 X Y ∧
     ∀ a b c : ℕ, (cube X a b c).card ≤ 2 ∨ (cube X a b c).card ≤ 3 ∨
       (cube X a b c).card ≤ 5 ∨ (cube X a b c).card ≤ 4)
    (hextra : SquareBatch11C.TilesOfBigCube220Extra11 2 3 5 X Y) :
    (∃ k D : ℕ, (D = 2 ∨ D = 5) ∧ 0 < k ∧ 3 ≤ k ∧ k < D ∧
      (∀ a < 2, ∀ b < 3, ∀ c < 5, (cube X a b c).card = k) ∧
      X.card = k * (2 * 3 * 5)) ∨
    (∃ D F : ℕ, (D = 2 ∨ D = 5) ∧ F.Prime ∧ F ≠ 2 ∧ F < D ∧
      ((2 : ℕ) = 2 ∨ (3 : ℕ) = 2 ∨ (5 : ℕ) = 2) ∧
      D ^ 2 * F ∣ X.card ∧
      D ≤ 2 * SquareBatch7C.cubeBound 2 3 5) :=
  bigCube220_regularGrid_or_binary76 Nat.prime_two (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    hs hX hY hnoP hnoQ hnoR hres hbig (by norm_num) hbound
    (Or.inr (Or.inl rfl)) hwit hdata9 hextra

/-- 回归例：(p,q,r)=(5,3,2) 大立方 §1 二分真调用
（D=p=5 支，rotate2 搬运）。 -/
theorem example76a1_bigCube_532
    {X Y : Finset (Sq 5 3 2)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 5 3 2), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 5 3 2), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty)
    (hbig : ¬ (∀ a b c, (cube X a b c).card < 3))
    (hbound : X.card ≤ SquareBatch7C.cubeBound 5 3 2 * (5 * 3 * 2))
    (hwit : ∃ a b c : ℕ, 3 ≤ (cube X a b c).card ∧
      (cube X a b c).card ≤ SquareBatch7C.cubeBound 5 3 2 ∧
      (5 ≤ 3 → SquareBatch4C.PlanarCube (cube X a b c) ∨
        SquareBatch4C.TripleType X))
    (hdata9 : SquareBatch9C.ResidualData 5 3 2 X Y ∧
     ∀ a b c : ℕ, (cube X a b c).card ≤ 5 ∨ (cube X a b c).card ≤ 3 ∨
       (cube X a b c).card ≤ 2 ∨ (cube X a b c).card ≤ 4)
    (hextra : SquareBatch11C.TilesOfBigCube220Extra11 5 3 2 X Y) :
    (∃ k D : ℕ, (D = 5 ∨ D = 2) ∧ 0 < k ∧ 3 ≤ k ∧ k < D ∧
      (∀ a < 5, ∀ b < 3, ∀ c < 2, (cube X a b c).card = k) ∧
      X.card = k * (5 * 3 * 2)) ∨
    (∃ D F : ℕ, (D = 5 ∨ D = 2) ∧ F.Prime ∧ F ≠ 2 ∧ F < D ∧
      ((5 : ℕ) = 2 ∨ (3 : ℕ) = 2 ∨ (2 : ℕ) = 2) ∧
      D ^ 2 * F ∣ X.card ∧
      D ≤ 2 * SquareBatch7C.cubeBound 5 3 2) :=
  bigCube220_regularGrid_or_binary76 (by decide) (by decide)
    Nat.prime_two (by norm_num) (by norm_num) (by norm_num)
    hs hX hY hnoP hnoQ hnoR hres hbig (by norm_num) hbound
    (Or.inr (Or.inl rfl)) hwit hdata9 hextra

/-- 回归例：(2,3,5) r 臂 palette mass 二分真调用。 -/
theorem example76a1_paletteR_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hPure : PureTopR Y) {a : ℕ}
    (hcard : ∀ i : Fin (5 - 1),
      (armPaletteR76 Y (i.val + 1)).card = a) :
    5 ^ 2 ∣ X.card ∨ (5 - 1) * a ≤ 2 * 3 :=
  sqDvd_or_mass_le_armPaletteR76 (by decide) hs hPure hcard

/-! ## 残余登记（精确）
本文件闭合：note-220 §1 在大立方核心假设形下的本体二分
（正则网格 k/D/N 界，或二元例外 D²F∣N、D≤2·cubeBound）
+ 最大轴臂 palette disjointness/mass bound 真比较导出。
未闭合（不在 A1 分工内，不冒充）：
* `TilesOfBigCube22011` 铺砌结论本体：正则网格支的
  §§2–4 product 图/shear（A2 injective-layer、A3/A4
  noninjective/planar orientation）；
* 二元例外支 §5 特征二入射 + shear 铺砌（A5）；
* palette 等基数 a 的供给（上层表/均匀臂计数，A2/A3
  消费时由其网格/匹配结构给出；本文件只导出相交⇒D²∣N
  与不交⇒mass bound，不假设 a 的来源）。
无新 supply Prop 打包未证目标。 -/

#check @bigCube220_regularGrid_or_binary76
#check @sqDvd_or_regularGrid_of_largestR
#check @sqDvd_or_regularGrid_of_largestP
#check @armPaletteR76_pairwise_disjoint
#check @armPaletteP76_pairwise_disjoint
#check @sqDvd_or_mass_le_armPaletteR76
#check @sqDvd_or_mass_le_armPaletteP76
#check @example76a1_bigCube_235
#check @example76a1_bigCube_532
#check @example76a1_paletteR_235

#print axioms bigCube220_regularGrid_or_binary76
#print axioms sqDvd_or_regularGrid_of_largestR
#print axioms sqDvd_or_regularGrid_of_largestP
#print axioms armPaletteR76_pairwise_disjoint
#print axioms armPaletteP76_pairwise_disjoint
#print axioms sqDvd_or_mass_le_armPaletteR76
#print axioms sqDvd_or_mass_le_armPaletteP76
#print axioms example76a1_bigCube_235
#print axioms example76a1_bigCube_532
#print axioms example76a1_paletteR_235

end PaqBRC.SquareBatch76A1
