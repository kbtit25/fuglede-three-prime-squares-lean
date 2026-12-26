module

public import PaqBRC.SquareBatch76A2
public import PaqBRC.SquareBatch76A3

@[expose] public section

/-!
# 三平方 batch77 线 A2：note-220 §§2–4 noninjective 核心

目标原核心（`SquareBatch11C`，原签名逐字）：
`GridTiles220NonInjectiveSmallCore11`。纸稿
`coordination/papers/note222-original/note-220.md` §§2–4；
消费 76A2（injective 核心无条件闭合 + k=1 shear）、
76A3（noninj profile / layer rectangle / k≠1）。

路线（轴序归一化）：三素数互异，置换三轴使
`(p,q,r) = (F,D,E)`（`E<F<D`，D 最大轴居中、F 中间轴
居首，故 `3 ≤ F`、`F < D`）。置换由 `swap23`/`rotate`
生成，假设逐件搬运、结论 `TilesG` 沿加法同构搬回。
归一化坐标下 `k ≤ cubeBound = max 4 F < D`，76A3
比较点支恒可用（残余组数 `m ≤ E < D`，`q²∣N` 支被
`k < D` 数值排除——二元/例外支在此归一化下不出现：
二元轴若存在必为最小轴 E，落在 r 位）。

归一化分案：
* D-inactive（`hinj`：每 `lowQ` 切片 `topQ` 恒定）⇒
  横向顶位皆单射 ⇒ `k ≤ min F E`，原 injective 核心
  （76A2）全部假设在归一化坐标内真构造 ⇒ 双岸铺砌
  （k=1 时 `TilesG Y`）。
* D-noninjective（见证切片）⇒ 76A3 profile：表全切片
  恒定、`k ≠ 1`（k=1 支真空，无需 shear 本体）、
  profile 二分。repeated 形在全平面立方下与见证矛盾；
  active 形（profile 全 `≤ 1`）经 76A3 general layer
  rectangle + 缺失层 annihilation 导出 product 图
  （§2：used 层 `topP` 只依赖 `lowP`、`topR` 只依赖
  `lowR`）与臂比较点顶位分离。

残余（文末精确登记）：active 形 bundle 对齐/取向
（§4）与 repeated 非平面立方（§4 {2,3,5} 中心计数）。
无新 supply Prop、无 sorry/新公理、不改历史定义。
边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch77A2

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. `TilesG` 沿加法同构搬运 -/

/-- **`TilesG` 搬回**：`φ` 加法双射、`X.image φ` 铺砌
⇒ `X` 铺砌（补集取原像）。 -/
theorem tilesG_of_tilesG_image {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq G] [DecidableEq H] {φ : G → H}
    (hadd : ∀ a b : G, φ (a + b) = φ a + φ b)
    (hbij : Function.Bijective φ) {X : Finset G}
    (h : SquareMissing.TilesG (X.image φ)) :
    SquareMissing.TilesG X := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨φ ⁻¹' T, ?_⟩
  intro z
  obtain ⟨⟨⟨x', hx'⟩, ⟨c, hc⟩⟩, hsum, huniq⟩ := hT (φ z)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
  obtain ⟨d, hd⟩ := hbij.surjective c
  refine ⟨(⟨x, hx⟩, ⟨d, by rw [Set.mem_preimage, hd]; exact hc⟩),
    ?_, ?_⟩
  · apply hbij.injective
    rw [hadd]
    show φ x + φ d = φ z
    rw [hd]
    exact hsum
  · rintro ⟨⟨u, hu⟩, ⟨e, he⟩⟩ heq
    have hφ : φ u + φ e = φ z := by
      rw [← hadd, heq]
    have hred := huniq (⟨⟨φ u, mem_image.mpr ⟨u, hu, rfl⟩⟩,
      ⟨φ e, he⟩⟩ : (X.image φ) × T) hφ
    have h1 : φ u = φ x := congrArg (fun a => a.1.val) hred
    have h2 : φ e = c := congrArg (fun a => a.2.val) hred
    have hu_eq : u = x := hbij.injective h1
    have he_eq : e = d := hbij.injective (by rw [h2, hd])
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext he_eq)

/-- `swap23` 加法。 -/
theorem swap23_add (x y : Sq p q r) :
    swap23 (x + y) = swap23 x + swap23 y := rfl

/-- `rotate` 加法。 -/
theorem rotate_add (x y : Sq p q r) :
    rotate (x + y) = rotate x + rotate y := rfl

/-- `swap23` 双射（对合）。 -/
theorem swap23_bijective :
    Function.Bijective (swap23 (p := p) (q := q) (r := r)) :=
  ⟨swap23_injective, fun y =>
    ⟨(y.1, y.2.2, y.2.1), rfl⟩⟩

/-- `rotate` 双射。 -/
theorem rotate_bijective :
    Function.Bijective (rotate (p := p) (q := q) (r := r)) :=
  ⟨rotate_injective, fun y =>
    ⟨(y.2.2, y.1, y.2.1), rfl⟩⟩

/-- `TilesG` 沿 `swap23` 搬回。 -/
theorem tilesG_of_tilesG_image_swap23 {X : Finset (Sq p q r)}
    (h : SquareMissing.TilesG (X.image swap23)) :
    SquareMissing.TilesG X :=
  tilesG_of_tilesG_image swap23_add swap23_bijective h

/-- `TilesG` 沿 `rotate` 搬回。 -/
theorem tilesG_of_tilesG_image_rotate {X : Finset (Sq p q r)}
    (h : SquareMissing.TilesG (X.image rotate)) :
    SquareMissing.TilesG X :=
  tilesG_of_tilesG_image rotate_add rotate_bijective h

/-! ## 1. `swap23` / `rotate` 坐标与假设搬运 -/

theorem lowP_swap23 (x : Sq p q r) : lowP (swap23 x) = lowP x := rfl
theorem lowQ_swap23 (x : Sq p q r) : lowQ (swap23 x) = lowR x := rfl
theorem lowR_swap23 (x : Sq p q r) : lowR (swap23 x) = lowQ x := rfl
theorem topP_swap23 (x : Sq p q r) : topP (swap23 x) = topP x := rfl
theorem topQ_swap23 (x : Sq p q r) : topQ (swap23 x) = topR x := rfl
theorem topR_swap23 (x : Sq p q r) : topR (swap23 x) = topQ x := rfl

theorem lowP_rotate (x : Sq p q r) : lowP (rotate x) = lowQ x := rfl
theorem lowQ_rotate (x : Sq p q r) : lowQ (rotate x) = lowR x := rfl
theorem lowR_rotate (x : Sq p q r) : lowR (rotate x) = lowP x := rfl
theorem topP_rotate (x : Sq p q r) : topP (rotate x) = topQ x := rfl
theorem topQ_rotate (x : Sq p q r) : topQ (rotate x) = topR x := rfl
theorem topR_rotate (x : Sq p q r) : topR (rotate x) = topP x := rfl

/-- 立方沿 `swap23` 搬运。 -/
theorem cube_swap23 (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image swap23) a c b = (cube X a b c).image swap23 := by
  ext y
  constructor
  · intro hy
    obtain ⟨⟨x, hxX, rfl⟩, h1, h2, h3⟩ := by
      simpa only [cube, mem_filter, mem_image] using hy
    exact mem_image.mpr ⟨x, mem_filter.mpr
      ⟨hxX, by rw [← lowP_swap23]; exact h1,
        by rw [← lowR_swap23]; exact h3,
        by rw [← lowQ_swap23]; exact h2⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxX, rfl⟩,
      by rw [lowP_swap23]; exact h1,
      by rw [lowQ_swap23]; exact h3,
      by rw [lowR_swap23]; exact h2⟩

/-- 立方沿 `rotate` 搬运。 -/
theorem cube_rotate (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image rotate) b c a = (cube X a b c).image rotate := by
  ext y
  constructor
  · intro hy
    obtain ⟨⟨x, hxX, rfl⟩, h1, h2, h3⟩ := by
      simpa only [cube, mem_filter, mem_image] using hy
    exact mem_image.mpr ⟨x, mem_filter.mpr
      ⟨hxX, by rw [← lowR_rotate]; exact h3,
        by rw [← lowP_rotate]; exact h1,
        by rw [← lowQ_rotate]; exact h2⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxX, rfl⟩,
      by rw [lowP_rotate]; exact h2,
      by rw [lowQ_rotate]; exact h3,
      by rw [lowR_rotate]; exact h1⟩

/-- 网格沿 `swap23` 搬运。 -/
theorem grid_swap23 {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) :
    ∀ a < p, ∀ b < r, ∀ c < q,
      (cube (X.image swap23) a b c).card = k := by
  intro a ha b hb c hc
  rw [cube_swap23, card_image_of_injective _ swap23_injective]
  exact hgrid a ha c hc b hb

/-- 网格沿 `rotate` 搬运。 -/
theorem grid_rotate {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) :
    ∀ a < q, ∀ b < r, ∀ c < p,
      (cube (X.image rotate) a b c).card = k := by
  intro a ha b hb c hc
  rw [cube_rotate, card_image_of_injective _ rotate_injective]
  exact hgrid c hc a ha b hb

/-- 满阶差沿 `swap23` 搬运。 -/
theorem fullPrimPair_image_swap23 {X : Finset (Sq p q r)}
    (hX : FullPrimPair X) : FullPrimPair (X.image swap23) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
    swap23 x', mem_image.mpr ⟨x', hx', rfl⟩,
    by rw [lowP_swap23, lowP_swap23]; exact h1,
    by rw [lowQ_swap23, lowQ_swap23]; exact h3,
    by rw [lowR_swap23, lowR_swap23]; exact h2⟩

/-- 满阶差沿 `rotate` 搬运。 -/
theorem fullPrimPair_image_rotate {X : Finset (Sq p q r)}
    (hX : FullPrimPair X) : FullPrimPair (X.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
    rotate x', mem_image.mpr ⟨x', hx', rfl⟩,
    by rw [lowP_rotate, lowP_rotate]; exact h2,
    by rw [lowQ_rotate, lowQ_rotate]; exact h3,
    by rw [lowR_rotate, lowR_rotate]; exact h1⟩

/-- 低位星形沿 `swap23` 搬运。 -/
theorem fullLowStar_image_swap23 {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image swap23) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rcases hstar x hx with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr (Or.inl ⟨by rw [lowP_swap23]; exact h1,
        by rw [lowR_swap23]; exact h2⟩)
    · exact Or.inl ⟨by rw [lowP_swap23]; exact h1,
        by rw [lowQ_swap23]; exact h3⟩
    · exact Or.inr (Or.inr ⟨by rw [lowQ_swap23]; exact h3,
        by rw [lowR_swap23]; exact h2⟩)
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      by rw [lowP_swap23]; exact h1,
      by rw [lowQ_swap23]; exact h3,
      by rw [lowR_swap23]; exact h2⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR b hb hb0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      by rw [lowP_swap23]; exact h1,
      by rw [lowQ_swap23]; exact h3,
      by rw [lowR_swap23]; exact h2⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ c hc hc0
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      by rw [lowP_swap23]; exact h1,
      by rw [lowQ_swap23]; exact h3,
      by rw [lowR_swap23]; exact h2⟩

/-- 低位星形沿 `rotate` 搬运。 -/
theorem fullLowStar_image_rotate {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image rotate) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rcases hstar x hx with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr (Or.inl ⟨by rw [lowP_rotate]; exact h2,
        by rw [lowR_rotate]; exact h1⟩)
    · exact Or.inr (Or.inr ⟨by rw [lowQ_rotate]; exact h3,
        by rw [lowR_rotate]; exact h1⟩)
    · exact Or.inl ⟨by rw [lowP_rotate]; exact h2,
        by rw [lowQ_rotate]; exact h3⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ a ha ha0
    exact ⟨rotate y, mem_image.mpr ⟨y, hy, rfl⟩,
      by rw [lowP_rotate]; exact h2,
      by rw [lowQ_rotate]; exact h3,
      by rw [lowR_rotate]; exact h1⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR b hb hb0
    exact ⟨rotate y, mem_image.mpr ⟨y, hy, rfl⟩,
      by rw [lowP_rotate]; exact h2,
      by rw [lowQ_rotate]; exact h3,
      by rw [lowR_rotate]; exact h1⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP c hc hc0
    exact ⟨rotate y, mem_image.mpr ⟨y, hy, rfl⟩,
      by rw [lowP_rotate]; exact h2,
      by rw [lowQ_rotate]; exact h3,
      by rw [lowR_rotate]; exact h1⟩

/-- 纯顶-free 沿 `swap23` 搬运（Q/R 互换）。 -/
theorem not_pureTop_image_swap23 {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X) :
    ¬ PureTopP (X.image swap23) ∧ ¬ PureTopQ (X.image swap23) ∧
      ¬ PureTopR (X.image swap23) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu, u', hu', h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    apply hnoP
    refine ⟨x, hx, x', hx', ?_, ?_, ?_⟩
    · exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
    · rwa [lowP_swap23, lowP_swap23] at hlow
    · rwa [topP_swap23, topP_swap23] at htop
  · rintro ⟨u, hu, u', hu', h1, h3, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    apply hnoR
    refine ⟨x, hx, x', hx', h1, ?_, ?_, ?_⟩
    · exact h3
    · rwa [lowQ_swap23, lowQ_swap23] at hlow
    · rwa [topQ_swap23, topQ_swap23] at htop
  · rintro ⟨u, hu, u', hu', h1, h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    apply hnoQ
    refine ⟨x, hx, x', hx', h1, ?_, ?_, ?_⟩
    · exact h2
    · rwa [lowR_swap23, lowR_swap23] at hlow
    · rwa [topR_swap23, topR_swap23] at htop

/-- 纯顶-free 沿 `rotate` 搬运（P→R→Q→P 轮换）。 -/
theorem not_pureTop_image_rotate {X : Finset (Sq p q r)}
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X) :
    ¬ PureTopP (X.image rotate) ∧ ¬ PureTopQ (X.image rotate) ∧
      ¬ PureTopR (X.image rotate) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu, u', hu', h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    apply hnoQ
    refine ⟨x, hx, x', hx', ?_, ?_, ?_, ?_⟩
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.fst h2
    · rwa [lowP_rotate, lowP_rotate] at hlow
    · rwa [topP_rotate, topP_rotate] at htop
  · rintro ⟨u, hu, u', hu', h1, h3, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    apply hnoR
    refine ⟨x, hx, x', hx', h3, h1, ?_, ?_⟩
    · rwa [lowQ_rotate, lowQ_rotate] at hlow
    · rwa [topQ_rotate, topQ_rotate] at htop
  · rintro ⟨u, hu, u', hu', h1, h2, hlow, htop⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
    apply hnoP
    refine ⟨x, hx, x', hx', ?_, ?_, ?_⟩
    · exact Prod.ext h1 h2
    · rwa [lowR_rotate, lowR_rotate] at hlow
    · rwa [topR_rotate, topR_rotate] at htop

/-! ## 2. 残余分解搬运（中心立方线剥离） -/

theorem swap23_shiftTopP (x : Sq p q r) (i : ℕ) :
    swap23 (shiftTopP x i) = shiftTopP (swap23 x) i := rfl
theorem swap23_shiftTopQ (x : Sq p q r) (j : ℕ) :
    swap23 (shiftTopQ x j) = shiftTopR (swap23 x) j := rfl
theorem swap23_shiftTopR (x : Sq p q r) (k : ℕ) :
    swap23 (shiftTopR x k) = shiftTopQ (swap23 x) k := rfl
theorem rotate_shiftTopP (x : Sq p q r) (i : ℕ) :
    rotate (shiftTopP x i) = shiftTopR (rotate x) i := rfl
theorem rotate_shiftTopQ (x : Sq p q r) (j : ℕ) :
    rotate (shiftTopQ x j) = shiftTopP (rotate x) j := rfl
theorem rotate_shiftTopR (x : Sq p q r) (k : ℕ) :
    rotate (shiftTopR x k) = shiftTopQ (rotate x) k := rfl

/-- 顶线沿 `swap23` 像仍是顶线（Q/R 互换）。 -/
theorem isTopLine_image_swap23 {ℓ : Finset (Sq p q r)}
    (hℓ : IsTopLine ℓ) : IsTopLine (ℓ.image swap23) := by
  rcases hℓ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · left
    refine ⟨swap23 x, ?_⟩
    unfold lineP
    rw [image_image]
    exact image_congr (fun i _ => swap23_shiftTopP x i)
  · right; right
    refine ⟨swap23 x, ?_⟩
    unfold lineQ lineR
    rw [image_image]
    exact image_congr (fun j _ => swap23_shiftTopQ x j)
  · right; left
    refine ⟨swap23 x, ?_⟩
    unfold lineR lineQ
    rw [image_image]
    exact image_congr (fun k _ => swap23_shiftTopR x k)

/-- 顶线沿 `rotate` 像仍是顶线（P→R→Q→P）。 -/
theorem isTopLine_image_rotate {ℓ : Finset (Sq p q r)}
    (hℓ : IsTopLine ℓ) : IsTopLine (ℓ.image rotate) := by
  rcases hℓ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · right; right
    refine ⟨rotate x, ?_⟩
    unfold lineP lineR
    rw [image_image]
    exact image_congr (fun i _ => rotate_shiftTopP x i)
  · left
    refine ⟨rotate x, ?_⟩
    unfold lineQ lineP
    rw [image_image]
    exact image_congr (fun j _ => rotate_shiftTopQ x j)
  · right; left
    refine ⟨rotate x, ?_⟩
    unfold lineR lineQ
    rw [image_image]
    exact image_congr (fun k _ => rotate_shiftTopR x k)

/-- 像坐标顶线的原像仍是顶线（`swap23`）。 -/
theorem exists_isTopLine_preimage_swap23
    {ℓ' : Finset (Sq p r q)} (hℓ' : IsTopLine ℓ') :
    ∃ ℓ : Finset (Sq p q r), IsTopLine ℓ ∧
      ℓ' = ℓ.image swap23 := by
  rcases hℓ' with ⟨x', rfl⟩ | ⟨x', rfl⟩ | ⟨x', rfl⟩
  · obtain ⟨x, rfl⟩ := swap23_bijective.surjective x'
    exact ⟨lineP x, Or.inl ⟨x, rfl⟩, by
      unfold lineP
      rw [image_image]
      exact (image_congr (fun i _ => swap23_shiftTopP x i)).symm⟩
  · obtain ⟨x, rfl⟩ := swap23_bijective.surjective x'
    exact ⟨lineR x, Or.inr (Or.inr ⟨x, rfl⟩), by
      unfold lineQ lineR
      rw [image_image]
      exact (image_congr (fun k _ => swap23_shiftTopR x k)).symm⟩
  · obtain ⟨x, rfl⟩ := swap23_bijective.surjective x'
    exact ⟨lineQ x, Or.inr (Or.inl ⟨x, rfl⟩), by
      unfold lineR lineQ
      rw [image_image]
      exact (image_congr (fun j _ => swap23_shiftTopQ x j)).symm⟩

/-- 像坐标顶线的原像仍是顶线（`rotate`）。 -/
theorem exists_isTopLine_preimage_rotate
    {ℓ' : Finset (Sq q r p)} (hℓ' : IsTopLine ℓ') :
    ∃ ℓ : Finset (Sq p q r), IsTopLine ℓ ∧
      ℓ' = ℓ.image rotate := by
  rcases hℓ' with ⟨x', rfl⟩ | ⟨x', rfl⟩ | ⟨x', rfl⟩
  · obtain ⟨x, rfl⟩ := rotate_bijective.surjective x'
    exact ⟨lineQ x, Or.inr (Or.inl ⟨x, rfl⟩), by
      unfold lineP lineQ
      rw [image_image]
      exact (image_congr (fun j _ => rotate_shiftTopQ x j)).symm⟩
  · obtain ⟨x, rfl⟩ := rotate_bijective.surjective x'
    exact ⟨lineR x, Or.inr (Or.inr ⟨x, rfl⟩), by
      unfold lineQ lineR
      rw [image_image]
      exact (image_congr (fun k _ => rotate_shiftTopR x k)).symm⟩
  · obtain ⟨x, rfl⟩ := rotate_bijective.surjective x'
    exact ⟨lineP x, Or.inl ⟨x, rfl⟩, by
      unfold lineR lineP
      rw [image_image]
      exact (image_congr (fun i _ => rotate_shiftTopP x i)).symm⟩

theorem lineUnion_image_swap23 {S : Finset (Sq p q r)}
    (hS : LineUnion S) : LineUnion (S.image swap23) := by
  classical
  obtain ⟨lines, hlines, hdisj, rfl⟩ := hS
  refine ⟨lines.image (fun ℓ => ℓ.image swap23), ?_, ?_, ?_⟩
  · intro ℓ' hℓ'
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
    exact isTopLine_image_swap23 (hlines ℓ hℓ)
  · intro ℓ₁' hℓ₁' ℓ₂' hℓ₂' hne
    obtain ⟨ℓ₁, hℓ₁, rfl⟩ := mem_image.mp hℓ₁'
    obtain ⟨ℓ₂, hℓ₂, rfl⟩ := mem_image.mp hℓ₂'
    have hne12 : ℓ₁ ≠ ℓ₂ := by
      intro h
      exact hne (by rw [h])
    have hd := hdisj (mem_coe.mpr hℓ₁) (mem_coe.mpr hℓ₂) hne12
    simp only [Function.onFun, id_eq] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hxx⟩ := mem_image.mp hy₂
    exact hd hx₁ (swap23_injective hxx ▸ hx₂)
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
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyℓ'
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨ℓ, hℓ, hx⟩, rfl⟩

theorem lineUnion_image_rotate {S : Finset (Sq p q r)}
    (hS : LineUnion S) : LineUnion (S.image rotate) := by
  classical
  obtain ⟨lines, hlines, hdisj, rfl⟩ := hS
  refine ⟨lines.image (fun ℓ => ℓ.image rotate), ?_, ?_, ?_⟩
  · intro ℓ' hℓ'
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
    exact isTopLine_image_rotate (hlines ℓ hℓ)
  · intro ℓ₁' hℓ₁' ℓ₂' hℓ₂' hne
    obtain ⟨ℓ₁, hℓ₁, rfl⟩ := mem_image.mp hℓ₁'
    obtain ⟨ℓ₂, hℓ₂, rfl⟩ := mem_image.mp hℓ₂'
    have hne12 : ℓ₁ ≠ ℓ₂ := by
      intro h
      exact hne (by rw [h])
    have hd := hdisj (mem_coe.mpr hℓ₁) (mem_coe.mpr hℓ₂) hne12
    simp only [Function.onFun, id_eq] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hxx⟩ := mem_image.mp hy₂
    exact hd hx₁ (rotate_injective hxx ▸ hx₂)
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨ℓ.image rotate,
        mem_image.mpr ⟨ℓ, hℓ, rfl⟩, mem_image.mpr ⟨x, hxℓ, rfl⟩⟩
    · intro hy
      obtain ⟨ℓ', hℓ', hyℓ'⟩ := mem_biUnion.mp hy
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyℓ'
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨ℓ, hℓ, hx⟩, rfl⟩

/-- 顶矩沿 `swap23` 不变。 -/
theorem topMoment_image_swap23 (S : Finset (Sq p q r)) :
    topMoment (S.image swap23) = topMoment S := by
  unfold topMoment
  rw [sum_image (fun x _ y _ h => swap23_injective h)]
  apply sum_congr rfl
  intro x _
  rw [topP_swap23, topQ_swap23, topR_swap23]
  ring

/-- 顶矩沿 `rotate` 不变。 -/
theorem topMoment_image_rotate (S : Finset (Sq p q r)) :
    topMoment (S.image rotate) = topMoment S := by
  unfold topMoment
  rw [sum_image (fun x _ y _ h => rotate_injective h)]
  apply sum_congr rfl
  intro x _
  rw [topP_rotate, topQ_rotate, topR_rotate]
  ring

theorem centerCube_image_swap23 (Y : Finset (Sq p q r)) :
    centerCube (Y.image swap23) = (centerCube Y).image swap23 :=
  cube_swap23 Y 0 0 0

theorem centerCube_image_rotate (Y : Finset (Sq p q r)) :
    centerCube (Y.image rotate) = (centerCube Y).image rotate :=
  cube_rotate Y 0 0 0

/-- 残余分解沿 `swap23` 搬运。 -/
theorem residual_image_swap23 {Y : Finset (Sq p q r)}
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty) :
    ∃ L R : Finset (Sq p r q), L ⊆ centerCube (Y.image swap23) ∧
      R ⊆ centerCube (Y.image swap23) ∧ Disjoint L R ∧
      L ∪ R = centerCube (Y.image swap23) ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq p r q), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ :=
    hres
  refine ⟨L.image swap23, R.image swap23, ?_, ?_, ?_, ?_,
    lineUnion_image_swap23 hline, ?_, ?_, ?_⟩
  · rw [centerCube_image_swap23]
    exact image_subset_image hL
  · rw [centerCube_image_swap23]
    exact image_subset_image hR
  · rw [Finset.disjoint_left] at hdisj ⊢
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hxx⟩ := mem_image.mp hy₂
    exact hdisj hx₁ (swap23_injective hxx ▸ hx₂)
  · rw [← image_union, hunion, centerCube_image_swap23]
  · intro ℓ' hℓ' hsub
    obtain ⟨ℓ, hℓ, rfl⟩ := exists_isTopLine_preimage_swap23 hℓ'
    apply hfree ℓ hℓ
    intro z hz
    have hz' : swap23 z ∈ R.image swap23 :=
      hsub (mem_image.mpr ⟨z, hz, rfl⟩)
    obtain ⟨w, hw, hww⟩ := mem_image.mp hz'
    rwa [swap23_injective hww] at hw
  · rw [topMoment_image_swap23]; exact htop
  · obtain ⟨z, hz⟩ := hRne
    exact ⟨swap23 z, mem_image.mpr ⟨z, hz, rfl⟩⟩

/-- 残余分解沿 `rotate` 搬运。 -/
theorem residual_image_rotate {Y : Finset (Sq p q r)}
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty) :
    ∃ L R : Finset (Sq q r p), L ⊆ centerCube (Y.image rotate) ∧
      R ⊆ centerCube (Y.image rotate) ∧ Disjoint L R ∧
      L ∪ R = centerCube (Y.image rotate) ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq q r p), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩ :=
    hres
  refine ⟨L.image rotate, R.image rotate, ?_, ?_, ?_, ?_,
    lineUnion_image_rotate hline, ?_, ?_, ?_⟩
  · rw [centerCube_image_rotate]
    exact image_subset_image hL
  · rw [centerCube_image_rotate]
    exact image_subset_image hR
  · rw [Finset.disjoint_left] at hdisj ⊢
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hxx⟩ := mem_image.mp hy₂
    exact hdisj hx₁ (rotate_injective hxx ▸ hx₂)
  · rw [← image_union, hunion, centerCube_image_rotate]
  · intro ℓ' hℓ' hsub
    obtain ⟨ℓ, hℓ, rfl⟩ := exists_isTopLine_preimage_rotate hℓ'
    apply hfree ℓ hℓ
    intro z hz
    have hz' : rotate z ∈ R.image rotate :=
      hsub (mem_image.mpr ⟨z, hz, rfl⟩)
    obtain ⟨w, hw, hww⟩ := mem_image.mp hz'
    rwa [rotate_injective hww] at hw
  · rw [topMoment_image_rotate]; exact htop
  · obtain ⟨z, hz⟩ := hRne
    exact ⟨rotate z, mem_image.mpr ⟨z, hz, rfl⟩⟩


/-! ## 3. D-inactive ⇒ injective 核心（76A2 真消费） -/

/-- 非单射否定 ⇒ 见证切片（76A3 profile 输入形）。 -/
theorem witness_of_not_hinj {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hnot : ¬ ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card) :
    ∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
      SquareBatch5C.tableW X b j a c ≠ k := by
  push Not at hnot
  obtain ⟨b, hb, hb'⟩ := hnot
  refine ⟨b, hb, fun j hj => ?_⟩
  obtain ⟨a, ha, c, hc, hne⟩ := hb' j hj
  exact ⟨a, ha, c, hc, by rwa [hgrid a ha b hb c hc] at hne⟩

/-- **D-inactive 双岸铺砌**：每 `lowQ` 切片 `topQ` 恒定
（`hinj`）+ 原核心其余假设 ⇒ injective 核心结论
（k=1 时 `TilesG Y`，k≥2 双岸）。横向顶位单射由
纯顶-free 导出（同意两顶 ⇒ 同点，76A3），`k ≤ min p r`
随之，`ResidualData`/Extra 数据在本地真构造，
76A2 主定理真消费、不重证。 -/
theorem tiles_of_hinj
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk0 : 0 < k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hd1 : ¬ (p ∣ k ∧ q ∣ k)) (hd2 : ¬ (p ∣ k ∧ r ∣ k))
    (hd3 : ¬ (q ∣ k ∧ r ∣ k))
    (hinj : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card)
    (hN : X.card = k * (p * q * r)) :
    (k = 1 → SquareMissing.TilesG Y) ∧
      (2 ≤ k → SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) := by
  classical
  choose j hjq hjW using hinj
  -- 每切片 topQ 恒定
  have hjtop : ∀ b (hb : b < q), ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b hb := by
    intro b hb a ha c hc x hx
    have hW := hjW b hb a ha c hc
    unfold SquareBatch5C.tableW at hW
    have hfilter : (cube X a b c).filter (fun x => topQ x = j b hb) =
        cube X a b c :=
      eq_of_subset_of_card_le (filter_subset _ _)
        (by exact_mod_cast hW.symm.le)
    have hx' : x ∈ (cube X a b c).filter
        (fun x => topQ x = j b hb) := by
      rw [hfilter]; exact hx
    exact (mem_filter.mp hx').2
  -- 立方结构：横向单射 + topQ 恒定
  have hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topQ x = topQ x') := by
    intro a b c
    have hb : ∀ x ∈ cube X a b c, b < q := by
      intro x hx
      have h2 := (mem_filter.mp hx).2.2.1
      rw [← h2]
      exact lowQ_lt hq.pos x
    refine ⟨?_, ?_, ?_⟩
    · intro x hx x' hx' hne hP
      exact hne (SquareBatch76A3.eq_of_agree_topP_topQ hnoR hx hx' hP
        (by
          have ha : a < p := by
            have h1 := (mem_filter.mp hx).2.1
            rw [← h1]; exact lowP_lt hp.pos x
          have hc : c < r := by
            have h3 := (mem_filter.mp hx).2.2.2
            rw [← h3]; exact lowR_lt hr.pos x
          rw [hjtop b (hb x hx) a ha c hc x hx,
            hjtop b (hb x' hx') a ha c hc x' hx']))
    · intro x hx x' hx' hne hR
      exact hne (SquareBatch76A3.eq_of_agree_topQ_topR hnoP hx hx'
        (by
          have ha : a < p := by
            have h1 := (mem_filter.mp hx).2.1
            rw [← h1]; exact lowP_lt hp.pos x
          have hc : c < r := by
            have h3 := (mem_filter.mp hx).2.2.2
            rw [← h3]; exact lowR_lt hr.pos x
          rw [hjtop b (hb x hx) a ha c hc x hx,
            hjtop b (hb x' hx') a ha c hc x' hx']) hR)
    · intro x hx x' hx'
      have ha : a < p := by
        have h1 := (mem_filter.mp hx).2.1
        rw [← h1]; exact lowP_lt hp.pos x
      have hc : c < r := by
        have h3 := (mem_filter.mp hx).2.2.2
        rw [← h3]; exact lowR_lt hr.pos x
      rw [hjtop b (hb x hx) a ha c hc x hx,
        hjtop b (hb x' hx') a ha c hc x' hx']
  -- k ≤ min p r
  have hkmin : k ≤ min p r := by
    have hcard := hgrid 0 hp.pos 0 hq.pos 0 hr.pos
    have hP : k ≤ p := by
      have hinjP : Set.InjOn topP ((cube X 0 0 0 : Finset (Sq p q r)) : Set (Sq p q r)) := by
        intro x hx x' hx' h
        by_contra hne
        exact (hstruct 0 0 0).1 x hx x' hx' hne h
      have himg : ((cube X 0 0 0).image topP).card = k := by
        rw [card_image_of_injOn hinjP, hcard]
      have hsub : (cube X 0 0 0).image topP ⊆ range p := by
        intro t ht
        obtain ⟨x, _, rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (topP_lt hp.pos x)
      calc k = ((cube X 0 0 0).image topP).card := himg.symm
        _ ≤ (range p).card := card_le_card hsub
        _ = p := card_range p
    have hR : k ≤ r := by
      have hinjR : Set.InjOn topR ((cube X 0 0 0 : Finset (Sq p q r)) : Set (Sq p q r)) := by
        intro x hx x' hx' h
        by_contra hne
        exact (hstruct 0 0 0).2.1 x hx x' hx' hne h
      have himg : ((cube X 0 0 0).image topR).card = k := by
        rw [card_image_of_injOn hinjR, hcard]
      have hsub : (cube X 0 0 0).image topR ⊆ range r := by
        intro t ht
        obtain ⟨x, _, rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (topR_lt hr.pos x)
      calc k = ((cube X 0 0 0).image topR).card := himg.symm
        _ ≤ (range r).card := card_le_card hsub
        _ = r := card_range r
    exact le_min hP hR
  -- 数据包
  have hresid : SquareBatch9C.ResidualData p q r X Y :=
    SquareBatch9C.residualData_of_residual hp hq hr hpq hpr hqr
      hs hX hres
  have hcases : k = 1 ∨ k = p ∨ k = r ∨
      (2 ≤ k ∧ k < min p r) := by
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    by_cases hkp : k = p
    · exact Or.inr (Or.inl hkp)
    by_cases hkr : k = r
    · exact Or.inr (Or.inr (Or.inl hkr))
    refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
    rcases lt_or_eq_of_le hkmin with h | h
    · exact h
    · exfalso
      rcases min_choice p r with hmin | hmin <;> omega
  have himgcards : ∀ a < p, ∀ b < q, ∀ c < r,
      ((cube X a b c).image topP).card = k ∧
      ((cube X a b c).image topR).card = k := by
    intro a ha b hb c hc
    constructor
    · rw [card_image_of_injOn (fun x hx x' hx' h => by
        by_contra hne
        exact (hstruct a b c).1 x hx x' hx' hne h),
        hgrid a ha b hb c hc]
    · rw [card_image_of_injOn (fun x hx x' hx' h => by
        by_contra hne
        exact (hstruct a b c).2.1 x hx x' hx' hne h),
        hgrid a ha b hb c hc]
  have hsurjP : k = p → ∀ a < p, ∀ b < q, ∀ c < r, ∀ t < p,
      ∃ x ∈ cube X a b c, topP x = t := by
    intro hkp a ha b hb c hc t ht
    have himg := (himgcards a ha b hb c hc).1
    rw [hkp] at himg
    have hsub : (cube X a b c).image topP ⊆ range p := by
      intro s hs'
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs'
      exact mem_range.mpr (topP_lt hp.pos x)
    have heq : (cube X a b c).image topP = range p :=
      eq_of_subset_of_card_le hsub (by rw [card_range, himg])
    have ht' : t ∈ (cube X a b c).image topP := by
      rw [heq]; exact mem_range.mpr ht
    obtain ⟨x, hx, hxt⟩ := mem_image.mp ht'
    exact ⟨x, hx, hxt⟩
  have hsurjR : k = r → ∀ a < p, ∀ b < q, ∀ c < r, ∀ t < r,
      ∃ x ∈ cube X a b c, topR x = t := by
    intro hkr a ha b hb c hc t ht
    have himg := (himgcards a ha b hb c hc).2
    rw [hkr] at himg
    have hsub : (cube X a b c).image topR ⊆ range r := by
      intro s hs'
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs'
      exact mem_range.mpr (topR_lt hr.pos x)
    have heq : (cube X a b c).image topR = range r :=
      eq_of_subset_of_card_le hsub (by rw [card_range, himg])
    have ht' : t ∈ (cube X a b c).image topR := by
      rw [heq]; exact mem_range.mpr ht
    obtain ⟨x, hx, hxt⟩ := mem_image.mp ht'
    exact ⟨x, hx, hxt⟩
  have hextra : SquareBatch11C.GridTiles220InjectiveSmallExtra11
      p q r X Y k := by
    refine ⟨⟨SquareBatch10C.oddProdDvd_of_residual hp hq hr hpq
        hpr hqr hresid,
      ⟨p * q * r, hN⟩, ⟨k, by rw [hN]; ring⟩,
      fun b hb => ⟨j b hb, hjq b hb,
        fun a ha c hc x hx => hjtop b hb a ha c hc x hx⟩,
      fun a ha b hb c hc => by
        rw [SquareBatch10C.sum_tableW_eq_cube_card hq a b c,
          hgrid a ha b hb c hc]⟩,
      SquareBatch11C.cubeBoundData11_of_hyps hp hq hr hpq hpr hqr
        hs hY hnoP hnoQ hnoR,
      SquareBatch11C.slice_cards_of_grid hp hq hr hgrid,
      SquareBatch11C.sum_tableW_total hp hq hr,
      ⟨fun b => if hb : b < q then j b hb else 0,
        fun b hb => by
          show (if hb' : b < q then j b hb' else 0) < q ∧
            ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
              topQ x = (if hb' : b < q then j b hb' else 0)
          rw [dif_pos hb]
          exact ⟨hjq b hb,
            fun a ha c hc x hx => hjtop b hb a ha c hc x hx⟩⟩,
      fun hdvd => le_antisymm (le_trans hkmin (min_le_left p r))
        (Nat.le_of_dvd hk0 hdvd),
      fun hdvd => le_antisymm (le_trans hkmin (min_le_right p r))
        (Nat.le_of_dvd hk0 hdvd)⟩
  exact SquareBatch76A2.gridTiles220InjectiveSmallCore11_76A2
    hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres k hk0
    hgrid hd1 hd2 hd3 (fun b hb => ⟨j b hb, hjq b hb, hjW b hb⟩)
    hkmin hN hstruct hsurjP hsurjR
    ⟨hresid, hcases, himgcards⟩ hextra


/-! ## 4. 归一化约化（`E = r < F = p < D = q`） -/

/-- **归一化约化**：`r < p < q`、`3 ≤ p`（最大轴居中、
中间轴居首）+ 原核心假设 ⇒ k=1 时 `TilesG Y` 全闭合；
k≥2 时或双岸铺砌（D-inactive 支），或落入 76A3
profile 残余（表全切片恒定、`k ≠ 1`、见证切片
profile `< k`/层和/二分）。`k < q` 由
`k ≤ cubeBound = max 4 p < q` 数值导出，比较点支
恒可用、二元例外支不出现。 -/
theorem normalized_reduction
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp : r < p) (hpq' : p < q) (hp3 : 3 ≤ p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk0 : 0 < k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hd1 : ¬ (p ∣ k ∧ q ∣ k)) (hd2 : ¬ (p ∣ k ∧ r ∣ k))
    (hd3 : ¬ (q ∣ k ∧ r ∣ k))
    (hN : X.card = k * (p * q * r))
    (hkB : k ≤ SquareBatch7C.cubeBound p q r) :
    (k = 1 → SquareMissing.TilesG Y) ∧
    (2 ≤ k → (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      ∃ b < q,
        (∀ b' < q, ∀ j < q, ∀ a < p, ∀ c < r, ∀ a' < p,
          ∀ c' < r, SquareBatch5C.tableW X b' j a c =
            SquareBatch5C.tableW X b' j a' c') ∧
        k ≠ 1 ∧
        (∀ j < q, SquareBatch5C.tableW X b j 0 0 < k) ∧
        (∑ j ∈ range q, SquareBatch5C.tableW X b j 0 0) = k ∧
        (((∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1) ∧
          ((range q).filter
            fun j => SquareBatch5C.tableW X b j 0 0 = 1).card
            = k) ∨
        (∃ j < q, 2 ≤ SquareBatch5C.tableW X b j 0 0))) := by
  classical
  have hkq : k < q := by
    unfold SquareBatch7C.cubeBound at hkB
    rw [min_eq_left hpq'.le, min_eq_right hrp.le,
      min_eq_right (le_trans hrp.le hpq'.le),
      max_self, max_eq_left hrp.le] at hkB
    have hq4 : q ≠ 4 := by
      intro h
      rw [h] at hq
      norm_num at hq
    rcases le_max_iff.mp hkB with h | h <;> omega
  by_cases hinj : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card
  · have h := tiles_of_hinj hp hq hr hpq hpr hqr hs hX hY hnoP
      hnoQ hnoR hres hk0 hgrid hd1 hd2 hd3 hinj hN
    exact ⟨h.1, fun hk2 => Or.inl (h.2 hk2)⟩
  · obtain ⟨hconst, hkne1, b, hb, hprof, hsum, hdich⟩ :=
      SquareBatch76A3.noninj_profile_of_core_hyps hp hq hr hpq
        hpr hqr hp3 (by omega) (Or.inl hpq') hs hX hY hres hk0
        hkq hgrid hN (witness_of_not_hinj hgrid hinj)
    exact ⟨fun hk1 => absurd hk1 hkne1,
      fun _ => Or.inr ⟨b, hb, hconst, hkne1, hprof, hsum, hdich⟩⟩


/-- `cubeBound` 沿 `swap23` 不变。 -/
theorem cubeBound_swap23 :
    SquareBatch7C.cubeBound p r q = SquareBatch7C.cubeBound p q r := by
  unfold SquareBatch7C.cubeBound
  omega

/-- `cubeBound` 沿 `rotate` 不变。 -/
theorem cubeBound_rotate :
    SquareBatch7C.cubeBound q r p = SquareBatch7C.cubeBound p q r := by
  unfold SquareBatch7C.cubeBound
  omega



/-! ## 5. 主约化：任意轴序 ⇒ 归一化（比较点源/二元支审计） -/

/-- **主约化**（原核心假设子集：素数互异、谱对、满阶差、
低位星形、纯顶-free、残余分解、网格 `k`、两两整除
否定、`N = k·pqr`、`k ≤ cubeBound`；非单射见证与
Extra 数据不需要）：置换三轴到 `(F,D,E)` 归一化后
k=1 时 `TilesG Y` 无条件闭合（D-inactive 时 76A2
shear，D-noninjective 时 profile 迫 `k ≠ 1` 真空）；
k≥2 时或双岸铺砌，或落入归一化 profile 残余
（显式数据 + `TilesG` 搬回蕴含）。二元轴恒为最小轴
E 落 r 位，`q²∣N` 例外支被 `k < D` 排除——原签名
无轴序假设的情形在此全部审计。 -/
theorem core_reduction
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    {k : ℕ} (hk0 : 0 < k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hd1 : ¬ (p ∣ k ∧ q ∣ k)) (hd2 : ¬ (p ∣ k ∧ r ∣ k))
    (hd3 : ¬ (q ∣ k ∧ r ∣ k))
    (hN : X.card = k * (p * q * r))
    (hkB : k ≤ SquareBatch7C.cubeBound p q r) :
    (k = 1 → SquareMissing.TilesG Y) ∧
    (2 ≤ k → (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      ∃ P Q R : ℕ, ∃ _ : NeZero P, ∃ _ : NeZero Q,
        ∃ _ : NeZero R, ∃ X' Y' : Finset (Sq P Q R),
        P.Prime ∧ Q.Prime ∧ R.Prime ∧ R < P ∧ P < Q ∧ 3 ≤ P ∧
        IsSpectralPair X' Y' ∧ FullPrimPair X' ∧
        FullLowStar Y' ∧ ¬ PureTopP X' ∧ ¬ PureTopQ X' ∧
        ¬ PureTopR X' ∧
        (∃ L Rr : Finset (Sq P Q R), L ⊆ centerCube Y' ∧
          Rr ⊆ centerCube Y' ∧ Disjoint L Rr ∧
          L ∪ Rr = centerCube Y' ∧ LineUnion L ∧
          (∀ ℓ : Finset (Sq P Q R), IsTopLine ℓ → ¬ ℓ ⊆ Rr) ∧
          topMoment Rr = 0 ∧ Rr.Nonempty) ∧
        (∀ a < P, ∀ b < Q, ∀ c < R, (cube X' a b c).card = k) ∧
        X'.card = k * (P * Q * R) ∧
        (SquareMissing.TilesG X' → SquareMissing.TilesG X) ∧
        (SquareMissing.TilesG Y' → SquareMissing.TilesG Y) ∧
        ∃ b < Q,
          (∀ b' < Q, ∀ j < Q, ∀ a < P, ∀ c < R, ∀ a' < P,
            ∀ c' < R, SquareBatch5C.tableW X' b' j a c =
              SquareBatch5C.tableW X' b' j a' c') ∧
          k ≠ 1 ∧
          (∀ j < Q, SquareBatch5C.tableW X' b j 0 0 < k) ∧
          (∑ j ∈ range Q, SquareBatch5C.tableW X' b j 0 0) = k ∧
          (((∀ j < Q, SquareBatch5C.tableW X' b j 0 0 ≤ 1) ∧
            ((range Q).filter
              fun j => SquareBatch5C.tableW X' b j 0 0 = 1).card
              = k) ∨
          (∃ j < Q, 2 ≤ SquareBatch5C.tableW X' b j 0 0))) := by
  classical
  by_cases hpq' : p < q <;> by_cases hqr' : q < r <;>
    by_cases hpr' : p < r
  · have h := normalized_reduction (p := q) (q := r) (r := p)
      hq hr hp hqr (Ne.symm hpq) (Ne.symm hpr) (by omega) (by omega)
      (by have := hp.two_le; omega)
      (spectralPair_rotate hs) (fullPrimPair_image_rotate hX) (fullLowStar_image_rotate hY)
      (not_pureTop_image_rotate hnoP hnoQ hnoR).1 (not_pureTop_image_rotate hnoP hnoQ hnoR).2.1 (not_pureTop_image_rotate hnoP hnoQ hnoR).2.2
      (residual_image_rotate hres) hk0 (grid_rotate hgrid) hd3 (fun h => hd1 ⟨h.2, h.1⟩) (fun h => hd2 ⟨h.2, h.1⟩)
      (by rw [card_image_of_injective _ rotate_injective, hN]; ring) (by rw [cubeBound_rotate]; exact hkB)
    refine ⟨fun hk1 => tilesG_of_tilesG_image_rotate (h.1 hk1), fun hk2 => ?_⟩
    rcases h.2 hk2 with ⟨hTX, hTY⟩ | hresid
    · exact Or.inl ⟨tilesG_of_tilesG_image_rotate hTX, tilesG_of_tilesG_image_rotate hTY⟩
    · exact Or.inr ⟨q, r, p, inferInstance, inferInstance,
        inferInstance, (X.image rotate), (Y.image rotate),
        hq, hr,
        hp, by omega, by omega,
        by have := hp.two_le; omega,
        spectralPair_rotate hs, fullPrimPair_image_rotate hX, fullLowStar_image_rotate hY,
        (not_pureTop_image_rotate hnoP hnoQ hnoR).1, (not_pureTop_image_rotate hnoP hnoQ hnoR).2.1, (not_pureTop_image_rotate hnoP hnoQ hnoR).2.2,
        residual_image_rotate hres, grid_rotate hgrid, (by rw [card_image_of_injective _ rotate_injective, hN]; ring),
        tilesG_of_tilesG_image_rotate, tilesG_of_tilesG_image_rotate, hresid⟩
  · exfalso; omega
  · have hno1 := not_pureTop_image_swap23 hnoP hnoQ hnoR
    have hno2 := not_pureTop_image_rotate hno1.1 hno1.2.1 hno1.2.2
    have h := normalized_reduction (p := r) (q := q) (r := p)
      hr hq hp (Ne.symm hqr) (Ne.symm hpr) (Ne.symm hpq) (by omega) (by omega)
      (by have := hp.two_le; omega)
      (spectralPair_rotate (spectralPair_swap23 hs)) (fullPrimPair_image_rotate (fullPrimPair_image_swap23 hX)) (fullLowStar_image_rotate (fullLowStar_image_swap23 hY))
      hno2.1 hno2.2.1 hno2.2.2
      (residual_image_rotate (residual_image_swap23 hres)) hk0 (grid_rotate (grid_swap23 hgrid)) (fun h => hd3 ⟨h.2, h.1⟩) (fun h => hd2 ⟨h.2, h.1⟩) (fun h => hd1 ⟨h.2, h.1⟩)
      (by rw [card_image_of_injective _ rotate_injective, card_image_of_injective _ swap23_injective, hN]; ring) (by rw [cubeBound_rotate, cubeBound_swap23]; exact hkB)
    refine ⟨fun hk1 => (fun h => tilesG_of_tilesG_image_swap23 (tilesG_of_tilesG_image_rotate h)) (h.1 hk1), fun hk2 => ?_⟩
    rcases h.2 hk2 with ⟨hTX, hTY⟩ | hresid
    · exact Or.inl ⟨(fun h => tilesG_of_tilesG_image_swap23 (tilesG_of_tilesG_image_rotate h)) hTX, (fun h => tilesG_of_tilesG_image_swap23 (tilesG_of_tilesG_image_rotate h)) hTY⟩
    · exact Or.inr ⟨r, q, p, inferInstance, inferInstance,
        inferInstance, ((X.image swap23).image rotate), ((Y.image swap23).image rotate),
        hr, hq,
        hp, by omega, by omega,
        by have := hp.two_le; omega,
        spectralPair_rotate (spectralPair_swap23 hs), fullPrimPair_image_rotate (fullPrimPair_image_swap23 hX), fullLowStar_image_rotate (fullLowStar_image_swap23 hY),
        hno2.1, hno2.2.1, hno2.2.2,
        residual_image_rotate (residual_image_swap23 hres), grid_rotate (grid_swap23 hgrid), (by rw [card_image_of_injective _ rotate_injective, card_image_of_injective _ swap23_injective, hN]; ring),
        (fun h => tilesG_of_tilesG_image_swap23 (tilesG_of_tilesG_image_rotate h)), (fun h => tilesG_of_tilesG_image_swap23 (tilesG_of_tilesG_image_rotate h)), hresid⟩
  · have h := normalized_reduction (p := p) (q := q) (r := r)
      hp hq hr hpq hpr hqr (by omega) (by omega)
      (by have := hr.two_le; omega)
      (hs) (hX) (hY)
      hnoP hnoQ hnoR
      (hres) hk0 (hgrid) hd1 hd2 hd3
      hN hkB
    refine ⟨fun hk1 => (fun h => h) (h.1 hk1), fun hk2 => ?_⟩
    rcases h.2 hk2 with ⟨hTX, hTY⟩ | hresid
    · exact Or.inl ⟨(fun h => h) hTX, (fun h => h) hTY⟩
    · exact Or.inr ⟨p, q, r, inferInstance, inferInstance,
        inferInstance, X, Y,
        hp, hq,
        hr, by omega, by omega,
        by have := hr.two_le; omega,
        hs, hX, hY,
        hnoP, hnoQ, hnoR,
        hres, hgrid, hN,
        (fun h => h), (fun h => h), hresid⟩
  · have h := normalized_reduction (p := p) (q := r) (r := q)
      hp hr hq hpr hpq (Ne.symm hqr) (by omega) (by omega)
      (by have := hq.two_le; omega)
      (spectralPair_swap23 hs) (fullPrimPair_image_swap23 hX) (fullLowStar_image_swap23 hY)
      (not_pureTop_image_swap23 hnoP hnoQ hnoR).1 (not_pureTop_image_swap23 hnoP hnoQ hnoR).2.1 (not_pureTop_image_swap23 hnoP hnoQ hnoR).2.2
      (residual_image_swap23 hres) hk0 (grid_swap23 hgrid) hd2 hd1 (fun h => hd3 ⟨h.2, h.1⟩)
      (by rw [card_image_of_injective _ swap23_injective, hN]; ring) (by rw [cubeBound_swap23]; exact hkB)
    refine ⟨fun hk1 => tilesG_of_tilesG_image_swap23 (h.1 hk1), fun hk2 => ?_⟩
    rcases h.2 hk2 with ⟨hTX, hTY⟩ | hresid
    · exact Or.inl ⟨tilesG_of_tilesG_image_swap23 hTX, tilesG_of_tilesG_image_swap23 hTY⟩
    · exact Or.inr ⟨p, r, q, inferInstance, inferInstance,
        inferInstance, (X.image swap23), (Y.image swap23),
        hp, hr,
        hq, by omega, by omega,
        by have := hq.two_le; omega,
        spectralPair_swap23 hs, fullPrimPair_image_swap23 hX, fullLowStar_image_swap23 hY,
        (not_pureTop_image_swap23 hnoP hnoQ hnoR).1, (not_pureTop_image_swap23 hnoP hnoQ hnoR).2.1, (not_pureTop_image_swap23 hnoP hnoQ hnoR).2.2,
        residual_image_swap23 hres, grid_swap23 hgrid, (by rw [card_image_of_injective _ swap23_injective, hN]; ring),
        tilesG_of_tilesG_image_swap23, tilesG_of_tilesG_image_swap23, hresid⟩
  · have hno1 := not_pureTop_image_rotate hnoP hnoQ hnoR
    have hno2 := not_pureTop_image_rotate hno1.1 hno1.2.1 hno1.2.2
    have h := normalized_reduction (p := r) (q := p) (r := q)
      hr hp hq (Ne.symm hpr) (Ne.symm hqr) hpq (by omega) (by omega)
      (by have := hq.two_le; omega)
      (spectralPair_rotate (spectralPair_rotate hs)) (fullPrimPair_image_rotate (fullPrimPair_image_rotate hX)) (fullLowStar_image_rotate (fullLowStar_image_rotate hY))
      hno2.1 hno2.2.1 hno2.2.2
      (residual_image_rotate (residual_image_rotate hres)) hk0 (grid_rotate (grid_rotate hgrid)) (fun h => hd2 ⟨h.2, h.1⟩) (fun h => hd3 ⟨h.2, h.1⟩) hd1
      (by rw [card_image_of_injective _ rotate_injective, card_image_of_injective _ rotate_injective, hN]; ring) (by rw [cubeBound_rotate, cubeBound_rotate]; exact hkB)
    refine ⟨fun hk1 => (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_rotate h)) (h.1 hk1), fun hk2 => ?_⟩
    rcases h.2 hk2 with ⟨hTX, hTY⟩ | hresid
    · exact Or.inl ⟨(fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_rotate h)) hTX, (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_rotate h)) hTY⟩
    · exact Or.inr ⟨r, p, q, inferInstance, inferInstance,
        inferInstance, ((X.image rotate).image rotate), ((Y.image rotate).image rotate),
        hr, hp,
        hq, by omega, by omega,
        by have := hq.two_le; omega,
        spectralPair_rotate (spectralPair_rotate hs), fullPrimPair_image_rotate (fullPrimPair_image_rotate hX), fullLowStar_image_rotate (fullLowStar_image_rotate hY),
        hno2.1, hno2.2.1, hno2.2.2,
        residual_image_rotate (residual_image_rotate hres), grid_rotate (grid_rotate hgrid), (by rw [card_image_of_injective _ rotate_injective, card_image_of_injective _ rotate_injective, hN]; ring),
        (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_rotate h)), (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_rotate h)), hresid⟩
  · exfalso; omega
  · have hno1 := not_pureTop_image_rotate hnoP hnoQ hnoR
    have hno2 := not_pureTop_image_swap23 hno1.1 hno1.2.1 hno1.2.2
    have h := normalized_reduction (p := q) (q := p) (r := r)
      hq hp hr (Ne.symm hpq) hqr hpr (by omega) (by omega)
      (by have := hr.two_le; omega)
      (spectralPair_swap23 (spectralPair_rotate hs)) (fullPrimPair_image_swap23 (fullPrimPair_image_rotate hX)) (fullLowStar_image_swap23 (fullLowStar_image_rotate hY))
      hno2.1 hno2.2.1 hno2.2.2
      (residual_image_swap23 (residual_image_rotate hres)) hk0 (grid_swap23 (grid_rotate hgrid)) (fun h => hd1 ⟨h.2, h.1⟩) hd3 hd2
      (by rw [card_image_of_injective _ swap23_injective, card_image_of_injective _ rotate_injective, hN]; ring) (by rw [cubeBound_swap23, cubeBound_rotate]; exact hkB)
    refine ⟨fun hk1 => (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_swap23 h)) (h.1 hk1), fun hk2 => ?_⟩
    rcases h.2 hk2 with ⟨hTX, hTY⟩ | hresid
    · exact Or.inl ⟨(fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_swap23 h)) hTX, (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_swap23 h)) hTY⟩
    · exact Or.inr ⟨q, p, r, inferInstance, inferInstance,
        inferInstance, ((X.image rotate).image swap23), ((Y.image rotate).image swap23),
        hq, hp,
        hr, by omega, by omega,
        by have := hr.two_le; omega,
        spectralPair_swap23 (spectralPair_rotate hs), fullPrimPair_image_swap23 (fullPrimPair_image_rotate hX), fullLowStar_image_swap23 (fullLowStar_image_rotate hY),
        hno2.1, hno2.2.1, hno2.2.2,
        residual_image_swap23 (residual_image_rotate hres), grid_swap23 (grid_rotate hgrid), (by rw [card_image_of_injective _ swap23_injective, card_image_of_injective _ rotate_injective, hN]; ring),
        (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_swap23 h)), (fun h => tilesG_of_tilesG_image_rotate (tilesG_of_tilesG_image_swap23 h)), hresid⟩

/-- **k=1 全闭合**（原核心 k=1 支，任意轴序/二元轴）：
原核心假设子集 + `k = 1` ⇒ `TilesG Y`。Y shear 本体
由 76A2 在归一化坐标供给，非单射支 profile 真空。 -/
theorem tilesG_Y_of_core_hyps_k1
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1)
    (hN : X.card = p * q * r) :
    SquareMissing.TilesG Y := by
  have hkB : 1 ≤ SquareBatch7C.cubeBound p q r := by
    unfold SquareBatch7C.cubeBound
    omega
  exact (core_reduction hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ
    hnoR hres one_pos hgrid
    (fun h => by
      have := Nat.le_of_dvd one_pos h.1
      have := hp.two_le
      omega)
    (fun h => by
      have := Nat.le_of_dvd one_pos h.1
      have := hp.two_le
      omega)
    (fun h => by
      have := Nat.le_of_dvd one_pos h.1
      have := hq.two_le
      omega)
    (by rw [hN]; ring) hkB).1 rfl


/-! ## 6. Active profile：product 图与臂分离（220 §2） -/

/-- `tableW` 在 `j ≥ q` 时为零（顶层不存在）。 -/
theorem tableW_eq_zero_of_q_le {X : Finset (Sq p q r)}
    {b j a c : ℕ} (hj : q ≤ j) :
    SquareBatch5C.tableW X b j a c = 0 := by
  unfold SquareBatch5C.tableW
  rw [filter_false_of_mem]
  · simp
  · intro x _ hx
    have := topQ_lt (NeZero.pos q) x
    omega

/-- **Repeated profile 平面排除**：见证切片每立方平面
⇒ repeated 形（某层 profile `≥ 2`）不可能
（76A3 平面二分 + profile `< k` + 表恒定）。故
repeated 支必有非平面立方（§4 {2,3,5} 中心计数）。 -/
theorem repeated_false_of_planar
    (hq : q.Prime)
    {X : Finset (Sq p q r)} {k b : ℕ} (hk0 : 0 < k) (hb : b < q)
    (hgrid : ∀ a < p, ∀ b' < q, ∀ c < r,
      (cube X a b' c).card = k)
    (hnoP : ¬ PureTopP X) (hnoR : ¬ PureTopR X)
    (hprof : ∀ j < q, SquareBatch5C.tableW X b j 0 0 < k)
    (hrep : ∃ j < q, 2 ≤ SquareBatch5C.tableW X b j 0 0)
    (hplanar : ∀ a < p, ∀ c < r,
      SquareBatch4C.PlanarCube (cube X a b c)) : False := by
  classical
  have hne : (cube X 0 b 0).Nonempty := by
    rw [← card_pos, hgrid 0 (NeZero.pos p) b hb 0 (NeZero.pos r)]
    exact hk0
  rcases SquareBatch76A3.planar_cube_profile_dichotomy hnoP hnoR
      (hplanar 0 (NeZero.pos p) 0 (NeZero.pos r)) hne with
    hle | ⟨j, hj⟩
  · obtain ⟨j, _, hj2⟩ := hrep
    have := hle j
    omega
  · rw [hgrid 0 (NeZero.pos p) b hb 0 (NeZero.pos r)] at hj
    have hjq : j < q := by
      by_contra hcon
      rw [tableW_eq_zero_of_q_le (by omega)] at hj
      omega
    have := hprof j hjq
    omega

/-- **Active 切片 product 图 + 臂分离**（220 §2）：
切片 `b` profile 全 `≤ 1`、层和 `k < q`、表在
`(lowP, lowR)` 上恒定 ⇒
(1) 臂分离：armP 点与 armQ 点 `topR` 必异、
armR 点与 armQ 点 `topP` 必异（缺失层 annihilation
+ 短正根和）；
(2) product 图：used 层 `j` 的真点 `topP` 只依赖
`lowP`（与 `lowR` 无关）、`topR` 只依赖 `lowR`
（general layer rectangle + 系数分离）。 -/
theorem active_product_graph
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    {k b : ℕ} (hk0 : 0 < k) (hkq : k < q) (hb : b < q)
    (hconst : ∀ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c =
        SquareBatch5C.tableW X b j 0 0)
    (hactive : ∀ j < q, SquareBatch5C.tableW X b j 0 0 ≤ 1)
    (hsum : (∑ j ∈ range q, SquareBatch5C.tableW X b j 0 0) = k) :
    (∀ yP ∈ Y, lowP yP ≠ 0 → lowQ yP = 0 → lowR yP = 0 →
      ∀ yQ ∈ Y, lowP yQ = 0 → lowQ yQ ≠ 0 → lowR yQ = 0 →
      topR yP ≠ topR yQ) ∧
    (∀ yR ∈ Y, lowP yR = 0 → lowQ yR = 0 → lowR yR ≠ 0 →
      ∀ yQ ∈ Y, lowP yQ = 0 → lowQ yQ ≠ 0 → lowR yQ = 0 →
      topP yR ≠ topP yQ) ∧
    (∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∀ c' < r,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c', topQ x' = j → topP x = topP x') ∧
    (∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ c < r, ∀ a < p, ∀ a' < p,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a' b c, topQ x' = j → topR x = topR x') := by
  classical
  -- 缺失层与 used 层
  obtain ⟨j0, hj0, hj0W⟩ : ∃ j0 < q,
      SquareBatch5C.tableW X b j0 0 0 = 0 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ j ∈ range q,
        SquareBatch5C.tableW X b j 0 0 = 1 := by
      intro j hj
      have hjq : j < q := mem_range.mp hj
      have h1 := hactive j hjq
      have h2 := SquareBatch76A3.tableW_nonneg X b j 0 0
      have h3 := hcon j hjq
      omega
    rw [sum_congr rfl hall] at hsum
    simp at hsum
    omega
  obtain ⟨j1, hj1, hj1W⟩ : ∃ j1 < q,
      SquareBatch5C.tableW X b j1 0 0 = 1 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ j ∈ range q,
        SquareBatch5C.tableW X b j 0 0 = 0 := by
      intro j hj
      have hjq : j < q := mem_range.mp hj
      have h1 := hactive j hjq
      have h2 := SquareBatch76A3.tableW_nonneg X b j 0 0
      have h3 := hcon j hjq
      omega
    rw [sum_congr rfl hall] at hsum
    simp at hsum
    omega
  -- used 层每立方恰一真点
  have hlayer : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r,
        ((cube X a b c).filter (fun x => topQ x = j)).card = 1 := by
    intro j hj hjW a ha c hc
    have h := hconst j hj a ha c hc
    rw [hjW] at h
    unfold SquareBatch5C.tableW at h
    exact_mod_cast h
  have hlayer0 : ∀ a < p, ∀ c < r,
      (cube X a b c).filter (fun x => topQ x = j0) = ∅ := by
    intro a ha c hc
    rw [← card_eq_zero]
    have h := hconst j0 hj0 a ha c hc
    rw [hj0W] at h
    unfold SquareBatch5C.tableW at h
    exact_mod_cast h
  -- 矩形消失（armP/armQ）
  have hrectP : ∀ {yP yQ : Sq p q r}, yP ∈ Y → yQ ∈ Y →
      ∀ {t s : ℕ}, t ≠ 0 → t < p → s ≠ 0 → s < q →
      lowP yP = t → lowQ yP = 0 → lowR yP = 0 →
      lowP yQ = 0 → lowQ yQ = s → lowR yQ = 0 →
      ∀ {a : ℕ}, a < p → ∀ {j : ℕ}, j < q →
      SquareBatch5C.tableW X b j 0 0 = 1 →
      (∑ c ∈ range r,
        (ZMod.stdAddChar (1 : ZMod r) ^
            (topR yP + r - topR yQ)) ^ c *
          ∑ x ∈ (cube X a b c).filter (fun x => topQ x = j),
            (ZMod.stdAddChar (1 : ZMod p) ^ t) ^ topP x) = 0 := by
    intro yP yQ hyP hyQ t s ht0 ht hs0 hsq h1 h2 h3 h4 h5 h6
      a ha j hj hjW
    have h := SquareBatch76A3.layerRect_eq_of_comparer_armQP
      hp hq hr hpq hpr hqr hs hyP hyQ ht0 ht hs0 hsq h1 h2 h3
      h4 h5 h6 ha hb hj hj0
    rw [h]
    apply sum_eq_zero
    intro c hc
    rw [hlayer0 a ha c (mem_range.mp hc)]
    simp
  -- 矩形消失（armR/armQ）
  have hrectR : ∀ {yR yQ : Sq p q r}, yR ∈ Y → yQ ∈ Y →
      ∀ {t' s : ℕ}, t' ≠ 0 → t' < r → s ≠ 0 → s < q →
      lowP yR = 0 → lowQ yR = 0 → lowR yR = t' →
      lowP yQ = 0 → lowQ yQ = s → lowR yQ = 0 →
      ∀ {c : ℕ}, c < r → ∀ {j : ℕ}, j < q →
      SquareBatch5C.tableW X b j 0 0 = 1 →
      (∑ a ∈ range p,
        (ZMod.stdAddChar (1 : ZMod p) ^
            (topP yR + p - topP yQ)) ^ a *
          ∑ x ∈ (cube X a b c).filter (fun x => topQ x = j),
            (ZMod.stdAddChar (1 : ZMod r) ^ t') ^ topR x) = 0 := by
    intro yR yQ hyR hyQ t' s ht0 ht hs0 hsq h1 h2 h3 h4 h5 h6
      c hc j hj hjW
    have h := SquareBatch76A3.layerRect_eq_of_comparer_armQR
      hp hq hr hpq hpr hqr hs hyR hyQ ht0 ht hs0 hsq h1 h2 h3
      h4 h5 h6 hb hc hj hj0
    rw [h]
    apply sum_eq_zero
    intro a ha
    rw [hlayer0 a (mem_range.mp ha) c hc]
    simp
  -- 臂分离 P
  have harmP : ∀ yP ∈ Y, lowP yP ≠ 0 → lowQ yP = 0 →
      lowR yP = 0 → ∀ yQ ∈ Y, lowP yQ = 0 → lowQ yQ ≠ 0 →
      lowR yQ = 0 → topR yP ≠ topR yQ := by
    intro yP hyP hP1 hP2 hP3 yQ hyQ hQ1 hQ2 hQ3 heq
    have hrect := hrectP hyP hyQ hP1 (lowP_lt hp.pos yP) hQ2
      (lowQ_lt hq.pos yQ) rfl hP2 hP3 hQ1 rfl hQ3 hp.pos hj1 hj1W
    have hw : topR yP + r - topR yQ = r := by omega
    rw [hw] at hrect
    have hζr : (ZMod.stdAddChar (1 : ZMod r)) ^ r = 1 := by
      rw [← stdAddChar_natCast_pow]
      simp
    rw [hζr] at hrect
    simp only [one_pow, one_mul] at hrect
    -- 每 c 层内唯一点（非依赖 choice）
    have hex : ∀ c : ℕ, ∃ x : Sq p q r, ∀ hc : c < r,
        x ∈ cube X 0 b c ∧ topQ x = j1 ∧
        (cube X 0 b c).filter (fun x => topQ x = j1) = {x} := by
      intro c
      by_cases hc : c < r
      · obtain ⟨x, hx⟩ := card_eq_one.mp
          (hlayer j1 hj1 hj1W 0 hp.pos c hc)
        have hxmem : x ∈ (cube X 0 b c).filter
            (fun x => topQ x = j1) := by
          rw [hx]; exact mem_singleton_self x
        exact ⟨x, fun _ => ⟨(mem_filter.mp hxmem).1,
          (mem_filter.mp hxmem).2, hx⟩⟩
      · exact ⟨0, fun hc' => absurd hc' hc⟩
    choose xof hxof using hex
    rw [sum_congr rfl (g := fun c =>
        (ZMod.stdAddChar (1 : ZMod p)) ^ (lowP yP * topP (xof c)))
      (fun c hc => by
        rw [(hxof c (mem_range.mp hc)).2.2, sum_singleton,
          ← pow_mul])] at hrect
    exact SquareBatch76A2.sum_zeta_pow_ne_zero_finset hp (range r)
      (fun c => lowP yP * topP (xof c))
      (by rw [card_range]
          intro hdvd
          exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hdvd))
      hrect
  -- 臂分离 R（镜像）
  have harmR : ∀ yR ∈ Y, lowP yR = 0 → lowQ yR = 0 →
      lowR yR ≠ 0 → ∀ yQ ∈ Y, lowP yQ = 0 → lowQ yQ ≠ 0 →
      lowR yQ = 0 → topP yR ≠ topP yQ := by
    intro yR hyR hR1 hR2 hR3 yQ hyQ hQ1 hQ2 hQ3 heq
    have hrect := hrectR hyR hyQ hR3 (lowR_lt hr.pos yR) hQ2
      (lowQ_lt hq.pos yQ) hR1 hR2 rfl hQ1 rfl hQ3 hr.pos hj1 hj1W
    have hw : topP yR + p - topP yQ = p := by omega
    rw [hw] at hrect
    have hζp : (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
      rw [← stdAddChar_natCast_pow]
      simp
    rw [hζp] at hrect
    simp only [one_pow, one_mul] at hrect
    have hex : ∀ a : ℕ, ∃ x : Sq p q r, ∀ ha : a < p,
        x ∈ cube X a b 0 ∧ topQ x = j1 ∧
        (cube X a b 0).filter (fun x => topQ x = j1) = {x} := by
      intro a
      by_cases ha : a < p
      · obtain ⟨x, hx⟩ := card_eq_one.mp
          (hlayer j1 hj1 hj1W a ha 0 hr.pos)
        have hxmem : x ∈ (cube X a b 0).filter
            (fun x => topQ x = j1) := by
          rw [hx]; exact mem_singleton_self x
        exact ⟨x, fun _ => ⟨(mem_filter.mp hxmem).1,
          (mem_filter.mp hxmem).2, hx⟩⟩
      · exact ⟨0, fun ha' => absurd ha' ha⟩
    choose xof hxof using hex
    rw [sum_congr rfl (g := fun a =>
        (ZMod.stdAddChar (1 : ZMod r)) ^ (lowR yR * topR (xof a)))
      (fun a ha => by
        rw [(hxof a (mem_range.mp ha)).2.2, sum_singleton,
          ← pow_mul])] at hrect
    exact SquareBatch76A2.sum_zeta_pow_ne_zero_finset hr (range p)
      (fun a => lowR yR * topR (xof a))
      (by rw [card_range]
          intro hdvd
          exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp
            hdvd).symm)
      hrect
  refine ⟨harmP, harmR, ?_, ?_⟩
  · -- product 图：topP 与 lowR 无关
    intro j hj hjW a ha c hc c' hc' x hx hxQ x' hx' hx'Q
    obtain ⟨yP, hyP, hyP1, hyP2, hyP3⟩ :=
      hY.2.1 1 hp.one_lt one_ne_zero
    obtain ⟨yQ, hyQ, hyQ1, hyQ2, hyQ3⟩ :=
      hY.2.2.1 1 hq.one_lt one_ne_zero
    have hne : topR yP ≠ topR yQ :=
      harmP yP hyP (by rw [hyP1]; exact one_ne_zero) hyP2 hyP3
        yQ hyQ hyQ1 (by rw [hyQ2]; exact one_ne_zero) hyQ3
    have hrect := hrectP hyP hyQ one_ne_zero hp.one_lt
      one_ne_zero hq.one_lt hyP1 hyP2 hyP3 hyQ1 hyQ2 hyQ3
      ha hj hjW
    have hex : ∀ c : ℕ, ∃ x : Sq p q r, ∀ hc : c < r,
        x ∈ cube X a b c ∧ topQ x = j ∧
        (cube X a b c).filter (fun x => topQ x = j) = {x} := by
      intro c
      by_cases hc : c < r
      · obtain ⟨x, hx⟩ := card_eq_one.mp (hlayer j hj hjW a ha c hc)
        have hxmem : x ∈ (cube X a b c).filter
            (fun x => topQ x = j) := by
          rw [hx]; exact mem_singleton_self x
        exact ⟨x, fun _ => ⟨(mem_filter.mp hxmem).1,
          (mem_filter.mp hxmem).2, hx⟩⟩
      · exact ⟨0, fun hc' => absurd hc' hc⟩
    choose xof hxof using hex
    have hxeq : x = xof c := by
      have hmem : x ∈ (cube X a b c).filter
          (fun x => topQ x = j) := mem_filter.mpr ⟨hx, hxQ⟩
      rw [(hxof c hc).2.2] at hmem
      exact mem_singleton.mp hmem
    have hx'eq : x' = xof c' := by
      have hmem : x' ∈ (cube X a b c').filter
          (fun x => topQ x = j) := mem_filter.mpr ⟨hx', hx'Q⟩
      rw [(hxof c' hc').2.2] at hmem
      exact mem_singleton.mp hmem
    rw [hxeq, hx'eq]
    have hCeq := coeff_eq_of_prime_sum hr
      ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
      (fun c => (ZMod.stdAddChar (1 : ZMod p)) ^ topP (xof c))
      (fun c _ => zeta_pow_mem_adjoin (dvd_refl p) _)
      (topR yP + r - topR yQ)
      (by
        intro hdvd
        have hlt : topR yP + r - topR yQ < 2 * r := by
          have h1 := topR_lt hr.pos yP
          have h2 := topR_lt hr.pos yQ
          omega
        have hpos : 0 < topR yP + r - topR yQ := by
          have h2 := topR_lt hr.pos yQ
          omega
        obtain ⟨m, hm⟩ := hdvd
        have hm2 : m < 2 := by
          by_contra hcon
          push Not at hcon
          have : r * 2 ≤ r * m := Nat.mul_le_mul_left r hcon
          omega
        interval_cases m
        · omega
        · simp at hm
          omega)
      (by
        rw [← hrect]
        apply sum_congr rfl
        intro c hc
        rw [(hxof c (mem_range.mp hc)).2.2, sum_singleton]
        simp)
      hc hc'
    have hform : (ZMod.stdAddChar (1 : ZMod p)) ^
          (1 * topP (xof c)) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (1 * topP (xof c')) := by
      simpa using hCeq
    exact SquareBatch76A2.alpha_eq_of_zeta_pow_eq hp
      hp.not_dvd_one (topP_lt hp.pos _)
      (topP_lt hp.pos _) hform
  · -- product 图：topR 与 lowP 无关
    intro j hj hjW c hc a ha a' ha' x hx hxQ x' hx' hx'Q
    obtain ⟨yR, hyR, hyR1, hyR2, hyR3⟩ :=
      hY.2.2.2 1 hr.one_lt one_ne_zero
    obtain ⟨yQ, hyQ, hyQ1, hyQ2, hyQ3⟩ :=
      hY.2.2.1 1 hq.one_lt one_ne_zero
    have hne : topP yR ≠ topP yQ :=
      harmR yR hyR hyR1 hyR2 (by rw [hyR3]; exact one_ne_zero)
        yQ hyQ hyQ1 (by rw [hyQ2]; exact one_ne_zero) hyQ3
    have hrect := hrectR hyR hyQ one_ne_zero hr.one_lt
      one_ne_zero hq.one_lt hyR1 hyR2 hyR3 hyQ1 hyQ2 hyQ3
      hc hj hjW
    have hex : ∀ a : ℕ, ∃ x : Sq p q r, ∀ ha : a < p,
        x ∈ cube X a b c ∧ topQ x = j ∧
        (cube X a b c).filter (fun x => topQ x = j) = {x} := by
      intro a
      by_cases ha : a < p
      · obtain ⟨x, hx⟩ := card_eq_one.mp (hlayer j hj hjW a ha c hc)
        have hxmem : x ∈ (cube X a b c).filter
            (fun x => topQ x = j) := by
          rw [hx]; exact mem_singleton_self x
        exact ⟨x, fun _ => ⟨(mem_filter.mp hxmem).1,
          (mem_filter.mp hxmem).2, hx⟩⟩
      · exact ⟨0, fun ha' => absurd ha' ha⟩
    choose xof hxof using hex
    have hxeq : x = xof a := by
      have hmem : x ∈ (cube X a b c).filter
          (fun x => topQ x = j) := mem_filter.mpr ⟨hx, hxQ⟩
      rw [(hxof a ha).2.2] at hmem
      exact mem_singleton.mp hmem
    have hx'eq : x' = xof a' := by
      have hmem : x' ∈ (cube X a' b c).filter
          (fun x => topQ x = j) := mem_filter.mpr ⟨hx', hx'Q⟩
      rw [(hxof a' ha').2.2] at hmem
      exact mem_singleton.mp hmem
    rw [hxeq, hx'eq]
    have hCeq := coeff_eq_of_prime_sum hp
      ((Nat.coprime_primes hp hr).mpr hpr)
      (fun a => (ZMod.stdAddChar (1 : ZMod r)) ^ topR (xof a))
      (fun a _ => zeta_pow_mem_adjoin (dvd_refl r) _)
      (topP yR + p - topP yQ)
      (by
        intro hdvd
        have hlt : topP yR + p - topP yQ < 2 * p := by
          have h1 := topP_lt hp.pos yR
          have h2 := topP_lt hp.pos yQ
          omega
        have hpos : 0 < topP yR + p - topP yQ := by
          have h2 := topP_lt hp.pos yQ
          omega
        obtain ⟨m, hm⟩ := hdvd
        have hm2 : m < 2 := by
          by_contra hcon
          push Not at hcon
          have : p * 2 ≤ p * m := Nat.mul_le_mul_left p hcon
          omega
        interval_cases m
        · omega
        · simp at hm
          omega)
      (by
        rw [← hrect]
        apply sum_congr rfl
        intro a ha
        rw [(hxof a (mem_range.mp ha)).2.2, sum_singleton]
        simp)
      ha ha'
    have hform : (ZMod.stdAddChar (1 : ZMod r)) ^
          (1 * topR (xof a)) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (1 * topR (xof a')) := by
      simpa using hCeq
    exact SquareBatch76A2.alpha_eq_of_zeta_pow_eq hr
      hr.not_dvd_one (topR_lt hr.pos _)
      (topR_lt hr.pos _) hform


/-- **Active bundle pair 取向**（220 §4）：used 层
`j ≠ j'` 的两 bundle 或 `topP` 图逐点全异，或
`topR` 图逐点全异（否则某立方两真点同意两横向顶、
`topQ` 异 ⇒ 纯顶 Q，矛盾）。product 图真消费。 -/
theorem active_pair_orientation
    {X : Finset (Sq p q r)} {b : ℕ}
    (hnoQ : ¬ PureTopQ X)
    (hgraphP : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∀ c' < r,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a b c', topQ x' = j → topP x = topP x')
    (hgraphR : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ c < r, ∀ a < p, ∀ a' < p,
        ∀ x ∈ cube X a b c, topQ x = j →
        ∀ x' ∈ cube X a' b c, topQ x' = j → topR x = topR x')
    (hlayer : ∀ j < q, SquareBatch5C.tableW X b j 0 0 = 1 →
      ∀ a < p, ∀ c < r, ∃ x ∈ cube X a b c, topQ x = j)
    {j j' : ℕ} (hj : j < q) (hj' : j' < q)
    (hjW : SquareBatch5C.tableW X b j 0 0 = 1)
    (hj'W : SquareBatch5C.tableW X b j' 0 0 = 1)
    (hjj' : j ≠ j') :
    (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
      ∀ x' ∈ cube X a b c, topQ x' = j' → topP x ≠ topP x') ∨
    (∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c, topQ x = j →
      ∀ x' ∈ cube X a b c, topQ x' = j' → topR x ≠ topR x') := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha, c, hc, x, hx, hxQ, x', hx', hx'Q, hPeq⟩,
    ⟨a', ha', c', hc', y, hy, hyQ, y', hy', hy'Q, hReq⟩⟩ := hcon
  obtain ⟨u, hu, huQ⟩ := hlayer j hj hjW a ha c' hc'
  obtain ⟨u', hu', hu'Q⟩ := hlayer j' hj' hj'W a ha c' hc'
  have hP : topP u = topP u' := by
    rw [hgraphP j hj hjW a ha c' hc' c hc u hu huQ x hx hxQ, hPeq,
      hgraphP j' hj' hj'W a ha c hc c' hc' x' hx' hx'Q u' hu' hu'Q]
  have hR : topR u = topR u' := by
    rw [hgraphR j hj hjW c' hc' a ha a' ha' u hu huQ y hy hyQ, hReq,
      hgraphR j' hj' hj'W c' hc' a' ha' a ha y' hy' hy'Q u' hu' hu'Q]
  obtain ⟨huX, hu1, hu2, hu3⟩ := mem_filter.mp hu
  obtain ⟨hu'X, hu'1, hu'2, hu'3⟩ := mem_filter.mp hu'
  apply hnoQ
  refine ⟨u, huX, u', hu'X, ?_, ?_, by rw [hu2, hu'2], ?_⟩
  · rw [coordP_eq_cast u, coordP_eq_cast u', hu1, hu'1, hP]
  · rw [coordR_eq_cast u, coordR_eq_cast u', hu3, hu'3, hR]
  · rw [huQ, hu'Q]
    exact hjj'

/-! ## 7. 回归例（真调用） -/

/-- 回归例：k=1 全闭合在 `(2,3,5)`（二元轴 p 位，
置换归一化真调用）。 -/
theorem example77a2_k1_235
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 2 3 5), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hgrid : ∀ a < 2, ∀ b < 3, ∀ c < 5, (cube X a b c).card = 1)
    (hN : X.card = 2 * 3 * 5) :
    SquareMissing.TilesG Y :=
  tilesG_Y_of_core_hyps_k1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hY hnoP hnoQ hnoR hres hgrid hN

/-- 回归例：主约化在 `(5,3,2)`（q 最小轴序）真调用，
k=1 支导出 `TilesG Y`。 -/
theorem example77a2_reduction_532
    {X Y : Finset (Sq 5 3 2)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 5 3 2), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 5 3 2), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hgrid : ∀ a < 5, ∀ b < 3, ∀ c < 2, (cube X a b c).card = 1)
    (hN : X.card = 5 * 3 * 2) :
    SquareMissing.TilesG Y :=
  tilesG_Y_of_core_hyps_k1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hY hnoP hnoQ hnoR hres hgrid hN

/-! ## 残余登记（精确，不冒充闭合）

`GridTiles220NonInjectiveSmallCore11` **未无条件
闭合**，但已约化到单一归一化残余。本文件无条件
真证：
1. 轴置换搬运全套（`swap23`/`rotate` 生成 S3：
   谱对/满阶差/低位星形/纯顶-free/残余分解/网格/
   `cubeBound`/`TilesG` 搬回）。
2. 归一化 `(F,D,E)`（`E<F<D`）下比较点源恒可用：
   `k ≤ max 4 F < D`，`q²∣N` 例外支数值排除，
   二元轴恒落最小轴位——原签名无轴序/二元情形
   全部审计，无需 §5 二元入射。
3. D-inactive 支双岸铺砌（横向单射 ⇒ `k ≤ min F E`，
   injective 核心 76A2 假设真构造真消费）。
4. **k=1 支全闭合**（任意轴序）：inactive 时 76A2
   shear，noninjective 时 76A3 profile 迫 `k ≠ 1`
   真空。原核心结论第一分量无条件成立。
5. Active profile product 图（§2）+ 臂分离 +
   bundle pair 取向（§4 pairwise）；repeated profile
   平面立方排除。

最小卡点（缺的命题，逐项）：
1. **Active bundle 对齐/取向统一**（220 §4 all-active
   + §3 triple）：pair 取向已证，缺 (a) 全切片取向
   统一（某切片 E-oriented ⇒ 全切片同向，经
   Y_F/Y_E 比较器 `topQ` 异时 upper table mixed
   moment 跨切片全等 + additive 差排除；比较器
   `topQ` 全同时 mask 计数 `N = F·a_F + E·a_E` +
   palette 不交质量界），(b) 对齐后归一到某横向轴
   inactive（再消费 76A2）或 k=F/k=E 显式补集，
   (c) triple-only `1<k<E` 排除（bundle 对齐 +
   free 低位打包基数矛盾，76A2 intermediate 的
   active 镜像）。
2. **Repeated 非平面立方**（220 §4）：平面已排除，
   缺非平面 ⇒ 三对型全出现 ⇒ 中心计数
   `m = N/2·(1/E+1/F+1/D−1)` 迫 `{2,3,5}`、
   `k ∈ {3,4}` 与残余中心 `≥ 6` 点矛盾的形式化。

无新定义、无新 supply Prop、无 sorry/新公理；
原核心签名未改，根 `PaqBRC.lean` 未改。
-/

#check @SquareBatch11C.GridTiles220NonInjectiveSmallCore11
#check @tilesG_of_tilesG_image
#check @witness_of_not_hinj
#check @tiles_of_hinj
#check @normalized_reduction
#check @core_reduction
#check @tilesG_Y_of_core_hyps_k1
#check @repeated_false_of_planar
#check @active_product_graph
#check @active_pair_orientation
#check @example77a2_k1_235
#check @example77a2_reduction_532
#print axioms tiles_of_hinj
#print axioms normalized_reduction
#print axioms core_reduction
#print axioms tilesG_Y_of_core_hyps_k1
#print axioms repeated_false_of_planar
#print axioms active_product_graph
#print axioms active_pair_orientation
#print axioms example77a2_k1_235
#print axioms example77a2_reduction_532


end PaqBRC.SquareBatch77A2
