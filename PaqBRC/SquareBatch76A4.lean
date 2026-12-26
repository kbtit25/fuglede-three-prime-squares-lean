module

public import PaqBRC.SquareBatch75B10

@[expose] public section

/-!
# 三平方 batch76 线 A4：note-220 prime-square-divisibility 分支

目标核心（`SquareBatch11C`，原签名逐字不改）：
`TilesOfSqDvd22011`，并处理 `TilesOfBigCube22011` 中
A1 regular-grid 之外的剩余部分。纸稿 note-220 §§1–5
（§§3–4 网格完成、§5 二元例外），依赖 note-214–219/222；
复用 75B4（网格 X 侧）、75B10（comparer/swap13）、
66C1（§1 二分 `sq_dvd_or_regularGrid220_of_original'`、
§5 带符号矩）、65C1/64C1/63B3 接收器。

路线（actual cyclic residual / original graph counts，
不用 virtual subspace cardinal）：§1 二分经轴置换搬运到
最大轴 `D`：`D² ∣ N ∨ RegularGrid220`。`TilesOfSqDvd22011`
八案中除 §5 二元形（`p=2,r<q,N=rq²` 与镜像）外，
`D² ∣ N` 支均与立方界/整除矛盾，只剩正则网格；
网格经单射层/非单射层二分归两网格核心11
（A2/A3 接口，文末登记精确形）。`TilesOfBigCube22011`
同理：网格支或归网格核心、或 `q ∣ k` 归
`TilesOfSqDvd22011`；`D² ∣ N` 支全奇不可能，
二元时化为 §5 精确形 `N = D²F`（`E=2`）。
§5 入射/shear 本体与网格核心本体不在本文件冒充闭合，
最小卡点文末精确登记。无新 supply Prop、无新定义冒充、
无 sorry/新公理；不改历史定义。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76A4

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 轴置换搬运（rotate / rotate2）

66C1 §1 二分以中间轴 `q` 为比较轴（`p < q`、每立方
`< q`）。把最大轴搬到比较轴位置只需 `rotate`
（`q' = r`）与 `rotate2`（`q' = p`）两置换；
`swap13` 已在 75B10。本节补两置换的
low/top/cube/center/line/topMoment/FullPrim/
FullLowStar/残余分解搬运，均为 actual 点集搬运。 -/

theorem lowP_rotate (x : Sq p q r) :
    lowP (rotate x) = lowQ x := rfl

theorem lowQ_rotate (x : Sq p q r) :
    lowQ (rotate x) = lowR x := rfl

theorem lowR_rotate (x : Sq p q r) :
    lowR (rotate x) = lowP x := rfl

theorem topP_rotate (x : Sq p q r) :
    topP (rotate x) = topQ x := rfl

theorem topQ_rotate (x : Sq p q r) :
    topQ (rotate x) = topR x := rfl

theorem topR_rotate (x : Sq p q r) :
    topR (rotate x) = topP x := rfl

theorem lowP_rotate2 (x : Sq p q r) :
    lowP (rotate2 x) = lowR x := rfl

theorem lowQ_rotate2 (x : Sq p q r) :
    lowQ (rotate2 x) = lowP x := rfl

theorem lowR_rotate2 (x : Sq p q r) :
    lowR (rotate2 x) = lowQ x := rfl

theorem topP_rotate2 (x : Sq p q r) :
    topP (rotate2 x) = topR x := rfl

theorem topQ_rotate2 (x : Sq p q r) :
    topQ (rotate2 x) = topP x := rfl

theorem topR_rotate2 (x : Sq p q r) :
    topR (rotate2 x) = topQ x := rfl

/-- `rotate` 的逆是目标坐标的 `rotate2`。 -/
theorem rotate2_rotate (x : Sq p q r) :
    rotate2 (rotate x) = x := rfl

theorem rotate_rotate2 (x : Sq p q r) :
    rotate (rotate2 x) = x := rfl

theorem rotate_surjective :
    Function.Surjective (rotate (p := p) (q := q) (r := r)) :=
  fun y => ⟨rotate2 y, rotate_rotate2 y⟩

theorem rotate2_surjective :
    Function.Surjective (rotate2 (p := p) (q := q) (r := r)) :=
  fun y => ⟨rotate y, rotate2_rotate y⟩

/-- 立方沿 `rotate` 搬运：低位三元组轮换。 -/
theorem cube_rotate (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image rotate) b c a = (cube X a b c).image rotate := by
  ext y
  constructor
  · intro hy
    simp only [cube, mem_filter, mem_image] at hy
    obtain ⟨⟨x, hxX, rfl⟩, h1, h2, h3⟩ := hy
    exact mem_image.mpr ⟨x, mem_filter.mpr
      ⟨hxX, by rw [← lowR_rotate]; exact h3,
        by rw [← lowP_rotate]; exact h1,
        by rw [← lowQ_rotate]; exact h2⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [cube, mem_filter] at hx ⊢
    exact ⟨mem_image.mpr ⟨x, hx.1, rfl⟩,
      by rw [lowP_rotate]; exact hx.2.2.1,
      by rw [lowQ_rotate]; exact hx.2.2.2,
      by rw [lowR_rotate]; exact hx.2.1⟩

/-- 立方沿 `rotate2` 搬运。 -/
theorem cube_rotate2 (X : Finset (Sq p q r)) (a b c : ℕ) :
    cube (X.image rotate2) c a b =
      (cube X a b c).image rotate2 := by
  ext y
  constructor
  · intro hy
    simp only [cube, mem_filter, mem_image] at hy
    obtain ⟨⟨x, hxX, rfl⟩, h1, h2, h3⟩ := hy
    exact mem_image.mpr ⟨x, mem_filter.mpr
      ⟨hxX, by rw [← lowQ_rotate2]; exact h2,
        by rw [← lowR_rotate2]; exact h3,
        by rw [← lowP_rotate2]; exact h1⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [cube, mem_filter] at hx ⊢
    exact ⟨mem_image.mpr ⟨x, hx.1, rfl⟩,
      by rw [lowP_rotate2]; exact hx.2.2.2,
      by rw [lowQ_rotate2]; exact hx.2.1,
      by rw [lowR_rotate2]; exact hx.2.2.1⟩

theorem centerCube_rotate (Y : Finset (Sq p q r)) :
    centerCube (Y.image rotate) =
      (centerCube Y).image rotate := by
  unfold centerCube
  rw [cube_rotate]

theorem centerCube_rotate2 (Y : Finset (Sq p q r)) :
    centerCube (Y.image rotate2) =
      (centerCube Y).image rotate2 := by
  unfold centerCube
  rw [cube_rotate2]

/-- 顶线沿 `rotate` 搬运：p 线→r 线、q 线→p 线、r 线→q 线。 -/
theorem image_lineP_rotate (x : Sq p q r) :
    (lineP x).image rotate = lineR (rotate x) := by
  unfold lineP lineR
  rw [Finset.image_image]
  apply Finset.image_congr
  intro k _
  rfl

theorem image_lineQ_rotate (x : Sq p q r) :
    (lineQ x).image rotate = lineP (rotate x) := by
  unfold lineQ lineP
  rw [Finset.image_image]
  apply Finset.image_congr
  intro k _
  rfl

theorem image_lineR_rotate (x : Sq p q r) :
    (lineR x).image rotate = lineQ (rotate x) := by
  unfold lineR lineQ
  rw [Finset.image_image]
  apply Finset.image_congr
  intro k _
  rfl

theorem image_lineP_rotate2 (x : Sq p q r) :
    (lineP x).image rotate2 = lineQ (rotate2 x) := by
  unfold lineP lineQ
  rw [Finset.image_image]
  apply Finset.image_congr
  intro k _
  rfl

theorem image_lineQ_rotate2 (x : Sq p q r) :
    (lineQ x).image rotate2 = lineR (rotate2 x) := by
  unfold lineQ lineR
  rw [Finset.image_image]
  apply Finset.image_congr
  intro k _
  rfl

theorem image_lineR_rotate2 (x : Sq p q r) :
    (lineR x).image rotate2 = lineP (rotate2 x) := by
  unfold lineR lineP
  rw [Finset.image_image]
  apply Finset.image_congr
  intro k _
  rfl

/-- 顶线并沿 `rotate` 搬运。 -/
theorem lineUnion_image_rotate {S : Finset (Sq p q r)}
    (hS : LineUnion S) : LineUnion (S.image rotate) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := hS
  refine ⟨lines.image (Finset.image rotate), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
    rcases hline ℓ₀ hℓ₀ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inr (Or.inr ⟨rotate x, image_lineP_rotate x⟩)
    · exact Or.inl ⟨rotate x, image_lineQ_rotate x⟩
    · exact Or.inr (Or.inl ⟨rotate x, image_lineR_rotate x⟩)
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
    obtain ⟨ℓ₀', hℓ₀', rfl⟩ := mem_image.mp hℓ'
    have hne₀ : ℓ₀ ≠ ℓ₀' := fun h => hne (by rw [h])
    have hd := hdisj hℓ₀ hℓ₀' hne₀
    simp only [Function.onFun] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨b, hb, hb2⟩ := mem_image.mp hz'
    have hab : a = b := rotate_injective hb2.symm
    subst hab
    exact hd ha hb
  · simp [Finset.biUnion_image, Finset.image_biUnion]

/-- 顶线并沿 `rotate2` 搬运。 -/
theorem lineUnion_image_rotate2 {S : Finset (Sq p q r)}
    (hS : LineUnion S) : LineUnion (S.image rotate2) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := hS
  refine ⟨lines.image (Finset.image rotate2), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
    rcases hline ℓ₀ hℓ₀ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inr (Or.inl ⟨rotate2 x, image_lineP_rotate2 x⟩)
    · exact Or.inr (Or.inr ⟨rotate2 x, image_lineQ_rotate2 x⟩)
    · exact Or.inl ⟨rotate2 x, image_lineR_rotate2 x⟩
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := mem_image.mp hℓ
    obtain ⟨ℓ₀', hℓ₀', rfl⟩ := mem_image.mp hℓ'
    have hne₀ : ℓ₀ ≠ ℓ₀' := fun h => hne (by rw [h])
    have hd := hdisj hℓ₀ hℓ₀' hne₀
    simp only [Function.onFun] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨b, hb, hb2⟩ := mem_image.mp hz'
    have hab : a = b := rotate2_injective hb2.symm
    subst hab
    exact hd ha hb
  · simp [Finset.biUnion_image, Finset.image_biUnion]

/-- 无顶线沿 `rotate` 搬运：目标顶线拉回原顶线。 -/
theorem noTopLine_image_rotate {R : Finset (Sq p q r)}
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) :
    ∀ ℓ : Finset (Sq q r p), IsTopLine ℓ →
      ¬ ℓ ⊆ R.image rotate := by
  intro ℓ hℓ hsub
  rcases hℓ with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨x, rfl⟩ := rotate_surjective y
    rw [← image_lineQ_rotate] at hsub
    exact hfree (lineQ x) (Or.inr (Or.inl ⟨x, rfl⟩))
      ((Finset.image_subset_image_iff rotate_injective).mp hsub)
  · obtain ⟨x, rfl⟩ := rotate_surjective y
    rw [← image_lineR_rotate] at hsub
    exact hfree (lineR x) (Or.inr (Or.inr ⟨x, rfl⟩))
      ((Finset.image_subset_image_iff rotate_injective).mp hsub)
  · obtain ⟨x, rfl⟩ := rotate_surjective y
    rw [← image_lineP_rotate] at hsub
    exact hfree (lineP x) (Or.inl ⟨x, rfl⟩)
      ((Finset.image_subset_image_iff rotate_injective).mp hsub)

/-- 无顶线沿 `rotate2` 搬运。 -/
theorem noTopLine_image_rotate2 {R : Finset (Sq p q r)}
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) :
    ∀ ℓ : Finset (Sq r p q), IsTopLine ℓ →
      ¬ ℓ ⊆ R.image rotate2 := by
  intro ℓ hℓ hsub
  rcases hℓ with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨x, rfl⟩ := rotate2_surjective y
    rw [← image_lineR_rotate2] at hsub
    exact hfree (lineR x) (Or.inr (Or.inr ⟨x, rfl⟩))
      ((Finset.image_subset_image_iff rotate2_injective).mp
        hsub)
  · obtain ⟨x, rfl⟩ := rotate2_surjective y
    rw [← image_lineP_rotate2] at hsub
    exact hfree (lineP x) (Or.inl ⟨x, rfl⟩)
      ((Finset.image_subset_image_iff rotate2_injective).mp
        hsub)
  · obtain ⟨x, rfl⟩ := rotate2_surjective y
    rw [← image_lineQ_rotate2] at hsub
    exact hfree (lineQ x) (Or.inr (Or.inl ⟨x, rfl⟩))
      ((Finset.image_subset_image_iff rotate2_injective).mp
        hsub)

/-- 顶矩沿置换不变（因子轮换）。 -/
theorem topMoment_image_rotate (S : Finset (Sq p q r)) :
    topMoment (S.image rotate) = topMoment S := by
  unfold topMoment
  rw [sum_image (fun x _ y _ h => rotate_injective h)]
  exact sum_congr rfl fun x _ => by
    rw [topP_rotate, topQ_rotate, topR_rotate]; ring

theorem topMoment_image_rotate2 (S : Finset (Sq p q r)) :
    topMoment (S.image rotate2) = topMoment S := by
  unfold topMoment
  rw [sum_image (fun x _ y _ h => rotate2_injective h)]
  exact sum_congr rfl fun x _ => by
    rw [topP_rotate2, topQ_rotate2, topR_rotate2]; ring

theorem fullPrimPair_image_rotate {S : Finset (Sq p q r)}
    (hS : FullPrimPair S) : FullPrimPair (S.image rotate) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hS
  exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
    rotate x', mem_image.mpr ⟨x', hx', rfl⟩,
    by rw [lowP_rotate, lowP_rotate]; exact h2,
    by rw [lowQ_rotate, lowQ_rotate]; exact h3,
    by rw [lowR_rotate, lowR_rotate]; exact h1⟩

theorem fullPrimPair_image_rotate2 {S : Finset (Sq p q r)}
    (hS : FullPrimPair S) : FullPrimPair (S.image rotate2) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hS
  exact ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩,
    rotate2 x', mem_image.mpr ⟨x', hx', rfl⟩,
    by rw [lowP_rotate2, lowP_rotate2]; exact h3,
    by rw [lowQ_rotate2, lowQ_rotate2]; exact h1,
    by rw [lowR_rotate2, lowR_rotate2]; exact h2⟩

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
    obtain ⟨x, hx, h1, h2, h3⟩ := harmQ a ha ha0
    exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
      by rw [lowP_rotate]; exact h2,
      by rw [lowQ_rotate]; exact h3,
      by rw [lowR_rotate]; exact h1⟩
  · intro a ha ha0
    obtain ⟨x, hx, h1, h2, h3⟩ := harmR a ha ha0
    exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
      by rw [lowP_rotate]; exact h2,
      by rw [lowQ_rotate]; exact h3,
      by rw [lowR_rotate]; exact h1⟩
  · intro a ha ha0
    obtain ⟨x, hx, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨rotate x, mem_image.mpr ⟨x, hx, rfl⟩,
      by rw [lowP_rotate]; exact h2,
      by rw [lowQ_rotate]; exact h3,
      by rw [lowR_rotate]; exact h1⟩

theorem fullLowStar_image_rotate2 {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image rotate2) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rcases hstar x hx with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr (Or.inr ⟨by rw [lowQ_rotate2]; exact h1,
        by rw [lowR_rotate2]; exact h2⟩)
    · exact Or.inl ⟨by rw [lowP_rotate2]; exact h3,
        by rw [lowQ_rotate2]; exact h1⟩
    · exact Or.inr (Or.inl ⟨by rw [lowP_rotate2]; exact h3,
        by rw [lowR_rotate2]; exact h2⟩)
  · intro a ha ha0
    obtain ⟨x, hx, h1, h2, h3⟩ := harmR a ha ha0
    exact ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩,
      by rw [lowP_rotate2]; exact h3,
      by rw [lowQ_rotate2]; exact h1,
      by rw [lowR_rotate2]; exact h2⟩
  · intro a ha ha0
    obtain ⟨x, hx, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩,
      by rw [lowP_rotate2]; exact h3,
      by rw [lowQ_rotate2]; exact h1,
      by rw [lowR_rotate2]; exact h2⟩
  · intro a ha ha0
    obtain ⟨x, hx, h1, h2, h3⟩ := harmQ a ha ha0
    exact ⟨rotate2 x, mem_image.mpr ⟨x, hx, rfl⟩,
      by rw [lowP_rotate2]; exact h3,
      by rw [lowQ_rotate2]; exact h1,
      by rw [lowR_rotate2]; exact h2⟩

/-! ## 1. note-220 §1 二分：最大轴形

66C1 二分（比较轴 `q`、需 `p < q` 与每立方 `< q`）
经 `rotate`/`rotate2` 搬运到比较轴为 `r`/`p` 两形；
应用时取比较轴为最大轴 `D`，立方界
`cubeBound < D`（下条）供给每立方 `< D`。 -/

/-- 低位+顶位同 ⇒ q 坐标同（65C1 两轴版的 q 轴补）。 -/
theorem snd_fst_eq_of_lowQ_topQ {x y : Sq p q r}
    (h1 : lowQ x = lowQ y) (h2 : topQ x = topQ y) :
    x.2.1 = y.2.1 := by
  rw [coordQ_eq_cast x, coordQ_eq_cast y, h1, h2]

/-- 统一立方界严格小于最大素数轴（不同素数）。 -/
theorem cubeBound_lt_max (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SquareBatch7C.cubeBound p q r < max p (max q r) := by
  unfold SquareBatch7C.cubeBound
  have h2p := hp.two_le
  have h2q := hq.two_le
  have h2r := hr.two_le
  have h4p : p ≠ 4 := by
    rintro rfl; norm_num at hp
  have h4q : q ≠ 4 := by
    rintro rfl; norm_num at hq
  have h4r : r ≠ 4 := by
    rintro rfl; norm_num at hr
  omega

/-- **§1 二分（比较轴 q 原形）**：`p < q`、每立方 `< q`
⇒ `q² ∣ N ∨ RegularGrid220`（66C1 真消费）。 -/
theorem sq_dvd_or_grid_q (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : p < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hXne : X.Nonempty)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < q) :
    q ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, -, hRne⟩ :=
    hres
  exact SquareBatch66C1.sq_dvd_or_regularGrid220_of_original'
    hp hq hr hpq hpr hqr hpq' hs hX hY hXne hR hdisj hunion
    hline hfree hRne hcube

/-- **§1 二分（比较轴 r 形）**：`q < r`、每立方 `< r`
⇒ `r² ∣ N ∨ RegularGrid220`（`rotate` 搬运 66C1）。 -/
theorem sq_dvd_or_grid_r (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hqr' : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hXne : X.Nonempty)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < r) :
    r ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop,
    hRne⟩ := hres
  have h := SquareBatch66C1.sq_dvd_or_regularGrid220_of_original'
    (p := q) (q := r) (r := p) hq hr hp hqr (Ne.symm hpq)
    (Ne.symm hpr) hqr' (spectralPair_rotate hs)
    (fullPrimPair_image_rotate hX) (fullLowStar_image_rotate hY)
    (hXne.image rotate)
    (L := L.image rotate) (R := R.image rotate)
    (by rw [centerCube_rotate];
        exact Finset.image_subset_image hR)
    (by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro z hz hz'
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      obtain ⟨b, hb, hb2⟩ := mem_image.mp hz'
      have hab : a = b := rotate_injective hb2.symm
      subst hab
      exact hdisj ha hb)
    (by rw [← Finset.image_union, hunion, centerCube_rotate])
    (lineUnion_image_rotate hline)
    (noTopLine_image_rotate hfree) (hRne.image rotate)
    (fun a b c => by
      rw [cube_rotate, card_image_of_injOn rotate_injective.injOn]
      exact hcube c a b)
  rcases h with hdvd | ⟨k, hk, hgrid⟩
  · left
    rwa [card_image_of_injOn rotate_injective.injOn] at hdvd
  · right
    refine ⟨k, hk, fun a ha b hb c hc => ?_⟩
    have h1 := hgrid b hb c hc a ha
    rwa [cube_rotate, card_image_of_injOn rotate_injective.injOn]
      at h1

/-- **§1 二分（比较轴 p 形）**：`r < p`、每立方 `< p`
⇒ `p² ∣ N ∨ RegularGrid220`（`rotate2` 搬运 66C1）。 -/
theorem sq_dvd_or_grid_p (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrp' : r < p)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hXne : X.Nonempty)
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < p) :
    p ^ 2 ∣ X.card ∨ SquareBatch4C.RegularGrid220 p q r X := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop,
    hRne⟩ := hres
  have h := SquareBatch66C1.sq_dvd_or_regularGrid220_of_original'
    (p := r) (q := p) (r := q) hr hp hq (Ne.symm hpr)
    (Ne.symm hqr) hpq hrp' (spectralPair_rotate2 hs)
    (fullPrimPair_image_rotate2 hX)
    (fullLowStar_image_rotate2 hY)
    (hXne.image rotate2)
    (L := L.image rotate2) (R := R.image rotate2)
    (by rw [centerCube_rotate2];
        exact Finset.image_subset_image hR)
    (by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro z hz hz'
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      obtain ⟨b, hb, hb2⟩ := mem_image.mp hz'
      have hab : a = b := rotate2_injective hb2.symm
      subst hab
      exact hdisj ha hb)
    (by rw [← Finset.image_union, hunion, centerCube_rotate2])
    (lineUnion_image_rotate2 hline)
    (noTopLine_image_rotate2 hfree) (hRne.image rotate2)
    (fun a b c => by
      rw [cube_rotate2, card_image_of_injOn rotate2_injective.injOn]
      exact hcube b c a)
  rcases h with hdvd | ⟨k, hk, hgrid⟩
  · left
    rwa [card_image_of_injOn rotate2_injective.injOn] at hdvd
  · right
    refine ⟨k, hk, fun a ha b hb c hc => ?_⟩
    have h1 := hgrid c hc a ha b hb
    rwa [cube_rotate2, card_image_of_injOn rotate2_injective.injOn]
      at h1

/-! ## 2. 正则网格 ⇒ 双岸铺砌（归两网格核心11）

220 §§2–4：网格 `k` 点/立方。单射层（每 `lowQ` 切片
`topQ` 恒定）时纯顶-free 给立方内 `topP/topR` 单射
（同顶 p、q 而顶 r 不同即纯顶 r 比较，余类推），
故 `k ≤ min p r`，归单射层核心；非单射层归非单射层
核心。两核心为 A2/A3 接口（显式假设传入，不打包
supply）；`k = 1` 的 X 侧用 75B4 free-top 补集。
整除对条件 `¬(p∣k∧q∣k)` 等由各应用案算术供给。 -/

/-- **网格归约**：正则网格 + 两网格核心11 ⇒ 双岸铺砌。 -/
theorem tiles_of_regularGrid_of_cores
    (hinjCore : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninjCore :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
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
    {k : ℕ} (hk : 0 < k)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    (hd1 : ¬ (p ∣ k ∧ q ∣ k)) (hd2 : ¬ (p ∣ k ∧ r ∣ k))
    (hd3 : ¬ (q ∣ k ∧ r ∣ k))
    (hkB : k ≤ SquareBatch7C.cubeBound p q r) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  classical
  have hN : X.card = k * (p * q * r) :=
    SquareBatch75B4.card_of_cube_card_const hgrid
  have hresData : SquareBatch9C.ResidualData p q r X Y :=
    SquareBatch9C.residualData_of_residual hp hq hr hpq hpr hqr
      hs hX hres
  have hodd : SquareBatch10C.OddProdDvd p q r X :=
    SquareBatch10C.oddProdDvd_of_residual hp hq hr hpq hpr hqr
      hresData
  have hboundData : SquareBatch11C.CubeBoundData11 p q r X :=
    SquareBatch11C.cubeBoundData11_of_hyps hp hq hr hpq hpr hqr
      hs hY hnoP hnoQ hnoR
  have hslice := SquareBatch11C.slice_cards_of_grid hp hq hr hgrid
  have htableTotal := SquareBatch11C.sum_tableW_total hp hq hr
    (X := X)
  have hsumW : ∀ a < p, ∀ b < q, ∀ c < r,
      ∑ j ∈ range q, SquareBatch5C.tableW X b j a c = (k : ℤ) :=
    fun a ha b hb c hc => by
      rw [SquareBatch10C.sum_tableW_eq_cube_card hq a b c,
        hgrid a ha b hb c hc]
  have hk_dvd : k ∣ X.card := hN ▸ dvd_mul_right k _
  have hpqr_dvd : p * q * r ∣ X.card := hN ▸ dvd_mul_left _ _
  by_cases hinjLayer : ∀ b < q, ∃ j < q, ∀ a < p, ∀ c < r,
      SquareBatch5C.tableW X b j a c = (cube X a b c).card
  · -- 单射层支：结构导出 + 单射层核心
    have htopQconst : ∀ a < p, ∀ b < q, ∀ c < r,
        ∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
        topQ x = topQ x' := by
      intro a ha b hb c hc x hx x' hx'
      obtain ⟨j, -, hW⟩ := hinjLayer b hb
      rw [SquareBatch75B10.topQ_eq_of_tableW (hW a ha c hc) hx,
        SquareBatch75B10.topQ_eq_of_tableW (hW a ha c hc) hx']
    have hstruct : ∀ a b c : ℕ,
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topP x ≠ topP x') ∧
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
          topR x ≠ topR x') ∧
        (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c,
          topQ x = topQ x') := by
      intro a b c
      by_cases hlt : a < p ∧ b < q ∧ c < r
      · obtain ⟨ha, hb, hc⟩ := hlt
        have hlow : ∀ x ∈ cube X a b c,
            lowP x = a ∧ lowQ x = b ∧ lowR x = c :=
          fun x hx => (mem_filter.mp hx).2
        have hxX : ∀ x ∈ cube X a b c, x ∈ X :=
          fun x hx => (mem_filter.mp hx).1
        have htopQeq : ∀ x ∈ cube X a b c,
            ∀ x' ∈ cube X a b c, topQ x = topQ x' :=
          fun x hx x' hx' =>
            htopQconst a ha b hb c hc x hx x' hx'
        refine ⟨?_, ?_, htopQeq⟩
        · intro x hx x' hx' hne htopP
          apply hne
          have htopR : topR x = topR x' := by
            by_contra htopR
            exact hnoR ⟨x, hxX x hx, x', hxX x' hx',
              SquareBatch65C1.fst_eq_of_lowP_topP
                (by rw [(hlow x hx).1, (hlow x' hx').1]) htopP,
              snd_fst_eq_of_lowQ_topQ
                (by rw [(hlow x hx).2.1, (hlow x' hx').2.1])
                (htopQeq x hx x' hx'),
              by rw [(hlow x hx).2.2, (hlow x' hx').2.2],
              htopR⟩
          exact eq_of_low_top
            (by rw [(hlow x hx).1, (hlow x' hx').1]) htopP
            (by rw [(hlow x hx).2.1, (hlow x' hx').2.1])
            (htopQeq x hx x' hx')
            (by rw [(hlow x hx).2.2, (hlow x' hx').2.2]) htopR
        · intro x hx x' hx' hne htopR
          apply hne
          have htopP : topP x = topP x' := by
            by_contra htopP
            exact hnoP ⟨x, hxX x hx, x', hxX x' hx',
              Prod.ext
                (snd_fst_eq_of_lowQ_topQ
                  (by rw [(hlow x hx).2.1, (hlow x' hx').2.1])
                  (htopQeq x hx x' hx'))
                (SquareBatch65C1.snd_snd_eq_of_lowR_topR
                  (by rw [(hlow x hx).2.2, (hlow x' hx').2.2])
                  htopR),
              by rw [(hlow x hx).1, (hlow x' hx').1], htopP⟩
          exact eq_of_low_top
            (by rw [(hlow x hx).1, (hlow x' hx').1]) htopP
            (by rw [(hlow x hx).2.1, (hlow x' hx').2.1])
            (htopQeq x hx x' hx')
            (by rw [(hlow x hx).2.2, (hlow x' hx').2.2]) htopR
      · have hempty : cube X a b c = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hx
          exact hlt ⟨h1 ▸ lowP_lt hp.pos x, h2 ▸ lowQ_lt hq.pos x,
            h3 ▸ lowR_lt hr.pos x⟩
        rw [hempty]
        exact ⟨fun x hx => absurd hx (notMem_empty x),
          fun x hx => absurd hx (notMem_empty x),
          fun x hx => absurd hx (notMem_empty x)⟩
    have hklep : k ≤ p := by
      have himg : ((cube X 0 0 0).image topP).card = k := by
        rw [card_image_of_injOn
          (SquareBatch11C.injOn_of_pairwise_ne
            (hstruct 0 0 0).1),
          hgrid 0 hp.pos 0 hq.pos 0 hr.pos]
      have hsub : (cube X 0 0 0).image topP ⊆ range p := by
        intro t ht
        obtain ⟨x, -, rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (topP_lt hp.pos x)
      calc k = ((cube X 0 0 0).image topP).card := himg.symm
        _ ≤ (range p).card := card_le_card hsub
        _ = p := card_range p
    have hkler : k ≤ r := by
      have himg : ((cube X 0 0 0).image topR).card = k := by
        rw [card_image_of_injOn
          (SquareBatch11C.injOn_of_pairwise_ne
            (hstruct 0 0 0).2.1),
          hgrid 0 hp.pos 0 hq.pos 0 hr.pos]
      have hsub : (cube X 0 0 0).image topR ⊆ range r := by
        intro t ht
        obtain ⟨x, -, rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (topR_lt hr.pos x)
      calc k = ((cube X 0 0 0).image topR).card := himg.symm
        _ ≤ (range r).card := card_le_card hsub
        _ = r := card_range r
    have hkmin : k ≤ min p r := le_min hklep hkler
    have hsurjP : k = p → ∀ a < p, ∀ b < q, ∀ c < r,
        ∀ t < p, ∃ x ∈ cube X a b c, topP x = t := by
      intro hkp a ha b hb c hc t ht
      have himg : ((cube X a b c).image topP).card = p := by
        rw [card_image_of_injOn
          (SquareBatch11C.injOn_of_pairwise_ne
            (hstruct a b c).1), hgrid a ha b hb c hc, hkp]
      have hsub : (cube X a b c).image topP ⊆ range p := by
        intro s hs
        obtain ⟨x, -, rfl⟩ := mem_image.mp hs
        exact mem_range.mpr (topP_lt hp.pos x)
      have heq : (cube X a b c).image topP = range p :=
        eq_of_subset_of_card_le hsub (by rw [himg, card_range])
      have htmem : t ∈ (cube X a b c).image topP := by
        rw [heq]; exact mem_range.mpr ht
      obtain ⟨x, hx, hxt⟩ := mem_image.mp htmem
      exact ⟨x, hx, hxt⟩
    have hsurjR : k = r → ∀ a < p, ∀ b < q, ∀ c < r,
        ∀ t < r, ∃ x ∈ cube X a b c, topR x = t := by
      intro hkr a ha b hb c hc t ht
      have himg : ((cube X a b c).image topR).card = r := by
        rw [card_image_of_injOn
          (SquareBatch11C.injOn_of_pairwise_ne
            (hstruct a b c).2.1), hgrid a ha b hb c hc, hkr]
      have hsub : (cube X a b c).image topR ⊆ range r := by
        intro s hs
        obtain ⟨x, -, rfl⟩ := mem_image.mp hs
        exact mem_range.mpr (topR_lt hr.pos x)
      have heq : (cube X a b c).image topR = range r :=
        eq_of_subset_of_card_le hsub (by rw [himg, card_range])
      have htmem : t ∈ (cube X a b c).image topR := by
        rw [heq]; exact mem_range.mpr ht
      obtain ⟨x, hx, hxt⟩ := mem_image.mp htmem
      exact ⟨x, hx, hxt⟩
    have hcore := hinjCore hp hq hr hpq hpr hqr hs hX hY hnoP
      hnoQ hnoR hres k hk hgrid hd1 hd2 hd3 hinjLayer hkmin hN
      hstruct hsurjP hsurjR
      ⟨hresData,
        by
          by_cases hk1 : k = 1
          · exact Or.inl hk1
          by_cases hkp : k = p
          · exact Or.inr (Or.inl hkp)
          by_cases hkr : k = r
          · exact Or.inr (Or.inr (Or.inl hkr))
          right; right; right
          have hklt : k < min p r := by
            rcases min_choice p r with hmin | hmin <;> omega
          omega,
        fun a ha b hb c hc => ⟨by
          rw [card_image_of_injOn
            (SquareBatch11C.injOn_of_pairwise_ne
              (hstruct a b c).1), hgrid a ha b hb c hc],
          by
          rw [card_image_of_injOn
            (SquareBatch11C.injOn_of_pairwise_ne
              (hstruct a b c).2.1), hgrid a ha b hb c hc]⟩⟩
      ⟨⟨hodd, hk_dvd, hpqr_dvd,
          fun b hb => by
            obtain ⟨j, hj, hW⟩ := hinjLayer b hb
            exact ⟨j, hj, fun a ha c hc x hx =>
              SquareBatch75B10.topQ_eq_of_tableW (hW a ha c hc)
                hx⟩,
          hsumW⟩,
        hboundData, hslice, htableTotal,
        ⟨fun b => if hb : b < q then
            Classical.choose (hinjLayer b hb) else 0,
          fun b hb => by
            simp only [dif_pos hb]
            obtain ⟨hj, hW⟩ :=
              Classical.choose_spec (hinjLayer b hb)
            exact ⟨hj, fun a ha c hc x hx =>
              SquareBatch75B10.topQ_eq_of_tableW (hW a ha c hc)
                hx⟩⟩,
        fun h => le_antisymm hklep (Nat.le_of_dvd hk h),
        fun h => le_antisymm hkler (Nat.le_of_dvd hk h)⟩
    by_cases hk1 : k = 1
    · exact ⟨SquareBatch75B4.tilesG_of_cube_card_one
        (fun a ha b hb c hc => by
          rw [hgrid a ha b hb c hc, hk1]), hcore.1 hk1⟩
    · exact hcore.2 (by omega)
  · -- 非单射层支
    have hwit : ∃ b < q, ∀ j < q, ∃ a < p, ∃ c < r,
        SquareBatch5C.tableW X b j a c ≠ (cube X a b c).card := by
      have h := hinjLayer
      push_neg at h
      obtain ⟨b, hb, hj⟩ := h
      exact ⟨b, hb, fun j hjj => by
        obtain ⟨a, ha, c, hc, hne⟩ := hj j hjj
        exact ⟨a, ha, c, hc, hne⟩⟩
    have hcore := hnoninjCore hp hq hr hpq hpr hqr hs hX hY hnoP
      hnoQ hnoR hres k hk hgrid hd1 hd2 hd3 hinjLayer hwit hN
      hkB
      ⟨hresData, by
        obtain ⟨b, hb, hj⟩ := hwit
        refine ⟨b, hb, fun j hjj => ?_⟩
        obtain ⟨a, ha, c, hc, hne⟩ := hj j hjj
        exact ⟨a, ha, c, hc, by
          rw [hgrid a ha b hb c hc] at hne
          exact_mod_cast hne⟩⟩
      ⟨⟨hodd, hk_dvd, hpqr_dvd, by
          obtain ⟨b, hb, hj⟩ := hwit
          refine ⟨b, hb, fun j hjj => ?_⟩
          obtain ⟨a, ha, c, hc, hne⟩ := hj j hjj
          refine ⟨a, ha, c, hc, ?_⟩
          have hle : SquareBatch5C.tableW X b j a c ≤ (k : ℤ) := by
            unfold SquareBatch5C.tableW
            rw [← hgrid a ha b hb c hc]
            exact_mod_cast card_filter_le _ _
          have hne' : SquareBatch5C.tableW X b j a c ≠ (k : ℤ) := by
            rw [hgrid a ha b hb c hc] at hne
            exact_mod_cast hne
          exact lt_of_le_of_ne hle hne',
          hsumW⟩,
        hboundData, hslice, htableTotal,
        fun a ha b hb c hc => by
          by_contra hcon
          push_neg at hcon
          have hsum := hsumW a ha b hb c hc
          have hnonpos : ∑ j ∈ range q,
              SquareBatch5C.tableW X b j a c ≤ 0 :=
            sum_nonpos (fun j hj =>
              hcon j (mem_range.mp hj))
          have hk' : (0 : ℤ) < k := by exact_mod_cast hk
          omega⟩
    by_cases hk1 : k = 1
    · exact ⟨SquareBatch75B4.tilesG_of_cube_card_one
        (fun a ha b hb c hc => by
          rw [hgrid a ha b hb c hc, hk1]), hcore.1 hk1⟩
    · exact hcore.2 (by omega)

/-! ## 3. `TilesOfSqDvd22011` 八案归约

原核心假设逐字展开（不改签名）：`q² ∣ N` + 八案析取。
除 §5 二元形两案（`p=2,r<q` 与镜像，`t=1` 精确化
`N = rq²` / `N = pq²`）外，每案经最大轴二分：
`D² ∣ N` 支与整除+立方界矛盾，网格支归 §2。
结论析取右支即 §5 最小残余（文末登记接口）。 -/

/-- 不同素数互不整除。 -/
theorem prime_not_dvd_prime {u v : ℕ} (hu : u.Prime)
    (hv : v.Prime) (huv : u ≠ v) : ¬ u ∣ v :=
  fun h => huv ((Nat.prime_dvd_prime_iff_eq hu hv).mp h)

set_option maxHeartbeats 1600000 in
/-- **`TilesOfSqDvd22011` 归约**：两网格核心11 +
原核心全部假设 ⇒ 双岸铺砌，或 §5 二元精确形
（`p=2,r<q,N=rq²` / `r=2,p<q,N=pq²`）。 -/
theorem tiles_of_sqDvd_of_cores
    (hinjCore : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninjCore :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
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
    (hqdvd : q ^ 2 ∣ X.card)
    (hnotlarge : ¬ (5 ≤ q ∧ p < q ∧ r < q ∧ p ≠ 2 ∧ r ≠ 2))
    (hpdvd : p ≠ 2 → p ∣ X.card) (hrdvd : r ≠ 2 → r ∣ X.card)
    (hbound : X.card ≤
      SquareBatch7C.cubeBound p q r * (p * q * r))
    (hcase : (q = 2 ∨ q = 3 ∨
      (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ q < p ∧ q < r ∧
        p * r * q ^ 2 ∣ X.card) ∨
      (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ ((p < q ∧ q < r) ∨
        (r < q ∧ q < p)) ∧ X.card = p * r * q ^ 2 ∧
        ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = q) ∨
      (5 ≤ q ∧ p = 2 ∧ r < q ∧ ∃ t : ℕ, X.card = r * q ^ 2 * t ∧
        q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
      (5 ≤ q ∧ r = 2 ∧ p < q ∧ ∃ t : ℕ, X.card = p * q ^ 2 * t ∧
        q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
      (5 ≤ q ∧ p = 2 ∧ q < r ∧ ∃ t : ℕ, t ≤ 2 ∧
        X.card = r * q ^ 2 * t ∧
        (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
          (cube X a b c).card = q)) ∨
      (5 ≤ q ∧ r = 2 ∧ q < p ∧ ∃ t : ℕ, t ≤ 2 ∧
        X.card = p * q ^ 2 * t ∧
        (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
          (cube X a b c).card = q))))
    (hdata9 : SquareBatch9C.ResidualData p q r X Y ∧
      (q = 2 → p * r * 4 ∣ X.card) ∧
      (∀ t : ℕ, X.card = r * q ^ 2 * t → 0 < t) ∧
      (∀ t : ℕ, X.card = p * q ^ 2 * t → 0 < t))
    (hextra : SquareBatch11C.TilesOfSqDvd220Extra11 p q r X Y) :
    (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      (p = 2 ∧ r < q ∧ X.card = r * q ^ 2) ∨
      (r = 2 ∧ p < q ∧ X.card = p * q ^ 2) := by
  classical
  obtain ⟨hextra10, hboundData, -, -, -⟩ := hextra
  obtain ⟨hodd, hprq2, hrq2, hpq2, hq2le⟩ := hextra10
  have hNpos : 0 < X.card := lt_of_lt_of_le (pow_pos hq.pos 2) hq2le
  have hXne : X.Nonempty := Finset.card_pos.mp hNpos
  have hBlt : SquareBatch7C.cubeBound p q r <
      max p (max q r) :=
    cubeBound_lt_max hp hq hr hpq hpr hqr
  have hcube_le_B : ∀ a b c, (cube X a b c).card ≤
      SquareBatch7C.cubeBound p q r := hboundData
  -- 网格支统一入口
  have hgridTiles : ∀ {k : ℕ}, 0 < k →
      (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) →
      ¬ (p ∣ k ∧ q ∣ k) → ¬ (p ∣ k ∧ r ∣ k) →
      ¬ (q ∣ k ∧ r ∣ k) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
    intro k hk hgrid hd1 hd2 hd3
    refine tiles_of_regularGrid_of_cores hinjCore hnoninjCore
      hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hk
      hgrid hd1 hd2 hd3 ?_
    have h1 := hcube_le_B 0 0 0
    rwa [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h1
  -- 立方 < 最大轴
  have hcube_lt_max : ∀ a b c, (cube X a b c).card <
      max p (max q r) :=
    fun a b c => lt_of_le_of_lt (hcube_le_B a b c) hBlt
  rcases hcase with hq2 | hq3 |
    ⟨hq5, hp2, hr2, hqp, hqr', hprq2dvd⟩ |
    ⟨hq5, hp2, hr2, hmid, hNform, hgridq⟩ |
    ⟨hq5, hp2, hrq, t, hNform, htbound⟩ |
    ⟨hq5, hr2, hpq', t, hNform, htbound⟩ |
    ⟨hq5, hp2, hqr', t, ht2, hNform, -⟩ |
    ⟨hq5, hr2, hqp, t, ht2, hNform, -⟩
  · -- 案1：q = 2
    subst hq2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hr3 : 3 ≤ r := by
      have := hr.two_le
      omega
    have h4pr : p * r * 4 ∣ X.card := hdata9.2.1 rfl
    have hBupper : SquareBatch7C.cubeBound p 2 r ≤
        max 4 (min p r) := by
      unfold SquareBatch7C.cubeBound
      omega
    -- 网格支公共算术：k 偶、p ∤ k、r ∤ k
    have hgrid_case : ∀ {k : ℕ}, 0 < k →
        (∀ a < p, ∀ b < 2, ∀ c < r, (cube X a b c).card = k) →
        SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
      intro k hk hgrid
      have hNk : X.card = k * (p * 2 * r) :=
        SquareBatch75B4.card_of_cube_card_const hgrid
      obtain ⟨t, ht⟩ := h4pr
      have hk2t : k = 2 * t := by
        have h1 : 2 * k * (p * r) = 4 * t * (p * r) := by
          ring_nf
          ring_nf at hNk ht
          linarith
        have h2 := Nat.eq_of_mul_eq_mul_right
          (mul_pos hp.pos hr.pos) h1
        omega
      have htpos : 0 < t := by omega
      have hkB : k ≤ SquareBatch7C.cubeBound p 2 r := by
        have h1 := hcube_le_B 0 0 0
        rwa [hgrid 0 hp.pos 0 (by norm_num) 0 hr.pos] at h1
      have hp_not_dvd : ¬ p ∣ k := by
        intro hdvd
        rw [hk2t] at hdvd
        rcases (hp.dvd_mul.mp hdvd) with h | h
        · have := Nat.le_of_dvd (by norm_num) h
          omega
        · have hple : p ≤ t := Nat.le_of_dvd htpos h
          omega
      have hr_not_dvd : ¬ r ∣ k := by
        intro hdvd
        rw [hk2t] at hdvd
        rcases (hr.dvd_mul.mp hdvd) with h | h
        · have := Nat.le_of_dvd (by norm_num) h
          omega
        · have hrle : r ≤ t := Nat.le_of_dvd htpos h
          have hBlt' : SquareBatch7C.cubeBound p 2 r <
              max p r := by
            have h := hBlt
            omega
          omega
      exact hgridTiles hk hgrid
        (fun h => hp_not_dvd h.1) (fun h => hp_not_dvd h.1)
        (fun h => hr_not_dvd h.2)
    rcases lt_or_gt_of_ne hpr with hlt | hlt
    · rcases sq_dvd_or_grid_r hp hq hr hpq hpr hqr
          (by omega) hs hX hY hXne hres
          (fun a b c => by
            have h := hcube_lt_max a b c
            omega) with hdvd | ⟨k, hk, hgrid⟩
      · exfalso
        obtain ⟨t, ht⟩ := h4pr
        obtain ⟨s, hs'⟩ := hdvd
        have hrt : r ∣ t := by
          have h1 : r ∣ 4 * p * t := by
            refine ⟨s, ?_⟩
            have h2 : p * r * 4 * t = r ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hr.pos]
          rcases (hr.dvd_mul.mp h1) with h | h
          · rcases (hr.dvd_mul.mp h) with h' | h'
            · have hrle : r ≤ 4 := Nat.le_of_dvd (by norm_num) h'
              have hr4 : r ≠ 4 := by
                rintro rfl; norm_num at hr
              have : r = 3 := by omega
              subst this
              norm_num at h'
            · exact absurd h' (prime_not_dvd_prime hr hp
                (Ne.symm hpr))
          · exact h
        obtain ⟨t', rfl⟩ := hrt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp at ht
          obtain ⟨x, hx⟩ := hXne
          rw [ht] at hx
          exact notMem_empty x hx
        have hBlt' : SquareBatch7C.cubeBound p 2 r < r := by
          have h := hBlt
          rw [max_eq_right (by omega : 2 ≤ r),
            max_eq_right hlt.le] at h
          exact h
        have hmul := mul_lt_mul_of_pos_right hBlt'
          (show 0 < p * 2 * r from mul_pos (mul_pos hp.pos (by norm_num)) hr.pos)
        nlinarith [hbound, ht, hmul, hp.pos, hr.pos, ht'pos,
          mul_pos hp.pos hr.pos]
      · exact Or.inl (hgrid_case hk hgrid)
    · rcases sq_dvd_or_grid_p hp hq hr hpq hpr hqr hlt
          hs hX hY hXne hres
          (fun a b c => by
            have h := hcube_lt_max a b c
            omega) with hdvd | ⟨k, hk, hgrid⟩
      · exfalso
        obtain ⟨t, ht⟩ := h4pr
        obtain ⟨s, hs'⟩ := hdvd
        have hpt : p ∣ t := by
          have h1 : p ∣ 4 * r * t := by
            refine ⟨s, ?_⟩
            have h2 : p * r * 4 * t = p ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hp.pos]
          rcases (hp.dvd_mul.mp h1) with h | h
          · rcases (hp.dvd_mul.mp h) with h' | h'
            · have hple : p ≤ 4 := Nat.le_of_dvd (by norm_num) h'
              have hp4 : p ≠ 4 := by
                rintro rfl; norm_num at hp
              have : p = 3 := by omega
              subst this
              norm_num at h'
            · exact absurd h' (prime_not_dvd_prime hp hr hpr)
          · exact h
        obtain ⟨t', rfl⟩ := hpt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp at ht
          obtain ⟨x, hx⟩ := hXne
          rw [ht] at hx
          exact notMem_empty x hx
        have hBlt' : SquareBatch7C.cubeBound p 2 r < p := by
          have h := hBlt
          rw [max_eq_right (by omega : 2 ≤ r),
            max_eq_left hlt.le] at h
          exact h
        have hmul := mul_lt_mul_of_pos_right hBlt'
          (show 0 < p * 2 * r from mul_pos (mul_pos hp.pos (by norm_num)) hr.pos)
        nlinarith [hbound, ht, hmul, hp.pos, hr.pos, ht'pos,
          mul_pos hp.pos hr.pos]
      · exact Or.inl (hgrid_case hk hgrid)
  · -- 案2：q = 3
    subst hq3
    by_cases hp2 : p = 2
    · subst hp2
      have hr5 : 5 ≤ r := by
        have h1 := hr.two_le
        have h2 : r ≠ 2 := Ne.symm hpr
        have h3 : r ≠ 3 := Ne.symm hqr
        have h4 : r ≠ 4 := by
          rintro rfl; norm_num at hr
        omega
      have hB4 : SquareBatch7C.cubeBound 2 3 r ≤ 4 := by
        unfold SquareBatch7C.cubeBound
        omega
      rcases sq_dvd_or_grid_r hp hq hr hpq hpr hqr
          (by omega) hs hX hY hXne hres
          (fun a b c => by
            have h := hcube_lt_max a b c
            rw [max_eq_right (by omega : 3 ≤ r),
              max_eq_right (by omega : 2 ≤ r)] at h
            exact h) with hdvd | ⟨k, hk, hgrid⟩
      · exfalso
        obtain ⟨t, ht⟩ := hrq2 rfl
        obtain ⟨s, hs'⟩ := hdvd
        have hrt : r ∣ t := by
          have h1 : r ∣ 9 * t := by
            refine ⟨s, ?_⟩
            have h2 : r * 3 ^ 2 * t = r ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hr.pos]
          rcases (hr.dvd_mul.mp h1) with h | h
          · have h3 : r ∣ 3 :=
              hr.dvd_of_dvd_pow (n := 2) (by exact h)
            exact absurd h3 (prime_not_dvd_prime hr (by norm_num)
              (by omega))
          · exact h
        obtain ⟨t', rfl⟩ := hrt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp at ht
          obtain ⟨x, hx⟩ := hXne
          rw [ht] at hx
          exact notMem_empty x hx
        nlinarith [hbound, ht, hB4, hr5, ht'pos,
          mul_pos hr.pos hr.pos]
      · refine Or.inl ?_
        have hNk : X.card = k * (2 * 3 * r) :=
          SquareBatch75B4.card_of_cube_card_const hgrid
        obtain ⟨t, ht⟩ := hrq2 rfl
        have h3k : 3 ∣ k := by
          have h1 : 2 * k * (3 * r) = 3 * t * (3 * r) := by
            ring_nf
            ring_nf at hNk ht
            linarith
          have h2 := Nat.eq_of_mul_eq_mul_right
            (mul_pos (by norm_num) hr.pos) h1
          have h3 : (3 : ℕ) ∣ 2 * k := ⟨t, by omega⟩
          rcases ((by norm_num : Nat.Prime 3).dvd_mul.mp h3)
            with h | h
          · norm_num at h
          · exact h
        have hkB : k ≤ 4 := by
          have h1 := hcube_le_B 0 0 0
          rw [hgrid 0 (by norm_num) 0 (by norm_num) 0 hr.pos]
            at h1
          omega
        obtain ⟨u, hu⟩ := h3k
        have hk3 : k = 3 := by omega
        subst hk3
        exact hgridTiles (by norm_num) hgrid
          (by decide) (fun h => by norm_num at h)
          (fun h => prime_not_dvd_prime hr (by norm_num)
            (by omega) h.2)
    · by_cases hr2 : r = 2
      · subst hr2
        have hp5 : 5 ≤ p := by
          have h1 := hp.two_le
          have h3 : p ≠ 3 := hpq
          have h4 : p ≠ 4 := by
            rintro rfl; norm_num at hp
          omega
        have hB4 : SquareBatch7C.cubeBound p 3 2 ≤ 4 := by
          unfold SquareBatch7C.cubeBound
          omega
        rcases sq_dvd_or_grid_p hp hq hr hpq hpr hqr
            (by omega) hs hX hY hXne hres
            (fun a b c => by
              have h := hcube_lt_max a b c
              rw [max_eq_left (by omega : 2 ≤ 3),
                max_eq_left (by omega : 3 ≤ p)] at h
              exact h) with hdvd | ⟨k, hk, hgrid⟩
        · exfalso
          obtain ⟨t, ht⟩ := hpq2 rfl
          obtain ⟨s, hs'⟩ := hdvd
          have hpt : p ∣ t := by
            have h1 : p ∣ 9 * t := by
              refine ⟨s, ?_⟩
              have h2 : p * 3 ^ 2 * t = p ^ 2 * s := by
                rw [← ht, hs']
              nlinarith [h2, hp.pos]
            rcases (hp.dvd_mul.mp h1) with h | h
            · have h3 : p ∣ 3 :=
                hp.dvd_of_dvd_pow (n := 2) (by exact h)
              exact absurd h3 (prime_not_dvd_prime hp (by norm_num)
                hpq)
            · exact h
          obtain ⟨t', rfl⟩ := hpt
          have ht'pos : 0 < t' := by
            by_contra hcon
            push Not at hcon
            have ht0 : t' = 0 := by omega
            subst ht0
            simp at ht
            obtain ⟨x, hx⟩ := hXne
            rw [ht] at hx
            exact notMem_empty x hx
          nlinarith [hbound, ht, hB4, hp5, ht'pos,
            mul_pos hp.pos hp.pos]
        · refine Or.inl ?_
          have hNk : X.card = k * (p * 3 * 2) :=
            SquareBatch75B4.card_of_cube_card_const hgrid
          obtain ⟨t, ht⟩ := hpq2 rfl
          have h3k : 3 ∣ k := by
            have h1 : 2 * k * (3 * p) = 3 * t * (3 * p) := by
              ring_nf
              ring_nf at hNk ht
              linarith
            have h2 := Nat.eq_of_mul_eq_mul_right
              (mul_pos (by norm_num) hp.pos) h1
            have h3 : (3 : ℕ) ∣ 2 * k := ⟨t, by omega⟩
            rcases ((by norm_num : Nat.Prime 3).dvd_mul.mp h3)
              with h | h
            · norm_num at h
            · exact h
          have hkB : k ≤ 4 := by
            have h1 := hcube_le_B 0 0 0
            rw [hgrid 0 hp.pos 0 (by norm_num) 0 (by norm_num)]
              at h1
            omega
          obtain ⟨u, hu⟩ := h3k
          have hk3 : k = 3 := by omega
          subst hk3
          exact hgridTiles (by norm_num) hgrid
            (fun h => prime_not_dvd_prime hp (by norm_num) hpq
              h.1) (fun h => by norm_num at h) (by decide)
      · -- q=3、p,r 皆奇
        have hp5 : 5 ≤ p := by
          have h1 := hp.two_le
          have h4 : p ≠ 4 := by
            rintro rfl; norm_num at hp
          omega
        have hr5 : 5 ≤ r := by
          have h1 := hr.two_le
          have h3 : r ≠ 3 := Ne.symm hqr
          have h4 : r ≠ 4 := by
            rintro rfl; norm_num at hr
          omega
        have h9pr : p * r * 3 ^ 2 ∣ X.card := hprq2 hp2 hr2
        have hBupper : SquareBatch7C.cubeBound p 3 r ≤
            min p r := by
          unfold SquareBatch7C.cubeBound
          omega
        have hgrid_case : ∀ {k : ℕ}, 0 < k →
            (∀ a < p, ∀ b < 3, ∀ c < r,
              (cube X a b c).card = k) →
            SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
          intro k hk hgrid
          have hNk : X.card = k * (p * 3 * r) :=
            SquareBatch75B4.card_of_cube_card_const hgrid
          obtain ⟨t, ht⟩ := h9pr
          have hk3t : k = 3 * t := by
            have h1 : k * (3 * (p * r)) = 3 * t * (3 * (p * r)) := by
              ring_nf
              ring_nf at hNk ht
              linarith
            exact Nat.eq_of_mul_eq_mul_right
              (mul_pos (by norm_num) (mul_pos hp.pos hr.pos)) h1
          have htpos : 0 < t := by omega
          have hkB : k ≤ SquareBatch7C.cubeBound p 3 r := by
            have h1 := hcube_le_B 0 0 0
            rwa [hgrid 0 hp.pos 0 (by norm_num) 0 hr.pos] at h1
          have hp_not_dvd : ¬ p ∣ k := by
            intro hdvd
            rw [hk3t] at hdvd
            rcases (hp.dvd_mul.mp hdvd) with h | h
            · exact prime_not_dvd_prime hp (by norm_num) hpq h
            · have hple : p ≤ t := Nat.le_of_dvd htpos h
              omega
          have hr_not_dvd : ¬ r ∣ k := by
            intro hdvd
            rw [hk3t] at hdvd
            rcases (hr.dvd_mul.mp hdvd) with h | h
            · exact prime_not_dvd_prime hr (by norm_num)
                (Ne.symm hqr) h
            · have hrle : r ≤ t := Nat.le_of_dvd htpos h
              omega
          exact hgridTiles hk hgrid
            (fun h => hp_not_dvd h.1) (fun h => hp_not_dvd h.1)
            (fun h => hr_not_dvd h.2)
        rcases lt_or_gt_of_ne hpr with hlt | hlt
        · rcases sq_dvd_or_grid_r hp hq hr hpq hpr hqr
              (by omega) hs hX hY hXne hres
              (fun a b c => by
                have h := hcube_lt_max a b c
                rw [max_eq_right (by omega : 3 ≤ r),
                  max_eq_right hlt.le] at h
                exact h) with hdvd | ⟨k, hk, hgrid⟩
          · exfalso
            obtain ⟨t, ht⟩ := h9pr
            obtain ⟨s, hs'⟩ := hdvd
            have hrt : r ∣ t := by
              have h1 : r ∣ 9 * p * t := by
                refine ⟨s, ?_⟩
                have h2 : p * r * 3 ^ 2 * t = r ^ 2 * s := by
                  rw [← ht, hs']
                nlinarith [h2, hr.pos]
              rcases (hr.dvd_mul.mp h1) with h | h
              · rcases (hr.dvd_mul.mp h) with h' | h'
                · have h3 : r ∣ 3 :=
                    hr.dvd_of_dvd_pow (n := 2) (by exact h')
                  exact absurd h3 (prime_not_dvd_prime hr
                    (by norm_num) (by omega))
                · exact absurd h' (prime_not_dvd_prime hr hp
                    (Ne.symm hpr))
              · exact h
            obtain ⟨t', rfl⟩ := hrt
            have ht'pos : 0 < t' := by
              by_contra hcon
              push Not at hcon
              have ht0 : t' = 0 := by omega
              subst ht0
              simp at ht
              obtain ⟨x, hx⟩ := hXne
              rw [ht] at hx
              exact notMem_empty x hx
            have hBlt' : SquareBatch7C.cubeBound p 3 r < r := by
              have h := hBlt
              rw [max_eq_right (by omega : 3 ≤ r),
                max_eq_right hlt.le] at h
              exact h
            have hmul := mul_lt_mul_of_pos_right hBlt'
              (show 0 < p * 3 * r from mul_pos (mul_pos hp.pos (by norm_num)) hr.pos)
            nlinarith [hbound, ht, hmul, hp.pos, hr.pos, ht'pos,
              mul_pos hp.pos hr.pos]
          · exact Or.inl (hgrid_case hk hgrid)
        · rcases sq_dvd_or_grid_p hp hq hr hpq hpr hqr hlt
              hs hX hY hXne hres
              (fun a b c => by
                have h := hcube_lt_max a b c
                rw [max_eq_right (by omega : 3 ≤ r),
                  max_eq_left hlt.le] at h
                exact h) with hdvd | ⟨k, hk, hgrid⟩
          · exfalso
            obtain ⟨t, ht⟩ := h9pr
            obtain ⟨s, hs'⟩ := hdvd
            have hpt : p ∣ t := by
              have h1 : p ∣ 9 * r * t := by
                refine ⟨s, ?_⟩
                have h2 : p * r * 3 ^ 2 * t = p ^ 2 * s := by
                  rw [← ht, hs']
                nlinarith [h2, hp.pos]
              rcases (hp.dvd_mul.mp h1) with h | h
              · rcases (hp.dvd_mul.mp h) with h' | h'
                · have h3 : p ∣ 3 :=
                    hp.dvd_of_dvd_pow (n := 2) (by exact h')
                  exact absurd h3 (prime_not_dvd_prime hp
                    (by norm_num) hpq)
                · exact absurd h' (prime_not_dvd_prime hp hr hpr)
              · exact h
            obtain ⟨t', rfl⟩ := hpt
            have ht'pos : 0 < t' := by
              by_contra hcon
              push Not at hcon
              have ht0 : t' = 0 := by omega
              subst ht0
              simp at ht
              obtain ⟨x, hx⟩ := hXne
              rw [ht] at hx
              exact notMem_empty x hx
            have hBlt' : SquareBatch7C.cubeBound p 3 r < p := by
              have h := hBlt
              rw [max_eq_right (by omega : 3 ≤ r),
                max_eq_left hlt.le] at h
              exact h
            have hmul := mul_lt_mul_of_pos_right hBlt'
              (show 0 < p * 3 * r from mul_pos (mul_pos hp.pos (by norm_num)) hr.pos)
            nlinarith [hbound, ht, hmul, hp.pos, hr.pos, ht'pos,
              mul_pos hp.pos hr.pos]
          · exact Or.inl (hgrid_case hk hgrid)
  · -- 案3：q 最小奇
    have hBupper : SquareBatch7C.cubeBound p q r ≤ min p r := by
      unfold SquareBatch7C.cubeBound
      omega
    have hgrid_case : ∀ {k : ℕ}, 0 < k →
        (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) →
        SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
      intro k hk hgrid
      have hNk : X.card = k * (p * q * r) :=
        SquareBatch75B4.card_of_cube_card_const hgrid
      obtain ⟨t, ht⟩ := hprq2dvd
      have hkqt : k = q * t := by
        have h1 : k * (p * q * r) = q * t * (p * q * r) := by
          ring_nf
          ring_nf at hNk ht
          linarith
        exact Nat.eq_of_mul_eq_mul_right
          (mul_pos (mul_pos hp.pos hq.pos) hr.pos) h1
      have htpos : 0 < t := by
        by_contra hcon
        push Not at hcon
        have ht0 : t = 0 := by omega
        subst ht0
        simp at hkqt
        omega
      have hkB : k ≤ SquareBatch7C.cubeBound p q r := by
        have h1 := hcube_le_B 0 0 0
        rwa [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h1
      have hp_not_dvd : ¬ p ∣ k := by
        intro hdvd
        rw [hkqt] at hdvd
        rcases (hp.dvd_mul.mp hdvd) with h | h
        · exact prime_not_dvd_prime hp hq hpq h
        · have hple : p ≤ t := Nat.le_of_dvd htpos h
          have h5p : 5 * p ≤ q * t :=
            Nat.mul_le_mul hq5 hple
          omega
      have hr_not_dvd : ¬ r ∣ k := by
        intro hdvd
        rw [hkqt] at hdvd
        rcases (hr.dvd_mul.mp hdvd) with h | h
        · exact prime_not_dvd_prime hr hq (Ne.symm hqr) h
        · have hrle : r ≤ t := Nat.le_of_dvd htpos h
          have h5r : 5 * r ≤ q * t :=
            Nat.mul_le_mul hq5 hrle
          omega
      exact hgridTiles hk hgrid
        (fun h => hp_not_dvd h.1) (fun h => hp_not_dvd h.1)
        (fun h => hr_not_dvd h.2)
    rcases lt_or_gt_of_ne hpr with hlt | hlt
    · rcases sq_dvd_or_grid_r hp hq hr hpq hpr hqr
          hqr' hs hX hY hXne hres
          (fun a b c => by
            have h := hcube_lt_max a b c
            rw [max_eq_right hqr'.le, max_eq_right hlt.le] at h
            exact h) with hdvd | ⟨k, hk, hgrid⟩
      · exfalso
        obtain ⟨t, ht⟩ := hprq2dvd
        obtain ⟨s, hs'⟩ := hdvd
        have hrt : r ∣ t := by
          have h1 : r ∣ p * q ^ 2 * t := by
            refine ⟨s, ?_⟩
            have h2 : p * r * q ^ 2 * t = r ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hr.pos]
          rcases (hr.dvd_mul.mp h1) with h | h
          · rcases (hr.dvd_mul.mp h) with h' | h'
            · exact absurd h' (prime_not_dvd_prime hr hp
                (Ne.symm hpr))
            · have h3 : r ∣ q := hr.dvd_of_dvd_pow h'
              exact absurd h3 (prime_not_dvd_prime hr hq
                (Ne.symm hqr))
          · exact h
        obtain ⟨t', rfl⟩ := hrt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp at ht
          obtain ⟨x, hx⟩ := hXne
          rw [ht] at hx
          exact notMem_empty x hx
        have hBlt' : SquareBatch7C.cubeBound p q r < r := by
          have h := hBlt
          rw [max_eq_right hqr'.le, max_eq_right hlt.le] at h
          exact h
        have hmul := mul_lt_mul_of_pos_right hBlt'
          (mul_pos (mul_pos hp.pos hq.pos) hr.pos)
        have hge : p * r ^ 2 * q ^ 2 ≤ X.card := by
          rw [ht]
          have h1 := Nat.le_mul_of_pos_right (p * r ^ 2 * q ^ 2)
            ht'pos
          nlinarith [h1]
        have hq2 : q < q ^ 2 := by nlinarith [hq5]
        have hlt2 := mul_lt_mul_of_pos_left hq2
          (show 0 < p * r ^ 2 from
            mul_pos hp.pos (pow_pos hr.pos 2))
        ring_nf at hge hbound hmul hlt2
        linarith
      · exact Or.inl (hgrid_case hk hgrid)
    · rcases sq_dvd_or_grid_p hp hq hr hpq hpr hqr hlt
          hs hX hY hXne hres
          (fun a b c => by
            have h := hcube_lt_max a b c
            rw [max_eq_right hqr'.le, max_eq_left hlt.le] at h
            exact h) with hdvd | ⟨k, hk, hgrid⟩
      · exfalso
        obtain ⟨t, ht⟩ := hprq2dvd
        obtain ⟨s, hs'⟩ := hdvd
        have hpt : p ∣ t := by
          have h1 : p ∣ r * q ^ 2 * t := by
            refine ⟨s, ?_⟩
            have h2 : p * r * q ^ 2 * t = p ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hp.pos]
          rcases (hp.dvd_mul.mp h1) with h | h
          · rcases (hp.dvd_mul.mp h) with h' | h'
            · exact absurd h' (prime_not_dvd_prime hp hr hpr)
            · have h3 : p ∣ q := hp.dvd_of_dvd_pow h'
              exact absurd h3 (prime_not_dvd_prime hp hq hpq)
          · exact h
        obtain ⟨t', rfl⟩ := hpt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp at ht
          obtain ⟨x, hx⟩ := hXne
          rw [ht] at hx
          exact notMem_empty x hx
        have hBlt' : SquareBatch7C.cubeBound p q r < p := by
          have h := hBlt
          rw [max_eq_right hqr'.le, max_eq_left hlt.le] at h
          exact h
        have hmul := mul_lt_mul_of_pos_right hBlt'
          (mul_pos (mul_pos hp.pos hq.pos) hr.pos)
        have hge : p ^ 2 * r * q ^ 2 ≤ X.card := by
          rw [ht]
          have h1 := Nat.le_mul_of_pos_right (p ^ 2 * r * q ^ 2)
            ht'pos
          nlinarith [h1]
        have hq2 : q < q ^ 2 := by nlinarith [hq5]
        have hlt2 := mul_lt_mul_of_pos_left hq2
          (show 0 < p ^ 2 * r from
            mul_pos (pow_pos hp.pos 2) hr.pos)
        ring_nf at hge hbound hmul hlt2
        linarith
      · exact Or.inl (hgrid_case hk hgrid)
  · -- 案4：q 中间、每立方 q 点（网格 k=q）
    refine Or.inl (hgridTiles hq.pos hgridq ?_ ?_ ?_)
    · exact fun h => prime_not_dvd_prime hp hq hpq h.1
    · exact fun h => prime_not_dvd_prime hp hq hpq h.1
    · exact fun h => prime_not_dvd_prime hr hq (Ne.symm hqr) h.2
  · -- 案5：p=2、r<q（§5 形，t=1 精确化）
    have htpos : 0 < t := hdata9.2.2.1 t hNform
    have hBupper : SquareBatch7C.cubeBound p q r ≤ max 4 r := by
      unfold SquareBatch7C.cubeBound
      omega
    have ht1 : t = 1 := by
      by_contra hcon
      have ht2 : 2 ≤ t := by omega
      have h2q : 2 * q ≤ q * t := by
        have h := Nat.mul_le_mul_left q ht2
        omega
      omega
    refine Or.inr (Or.inl ⟨hp2, hrq, ?_⟩)
    rw [hNform, ht1, mul_one]
  · -- 案6：r=2、p<q（§5 镜像，t=1）
    have htpos : 0 < t := hdata9.2.2.2 t hNform
    have hBupper : SquareBatch7C.cubeBound p q r ≤ max 4 p := by
      unfold SquareBatch7C.cubeBound
      omega
    have ht1 : t = 1 := by
      by_contra hcon
      have ht2 : 2 ≤ t := by omega
      have h2q : 2 * q ≤ q * t := by
        have h := Nat.mul_le_mul_left q ht2
        omega
      omega
    refine Or.inr (Or.inr ⟨hr2, hpq', ?_⟩)
    rw [hNform, ht1, mul_one]
  · -- 案7：p=2、q<r、t≤2
    subst hp2
    have htpos : 0 < t := hdata9.2.2.1 t hNform
    rcases sq_dvd_or_grid_r hp hq hr hpq hpr hqr
        hqr' hs hX hY hXne hres
        (fun a b c => by
          have h := hcube_lt_max a b c
          rw [max_eq_right hqr'.le,
            max_eq_right (by omega : 2 ≤ r)] at h
          exact h) with hdvd | ⟨k, hk, hgrid⟩
    · exfalso
      obtain ⟨s, hs'⟩ := hdvd
      have hrt : r ∣ t := by
        have h1 : r ∣ q ^ 2 * t := by
          refine ⟨s, ?_⟩
          have h2 : r * q ^ 2 * t = r ^ 2 * s := by
            rw [← hNform, hs']
          nlinarith [h2, hr.pos]
        rcases (hr.dvd_mul.mp h1) with h | h
        · have h3 : r ∣ q := hr.dvd_of_dvd_pow h
          exact absurd h3 (prime_not_dvd_prime hr hq
            (Ne.symm hqr))
        · exact h
      have hrle : r ≤ t := Nat.le_of_dvd htpos hrt
      omega
    · refine Or.inl ?_
      have hNk : X.card = k * (2 * q * r) :=
        SquareBatch75B4.card_of_cube_card_const hgrid
      have h2k : 2 * k = q * t := by
        have h1 : 2 * k * (q * r) = q * t * (q * r) := by
          ring_nf
          ring_nf at hNk hNform
          linarith
        exact Nat.eq_of_mul_eq_mul_right
          (mul_pos hq.pos hr.pos) h1
      have ht2' : t = 2 := by
        have h2t : 2 ∣ t := by
          have h1 : 2 ∣ q * t := ⟨k, by omega⟩
          rcases ((by norm_num : Nat.Prime 2).dvd_mul.mp h1)
            with h | h
          · have h2q : 2 = q :=
              (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h
            omega
          · exact h
        obtain ⟨u, hu⟩ := h2t
        omega
      have hkq : k = q := by rw [ht2'] at h2k; omega
      refine hgridTiles hq.pos ?_ ?_ ?_ ?_
      · intro a ha b hb c hc
        rw [hgrid a ha b hb c hc, hkq]
      · exact fun h => by
          have h2q : 2 = q :=
            (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h.1
          omega
      · exact fun h => by
          have h2q : 2 = q :=
            (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h.1
          omega
      · exact fun h => prime_not_dvd_prime hr hq (Ne.symm hqr)
          h.2
  · -- 案8：r=2、q<p、t≤2
    subst hr2
    have htpos : 0 < t := hdata9.2.2.2 t hNform
    rcases sq_dvd_or_grid_p hp hq hr hpq hpr hqr
        (by omega) hs hX hY hXne hres
        (fun a b c => by
          have h := hcube_lt_max a b c
          rw [max_eq_left (by omega : 2 ≤ q),
            max_eq_left hqp.le] at h
          exact h) with hdvd | ⟨k, hk, hgrid⟩
    · exfalso
      obtain ⟨s, hs'⟩ := hdvd
      have hpt : p ∣ t := by
        have h1 : p ∣ q ^ 2 * t := by
          refine ⟨s, ?_⟩
          have h2 : p * q ^ 2 * t = p ^ 2 * s := by
            rw [← hNform, hs']
          nlinarith [h2, hp.pos]
        rcases (hp.dvd_mul.mp h1) with h | h
        · have h3 : p ∣ q := hp.dvd_of_dvd_pow h
          exact absurd h3 (prime_not_dvd_prime hp hq hpq)
        · exact h
      have hple : p ≤ t := Nat.le_of_dvd htpos hpt
      omega
    · refine Or.inl ?_
      have hNk : X.card = k * (p * q * 2) :=
        SquareBatch75B4.card_of_cube_card_const hgrid
      have h2k : 2 * k = q * t := by
        have h1 : 2 * k * (q * p) = q * t * (q * p) := by
          ring_nf
          ring_nf at hNk hNform
          linarith
        exact Nat.eq_of_mul_eq_mul_right
          (mul_pos hq.pos hp.pos) h1
      have ht2' : t = 2 := by
        have h2t : 2 ∣ t := by
          have h1 : 2 ∣ q * t := ⟨k, by omega⟩
          rcases ((by norm_num : Nat.Prime 2).dvd_mul.mp h1)
            with h | h
          · have h2q : 2 = q :=
              (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h
            omega
          · exact h
        obtain ⟨u, hu⟩ := h2t
        omega
      have hkq : k = q := by rw [ht2'] at h2k; omega
      refine hgridTiles hq.pos ?_ ?_ ?_ ?_
      · intro a ha b hb c hc
        rw [hgrid a ha b hb c hc, hkq]
      · exact fun h => prime_not_dvd_prime hp hq hpq h.1
      · exact fun h => prime_not_dvd_prime hp hq hpq h.1
      · exact fun h => by
          have h2q : 2 = q :=
            (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h.2
          omega


/-! ## 4. `TilesOfBigCube22011` 归约（A1 regular-grid 之外）

最大轴二分：网格支中 `q ∤ k` 时整除对自动成立
（`pr ∤ k` 因 `k ≤ cubeBound < pr`）归 §2 网格归约；
`q ∣ k` 时 `q² ∣ N`，构造 `TilesOfSqDvd22011` 全部
假设后归 §3。`D² ∣ N` 支：全奇与立方界矛盾；
二元时精确化为 §5 形 `N = D²F`（`E = 2`，六种
轴位）。A1 若供给 regular-grid 本体，与本节接口为
`tiles_of_regularGrid_of_cores` 的网格/整除对假设形
（文末登记）。 -/

/-- `cubeBound < p * r`（不同素数）：网格 `k` 不能同时
被 `p,r` 整除。 -/
theorem cubeBound_lt_mul_pr (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SquareBatch7C.cubeBound p q r < p * r := by
  have hpr6 : 6 ≤ p * r := by
    by_cases hp2 : p = 2
    · subst hp2
      have hr3 : 3 ≤ r := by
        have h1 := hr.two_le
        omega
      nlinarith
    by_cases hr2 : r = 2
    · subst hr2
      have hp3 : 3 ≤ p := by
        have h1 := hp.two_le
        omega
      nlinarith
    · have hp3 : 3 ≤ p := by
        have h1 := hp.two_le
        omega
      have hr3 : 3 ≤ r := by
        have h1 := hr.two_le
        omega
      nlinarith [Nat.mul_le_mul hp3 hr3]
  have hplt : p < p * r :=
    lt_mul_of_one_lt_right hp.pos hr.two_le
  have hrlt : r < p * r := by
    rw [Nat.mul_comm]
    exact lt_mul_of_one_lt_right hr.pos hp.two_le
  unfold SquareBatch7C.cubeBound
  omega

set_option maxHeartbeats 1600000 in
/-- **`TilesOfBigCube22011` 归约**：两网格核心11 +
原核心全部假设 ⇒ 双岸铺砌，或 §5 二元精确形
（六种轴位，`E = 2`、`N = D²F`）。 -/
theorem tiles_of_bigCube_of_cores
    (hinjCore : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninjCore :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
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
    (hbig : ¬ (∀ a b c, (cube X a b c).card < q))
    (hnotlarge : ¬ (5 ≤ q ∧ p < q ∧ r < q))
    (hbound : X.card ≤
      SquareBatch7C.cubeBound p q r * (p * q * r))
    (hqcase : q = 2 ∨ q = 3 ∨ (5 ≤ q ∧ (q < p ∨ q < r)))
    (hwit : ∃ a b c : ℕ, q ≤ (cube X a b c).card ∧
      (cube X a b c).card ≤ SquareBatch7C.cubeBound p q r ∧
      (5 ≤ q → SquareBatch4C.PlanarCube (cube X a b c) ∨
        SquareBatch4C.TripleType X))
    (hdata9 : SquareBatch9C.ResidualData p q r X Y ∧
      ∀ a b c : ℕ, (cube X a b c).card ≤ p ∨
        (cube X a b c).card ≤ q ∨ (cube X a b c).card ≤ r ∨
        (cube X a b c).card ≤ 4)
    (hextra : SquareBatch11C.TilesOfBigCube220Extra11 p q r X Y) :
    (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      (p = 2 ∧ r < q ∧ X.card = r * q ^ 2) ∨
      (r = 2 ∧ p < q ∧ X.card = p * q ^ 2) ∨
      (q = 2 ∧ p < r ∧ X.card = p * r ^ 2) ∨
      (q = 2 ∧ r < p ∧ X.card = r * p ^ 2) ∨
      (p = 2 ∧ q < r ∧ X.card = q * r ^ 2) ∨
      (r = 2 ∧ q < p ∧ X.card = q * p ^ 2) := by
  classical
  obtain ⟨hextra10, hboundData, havgData, -⟩ := hextra
  obtain ⟨hodd, hqleN, -, hXne, -⟩ := hextra10
  have hNpos : 0 < X.card :=
    lt_of_lt_of_le hq.pos hqleN
  have hresData := hdata9.1
  have hBlt : SquareBatch7C.cubeBound p q r <
      max p (max q r) :=
    cubeBound_lt_max hp hq hr hpq hpr hqr
  have hcube_le_B : ∀ a b c, (cube X a b c).card ≤
      SquareBatch7C.cubeBound p q r := hboundData
  have hcube_lt_max : ∀ a b c, (cube X a b c).card <
      max p (max q r) :=
    fun a b c => lt_of_le_of_lt (hcube_le_B a b c) hBlt
  -- 见证立方给出网格 k ≥ q（网格支用）
  obtain ⟨wa, wb, wc, hwq, -, -⟩ := hwit
  have hwa : wa < p := by
    by_contra hcon
    push Not at hcon
    have hempty : cube X wa wb wc = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := (mem_filter.mp hx).2.1
      have h2 := lowP_lt hp.pos x
      omega
    rw [hempty] at hwq
    simp at hwq
    omega
  have hwb : wb < q := by
    by_contra hcon
    push Not at hcon
    have hempty : cube X wa wb wc = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := (mem_filter.mp hx).2.2.1
      have h2 := lowQ_lt hq.pos x
      omega
    rw [hempty] at hwq
    simp at hwq
    omega
  have hwc : wc < r := by
    by_contra hcon
    push Not at hcon
    have hempty : cube X wa wb wc = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := (mem_filter.mp hx).2.2.2
      have h2 := lowR_lt hr.pos x
      omega
    rw [hempty] at hwq
    simp at hwq
    omega
  -- 网格支处理：q∤k 归网格归约；q∣k 构造 SqDvd 假设归 §3
  have hgrid_case : ∀ {k : ℕ}, 0 < k →
      (∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k) →
      (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
        (p = 2 ∧ r < q ∧ X.card = r * q ^ 2) ∨
        (r = 2 ∧ p < q ∧ X.card = p * q ^ 2) ∨
        (q = 2 ∧ p < r ∧ X.card = p * r ^ 2) ∨
        (q = 2 ∧ r < p ∧ X.card = r * p ^ 2) ∨
        (p = 2 ∧ q < r ∧ X.card = q * r ^ 2) ∨
        (r = 2 ∧ q < p ∧ X.card = q * p ^ 2) := by
    intro k hk hgrid
    have hkq : q ≤ k := by
      have h1 := hgrid wa hwa wb hwb wc hwc
      omega
    have hkB : k ≤ SquareBatch7C.cubeBound p q r := by
      have h1 := hcube_le_B 0 0 0
      rwa [hgrid 0 hp.pos 0 hq.pos 0 hr.pos] at h1
    have hNk : X.card = k * (p * q * r) :=
      SquareBatch75B4.card_of_cube_card_const hgrid
    by_cases hqk : q ∣ k
    · -- q∣k：q²∣N，构造 SqDvd 假设
      obtain ⟨u, hu⟩ := hqk
      have hu_pos : 0 < u := by
        by_contra hcon
        push Not at hcon
        have : u = 0 := by omega
        subst this
        simp at hu
        omega
      have hqu : q ≤ k := by
        rw [hu]
        exact Nat.le_mul_of_pos_right q hu_pos
      have hqdvd : q ^ 2 ∣ X.card := by
        refine ⟨u * (p * r), ?_⟩
        rw [hNk, hu]
        ring
      have hpdvd : p ≠ 2 → p ∣ X.card :=
        fun h => (hresData.1 h).2
      have hrdvd : r ≠ 2 → r ∣ X.card :=
        fun h => (hresData.2.2 h).2
      have hq2dvd_mul : ∀ {v : ℕ}, v.Prime → v ≠ q →
          v ∣ X.card → v * q ^ 2 ∣ X.card := by
        intro v hv hvq hvdvd
        exact SquareBatch9C.mul_dvd_of_coprime_dvd
          (((Nat.coprime_primes hv hq).mpr hvq).pow_right 2)
          hvdvd hqdvd
      have hcase : (q = 2 ∨ q = 3 ∨
          (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ q < p ∧ q < r ∧
            p * r * q ^ 2 ∣ X.card) ∨
          (5 ≤ q ∧ p ≠ 2 ∧ r ≠ 2 ∧ ((p < q ∧ q < r) ∨
            (r < q ∧ q < p)) ∧ X.card = p * r * q ^ 2 ∧
            ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = q) ∨
          (5 ≤ q ∧ p = 2 ∧ r < q ∧ ∃ t : ℕ,
            X.card = r * q ^ 2 * t ∧
            q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
          (5 ≤ q ∧ r = 2 ∧ p < q ∧ ∃ t : ℕ,
            X.card = p * q ^ 2 * t ∧
            q * t ≤ 2 * SquareBatch7C.cubeBound p q r) ∨
          (5 ≤ q ∧ p = 2 ∧ q < r ∧ ∃ t : ℕ, t ≤ 2 ∧
            X.card = r * q ^ 2 * t ∧
            (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
              (cube X a b c).card = q)) ∨
          (5 ≤ q ∧ r = 2 ∧ q < p ∧ ∃ t : ℕ, t ≤ 2 ∧
            X.card = p * q ^ 2 * t ∧
            (t = 2 → ∀ a < p, ∀ b < q, ∀ c < r,
              (cube X a b c).card = q))) := by
        rcases hqcase with h | h | ⟨hq5, hqp | hqr'⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · -- 5≤q、q<p
          by_cases hp2 : p = 2
          · omega
          by_cases hr2 : r = 2
          · subst hr2
            -- 案8形：k=q（k≥q、k≤B≤q）
            have hBq : SquareBatch7C.cubeBound p q 2 ≤ q := by
              unfold SquareBatch7C.cubeBound
              omega
            have hk_eq : k = q := le_antisymm (le_trans hkB hBq) hkq
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr ⟨hq5, rfl, hqp, 2, le_rfl, ?_,
                fun _ => hk_eq ▸ hgrid⟩))))))
            rw [hNk, hk_eq]
            ring
          · by_cases hqr2 : q < r
            · -- q 最小：prq²∣N
              refine Or.inr (Or.inr (Or.inl ⟨hq5, hp2, hr2, hqp,
                hqr2, ?_⟩))
              have h1 : p * q ^ 2 ∣ X.card :=
                hq2dvd_mul hp hpq (hpdvd hp2)
              have h2 := SquareBatch9C.mul_dvd_of_coprime_dvd
                (Nat.Coprime.mul_right
                  ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
                  (((Nat.coprime_primes hr hq).mpr
                    (Ne.symm hqr)).pow_right 2)) (hrdvd hr2) h1
              obtain ⟨t, ht⟩ := h2
              refine ⟨t, ?_⟩
              rw [ht]
              ring
            · -- r<q<p 中间：k=q
              have hrq : r < q := by
                have h1 := hr.two_le
                omega
              have hBq : SquareBatch7C.cubeBound p q r ≤ q := by
                unfold SquareBatch7C.cubeBound
                omega
              have hk_eq : k = q := le_antisymm (le_trans hkB hBq) hkq
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hq5, hp2,
                hr2, Or.inr ⟨hrq, hqp⟩, ?_, hk_eq ▸ hgrid⟩)))
              rw [hNk, hk_eq]
              ring
        · -- 5≤q、q<r
          by_cases hr2 : r = 2
          · omega
          by_cases hp2 : p = 2
          · subst hp2
            have hBq : SquareBatch7C.cubeBound 2 q r ≤ q := by
              unfold SquareBatch7C.cubeBound
              omega
            have hk_eq : k = q := le_antisymm (le_trans hkB hBq) hkq
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨hq5, rfl, hqr', 2, le_rfl, ?_,
                fun _ => hk_eq ▸ hgrid⟩))))))
            rw [hNk, hk_eq]
            ring
          · by_cases hqp2 : q < p
            · refine Or.inr (Or.inr (Or.inl ⟨hq5, hp2, hr2, hqp2,
                hqr', ?_⟩))
              have h1 : p * q ^ 2 ∣ X.card :=
                hq2dvd_mul hp hpq (hpdvd hp2)
              have h2 := SquareBatch9C.mul_dvd_of_coprime_dvd
                (Nat.Coprime.mul_right
                  ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
                  (((Nat.coprime_primes hr hq).mpr
                    (Ne.symm hqr)).pow_right 2)) (hrdvd hr2) h1
              obtain ⟨t, ht⟩ := h2
              refine ⟨t, ?_⟩
              rw [ht]
              ring
            · have hpq2 : p < q := by
                have h1 := hp.two_le
                omega
              have hBq : SquareBatch7C.cubeBound p q r ≤ q := by
                unfold SquareBatch7C.cubeBound
                omega
              have hk_eq : k = q := le_antisymm (le_trans hkB hBq) hkq
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hq5, hp2,
                hr2, Or.inl ⟨hpq2, hqr'⟩, ?_, hk_eq ▸ hgrid⟩)))
              rw [hNk, hk_eq]
              ring
      have hdata9' : SquareBatch9C.ResidualData p q r X Y ∧
          (q = 2 → p * r * 4 ∣ X.card) ∧
          (∀ t : ℕ, X.card = r * q ^ 2 * t → 0 < t) ∧
          (∀ t : ℕ, X.card = p * q ^ 2 * t → 0 < t) := by
        refine ⟨hresData, ?_, fun t ht => by
          by_contra hcon
          push Not at hcon
          have : t = 0 := by omega
          subst this
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos), fun t ht => by
          by_contra hcon
          push Not at hcon
          have : t = 0 := by omega
          subst this
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos)⟩
        intro hq2
        subst hq2
        have hp2 : p ≠ 2 := hpq
        have hr2 : r ≠ 2 := Ne.symm hqr
        have h1 : p * 2 ^ 2 ∣ X.card :=
          hq2dvd_mul hp hpq (hpdvd hp2)
        have h2 := SquareBatch9C.mul_dvd_of_coprime_dvd
          (Nat.Coprime.mul_right
            ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
            (by
              have hcop : Nat.Coprime r 2 :=
                (Nat.coprime_primes hr (by norm_num)).mpr hr2
              exact hcop.pow_right 2)) (hrdvd hr2) h1
        obtain ⟨t, ht⟩ := h2
        refine ⟨t, ?_⟩
        rw [ht]
        ring
      have hextra' :
          SquareBatch11C.TilesOfSqDvd220Extra11 p q r X Y := by
        refine ⟨⟨hodd, ?_, ?_, ?_,
          Nat.le_of_dvd hNpos hqdvd⟩, hboundData, havgData,
          fun hq2 => by subst hq2; exact hqdvd, ?_⟩
        · intro hp2 hr2
          have h1 : p * q ^ 2 ∣ X.card :=
            hq2dvd_mul hp hpq (hpdvd hp2)
          have h2 := SquareBatch9C.mul_dvd_of_coprime_dvd
            (Nat.Coprime.mul_right
              ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
              (((Nat.coprime_primes hr hq).mpr
                (Ne.symm hqr)).pow_right 2)) (hrdvd hr2) h1
          obtain ⟨t, ht⟩ := h2
          refine ⟨t, ?_⟩
          rw [ht]
          ring
        · intro hp2
          subst hp2
          have hr2 : r ≠ 2 := Ne.symm hpr
          exact hq2dvd_mul hr (Ne.symm hqr) (hrdvd hr2)
        · intro hr2
          subst hr2
          have hp2 : p ≠ 2 := hpr
          exact hq2dvd_mul hp hpq (hpdvd hp2)
        · rintro ⟨hq5, hp2, hr2, hmid⟩
          have hBq : SquareBatch7C.cubeBound p q r ≤ q := by
            unfold SquareBatch7C.cubeBound
            rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hk_eq : k = q := le_antisymm (le_trans hkB hBq) hkq
          refine ⟨?_, hk_eq ▸ hgrid⟩
          rw [hNk, hk_eq]
          ring
      rcases tiles_of_sqDvd_of_cores hinjCore hnoninjCore hp hq
          hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR hres hqdvd
          (fun h => hnotlarge ⟨h.1, h.2.1, h.2.2.1⟩) hpdvd
          hrdvd hbound hcase hdata9' hextra' with
        h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · -- q∤k：整除对自动
      refine Or.inl (tiles_of_regularGrid_of_cores hinjCore
        hnoninjCore hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ
        hnoR hres hk hgrid ?_ ?_ ?_ hkB)
      · exact fun h => hqk h.2
      · intro h
        have hpr_dvd : p * r ∣ k :=
          SquareBatch9C.mul_dvd_of_coprime_dvd
            ((Nat.coprime_primes hp hr).mpr hpr) h.1 h.2
        have hle : p * r ≤ k := Nat.le_of_dvd hk hpr_dvd
        have hlt := cubeBound_lt_mul_pr hp hq hr hpq hpr hqr
        omega
      · exact fun h => hqk h.1
  -- D² 支：D = max p r（q 非最大轴，BigCube 假设）
  have h4p : p ≠ 4 := by
    rintro rfl; norm_num at hp
  have h4q : q ≠ 4 := by
    rintro rfl; norm_num at hq
  have h4r : r ≠ 4 := by
    rintro rfl; norm_num at hr
  rcases lt_or_gt_of_ne hpr with hlt | hlt
  · have hqr' : q < r := by
      rcases hqcase with h | h | ⟨hq5, hqp | hqr''⟩
      · omega
      · have h1 := hp.two_le
        have h2 := hr.two_le
        omega
      · omega
      · exact hqr''
    rcases sq_dvd_or_grid_r hp hq hr hpq hpr hqr hqr'
        hs hX hY hXne hres
        (fun a b c => by
          have h := hcube_lt_max a b c
          rw [max_eq_right hqr'.le, max_eq_right hlt.le] at h
          exact h) with hdvd | ⟨k, hk, hgrid⟩
    · -- r² ∣ N
      have hBlt' : SquareBatch7C.cubeBound p q r < r := by
        have h := hBlt
        rw [max_eq_right hqr'.le, max_eq_right hlt.le] at h
        exact h
      by_cases hq2 : q = 2
      · subst hq2
        obtain ⟨t, ht⟩ := hodd.2.2.1 rfl
        obtain ⟨s, hs'⟩ := hdvd
        have hrt : r ∣ t := by
          have h1 : r ∣ p * t := by
            refine ⟨s, ?_⟩
            have h2 : p * r * t = r ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hr.pos]
          rcases (hr.dvd_mul.mp h1) with h | h
          · exact absurd h (prime_not_dvd_prime hr hp
              (Ne.symm hpr))
          · exact h
        obtain ⟨t', rfl⟩ := hrt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos)
        have ht'1 : t' = 1 := by
          by_contra hcon
          have ht2 : 2 ≤ t' := by omega
          have hmul := mul_lt_mul_of_pos_right hBlt'
            (show 0 < p * 2 * r from
              mul_pos (mul_pos hp.pos (by norm_num)) hr.pos)
          nlinarith [hbound, ht, hmul, ht2, hp.pos, hr.pos,
            mul_pos hp.pos hr.pos]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hlt, ?_⟩)))
        rw [ht, ht'1]
        ring
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨t, ht⟩ := hodd.2.1 rfl
        obtain ⟨s, hs'⟩ := hdvd
        have hrt : r ∣ t := by
          have h1 : r ∣ q * t := by
            refine ⟨s, ?_⟩
            have h2 : q * r * t = r ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hr.pos]
          rcases (hr.dvd_mul.mp h1) with h | h
          · exact absurd h (prime_not_dvd_prime hr hq
              (Ne.symm hqr))
          · exact h
        obtain ⟨t', rfl⟩ := hrt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos)
        have ht'1 : t' = 1 := by
          by_contra hcon
          have ht2 : 2 ≤ t' := by omega
          have hmul := mul_lt_mul_of_pos_right hBlt'
            (show 0 < 2 * q * r from
              mul_pos (mul_pos (by norm_num) hq.pos) hr.pos)
          nlinarith [hbound, ht, hmul, ht2, hq.pos, hr.pos,
            mul_pos hq.pos hr.pos]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, hqr', ?_⟩)))))
        rw [ht, ht'1]
        ring
      · -- 全奇：矛盾
        exfalso
        have hr2 : r ≠ 2 := by
          have h1 := hp.two_le
          omega
        obtain ⟨t, ht⟩ := hodd.1 hp2 hq2 hr2
        obtain ⟨s, hs'⟩ := hdvd
        have hrt : r ∣ t := by
          have h1 : r ∣ p * q * t := by
            refine ⟨s, ?_⟩
            have h2 : p * q * r * t = r ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hr.pos]
          rcases (hr.dvd_mul.mp h1) with h | h
          · rcases (hr.dvd_mul.mp h) with h' | h'
            · exact absurd h' (prime_not_dvd_prime hr hp
                (Ne.symm hpr))
            · exact absurd h' (prime_not_dvd_prime hr hq
                (Ne.symm hqr))
          · exact h
        obtain ⟨t', rfl⟩ := hrt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos)
        have hmul := mul_lt_mul_of_pos_right hBlt'
          (show 0 < p * q * r from
            mul_pos (mul_pos hp.pos hq.pos) hr.pos)
        have hge : p * q * r ^ 2 ≤ X.card := by
          rw [ht]
          have h1 := Nat.le_mul_of_pos_right (p * q * r ^ 2)
            ht'pos
          nlinarith [h1]
        ring_nf at hge hbound hmul
        linarith
    · exact hgrid_case hk hgrid
  · have hqp : q < p := by
      rcases hqcase with h | h | ⟨hq5, hqp' | hqr''⟩
      · omega
      · have h1 := hp.two_le
        have h2 := hr.two_le
        omega
      · exact hqp'
      · omega
    rcases sq_dvd_or_grid_p hp hq hr hpq hpr hqr hlt
        hs hX hY hXne hres
        (fun a b c => by
          have h := hcube_lt_max a b c
          rw [max_eq_left (max_le hqp.le hlt.le)] at h
          exact h) with hdvd | ⟨k, hk, hgrid⟩
    · have hBlt' : SquareBatch7C.cubeBound p q r < p := by
        have h := hBlt
        rw [max_eq_left (max_le hqp.le hlt.le)] at h
        exact h
      by_cases hq2 : q = 2
      · subst hq2
        obtain ⟨t, ht⟩ := hodd.2.2.1 rfl
        obtain ⟨s, hs'⟩ := hdvd
        have hpt : p ∣ t := by
          have h1 : p ∣ r * t := by
            refine ⟨s, ?_⟩
            have h2 : p * r * t = p ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hp.pos]
          rcases (hp.dvd_mul.mp h1) with h | h
          · exact absurd h (prime_not_dvd_prime hp hr hpr)
          · exact h
        obtain ⟨t', rfl⟩ := hpt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos)
        have ht'1 : t' = 1 := by
          by_contra hcon
          have ht2 : 2 ≤ t' := by omega
          have hmul := mul_lt_mul_of_pos_right hBlt'
            (show 0 < p * 2 * r from
              mul_pos (mul_pos hp.pos (by norm_num)) hr.pos)
          nlinarith [hbound, ht, hmul, ht2, hp.pos, hr.pos,
            mul_pos hp.pos hr.pos]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, hlt, ?_⟩))))
        rw [ht, ht'1]
        ring
      by_cases hr2 : r = 2
      · subst hr2
        obtain ⟨t, ht⟩ := hodd.2.2.2 rfl
        obtain ⟨s, hs'⟩ := hdvd
        have hpt : p ∣ t := by
          have h1 : p ∣ q * t := by
            refine ⟨s, ?_⟩
            have h2 : p * q * t = p ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hp.pos]
          rcases (hp.dvd_mul.mp h1) with h | h
          · exact absurd h (prime_not_dvd_prime hp hq hpq)
          · exact h
        obtain ⟨t', rfl⟩ := hpt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos)
        have ht'1 : t' = 1 := by
          by_contra hcon
          have ht2 : 2 ≤ t' := by omega
          have hmul := mul_lt_mul_of_pos_right hBlt'
            (show 0 < p * q * 2 from
              mul_pos (mul_pos hp.pos hq.pos) (by norm_num))
          nlinarith [hbound, ht, hmul, ht2, hp.pos, hq.pos,
            mul_pos hp.pos hq.pos]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨rfl, hqp, ?_⟩)))))
        rw [ht, ht'1]
        ring
      · exfalso
        have hp2 : p ≠ 2 := by
          have h1 := hr.two_le
          omega
        obtain ⟨t, ht⟩ := hodd.1 hp2 hq2 hr2
        obtain ⟨s, hs'⟩ := hdvd
        have hpt : p ∣ t := by
          have h1 : p ∣ q * r * t := by
            refine ⟨s, ?_⟩
            have h2 : p * q * r * t = p ^ 2 * s := by
              rw [← ht, hs']
            nlinarith [h2, hp.pos]
          rcases (hp.dvd_mul.mp h1) with h | h
          · rcases (hp.dvd_mul.mp h) with h' | h'
            · exact absurd h' (prime_not_dvd_prime hp hq hpq)
            · exact absurd h' (prime_not_dvd_prime hp hr hpr)
          · exact h
        obtain ⟨t', rfl⟩ := hpt
        have ht'pos : 0 < t' := by
          by_contra hcon
          push Not at hcon
          have ht0 : t' = 0 := by omega
          subst ht0
          simp only [mul_zero] at ht
          exact absurd ht (ne_of_gt hNpos)
        have hmul := mul_lt_mul_of_pos_right hBlt'
          (show 0 < p * q * r from
            mul_pos (mul_pos hp.pos hq.pos) hr.pos)
        have hge : p ^ 2 * q * r ≤ X.card := by
          rw [ht]
          have h1 := Nat.le_mul_of_pos_right (p ^ 2 * q * r)
            ht'pos
          nlinarith [h1]
        ring_nf at hge hbound hmul
        linarith
    · exact hgrid_case hk hgrid



/-! ## 5. 回归例（真调用，`(2,3,5)`） -/

/-- 回归例：网格归约在 `(2,3,5)`、每立方 3 点真调用
（两网格核心显式假设保留）。 -/
theorem example76a4_grid_235
    (hinjCore : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninjCore :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 2 3 5), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hgrid : ∀ a < 2, ∀ b < 3, ∀ c < 5,
      (cube X a b c).card = 3) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  tiles_of_regularGrid_of_cores hinjCore hnoninjCore
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hY hnoP hnoQ hnoR hres
    (by norm_num) hgrid (by decide) (by decide) (by decide)
    (by decide)

/-- 回归例：`TilesOfSqDvd22011` 归约在 `(2,3,5)` 真调用
（原核心假设逐项保留，结论析取含 §5 形）。 -/
theorem example76a4_sqDvd_235
    (hinjCore : SquareBatch11C.GridTiles220InjectiveSmallCore11)
    (hnoninjCore :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    {X Y : Finset (Sq 2 3 5)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 2 3 5), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 2 3 5), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hqdvd : 3 ^ 2 ∣ X.card)
    (hnotlarge : ¬ (5 ≤ 3 ∧ 2 < 3 ∧ 5 < 3 ∧ 2 ≠ 2 ∧ 5 ≠ 2))
    (hpdvd : 2 ≠ 2 → 2 ∣ X.card) (hrdvd : 5 ≠ 2 → 5 ∣ X.card)
    (hbound : X.card ≤
      SquareBatch7C.cubeBound 2 3 5 * (2 * 3 * 5))
    (hcase : (3 = 2 ∨ 3 = 3 ∨
      (5 ≤ 3 ∧ 2 ≠ 2 ∧ 5 ≠ 2 ∧ 3 < 2 ∧ 3 < 5 ∧
        2 * 5 * 3 ^ 2 ∣ X.card) ∨
      (5 ≤ 3 ∧ 2 ≠ 2 ∧ 5 ≠ 2 ∧ ((2 < 3 ∧ 3 < 5) ∨
        (5 < 3 ∧ 3 < 2)) ∧ X.card = 2 * 5 * 3 ^ 2 ∧
        ∀ a < 2, ∀ b < 3, ∀ c < 5, (cube X a b c).card = 3) ∨
      (5 ≤ 3 ∧ 2 = 2 ∧ 5 < 3 ∧ ∃ t : ℕ, X.card = 5 * 3 ^ 2 * t ∧
        3 * t ≤ 2 * SquareBatch7C.cubeBound 2 3 5) ∨
      (5 ≤ 3 ∧ 5 = 2 ∧ 2 < 3 ∧ ∃ t : ℕ, X.card = 2 * 3 ^ 2 * t ∧
        3 * t ≤ 2 * SquareBatch7C.cubeBound 2 3 5) ∨
      (5 ≤ 3 ∧ 2 = 2 ∧ 3 < 5 ∧ ∃ t : ℕ, t ≤ 2 ∧
        X.card = 5 * 3 ^ 2 * t ∧
        (t = 2 → ∀ a < 2, ∀ b < 3, ∀ c < 5,
          (cube X a b c).card = 3)) ∨
      (5 ≤ 3 ∧ 5 = 2 ∧ 3 < 2 ∧ ∃ t : ℕ, t ≤ 2 ∧
        X.card = 2 * 3 ^ 2 * t ∧
        (t = 2 → ∀ a < 2, ∀ b < 3, ∀ c < 5,
          (cube X a b c).card = 3))))
    (hdata9 : SquareBatch9C.ResidualData 2 3 5 X Y ∧
      (3 = 2 → 2 * 5 * 4 ∣ X.card) ∧
      (∀ t : ℕ, X.card = 5 * 3 ^ 2 * t → 0 < t) ∧
      (∀ t : ℕ, X.card = 2 * 3 ^ 2 * t → 0 < t))
    (hextra : SquareBatch11C.TilesOfSqDvd220Extra11 2 3 5 X Y) :
    (SquareMissing.TilesG X ∧ SquareMissing.TilesG Y) ∨
      (2 = 2 ∧ 5 < 3 ∧ X.card = 5 * 3 ^ 2) ∨
      (5 = 2 ∧ 2 < 3 ∧ X.card = 2 * 3 ^ 2) :=
  tiles_of_sqDvd_of_cores hinjCore hnoninjCore
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hX hY hnoP hnoQ hnoR hres
    hqdvd hnotlarge hpdvd hrdvd hbound hcase hdata9 hextra

/-! ## 残余登记（精确，不冒充闭合）

已闭合（无条件，actual 谱对/残余/图计数）：
* 轴置换搬运 `rotate/rotate2` 全套（cube/center/line/
  topMoment/FullPrim/FullLowStar/无顶线）；
* §1 二分最大轴三形 `sq_dvd_or_grid_q/r/p`
  （66C1 二分真消费）+ `cubeBound < max`；
* 网格归约 `tiles_of_regularGrid_of_cores`：正则网格
  经单射层结构导出（纯顶-free ⇒ 立方内 topP/topR 单射、
  `k ≤ min p r`）/非单射层二分，归两网格核心11；
  `k = 1` X 侧 75B4 free-top。
* `TilesOfSqDvd22011` 八案中六案（q=2、q=3 三子案、
  q 最小、q 中间、p=2/q<r、r=2/q<p）经最大轴二分
  排除 `D²∣N` 支后归网格归约；余两案精确化
  `t = 1`：`p=2,r<q,N=rq²` 与 `r=2,p<q,N=pq²`。
* `TilesOfBigCube22011`：网格支 `q∤k` 归网格归约、
  `q∣k` 构造 SqDvd 全部假设归上条；`D²∣N` 支全奇
  矛盾、二元精确化 `N = D²F`（六轴位）。A1 若供给
  regular-grid 本体 `⟨k,0<k,hgrid⟩` + 见证 `q ≤ k`，
  接口即本文件 `hgrid_case` 的输入形（网格 + 见证），
  或直接消费 `tiles_of_bigCube_of_cores` 结论析取。

未闭合，逐卡点（最小缺失命题）：
1. **两网格核心11 本体**（A2 单射层 / A3 非单射层）：
   `GridTiles220InjectiveSmallCore11`、
   `GridTiles220NonInjectiveSmallCore11` 在本文件为
   显式假设传入（不打包 supply Prop）；其本体
   （comparer/bundle 对齐、中间 k 排除、Y 侧 shear）
   见 75B10 残余登记。两核心闭合后，本文件两归约
   的网格支即无条件。
2. **§5 二元入射/shear 本体**（与 A5 接口）：余形
   统一为 `E=2`、奇素数 `F<D`、`N=D²F`（SqDvd 两形
   `p=2,r<q,N=rq²`/`r=2,p<q,N=pq²`；BigCube 另四形
   `q=2,p<r,N=pr²`/`q=2,r<p,N=rp²`/
   `p=2,q<r,N=qr²`/`r=2,q<p,N=qp²`），在其余原假设
   （谱对、FullPrim、FullLowStar、纯顶-free、残余
   非空分解）下缺：(a) actual Δ 对/零点族导出
   （`F¹D²`、`F¹D¹` 阶零点经 Galois 覆盖）；
   (b) 特征 2 约化得每 `(F-low, exact D)` 计数
   mod 2 同余 ⇒ 恰 1 的图结构（接收器已备：
   66C1 `signed_moment_eq_zero_of_binary_pair`/
   `lowR_fiber_card_congr_two_of_binary_pair`、
   64C1 `congr_two_of_dft_modes`/`tilesG_of_mod2_dft`、
   63B3 `tilesG_of_congr_two_counts`，但 Δ 对存在性
   与模消失导出未形式化——中心残余同 topQ 不同 topP
   点对不存在，Δ 须经臂点构造）；(c) Y 侧 shear
   补集 `ψ(f) ∈ {0,f,Df}` 三案 Fourier 避零
   （接收器 63B3 `tilesWith_shear_of_diff_avoid`）。
   A5 若证一般 `E=2` §5 定理（上述假设形 ⇒ 双岸
   铺砌），两归约即闭合（模两网格核心）。
3. `TilesOfSqDvd22011`/`TilesOfBigCube22011` 本体
   **未无条件闭合**：结论为双岸铺砌 ∨ §5 精确形
   析取，不冒充原核心。核心结论不强于原分支：
   六案/网格支已真证，残余恰 §5 原分支形。
   原签名未改，无新定义/supply Prop，无 sorry/新公理。
   两大定理用 `set_option maxHeartbeats 1600000`。
-/

#check @SquareBatch11C.TilesOfSqDvd22011
#check @SquareBatch11C.TilesOfBigCube22011
#check @cube_rotate
#check @cube_rotate2
#check @lineUnion_image_rotate
#check @noTopLine_image_rotate2
#check @topMoment_image_rotate
#check @fullLowStar_image_rotate2
#check @cubeBound_lt_max
#check @sq_dvd_or_grid_q
#check @sq_dvd_or_grid_r
#check @sq_dvd_or_grid_p
#check @tiles_of_regularGrid_of_cores
#check @tiles_of_sqDvd_of_cores
#check @cubeBound_lt_mul_pr
#check @tiles_of_bigCube_of_cores
#check @example76a4_grid_235
#check @example76a4_sqDvd_235
#print axioms cube_rotate
#print axioms lineUnion_image_rotate
#print axioms topMoment_image_rotate
#print axioms fullLowStar_image_rotate2
#print axioms cubeBound_lt_max
#print axioms sq_dvd_or_grid_r
#print axioms sq_dvd_or_grid_p
#print axioms tiles_of_regularGrid_of_cores
#print axioms tiles_of_sqDvd_of_cores
#print axioms cubeBound_lt_mul_pr
#print axioms tiles_of_bigCube_of_cores
#print axioms example76a4_grid_235
#print axioms example76a4_sqDvd_235


end PaqBRC.SquareBatch76A4
