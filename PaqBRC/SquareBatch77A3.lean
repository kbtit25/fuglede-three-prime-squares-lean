module

public import PaqBRC.SquareBatch76A4
public import PaqBRC.SquareBatch76A2
public import PaqBRC.SquareBatch76A1
public import PaqBRC.SquareBatch76A3
public import PaqBRC.SquareBatch75B3

@[expose] public section

/-!
# 三平方 batch77 线 A3：note-220 集成
（`TilesOfSqDvd22011` / `TilesOfBigCube22011`）

路线：76A4 两归约（`tiles_of_sqDvd_of_cores` /
`tiles_of_bigCube_of_cores`）+ 76A2 单射层核心无条件
（`gridTiles220InjectiveSmallCore11_76A2`，不重复证）
⇒ 两核心只剩 §5 二元精确形 `N = D²F`（`E = 2`）析取。
§5 形经轴置换搬到 `(F, 2, D)` 后构造原核心
`BinaryComparator22011` 的全部假设：第三分支
（大立方见证：平均立方 `D/2 ≥ 2` + 立方界 +
纯顶-free ⇒ 立方内点对给出 PairType/TripleType），
其结论右支含 `∀ cube < 2`，与见证矛盾，故双岸铺砌。
剩余原类型参数恰：77A2 `GridTiles220NonInjectiveSmallCore11`
与 77A1 `BinaryComparator22011`（原签名逐字，不造新 supply）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch77A3

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 置换的加法等价与 TilesG 搬运 -/

def rotateEquiv77 : Sq p q r ≃+ Sq q r p where
  toFun := rotate
  invFun := rotate2
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

def rotate2Equiv77 : Sq p q r ≃+ Sq r p q where
  toFun := rotate2
  invFun := rotate
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

def swap23Equiv77 : Sq p q r ≃+ Sq p r q where
  toFun := swap23
  invFun := swap23
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

theorem tilesG_image_rotate77 {X : Finset (Sq p q r)} :
    SquareMissing.TilesG (X.image rotate) ↔
      SquareMissing.TilesG X :=
  SquareBatch13A.tilesG_image_addEquiv rotateEquiv77

theorem tilesG_image_rotate2_77 {X : Finset (Sq p q r)} :
    SquareMissing.TilesG (X.image rotate2) ↔
      SquareMissing.TilesG X :=
  SquareBatch13A.tilesG_image_addEquiv rotate2Equiv77

theorem tilesG_image_swap23_77 {X : Finset (Sq p q r)} :
    SquareMissing.TilesG (X.image swap23) ↔
      SquareMissing.TilesG X :=
  SquareBatch13A.tilesG_image_addEquiv swap23Equiv77

/-! ## 1. 纯顶沿置换拉回（否定形搬运） -/

theorem pureTopQ_of_pureTopP_image_rotate {X : Finset (Sq p q r)}
    (h : PureTopP (X.image rotate)) : PureTopQ X := by
  obtain ⟨u, hu, u', hu', hcoord, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', congrArg Prod.snd hcoord, congrArg Prod.fst hcoord, hlow, htop⟩

theorem pureTopR_of_pureTopQ_image_rotate {X : Finset (Sq p q r)}
    (h : PureTopQ (X.image rotate)) : PureTopR X := by
  obtain ⟨u, hu, u', hu', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', h2, h1, hlow, htop⟩

theorem pureTopP_of_pureTopR_image_rotate {X : Finset (Sq p q r)}
    (h : PureTopR (X.image rotate)) : PureTopP X := by
  obtain ⟨u, hu, u', hu', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', Prod.ext h1 h2, hlow, htop⟩

theorem pureTopR_of_pureTopP_image_rotate2 {X : Finset (Sq p q r)}
    (h : PureTopP (X.image rotate2)) : PureTopR X := by
  obtain ⟨u, hu, u', hu', hcoord, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', (congrArg Prod.fst hcoord :
    (rotate2 x).2.1 = (rotate2 x').2.1),
    (congrArg Prod.snd hcoord :
    (rotate2 x).2.2 = (rotate2 x').2.2), hlow, htop⟩

theorem pureTopP_of_pureTopQ_image_rotate2 {X : Finset (Sq p q r)}
    (h : PureTopQ (X.image rotate2)) : PureTopP X := by
  obtain ⟨u, hu, u', hu', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', Prod.ext h2 h1, hlow, htop⟩

theorem pureTopQ_of_pureTopR_image_rotate2 {X : Finset (Sq p q r)}
    (h : PureTopR (X.image rotate2)) : PureTopQ X := by
  obtain ⟨u, hu, u', hu', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', h2, h1, hlow, htop⟩

theorem pureTopP_of_pureTopP_image_swap23 {X : Finset (Sq p q r)}
    (h : PureTopP (X.image swap23)) : PureTopP X := by
  obtain ⟨u, hu, u', hu', hcoord, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', Prod.ext (congrArg Prod.snd hcoord) (congrArg Prod.fst hcoord), hlow, htop⟩

theorem pureTopR_of_pureTopQ_image_swap23 {X : Finset (Sq p q r)}
    (h : PureTopQ (X.image swap23)) : PureTopR X := by
  obtain ⟨u, hu, u', hu', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', h1, h2, hlow, htop⟩

theorem pureTopQ_of_pureTopR_image_swap23 {X : Finset (Sq p q r)}
    (h : PureTopR (X.image swap23)) : PureTopQ X := by
  obtain ⟨u, hu, u', hu', h1, h2, hlow, htop⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hu'
  exact ⟨x, hx, x', hx', h1, h2, hlow, htop⟩

/-! ## 2. 残余分解沿置换搬运 -/

theorem residual_image_rotate77 {Y : Finset (Sq p q r)}
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty) :
    ∃ L R : Finset (Sq q r p), L ⊆ centerCube (Y.image rotate) ∧
      R ⊆ centerCube (Y.image rotate) ∧ Disjoint L R ∧
      L ∪ R = centerCube (Y.image rotate) ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq q r p), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop,
    hRne⟩ := hres
  refine ⟨L.image rotate, R.image rotate, ?_, ?_, ?_, ?_,
    SquareBatch76A4.lineUnion_image_rotate hline,
    SquareBatch76A4.noTopLine_image_rotate hfree, ?_, ?_⟩
  · rw [SquareBatch76A4.centerCube_rotate]
    exact image_subset_image hL
  · rw [SquareBatch76A4.centerCube_rotate]
    exact image_subset_image hR
  · rw [disjoint_left] at hdisj ⊢
    intro u hu hu'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', hx'eq⟩ := mem_image.mp hu'
    exact hdisj hx (rotate_injective hx'eq ▸ hx')
  · rw [← image_union, hunion,
      SquareBatch76A4.centerCube_rotate]
  · rw [SquareBatch76A4.topMoment_image_rotate]; exact htop
  · exact image_nonempty.mpr hRne

theorem residual_image_rotate2_77 {Y : Finset (Sq p q r)}
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty) :
    ∃ L R : Finset (Sq r p q), L ⊆ centerCube (Y.image rotate2) ∧
      R ⊆ centerCube (Y.image rotate2) ∧ Disjoint L R ∧
      L ∪ R = centerCube (Y.image rotate2) ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq r p q), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop,
    hRne⟩ := hres
  refine ⟨L.image rotate2, R.image rotate2, ?_, ?_, ?_, ?_,
    SquareBatch76A4.lineUnion_image_rotate2 hline,
    SquareBatch76A4.noTopLine_image_rotate2 hfree, ?_, ?_⟩
  · rw [SquareBatch76A4.centerCube_rotate2]
    exact image_subset_image hL
  · rw [SquareBatch76A4.centerCube_rotate2]
    exact image_subset_image hR
  · rw [disjoint_left] at hdisj ⊢
    intro u hu hu'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', hx'eq⟩ := mem_image.mp hu'
    exact hdisj hx (rotate2_injective hx'eq ▸ hx')
  · rw [← image_union, hunion,
      SquareBatch76A4.centerCube_rotate2]
  · rw [SquareBatch76A4.topMoment_image_rotate2]; exact htop
  · exact image_nonempty.mpr hRne

theorem residual_image_swap23_77 {Y : Finset (Sq p q r)}
    (hres : ∃ L R : Finset (Sq p q r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p q r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty) :
    ∃ L R : Finset (Sq p r q), L ⊆ centerCube (Y.image swap23) ∧
      R ⊆ centerCube (Y.image swap23) ∧ Disjoint L R ∧
      L ∪ R = centerCube (Y.image swap23) ∧ LineUnion L ∧
      (∀ ℓ : Finset (Sq p r q), IsTopLine ℓ → ¬ ℓ ⊆ R) ∧
      topMoment R = 0 ∧ R.Nonempty := by
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop,
    hRne⟩ := hres
  refine ⟨L.image swap23, R.image swap23, ?_, ?_, ?_, ?_,
    SquareBatch76A1.lineUnion_image_swap23 hline,
    SquareBatch76A1.noTopLine_image_swap23 hfree, ?_, ?_⟩
  · rw [SquareBatch76A1.centerCube_image_swap23]
    exact image_subset_image hL
  · rw [SquareBatch76A1.centerCube_image_swap23]
    exact image_subset_image hR
  · rw [disjoint_left] at hdisj ⊢
    intro u hu hu'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨x', hx', hx'eq⟩ := mem_image.mp hu'
    exact hdisj hx (swap23_injective hx'eq ▸ hx')
  · rw [← image_union, hunion,
      SquareBatch76A1.centerCube_image_swap23]
  · rw [SquareBatch5C.topMoment_image_swap23]; exact htop
  · exact image_nonempty.mpr hRne

/-! ## 3. 大立方 ⇒ PairType/TripleType（纯顶-free） -/

theorem pairType_or_triple_of_cube_card_ge_two77
    {X : Finset (Sq p q r)} (hnoP : ¬ PureTopP X)
    (hnoQ : ¬ PureTopQ X) (hnoR : ¬ PureTopR X)
    {a b c : ℕ} (hcard : 2 ≤ (cube X a b c).card) :
    SquareBatch4C.PairType01 X ∨ SquareBatch4C.PairType02 X ∨
      SquareBatch4C.PairType12 X ∨ SquareBatch4C.TripleType X := by
  classical
  obtain ⟨x, hx, x', hx', hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (cube X a b c).card)
  obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.mp hx
  obtain ⟨hx'X, h1', h2', h3'⟩ := mem_filter.mp hx'
  have hlowP : lowP x = lowP x' := by rw [h1, h1']
  have hlowQ : lowQ x = lowQ x' := by rw [h2, h2']
  have hlowR : lowR x = lowR x' := by rw [h3, h3']
  by_cases hP : topP x = topP x' <;>
    by_cases hQ : topQ x = topQ x' <;>
    by_cases hR : topR x = topR x'
  · exact absurd (eq_of_low_top hlowP hP hlowQ hQ hlowR hR) hne
  · exact absurd ⟨x, hxX, x', hx'X,
      SquareBatch65C1.fst_eq_of_lowP_topP hlowP hP,
      SquareBatch76A3.snd_fst_eq_of_lowQ_topQ hlowQ hQ,
      hlowR, hR⟩ hnoR
  · exact absurd ⟨x, hxX, x', hx'X,
      SquareBatch65C1.fst_eq_of_lowP_topP hlowP hP,
      SquareBatch65C1.snd_snd_eq_of_lowR_topR hlowR hR,
      hlowQ, hQ⟩ hnoQ
  · refine Or.inr (Or.inr (Or.inl ⟨x, hxX, x', hx'X,
      hlowP, hlowQ, hlowR, ?_⟩))
    ext i
    fin_cases i <;>
      simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]
  · exact absurd ⟨x, hxX, x', hx'X,
      Prod.ext
        (SquareBatch76A3.snd_fst_eq_of_lowQ_topQ hlowQ hQ)
        (SquareBatch65C1.snd_snd_eq_of_lowR_topR hlowR hR),
      hlowP, hP⟩ hnoP
  · refine Or.inr (Or.inl ⟨x, hxX, x', hx'X,
      hlowP, hlowQ, hlowR, ?_⟩)
    ext i
    fin_cases i <;>
      simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]
  · refine Or.inl ⟨x, hxX, x', hx'X, hlowP, hlowQ, hlowR, ?_⟩
    ext i
    fin_cases i <;>
      simp [SquareBatch2B.mem_topDiffSet, hP, hQ, hR]
  · exact Or.inr (Or.inr (Or.inr
      ⟨x, hxX, x', hx'X, hlowP, hlowQ, hlowR, hP, hQ, hR⟩))

/-! ## 4. §5 二元形 `(F, 2, D)`，`N = D²F`：经原
`BinaryComparator22011` 第三分支闭合 -/

theorem tiles_of_binaryForm77
    (hbin : SquareBatch11C.BinaryComparator22011)
    {F D : ℕ} [NeZero F] [NeZero D] (hF : F.Prime)
    (hD : D.Prime) (hF2 : F ≠ 2) (hD2 : D ≠ 2) (hFD : F ≠ D)
    {X Y : Finset (Sq F 2 D)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq F 2 D), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq F 2 D), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hN : X.card = D ^ 2 * F) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  classical
  obtain ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop,
    hRne⟩ := hres
  have hresdata := SquareBatch9C.residualData_of_residual hF
    (by norm_num) hD hF2 hFD (Ne.symm hD2) hs hX
    ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩
  have hodd := SquareBatch10C.oddProdDvd_of_residual hF
    (by norm_num) hD hF2 hFD (Ne.symm hD2) hresdata
  have hboundData := SquareBatch11C.cubeBoundData11_of_hyps hF
    (by norm_num) hD hF2 hFD (Ne.symm hD2) hs hY hnoP hnoQ hnoR
  -- 平均立方见证：`N = D²F`、`2FD` 个立方 ⇒ 某立方 ≥ 2
  obtain ⟨a, -, b, -, c, -, havg⟩ :=
    (SquareBatch11C.averageData11_of_primes hF (by norm_num)
      hD (X := X)).1
  have hD3 : 3 ≤ D := by
    have := hD.two_le; omega
  have hk2 : 2 ≤ (cube X a b c).card := by
    by_contra hcon
    push Not at hcon
    rw [hN] at havg
    nlinarith [mul_pos hF.pos hD.pos, havg, hcon, hD3,
      hF.pos]
  have hbranch :
      ((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
          ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∧
        (∃ y ∈ Y, ∃ z ∈ Y, y.1 = z.1 ∧ y.2.2 = z.2.2 ∧
          lowQ y ≠ lowQ z) ∧
        F ∣ X.card ∧ D ∣ X.card ∧ (PureTopQ Y → 4 ∣ X.card)) ∨
       ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
        (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
          ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 → lowR y' = 0 →
          topP y = topP y' ∧ topR y = topR y') ∧
        ∃ u v : ℕ,
          (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
            topP y = u ∧ topR y = v) ∧
          (∀ z ∈ R, topP z ≠ u ∨ topR z ≠ v) ∧
          (∀ z ∈ R, topP z = u ∨ topR z = v)) ∨
       (¬ (∀ a b c, (cube X a b c).card < 2) ∧
        ∃ a b c : ℕ, 2 ≤ (cube X a b c).card ∧
          (cube X a b c).card ≤
            SquareBatch7C.cubeBound F 2 D ∧
          (SquareBatch4C.PairType01 X ∨
           SquareBatch4C.PairType02 X ∨
           SquareBatch4C.PairType12 X ∨
           SquareBatch4C.TripleType X)) ∨
       (¬ PureTopQ Y ∧
        ((∃ y ∈ Y, lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
            ∃ z ∈ R, topP z = topP y ∧ topR z = topR y) ∨
         (∃ y zP zR zM : Sq F 2 D, y ∈ Y ∧ zP ∈ Y ∧ zR ∈ Y ∧
            zM ∈ Y ∧
            lowP y = 0 ∧ lowQ y ≠ 0 ∧ lowR y = 0 ∧
            lowP zP = 0 ∧ lowQ zP = 0 ∧ lowR zP = 0 ∧
            lowP zR = 0 ∧ lowQ zR = 0 ∧ lowR zR = 0 ∧
            lowP zM = 0 ∧ lowQ zM = 0 ∧ lowR zM = 0 ∧
            topP y ≠ topP zP ∧ topR y = topR zP ∧
            topR y ≠ topR zR ∧ topP y = topP zR ∧
            topP y ≠ topP zM ∧ topR y ≠ topR zM) ∨
         ((∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
            ∀ z ∈ R, topP z ≠ topP y ∨ topR z ≠ topR y) ∧
          (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
            ∀ z ∈ R, topP z = topP y ∨ topR z = topR y) ∧
          (∀ y ∈ Y, lowP y = 0 → lowQ y ≠ 0 → lowR y = 0 →
            ∀ y' ∈ Y, lowP y' = 0 → lowQ y' ≠ 0 →
            lowR y' = 0 →
            topP y = topP y' ∧ topR y = topR y')))) :=
    Or.inr (Or.inr (Or.inl
      ⟨fun hall => by
        have := hall a b c; omega,
       a, b, c, hk2, hboundData a b c,
       pairType_or_triple_of_cube_card_ge_two77 hnoP hnoQ hnoR
         hk2⟩))
  have hdata9 : PureTopP Y ∧ PureTopR Y ∧ F ∣ X.card ∧
      D ∣ X.card ∧ F ≠ 2 ∧ D ≠ 2 :=
    ⟨(hresdata.1 hF2).1, (hresdata.2.2 hD2).1,
     (hresdata.1 hF2).2, (hresdata.2.2 hD2).2, hF2, hD2⟩
  have hFDdvd : F * D ∣ X.card := hodd.2.2.1 rfl
  have hNpos : 0 < X.card := by
    rw [hN]; exact mul_pos (pow_pos hD.pos 2) hF.pos
  have hextra10 :
      SquareBatch10C.BinaryComparator220Extra10 F 2 D X Y := by
    refine ⟨hodd, hFDdvd, fun hpure => ?_,
      (SquareBatch10C.armTot_eq_aCount_of_prime_eq_two
        (Y := Y)).2.1 rfl,
      Nat.le_of_dvd hNpos hFDdvd⟩
    have h2dvd : 2 ∣ X.card := by
      have hd := dvd_card_of_pureTopQ (by norm_num) hs.symm
        hpure
      rw [← hs.card_eq] at hd
      exact hd
    have hcop : Nat.Coprime 2 (F * D) :=
      Nat.Coprime.mul_right
        ((Nat.coprime_primes (by norm_num) hF).mpr
          (fun e => hF2 e.symm))
        ((Nat.coprime_primes (by norm_num) hD).mpr
          (fun e => hD2 e.symm))
    have hmul := SquareBatch9C.mul_dvd_of_coprime_dvd hcop
      h2dvd hFDdvd
    rwa [← mul_assoc] at hmul
  have hextra :
      SquareBatch11C.BinaryComparator220Extra11 F 2 D X Y R :=
    ⟨hextra10, hboundData,
     SquareBatch11C.averageData11_of_primes hF (by norm_num) hD,
     fun u v hhole => by
       rw [SquareBatch2B.armTot_image_ePt_one]
       exact SquareBatch11C.armQ_card_le_two_of_hole rfl hhole,
     fun u v hcross =>
       SquareBatch11C.card_le_of_cross hF (by norm_num) hD
         (fun z hz => by
           have hzC := hR hz
           exact ⟨(mem_filter.mp hzC).2.1,
             (mem_filter.mp hzC).2.2.1,
             (mem_filter.mp hzC).2.2.2⟩) hcross⟩
  rcases hbin hF (by norm_num) hD hF2 hFD (Ne.symm hD2) hs hX
      hY hnoP hnoQ hnoR L R hL hR hdisj hunion hline hfree
      htop hRne rfl hbranch hdata9 hextra with htiles | hbad
  · exact htiles
  · obtain ⟨-, -, hcube_lt, -⟩ := hbad
    have := hcube_lt a b c
    omega

/-! ## 5. 两原核心组装：76A4 归约 + 76A2 无条件 +
§5 形经置换归 `tiles_of_binaryForm77`。
剩余原参数恰 77A2 非单射核心与 77A1 二元比较核心。 -/

theorem tilesOfSqDvd22011_of_cores77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hbin : SquareBatch11C.BinaryComparator22011) :
    SquareBatch11C.TilesOfSqDvd22011 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres hqdvd hnotlarge hpdvd hrdvd hbound hcase hdata9
    hextra
  rcases SquareBatch76A4.tiles_of_sqDvd_of_cores
      SquareBatch76A2.gridTiles220InjectiveSmallCore11_76A2
      hnoninj hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR
      hres hqdvd hnotlarge hpdvd hrdvd hbound hcase hdata9
      hextra with htiles | ⟨hp2, hrq, hNform⟩ |
      ⟨hr2, hpq', hNform⟩
  · exact htiles
  · -- §5 形 `p = 2, r < q, N = r q²`：rotate2 → `(r, 2, q)`
    subst hp2
    have hr2 : r ≠ 2 := fun e => hpr e.symm
    have hq2 : q ≠ 2 := fun e => hpq e.symm
    have h := tiles_of_binaryForm77 hbin hr hq hr2 hq2
      (Ne.symm hqr) (spectralPair_rotate2 hs)
      (SquareBatch76A4.fullPrimPair_image_rotate2 hX)
      (SquareBatch76A4.fullLowStar_image_rotate2 hY)
      (fun hh => hnoR
        (pureTopR_of_pureTopP_image_rotate2 hh))
      (fun hh => hnoP
        (pureTopP_of_pureTopQ_image_rotate2 hh))
      (fun hh => hnoQ
        (pureTopQ_of_pureTopR_image_rotate2 hh))
      (residual_image_rotate2_77 hres)
      (by rw [card_image_of_injective _ rotate2_injective,
        hNform]; ring)
    exact ⟨tilesG_image_rotate2_77.mp h.1,
      tilesG_image_rotate2_77.mp h.2⟩
  · -- §5 形 `r = 2, p < q, N = p q²`：swap23 → `(p, 2, q)`
    subst hr2
    have hp2 : p ≠ 2 := fun e => hpr e
    have hq2 : q ≠ 2 := fun e => hqr e
    have h := tiles_of_binaryForm77 hbin hp hq hp2 hq2 hpq
      (spectralPair_swap23 hs)
      (SquareBatch76A1.fullPrimPair_image_swap23 hX)
      (SquareBatch76A1.fullLowStar_image_swap23 hY)
      (fun hh => hnoP
        (pureTopP_of_pureTopP_image_swap23 hh))
      (fun hh => hnoR
        (pureTopR_of_pureTopQ_image_swap23 hh))
      (fun hh => hnoQ
        (pureTopQ_of_pureTopR_image_swap23 hh))
      (residual_image_swap23_77 hres)
      (by rw [card_image_of_injective _ swap23_injective,
        hNform]; ring)
    exact ⟨tilesG_image_swap23_77.mp h.1,
      tilesG_image_swap23_77.mp h.2⟩

theorem tilesOfBigCube22011_of_cores77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hbin : SquareBatch11C.BinaryComparator22011) :
    SquareBatch11C.TilesOfBigCube22011 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres hbig hnotlarge hbound hqcase hwit hdata9 hextra
  rcases SquareBatch76A4.tiles_of_bigCube_of_cores
      SquareBatch76A2.gridTiles220InjectiveSmallCore11_76A2
      hnoninj hp hq hr hpq hpr hqr hs hX hY hnoP hnoQ hnoR
      hres hbig hnotlarge hbound hqcase hwit hdata9 hextra with
    htiles | ⟨hp2, hrq, hNform⟩ | ⟨hr2, hpq', hNform⟩ |
    ⟨hq2, hpr', hNform⟩ | ⟨hq2, hrp, hNform⟩ |
    ⟨hp2, hqr', hNform⟩ | ⟨hr2, hqp, hNform⟩
  · exact htiles
  · -- `p = 2, r < q, N = r q²`：rotate2 → `(r, 2, q)`
    subst hp2
    have hr2 : r ≠ 2 := fun e => hpr e.symm
    have hq2 : q ≠ 2 := fun e => hpq e.symm
    have h := tiles_of_binaryForm77 hbin hr hq hr2 hq2
      (Ne.symm hqr) (spectralPair_rotate2 hs)
      (SquareBatch76A4.fullPrimPair_image_rotate2 hX)
      (SquareBatch76A4.fullLowStar_image_rotate2 hY)
      (fun hh => hnoR
        (pureTopR_of_pureTopP_image_rotate2 hh))
      (fun hh => hnoP
        (pureTopP_of_pureTopQ_image_rotate2 hh))
      (fun hh => hnoQ
        (pureTopQ_of_pureTopR_image_rotate2 hh))
      (residual_image_rotate2_77 hres)
      (by rw [card_image_of_injective _ rotate2_injective,
        hNform]; ring)
    exact ⟨tilesG_image_rotate2_77.mp h.1,
      tilesG_image_rotate2_77.mp h.2⟩
  · -- `r = 2, p < q, N = p q²`：swap23 → `(p, 2, q)`
    subst hr2
    have hp2 : p ≠ 2 := fun e => hpr e
    have hq2 : q ≠ 2 := fun e => hqr e
    have h := tiles_of_binaryForm77 hbin hp hq hp2 hq2 hpq
      (spectralPair_swap23 hs)
      (SquareBatch76A1.fullPrimPair_image_swap23 hX)
      (SquareBatch76A1.fullLowStar_image_swap23 hY)
      (fun hh => hnoP
        (pureTopP_of_pureTopP_image_swap23 hh))
      (fun hh => hnoR
        (pureTopR_of_pureTopQ_image_swap23 hh))
      (fun hh => hnoQ
        (pureTopQ_of_pureTopR_image_swap23 hh))
      (residual_image_swap23_77 hres)
      (by rw [card_image_of_injective _ swap23_injective,
        hNform]; ring)
    exact ⟨tilesG_image_swap23_77.mp h.1,
      tilesG_image_swap23_77.mp h.2⟩
  · -- `q = 2, p < r, N = p r²`：恒等 `(p, 2, r)`
    subst hq2
    have hp2 : p ≠ 2 := fun e => hpq e
    have hr2 : r ≠ 2 := fun e => hqr e.symm
    exact tiles_of_binaryForm77 hbin hp hr hp2 hr2 hpr hs hX hY
      hnoP hnoQ hnoR hres (by rw [hNform]; ring)
  · -- `q = 2, r < p, N = r p²`：swap23∘rotate → `(r, 2, p)`
    subst hq2
    have hp2 : p ≠ 2 := fun e => hpq e
    have hr2 : r ≠ 2 := fun e => hqr e.symm
    have h := tiles_of_binaryForm77 hbin hr hp hr2 hp2
      (Ne.symm hpr)
      (spectralPair_rotate (spectralPair_swap23 hs))
      (SquareBatch76A4.fullPrimPair_image_rotate
        (SquareBatch76A1.fullPrimPair_image_swap23 hX))
      (SquareBatch76A4.fullLowStar_image_rotate
        (SquareBatch76A1.fullLowStar_image_swap23 hY))
      (fun hh => hnoR (pureTopR_of_pureTopQ_image_swap23
        (pureTopQ_of_pureTopP_image_rotate hh)))
      (fun hh => hnoQ (pureTopQ_of_pureTopR_image_swap23
        (pureTopR_of_pureTopQ_image_rotate hh)))
      (fun hh => hnoP (pureTopP_of_pureTopP_image_swap23
        (pureTopP_of_pureTopR_image_rotate hh)))
      (residual_image_rotate77 (residual_image_swap23_77 hres))
      (by
        rw [card_image_of_injective _ rotate_injective,
          card_image_of_injective _ swap23_injective, hNform]
        ring)
    exact ⟨tilesG_image_swap23_77.mp
        (tilesG_image_rotate77.mp h.1),
      tilesG_image_swap23_77.mp
        (tilesG_image_rotate77.mp h.2)⟩
  · -- `p = 2, q < r, N = q r²`：
    -- swap23∘rotate∘rotate → `(q, 2, r)`
    subst hp2
    have hq2 : q ≠ 2 := fun e => hpq e.symm
    have hr2 : r ≠ 2 := fun e => hpr e.symm
    have h := tiles_of_binaryForm77 hbin hq hr hq2 hr2 hqr
      (spectralPair_rotate (spectralPair_rotate
        (spectralPair_swap23 hs)))
      (SquareBatch76A4.fullPrimPair_image_rotate
        (SquareBatch76A4.fullPrimPair_image_rotate
          (SquareBatch76A1.fullPrimPair_image_swap23 hX)))
      (SquareBatch76A4.fullLowStar_image_rotate
        (SquareBatch76A4.fullLowStar_image_rotate
          (SquareBatch76A1.fullLowStar_image_swap23 hY)))
      (fun hh => hnoQ (pureTopQ_of_pureTopR_image_swap23
        (pureTopR_of_pureTopQ_image_rotate
          (pureTopQ_of_pureTopP_image_rotate hh))))
      (fun hh => hnoP (pureTopP_of_pureTopP_image_swap23
        (pureTopP_of_pureTopR_image_rotate
          (pureTopR_of_pureTopQ_image_rotate hh))))
      (fun hh => hnoR (pureTopR_of_pureTopQ_image_swap23
        (pureTopQ_of_pureTopP_image_rotate
          (pureTopP_of_pureTopR_image_rotate hh))))
      (residual_image_rotate77 (residual_image_rotate77
        (residual_image_swap23_77 hres)))
      (by
        rw [card_image_of_injective _ rotate_injective,
          card_image_of_injective _ rotate_injective,
          card_image_of_injective _ swap23_injective, hNform]
        ring)
    exact ⟨tilesG_image_swap23_77.mp
        (tilesG_image_rotate77.mp
          (tilesG_image_rotate77.mp h.1)),
      tilesG_image_swap23_77.mp
        (tilesG_image_rotate77.mp
          (tilesG_image_rotate77.mp h.2))⟩
  · -- `r = 2, q < p, N = q p²`：rotate → `(q, 2, p)`
    subst hr2
    have hp2 : p ≠ 2 := fun e => hpr e
    have hq2 : q ≠ 2 := fun e => hqr e
    have h := tiles_of_binaryForm77 hbin hq hp hq2 hp2
      (Ne.symm hpq) (spectralPair_rotate hs)
      (SquareBatch76A4.fullPrimPair_image_rotate hX)
      (SquareBatch76A4.fullLowStar_image_rotate hY)
      (fun hh => hnoQ
        (pureTopQ_of_pureTopP_image_rotate hh))
      (fun hh => hnoR
        (pureTopR_of_pureTopQ_image_rotate hh))
      (fun hh => hnoP
        (pureTopP_of_pureTopR_image_rotate hh))
      (residual_image_rotate77 hres)
      (by rw [card_image_of_injective _ rotate_injective,
        hNform]; ring)
    exact ⟨tilesG_image_rotate77.mp h.1,
      tilesG_image_rotate77.mp h.2⟩

/-- **220 供给组装**：77A2 非单射核心 + 77A1 二元比较核心
（原签名）⇒ `PureFreeResidualSupply`（2B 原签名），
单射核心由 76A2 无条件供给。 -/
theorem pureFreeResidual_of_cores77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hbin : SquareBatch11C.BinaryComparator22011) :
    SquareBatch2B.PureFreeResidualSupply :=
  SquareBatch75B3.pureFreeResidual_of_cores75
    (tilesOfSqDvd22011_of_cores77 hnoninj hbin)
    (tilesOfBigCube22011_of_cores77 hnoninj hbin)
    hbin
    SquareBatch76A2.gridTiles220InjectiveSmallCore11_76A2
    hnoninj

/-! ## 6. 回归（真调用） -/

example (hbin : SquareBatch11C.BinaryComparator22011)
    {X Y : Finset (Sq 3 2 5)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    (hres : ∃ L R : Finset (Sq 3 2 5), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq 3 2 5), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty)
    (hN : X.card = 5 ^ 2 * 3) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  tiles_of_binaryForm77 hbin (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hs hX hY hnoP
    hnoQ hnoR hres hN

example
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11)
    (hbin : SquareBatch11C.BinaryComparator22011) :
    SquareBatch11C.TilesOfSqDvd22011 ∧
      SquareBatch11C.TilesOfBigCube22011 ∧
      SquareBatch2B.PureFreeResidualSupply :=
  ⟨tilesOfSqDvd22011_of_cores77 hnoninj hbin,
   tilesOfBigCube22011_of_cores77 hnoninj hbin,
   pureFreeResidual_of_cores77 hnoninj hbin⟩

/-! ## 残余登记（精确，不冒充闭合）

已闭合（actual 谱对/残余/图计数，无新 supply Prop）：
* §5 二元形 `(F,2,D)`、`N = D²F` 本体
  `tiles_of_binaryForm77`：构造原核心
  `BinaryComparator22011` 全部假设（第三分支大立方
  见证 + PairType/TripleType + Extra11 全数据），
  其结论右支 `∀ cube < 2` 与见证矛盾 ⇒ 双岸铺砌。
  注：此路线不消费 76A5 五比较对；比较对统一化仍是
  77A1 证 `BinaryComparator22011` 本体的事。
* `TilesOfSqDvd22011` / `TilesOfBigCube22011` 组装
  `tilesOfSqDvd22011_of_cores77` /
  `tilesOfBigCube22011_of_cores77`：76A4 归约 +
  76A2 单射核心无条件供给 + §5 六轴位形
  （rotate2/swap23/恒等/swap23∘rotate/
  swap23∘rotate∘rotate/rotate）逐形搬运闭合。
* `pureFreeResidual_of_cores77`：同两参数 ⇒
  `PureFreeResidualSupply`（75B3 链真消费）。

未闭合，确切剩余原类型参数（逐字原签名）：
1. `SquareBatch11C.GridTiles220NonInjectiveSmallCore11`
   （77A2 线；本文件写作时其模块未落地最终核心定理）。
2. `SquareBatch11C.BinaryComparator22011`
   （77A1 线；同上）。
两参数落地后本文件三定理即无条件给出两原核心与
220 供给；在此之前不标两核心无条件闭合。
原签名未改，无新定义/supply Prop（置换 AddEquiv 为
搬运工具，非核心替代），无 sorry/新公理。
-/

#check @SquareBatch11C.TilesOfSqDvd22011
#check @SquareBatch11C.TilesOfBigCube22011
#check @tiles_of_binaryForm77
#check @tilesOfSqDvd22011_of_cores77
#check @tilesOfBigCube22011_of_cores77
#check @pureFreeResidual_of_cores77
#print axioms tilesG_image_rotate77
#print axioms pairType_or_triple_of_cube_card_ge_two77
#print axioms tiles_of_binaryForm77
#print axioms tilesOfSqDvd22011_of_cores77
#print axioms tilesOfBigCube22011_of_cores77
#print axioms pureFreeResidual_of_cores77

end PaqBRC.SquareBatch77A3
