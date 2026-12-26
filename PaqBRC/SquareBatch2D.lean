module

public import PaqBRC.SquareStar
public import PaqBRC.SquareMissing
public import PaqBRC.SquareBranches
public import PaqBRC.ReverseT2

@[expose] public section

/-!
# 三平方支线第二批 D 路：顶层正向条件组装 + 反向评估子结论

纸稿：`~/workspace/fuglede_square/纸稿/note-222.md` §0–§4；
分支图：`BRANCH_MAP_SQUARE.md`（第一批三模块）。
环境恒为三平方 `Sq p q r = ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，
`p q r` 两两不同素数（允许 2）；不添大小门槛、点数假设。

## 正向（条件组装，不标「三平方正向过 Lean」）

顶层定理 `square_forward_of_supplies`：非空真实谱对 ⇒ 原两边都
`TilesG`，以剩余供给 `ForwardSupplies p q r` 为显式参数。供给清单
最小化为五项（固定三元组 `(p,q,r)`，不量化到一切素数三元组）：

1. `missingP / missingQ / missingR`：缺位降阶（note-222 §0）的端点
   供给，按缺失轴位置各一项。降阶本体、奇数进位回提、二元子群/商
   回提已在 `SquareMissing` 无条件证完；这里只剩端点本身：
   缺失轴为奇素数 `t` 时要 note-207 型 canonical 共用补集供给
   `OddSingletonCanonicalSupply`（同一补集服务一切合法源侧平移，
   不能由每个平移对各自铺砌推出），缺失轴为 `2` 时要二元单例
   公开端点 `BinarySingletonEndpointSupply`。三轴位置经轴置换
   （`swap23` / `rotate`，谱对与铺砌双向搬运在本文件真证）归到
   `SquareMissing` 的「缺失轴第三」形状，故供给只需这三种放置。
2. `bothFull`：note-222 §2（双方有满阶差，214–216 本体）剩余体，
   已带「双方无标签缺失」假设（§0 已先分流）。
3. `exactlyOne`：note-222 §3（恰一侧有满阶差，217–221 本体）
   剩余体，同样带双方无标签缺失假设。

已无条件真接的部分：双方无满阶差 + 无标签缺失不可能
（`SquareStar.both_noFullDiff_impossible`，§1 全闭合）；缺位降阶
与回提（`SquareMissing.tiles_of_odd_canonical` /
`tiles_of_binary_endpoint`）；满阶差两种表述
（`SquareBranches.FullPrimPair` ⟺ ¬`SquareStar.NoFullDiff`）与
边际缺失的轴向分解在本文件证。

## 反向（评估见 `REVERSE_SQUARE.md`，子结论在此真证）

反向不由正向转置，门槛版反向不能代替三平方版（本文件证
`threshold_square_iff` 与 `(2,3,5)` 例：门槛 `p*q<r` 对一切排序
皆假）。已有可复用件的组装：

* (T1) 必要性无门槛已证（`ReverseT1.finiteT1_of_tiles`，只用
  两两不同），三平方特化 `square_finiteT1_of_tiles`；
* 修正版 `FiniteT2'` + `FiniteT1` ⇒ 谱已证
  （`ReverseT2.exists_spectralPair_of_finiteT1_finiteT2'`；
  旧 `FiniteT2` 有全零层级缺陷、不可满足，本文件不引）；
* 故三平方反向只剩单一供给 `SquareReverseSupply`：三平方铺砌
  ⇒ `FiniteT2'`（即 LL splitting / CM (T2) 必要性的三平方特化，
  无门槛、无排序）。`square_reverse_of_supply` 为条件组装；
* 无条件子情形：纯层级至多落在一轴时 `FiniteT2'` 已证
  （`ReverseT2.finiteT2'_of_only_*_pureLevels`），故该子情形
  反向无条件闭合 `square_reverse_of_tiles_pureLevels`。
-/

namespace PaqBRC.SquareBatch2D

open Finset

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 表述桥：满阶差、边际缺失、铺砌定义 -/

/-- `SquareBranches.FullPrimPair`（低位三坐标全不同）恰为
`SquareStar.NoFullDiff` 的否定。 -/
theorem fullPrimPair_iff_not_noFullDiff {S : Finset (SquareBranches.Sq p q r)} :
    SquareBranches.FullPrimPair S ↔ ¬ SquareStar.NoFullDiff S := by
  constructor
  · rintro ⟨x, hx, x', hx', h1, h2, h3⟩ hnd
    exact hnd x hx x' hx' ⟨fun h => h1 (congrArg Fin.val h),
      fun h => h2 (congrArg Fin.val h), fun h => h3 (congrArg Fin.val h)⟩
  · intro h
    unfold SquareStar.NoFullDiff at h
    push Not at h
    obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := h
    exact ⟨x, hx, x', hx',
      fun hv => h1 (Fin.ext hv), fun hv => h2 (Fin.ext hv),
      fun hv => h3 (Fin.ext hv)⟩

/-- 无满阶差（`NoFullDiff` 形）由 ¬`FullPrimPair` 得。 -/
theorem noFullDiff_of_not_fullPrimPair {S : Finset (SquareBranches.Sq p q r)}
    (h : ¬ SquareBranches.FullPrimPair S) : SquareStar.NoFullDiff S :=
  fun x hx x' hx' hfd =>
    h (fullPrimPair_iff_not_noFullDiff.mpr
      (fun hnd => hnd x hx x' hx' hfd))

/-- 边际不全 ⇒ 某一轴缺一个最低标签（轴向分解，note-222 §0 入口）。 -/
theorem missing_of_not_fullMarginal {S : Finset (SquareBranches.Sq p q r)}
    (h : ¬ SquareStar.FullMarginal S) :
    (∃ a < p, ∀ y ∈ S, SquareBranches.lowP y ≠ a) ∨
    (∃ b < q, ∀ y ∈ S, SquareBranches.lowQ y ≠ b) ∨
    (∃ c < r, ∀ y ∈ S, SquareBranches.lowR y ≠ c) := by
  by_cases h1 : ∀ a : Fin p, ∃ x ∈ S, (SquareStar.lowTriple x).1 = a
  · by_cases h2 : ∀ b : Fin q, ∃ x ∈ S, (SquareStar.lowTriple x).2.1 = b
    · right; right
      have h3 : ¬ ∀ c : Fin r, ∃ x ∈ S, (SquareStar.lowTriple x).2.2 = c :=
        fun h3 => h ⟨h1, h2, h3⟩
      push Not at h3
      obtain ⟨c, hc⟩ := h3
      exact ⟨c.val, c.isLt, fun y hy hv =>
        hc y hy (Fin.ext hv)⟩
    · right; left
      push Not at h2
      obtain ⟨b, hb⟩ := h2
      exact ⟨b.val, b.isLt, fun y hy hv =>
        hb y hy (Fin.ext hv)⟩
  · left
    push Not at h1
    obtain ⟨a, ha⟩ := h1
    exact ⟨a.val, a.isLt, fun y hy hv =>
      ha y hy (Fin.ext hv)⟩

/-- `SquareMissing.TilesG` 与 `CRTBox.Tiles` 是同一铺砌定义
（存在实际平移补集、唯一分解）。 -/
theorem tilesG_iff_crtTiles {X : Finset (SquareBranches.Sq p q r)} :
    SquareMissing.TilesG X ↔ CRTBox.Tiles X :=
  Iff.rfl

/-! ## 1. 轴置换搬运：铺砌沿加法等价双向搬运 -/

/-- 铺砌沿加法等价的像搬运（补集取像）。 -/
theorem tilesG_image_of_tilesG {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq H] (e : G ≃+ H)
    {X : Finset G} (h : SquareMissing.TilesG X) :
    SquareMissing.TilesG (X.image e) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨e '' T, fun z => ?_⟩
  obtain ⟨a, ha, hua⟩ := hT (e.symm z)
  refine ⟨(⟨e a.1.val, Finset.mem_image_of_mem e a.1.2⟩,
      ⟨e a.2.val, a.2.val, a.2.2, rfl⟩), ?_, ?_⟩
  · show e a.1.val + e a.2.val = z
    rw [← map_add, ha, AddEquiv.apply_symm_apply]
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hb
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
    obtain ⟨t, ht, htv⟩ := hv
    have hb' : u + v = z := hb
    have hsum : x + t = e.symm z := by
      apply e.injective
      rw [map_add, AddEquiv.apply_symm_apply, hxu, htv]
      exact hb'
    have hpair := hua (⟨x, hx⟩, ⟨t, ht⟩) hsum
    have hx1 : x = a.1.val := congrArg (fun w => w.1.val) hpair
    have ht1 : t = a.2.val := congrArg (fun w => w.2.val) hpair
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show u = e a.1.val
      rw [← hxu, hx1]
    · show v = e a.2.val
      rw [← htv, ht1]

/-- 铺砌沿加法等价双向搬运。 -/
theorem tilesG_image_addEquiv {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [DecidableEq G] [DecidableEq H] (e : G ≃+ H)
    {X : Finset G} :
    SquareMissing.TilesG (X.image e) ↔ SquareMissing.TilesG X := by
  constructor
  · intro h
    have h2 := tilesG_image_of_tilesG e.symm h
    rw [Finset.image_image] at h2
    simpa using h2
  · exact tilesG_image_of_tilesG e

/-- 交换 q/r 两轴的加法等价（函数即 `SquareBranches.swap23`）。 -/
def swap23Equiv : SquareBranches.Sq p q r ≃+ SquareBranches.Sq p r q where
  toFun := SquareBranches.swap23
  invFun := SquareBranches.swap23
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

/-- 三轴轮换的加法等价（函数即 `SquareBranches.rotate`，
逆为 `SquareBranches.rotate2`）。 -/
def rotateEquiv : SquareBranches.Sq p q r ≃+ SquareBranches.Sq q r p where
  toFun := SquareBranches.rotate
  invFun := SquareBranches.rotate2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

theorem tilesG_swap23_iff {X : Finset (SquareBranches.Sq p q r)} :
    SquareMissing.TilesG (X.image SquareBranches.swap23) ↔
      SquareMissing.TilesG X :=
  tilesG_image_addEquiv swap23Equiv

theorem tilesG_rotate_iff {X : Finset (SquareBranches.Sq p q r)} :
    SquareMissing.TilesG (X.image SquareBranches.rotate) ↔
      SquareMissing.TilesG X :=
  tilesG_image_addEquiv rotateEquiv

/-! ## 2. 正向剩余供给清单（最小化，固定三元组） -/

/-- **正向剩余供给**（note-222 §0 端点 + §2 + §3 本体）。
五项，固定 `(p, q, r)`；已证部分（§1 不可能、§0 降阶与回提、
轴置换搬运）不在供给内。`missingP/Q/R` 按缺失轴位置分列：
奇素数缺失轴要 note-207 型 canonical 共用补集供给，缺失轴
为 `2` 要二元单例公开端点供给；放置形状与 `SquareMissing`
的「缺失轴第三」一致（`missingQ` 经 `swap23`、`missingP`
经 `rotate` 归到该形状）。`bothFull` / `exactlyOne` 带双方
无标签缺失假设（§0 已先分流），结论为原两边都铺砌。 -/
structure ForwardSupplies (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Prop where
  missingP :
    (p ≠ 2 → SquareMissing.OddSingletonCanonicalSupply q r p) ∧
    (p = 2 → SquareMissing.BinarySingletonEndpointSupply q r)
  missingQ :
    (q ≠ 2 → SquareMissing.OddSingletonCanonicalSupply p r q) ∧
    (q = 2 → SquareMissing.BinarySingletonEndpointSupply p r)
  missingR :
    (r ≠ 2 → SquareMissing.OddSingletonCanonicalSupply p q r) ∧
    (r = 2 → SquareMissing.BinarySingletonEndpointSupply p q)
  bothFull :
    ∀ X Y : Finset (SquareBranches.Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      SquareBranches.FullPrimPair X → SquareBranches.FullPrimPair Y →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y
  exactlyOne :
    ∀ X Y : Finset (SquareBranches.Sq p q r), IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      (SquareBranches.FullPrimPair X ∧
        ¬ SquareBranches.FullPrimPair Y) ∨
      (¬ SquareBranches.FullPrimPair X ∧
        SquareBranches.FullPrimPair Y) →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y

/-! ## 3. 缺位支真接（note-222 §0）：降阶 + 回提已证，只消费端点供给 -/

/-- 源岸 `Y` 缺一最低标签（任一轴）⇒ 原两边都铺砌，条件只剩
对应位置的端点供给。降阶本体、奇数进位回提、二元子群/商回提
由 `SquareMissing.tiles_of_odd_canonical` /
`tiles_of_binary_endpoint` 无条件供给；q/p 轴缺失经轴置换
搬运（谱对 `spectralPair_swap23/rotate`、铺砌
`tilesG_swap23_iff/rotate_iff`）归到缺失轴第三。 -/
theorem tiles_of_missing_source (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsup : ForwardSupplies p q r)
    {X Y : Finset (SquareBranches.Sq p q r)} (hs : IsSpectralPair X Y)
    (miss :
      (∃ a < p, ∀ y ∈ Y, SquareBranches.lowP y ≠ a) ∨
      (∃ b < q, ∀ y ∈ Y, SquareBranches.lowQ y ≠ b) ∨
      (∃ c < r, ∀ y ∈ Y, SquareBranches.lowR y ≠ c)) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  rcases miss with ⟨a, ha, hm⟩ | ⟨b, hb, hm⟩ | ⟨c, hc, hm⟩
  · -- p 轴缺失：rotate 把 p 轴搬到第三轴，Amb q r p
    have hs' := SquareBranches.spectralPair_rotate hs
    have miss' : ∃ a' < p, ∀ y ∈ Y.image SquareBranches.rotate,
        SquareMissing.low y ≠ a' := by
      refine ⟨a, ha, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    by_cases hp2 : p = 2
    · subst hp2
      have h := SquareMissing.tiles_of_binary_endpoint hq hr
        (fun h => hpq h.symm) (fun h => hpr h.symm)
        (hsup.missingP.2 rfl) hs' miss'
      exact ⟨tilesG_rotate_iff.mp h.1, tilesG_rotate_iff.mp h.2⟩
    · have h := SquareMissing.tiles_of_odd_canonical hp hq hr
        hpq hpr hp2 (hsup.missingP.1 hp2) hs' miss'
      exact ⟨tilesG_rotate_iff.mp h.1, tilesG_rotate_iff.mp h.2⟩
  · -- q 轴缺失：swap23 把 q 轴搬到第三轴，Amb p r q
    have hs' := SquareBranches.spectralPair_swap23 hs
    have miss' : ∃ b' < q, ∀ y ∈ Y.image SquareBranches.swap23,
        SquareMissing.low y ≠ b' := by
      refine ⟨b, hb, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      exact hm y hy
    by_cases hq2 : q = 2
    · subst hq2
      have h := SquareMissing.tiles_of_binary_endpoint hp hr
        hpq (fun h => hqr h.symm)
        (hsup.missingQ.2 rfl) hs' miss'
      exact ⟨tilesG_swap23_iff.mp h.1, tilesG_swap23_iff.mp h.2⟩
    · have h := SquareMissing.tiles_of_odd_canonical hq hp hr
        (fun h => hpq h.symm) hqr hq2 (hsup.missingQ.1 hq2) hs' miss'
      exact ⟨tilesG_swap23_iff.mp h.1, tilesG_swap23_iff.mp h.2⟩
  · -- r 轴缺失：已是缺失轴第三，Amb p q r
    by_cases hr2 : r = 2
    · subst hr2
      exact SquareMissing.tiles_of_binary_endpoint hp hq hpr hqr
        (hsup.missingR.2 rfl) hs ⟨c, hc, hm⟩
    · exact SquareMissing.tiles_of_odd_canonical hr hp hq
        (fun h => hpr h.symm) (fun h => hqr h.symm) hr2
        (hsup.missingR.1 hr2) hs ⟨c, hc, hm⟩

/-- §3 输入侧已证部分：无满阶差 + 无标签缺失的一岸是真实完整
低位星形（中心可空），`exactlyOne` 供给的证明可直接消费。 -/
theorem fullStar_of_not_fullPrim (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Y : Finset (SquareBranches.Sq p q r)}
    (hY : ¬ SquareBranches.FullPrimPair Y)
    (hYm : SquareStar.FullMarginal Y) :
    ∃ c : Fin p × Fin q × Fin r,
      (∀ y ∈ Y, SquareStar.TwoEq c (SquareStar.lowTriple y)) ∧
      ∀ i : Fin 3, ∀ a : Fin (![p, q, r] i),
        a ≠ SquareStar.coordLow i c →
        ∃ y ∈ Y, SquareStar.coordLow i (SquareStar.lowTriple y) = a ∧
          ∀ j : Fin 3, j ≠ i →
            SquareStar.coordLow j (SquareStar.lowTriple y) =
              SquareStar.coordLow j c :=
  SquareStar.exists_center_fullStar hp hq hr hpq hpr hqr
    (noFullDiff_of_not_fullPrimPair hY) hYm

/-! ## 4. 顶层正向条件组装（note-222 §0–§3 分流） -/

/-- **顶层正向条件组装定理**：三不同素数（含 2）三平方环境中，
非空真实谱对的原两边都铺砌——以 `ForwardSupplies` 五项剩余
供给为显式参数。分流：任一岸边际不全走 §0 缺位支
（`tiles_of_missing_source`，降阶/回提已证）；双方边际全时，
双方有满阶差走 §2 供给、恰一侧走 §3 供给、双方都无满阶差
由 §1 已证不可能（`SquareStar.both_noFullDiff_impossible`）
排除。供给未证前**不标**「三平方正向过 Lean」；CRT 桥到
字面 `ZMod (p^2*q^2*r^2)` 另接，不在本定理内。 -/
theorem square_forward_of_supplies (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsup : ForwardSupplies p q r)
    {X Y : Finset (SquareBranches.Sq p q r)}
    (_hX : X.Nonempty) (hs : IsSpectralPair X Y) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  by_cases hXm : SquareStar.FullMarginal X
  · by_cases hYm : SquareStar.FullMarginal Y
    · by_cases hXF : SquareBranches.FullPrimPair X
      · by_cases hYF : SquareBranches.FullPrimPair Y
        · exact hsup.bothFull X Y hs hXm hYm hXF hYF
        · exact hsup.exactlyOne X Y hs hXm hYm (Or.inl ⟨hXF, hYF⟩)
      · by_cases hYF : SquareBranches.FullPrimPair Y
        · exact hsup.exactlyOne X Y hs hXm hYm (Or.inr ⟨hXF, hYF⟩)
        · exact absurd
            (SquareStar.both_noFullDiff_impossible hp hq hr hpq hpr hqr
              hs (noFullDiff_of_not_fullPrimPair hXF)
              (noFullDiff_of_not_fullPrimPair hYF) hXm hYm)
            (by simp)
    · exact tiles_of_missing_source hp hq hr hpq hpr hqr hsup hs
        (missing_of_not_fullMarginal hYm)
  · have h := tiles_of_missing_source hp hq hr hpq hpr hqr hsup hs.symm
      (missing_of_not_fullMarginal hXm)
    exact ⟨h.2, h.1⟩

/-! ## 5. 反向组装（评估见 REVERSE_SQUARE.md） -/

/-- **三平方反向剩余供给**：三平方铺砌 ⇒ 修正版 `FiniteT2'`
（LL / CM (T2) 必要性的三平方特化，无门槛、无排序；旧
`FiniteT2` 有全零层级缺陷，不用）。这是反向唯一剩余项：
(T1) 与谱构造均已无门槛证完（下）。 -/
def SquareReverseSupply (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Prop :=
  ∀ X : Finset (SquareBranches.Sq p q r), X.Nonempty →
    CRTBox.Tiles X →
    ReverseT2.FiniteT2' (p := p) (q := q) (r := r)
      (a := 2) (b := 2) (c := 2) X

/-- (T1) 必要性三平方特化：无门槛，只用两两不同
（`ReverseT1.finiteT1_of_tiles` 真接）。 -/
theorem square_finiteT1_of_tiles (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (SquareBranches.Sq p q r)} (h : CRTBox.Tiles X) :
    ReverseDirection.FiniteT1 (p := p) (q := q) (r := r)
      (a := 2) (b := 2) (c := 2) X :=
  ReverseT1.finiteT1_of_tiles hp hq hr hpq hpr hqr h

/-- 反向组装核：铺砌 + 修正版 `FiniteT2'` ⇒ 存在非空谱
（(T1) 已证 + digit 谱集构造已证）。 -/
theorem square_reverse_of_finiteT2' (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (SquareBranches.Sq p q r)}
    (hTiles : SquareMissing.TilesG X)
    (hT2 : ReverseT2.FiniteT2' (p := p) (q := q) (r := r)
      (a := 2) (b := 2) (c := 2) X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  ReverseT2.exists_spectralPair_of_finiteT1_finiteT2' hp hq hr
    (square_finiteT1_of_tiles hp hq hr hpq hpr hqr
      (tilesG_iff_crtTiles.mp hTiles)) hT2

/-- **三平方反向条件组装**：单一供给 `SquareReverseSupply`
⇒ 非空铺砌集有非空谱。门槛版反向不能代替此供给（见
`threshold_square_iff` 与 `(2,3,5)` 例）。 -/
theorem square_reverse_of_supply (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsup : SquareReverseSupply p q r)
    {X : Finset (SquareBranches.Sq p q r)} (hX : X.Nonempty)
    (hTiles : SquareMissing.TilesG X) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y :=
  square_reverse_of_finiteT2' hp hq hr hpq hpr hqr hTiles
    (hsup X hX (tilesG_iff_crtTiles.mp hTiles))

/-- 反向无条件子情形：纯层级至多落在一轴时 `FiniteT2'` 已证
（`ReverseT2.finiteT2'_of_only_*_pureLevels`），故该子情形
铺砌 ⇒ 谱无条件闭合。 -/
theorem square_reverse_of_tiles_pureLevels (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (SquareBranches.Sq p q r)}
    (hTiles : SquareMissing.TilesG X)
    (h : (ReverseDirection.pureLevels X 1 = ∅ ∧
            ReverseDirection.pureLevels X 2 = ∅) ∨
          (ReverseDirection.pureLevels X 0 = ∅ ∧
            ReverseDirection.pureLevels X 2 = ∅) ∨
          (ReverseDirection.pureLevels X 0 = ∅ ∧
            ReverseDirection.pureLevels X 1 = ∅)) :
    ∃ Y : Finset (SquareBranches.Sq p q r),
      Y.Nonempty ∧ IsSpectralPair X Y := by
  apply square_reverse_of_finiteT2' hp hq hr hpq hpr hqr hTiles
  rcases h with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
  · exact ReverseT2.finiteT2'_of_only_fst_pureLevels h1 h2
  · exact ReverseT2.finiteT2'_of_only_snd_pureLevels h0 h2
  · exact ReverseT2.finiteT2'_of_only_thd_pureLevels h0 h1

/-- 门槛版反向的门槛在三平方指数下化为 `p * q < r`：
门槛版只覆盖大素数分离三元组，不能代替三平方反向供给。 -/
theorem threshold_square_iff {p q r : ℕ} :
    p ^ (2 - 1) * q ^ (2 - 1) < r ↔ p * q < r := by
  simp

/-- `(2,3,5)`：任一排序下「最大素数 > 另两素数之积」皆假，
门槛版反向（即便闭合）不覆盖此三平方情形。 -/
theorem example_threshold_fails_235 :
    ¬ (2 * 3 < 5) ∧ ¬ (2 * 5 < 3) ∧ ¬ (3 * 5 < 2) := by
  decide

/-! ## 6. 含 2 调用例

顶层正向为条件定理，供给未证前无真实例可代入（代入即等于
证完对应分支）；故例一真经无条件分流入口（满阶差/边际表述桥
+ 缺位轴向分解）判定 `(2,3,5)` 乘积谱对落入 §0 缺位支，
例二真经反向组装核（(T1) 特化 + `FiniteT2'` + digit 谱集）。 -/

/-- 例一辅助：`exFullY`（三轴顶线乘积）每点 p 低位为 0。 -/
theorem lowP_exFullY {y : SquareBranches.Sq 2 3 5}
    (hy : y ∈ SquareBranches.exFullY) : SquareBranches.lowP y = 0 := by
  obtain ⟨hy1, -⟩ := Finset.mem_product.mp hy
  obtain ⟨i, hi, hyi⟩ := Finset.mem_image.mp hy1
  have hi2 : i < 2 := Finset.mem_range.mp hi
  unfold SquareBranches.lowP
  rw [← hyi]
  interval_cases i <;> decide

/-- 例一（含 2，正向分流）：`Sq 2 3 5` 乘积谱对
`exFullX / exFullY`——`exFullX` 有满阶差且边际全，
`exFullY` 无满阶差且边际不全，缺位轴向分解给出 §0 缺位支
入口（故顶层组装对此对走缺位支，不走 §2/§3 供给）。 -/
theorem example_forward_routing_235 :
    IsSpectralPair SquareBranches.exFullX SquareBranches.exFullY ∧
    SquareBranches.FullPrimPair SquareBranches.exFullX ∧
    ¬ SquareBranches.FullPrimPair SquareBranches.exFullY ∧
    SquareStar.FullMarginal SquareBranches.exFullX ∧
    ¬ SquareStar.FullMarginal SquareBranches.exFullY ∧
    ((∃ a < 2, ∀ y ∈ SquareBranches.exFullY,
        SquareBranches.lowP y ≠ a) ∨
     (∃ b < 3, ∀ y ∈ SquareBranches.exFullY,
        SquareBranches.lowQ y ≠ b) ∨
     (∃ c < 5, ∀ y ∈ SquareBranches.exFullY,
        SquareBranches.lowR y ≠ c)) := by
  have hnotFull : ¬ SquareBranches.FullPrimPair SquareBranches.exFullY := by
    rintro ⟨x, hx, x', hx', h1, -, -⟩
    exact h1 (by rw [lowP_exFullY hx, lowP_exFullY hx'])
  have hmargX : SquareStar.FullMarginal SquareBranches.exFullX := by
    refine ⟨fun a => ?_, fun b => ?_, fun c => ?_⟩
    · refine ⟨(((a.val : ℕ) : ZMod (2 ^ 2)), 0, 0), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr
            ⟨a.val, Finset.mem_range.mpr a.isLt, rfl⟩,
           Finset.mem_product.mpr
            ⟨Finset.mem_image.mpr ⟨0, by decide, by simp⟩,
             Finset.mem_image.mpr ⟨0, by decide, by simp⟩⟩⟩
      · apply Fin.ext
        show ((a.val : ℕ) : ZMod (2 ^ 2)).val % 2 = a.val
        rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega)]
        exact Nat.mod_eq_of_lt a.isLt
    · refine ⟨(0, ((b.val : ℕ) : ZMod (3 ^ 2)), 0), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨0, by decide, by simp⟩,
           Finset.mem_product.mpr
            ⟨Finset.mem_image.mpr
              ⟨b.val, Finset.mem_range.mpr b.isLt, rfl⟩,
             Finset.mem_image.mpr ⟨0, by decide, by simp⟩⟩⟩
      · apply Fin.ext
        show ((b.val : ℕ) : ZMod (3 ^ 2)).val % 3 = b.val
        rw [ZMod.val_natCast_of_lt (by have := b.isLt; omega)]
        exact Nat.mod_eq_of_lt b.isLt
    · refine ⟨(0, 0, ((c.val : ℕ) : ZMod (5 ^ 2))), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨0, by decide, by simp⟩,
           Finset.mem_product.mpr
            ⟨Finset.mem_image.mpr ⟨0, by decide, by simp⟩,
             Finset.mem_image.mpr
              ⟨c.val, Finset.mem_range.mpr c.isLt, rfl⟩⟩⟩
      · apply Fin.ext
        show ((c.val : ℕ) : ZMod (5 ^ 2)).val % 5 = c.val
        rw [ZMod.val_natCast_of_lt (by have := c.isLt; omega)]
        exact Nat.mod_eq_of_lt c.isLt
  have hnotMargY :
      ¬ SquareStar.FullMarginal SquareBranches.exFullY := by
    intro h
    obtain ⟨y, hy, h1⟩ := h.1 1
    have hv : SquareBranches.lowP y = 1 := congrArg Fin.val h1
    rw [lowP_exFullY hy] at hv
    exact absurd hv (by decide)
  exact ⟨SquareBranches.exFull_spectral, SquareBranches.exFull_fullPrim,
    hnotFull, hmargX, hnotMargY,
    missing_of_not_fullMarginal hnotMargY⟩

/-- 例二（含 2，反向组装核）：`Sq 2 3 5` 全群铺砌
（补集 `{0}` 显式）、(T1) 经三平方特化、`FiniteT2'` 经
全群 Fourier 消失（层级不全零 ⇒ 频率非零），再经反向组装核
得非空谱。 -/
theorem example_reverse_univ_235 :
    SquareMissing.TilesG
        (Finset.univ : Finset (SquareBranches.Sq 2 3 5)) ∧
    ReverseDirection.FiniteT1 (p := 2) (q := 3) (r := 5)
      (a := 2) (b := 2) (c := 2) Finset.univ ∧
    ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 5)
      (a := 2) (b := 2) (c := 2) Finset.univ ∧
    ∃ Y : Finset (SquareBranches.Sq 2 3 5),
      Y.Nonempty ∧ IsSpectralPair Finset.univ Y := by
  have hTiles : SquareMissing.TilesG
      (Finset.univ : Finset (SquareBranches.Sq 2 3 5)) := by
    refine ⟨{0}, fun z => ?_⟩
    refine ⟨(⟨z, Finset.mem_univ z⟩, ⟨0, rfl⟩), by simp,
      fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hb => ?_⟩
    have hb' : u + v = z := hb
    have hv0 : v = 0 := hv
    subst hv0
    simp only [add_zero] at hb'
    exact Prod.ext (Subtype.ext hb') (Subtype.ext rfl)
  have hT1 := square_finiteT1_of_tiles (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (tilesG_iff_crtTiles.mp hTiles)
  have hT2 : ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 5)
      (a := 2) (b := 2) (c := 2) Finset.univ := by
    intro α β γ _ _ _ _ _ _ hpos y hy1 hy2 hy3
    have hα0 : α = 0 ∨ 0 < α := Nat.eq_zero_or_pos α
    have hyne : y ≠ 0 := by
      intro hy
      subst hy
      have e1 : (2 : ℕ) ^ α = 1 := by simpa using hy1.symm
      have e2 : (3 : ℕ) ^ β = 1 := by simpa using hy2.symm
      have e3 : (5 : ℕ) ^ γ = 1 := by simpa using hy3.symm
      have z1 : α = 0 := by
        rcases hα0 with h | h
        · exact h
        · exfalso
          have : 2 ≤ 2 ^ α := Nat.le_self_pow (by omega) 2
          omega
      have z2 : β = 0 := by
        rcases Nat.eq_zero_or_pos β with h | h
        · exact h
        · exfalso
          have : 3 ≤ 3 ^ β := Nat.le_self_pow (by omega) 3
          omega
      have z3 : γ = 0 := by
        rcases Nat.eq_zero_or_pos γ with h | h
        · exact h
        · exfalso
          have : 5 ≤ 5 ^ γ := Nat.le_self_pow (by omega) 5
          omega
      omega
    simpa [ReverseDirection.fourier] using
      ReverseDirection.sum_univ_productChar_eq_zero hyne
  exact ⟨hTiles, hT1, hT2,
    square_reverse_of_finiteT2' (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hTiles hT2⟩

/-! ## 7. 验收：签名与公理 -/

#check @fullPrimPair_iff_not_noFullDiff
#check @missing_of_not_fullMarginal
#check @tilesG_image_addEquiv
#check @ForwardSupplies
#check @tiles_of_missing_source
#check @square_forward_of_supplies
#check @SquareReverseSupply
#check @square_finiteT1_of_tiles
#check @square_reverse_of_supply
#check @square_reverse_of_tiles_pureLevels
#check @threshold_square_iff
#check @example_forward_routing_235
#check @example_reverse_univ_235

#print axioms fullPrimPair_iff_not_noFullDiff
#print axioms missing_of_not_fullMarginal
#print axioms tilesG_image_addEquiv
#print axioms tiles_of_missing_source
#print axioms square_forward_of_supplies
#print axioms square_finiteT1_of_tiles
#print axioms square_reverse_of_finiteT2'
#print axioms square_reverse_of_supply
#print axioms square_reverse_of_tiles_pureLevels
#print axioms example_forward_routing_235
#print axioms example_reverse_univ_235

end PaqBRC.SquareBatch2D
