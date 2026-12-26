module

public import PaqBRC.SquareBatch61B3

@[expose] public section

/-!
# 三平方 batch62 项 62B3：note-220 §§1–5 原机制（数组/几何层）

派单：batch62 B3/B4 节 B3 部分，基线 batch61 `31288aa`。
目标原五 `SquareBatch11C` claims（`TilesOfBigCube22011` /
`TilesOfSqDvd22011` / `BinaryComparator22011` /
`GridTiles220InjectiveSmallCore11` /
`GridTiles220NonInjectiveSmallCore11`，原签名不改）。
GPT 指示：不假设 `centerPhase = 0`、不加 supply 补丁，
回到 note-220 §§1–5 原机制：generic hole/grid constancy、
product/shear explicit complement、binary incidence；
61B3 的 selected 只在其已证无障碍域有效，不替代各核心。

本文件真证的原机制数组/几何层（无 sorry、无新 supply Prop）：

1. **§1 generic hole 网格恒定**（`grid_const_of_hole`）：
   非负表族 `W_d(e,f)` 两两差为常数、每格有某层为零
   （纸稿 `min_d W_d = 0`，由每立方 `< D` 点）⇒ 每层
   `W_d` 在整张 `E×F` 网格恒定。差常数由
   `diff_const_of_additive_pure` 从 mixed 加性 + 两纯矩
   行/列和条件导出（纸稿「additive by mixed, constant by
   the two pure moment differences」）。与 5C
   `exists_constant_table`（disjoint-support 单层形）不同：
   这里每层恒定、层间可重叠，正是 220 §1 的形。
   `tableW` 实例化（`tableW_const_of_hole`）：固定低位
   `b`，立方 `< q` 点给出每格零层，差常数 ⇒ 每顶层
   `tableW X b j · ·` 与 `(a,c)` 无关 ⇒ 每立方同基数
   （`cube_card_const_of_tableW_hole`，220 §1
   `N = k·E·F·D` 的网格导出形）。
2. **§2 product 图**（`eq_prod_of_cross`）：交叉封闭集
   `S ⊆ A×B`（`(a,b),(a',b')∈S ⇒ (a,b')∈S`）恰为两
   投影之积——product 横向图 `U_z × V_z` 的集合形。
   `graph_tilesG`：图集（每 base 恰一点）以
   `{0}×Fiber` 为显式补集铺砌（§3 `k=1`/free-top、
   §5 binary+F-top shift 的共同显式补集形）。
3. **§3 bundle 对齐**（`bundle_align_of_table_eq`）：
   上层表跨 `δ` 全同 + 基点标签单射 ⇒ bundle 两图
   跨 `δ` 对齐。
4. **§4 orientation**（`orientation_of_pairwise`）：
   graph-pair 族两两至少一坐标图全同 ⇒ 全族共享一整
   坐标图（E-oriented 或 F-oriented，纸稿 pairwise-
   coordinate-intersecting 论证）。
5. **§4 inactive 公共补集组装**
   （`tilesWith_of_common_slice_complement`）：`Y ⊆ H×K`
   每 `K`-切片以同一补集 `C` 铺砌 `H` ⇒ `Y` 以
   `C×{0}` 铺砌（纸稿 common H complement × free
   D-low 的组装形；切片补集的同一性本身是谱输入，
   见残余）。
6. **§5 binary incidence**（`eq_one_of_congr_two`）：
   `F` 奇、计数 `c_f` 两两同余 mod 2、总和 `= F`
   ⇒ 每 `c_f = 1`（纸稿特征二 Fourier 反演后的计数
   结论：每 exact D 坐标、每 F-low 恰一点的图形）。

## 精确残余（逐案，不冒充核销）

五核心本体均未在本文件闭合；缺的是把谱比较变成上述
数组输入的那一步，以及 Y 侧 shear packing 的谱避零：

* 通用缺口：generic hole 比较点存在性（§1 的
  interior/exceptional 二分 ⇒ `D²∣N` 或 generic hole）
  未从原假设导出；`tableW` 差常数的谱导出（mixed +
  纯矩比较点在中心残余 `R` 上）未证——61B3 已证
  selected 路线在障碍顶位 ⟺ 中心入口消失，故不能
  用 selected 替代此导出。
* `TilesOfBigCube22011` / 小 k 两核心：网格恒定层
  已备（本文件 §1）；缺 §2 product 图的谱导出
  （`g_z` 只依赖 `e`）与 §§3–4 bundle 对齐/Y shear。
  匹配表相等已有 4C `eq_of_matching_additive_diff`
  （不同素数边长），orientation 已备（本文件 §3）。
* `TilesOfSqDvd22011` / `BinaryComparator22011`：
  §5 计数结论已备；缺模 2 约化本身（`F¹D²/F¹D¹`
  零点 ⇒ 计数同余 mod 2）与三情形 shear packing
  的谱避零。
-/

namespace PaqBRC.SquareBatch62B3

open Finset PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. note-220 §1：generic hole 网格恒定 -/

/-- **差常数导出**（220 §1）：差表 `D(e,f) = u e + v f`
（mixed 比较给出的加性形），且行和与 `f` 无关、列和与
`e` 无关（两纯矩差）⇒ `D` 恒定。 -/
theorem diff_const_of_additive_pure {m n : ℕ} [NeZero m]
    [NeZero n] {D : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
    {v : Fin n → ℤ} (hD : ∀ e f, D e f = u e + v f)
    (hrow : ∀ f f', (∑ e, D e f) = ∑ e, D e f')
    (hcol : ∀ e e', (∑ f, D e f) = ∑ f, D e' f) :
    ∀ e f e' f', D e f = D e' f' := by
  have hv : ∀ f f', v f = v f' := by
    intro f f'
    have h := hrow f f'
    have hsum : ∀ g : Fin n, (∑ e, D e g) =
        (∑ e, u e) + m * v g := by
      intro g
      rw [sum_congr rfl (fun e _ => hD e g), sum_add_distrib,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum f, hsum f'] at h
    have hm : (m : ℤ) ≠ 0 := by
      exact_mod_cast (NeZero.pos m).ne'
    have h2 : (m : ℤ) * v f = m * v f' := by linarith
    exact mul_left_cancel₀ hm h2
  have hu : ∀ e e', u e = u e' := by
    intro e e'
    have h := hcol e e'
    have hsum : ∀ g : Fin m, (∑ f, D g f) =
        n * u g + ∑ f, v f := by
      intro g
      rw [sum_congr rfl (fun f _ => hD g f), sum_add_distrib,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum e, hsum e'] at h
    have hn : (n : ℤ) ≠ 0 := by
      exact_mod_cast (NeZero.pos n).ne'
    have h2 : (n : ℤ) * u e = n * u e' := by linarith
    exact mul_left_cancel₀ hn h2
  intro e f e' f'
  rw [hD e f, hD e' f', hu e e', hv f f']

/-- **generic hole 网格恒定**（220 §1 本体数组形）：
非负表族两两差常数、每格有某层为零
（`min_d W_d(e,f) = 0`）⇒ 每层在整网格恒定。 -/
theorem grid_const_of_hole {Dd m n : ℕ}
    {W : Fin Dd → Fin m → Fin n → ℤ}
    (hnonneg : ∀ d e f, 0 ≤ W d e f)
    (hdiff : ∀ d d', ∃ c : ℤ, ∀ e f, W d e f - W d' e f = c)
    (hhole : ∀ e f, ∃ d, W d e f = 0) :
    ∀ d e f e' f', W d e f = W d e' f' := by
  intro d e f e' f'
  obtain ⟨d₀, hd₀⟩ := hhole e f
  obtain ⟨d₁, hd₁⟩ := hhole e' f'
  obtain ⟨c₀, hc₀⟩ := hdiff d d₀
  obtain ⟨c₁, hc₁⟩ := hdiff d d₁
  have h1 : W d e f = c₀ := by
    have := hc₀ e f; omega
  have h2 : W d e' f' = c₁ := by
    have := hc₁ e' f'; omega
  have hle1 : c₀ ≤ W d e' f' := by
    have h := hc₀ e' f'
    have hnn := hnonneg d₀ e' f'
    omega
  have hle2 : c₁ ≤ W d e f := by
    have h := hc₁ e f
    have hnn := hnonneg d₁ e f
    omega
  omega

/-- §1 合并形：差加性 + 纯矩行/列和 + 每格零层
⇒ 每层恒定。 -/
theorem grid_const_of_additive_pure_hole {Dd m n : ℕ}
    [NeZero m] [NeZero n] {W : Fin Dd → Fin m → Fin n → ℤ}
    (hnonneg : ∀ d e f, 0 ≤ W d e f)
    (hadd : ∀ d d', ∃ u : Fin m → ℤ, ∃ v : Fin n → ℤ,
      ∀ e f, W d e f - W d' e f = u e + v f)
    (hrow : ∀ d d' f f',
      (∑ e, (W d e f - W d' e f)) =
        ∑ e, (W d e f' - W d' e f'))
    (hcol : ∀ d d' e e',
      (∑ f, (W d e f - W d' e f)) =
        ∑ f, (W d e' f - W d' e' f))
    (hhole : ∀ e f, ∃ d, W d e f = 0) :
    ∀ d e f e' f', W d e f = W d e' f' := by
  apply grid_const_of_hole hnonneg _ hhole
  intro d d'
  obtain ⟨u, v, huv⟩ := hadd d d'
  obtain ⟨e₀⟩ : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  obtain ⟨f₀⟩ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  refine ⟨W d e₀ f₀ - W d' e₀ f₀, fun e f => ?_⟩
  exact diff_const_of_additive_pure huv (hrow d d')
    (hcol d d') e f e₀ f₀

/-- **tableW 孔洞恒定**（220 §1 在真实表上的形）：固定
低位 `b`，每立方 `< q` 点（纸稿 `k < D`，每格有空顶层）
且顶层表两两差常数 ⇒ 每顶层表与 `(a,c)` 无关。 -/
theorem tableW_const_of_hole {X : Finset (Sq p q r)} {b : ℕ}
    (hsmall : ∀ a < p, ∀ c < r, (cube X a b c).card < q)
    (hdiff : ∀ j j' : Fin q, ∃ const : ℤ, ∀ a : Fin p,
      ∀ c : Fin r, SquareBatch5C.tableW X b j.val a.val c.val -
        SquareBatch5C.tableW X b j'.val a.val c.val = const) :
    ∀ (j : Fin q) (a a' : Fin p) (c c' : Fin r),
      SquareBatch5C.tableW X b j.val a.val c.val =
        SquareBatch5C.tableW X b j.val a'.val c'.val := by
  intro j a a' c c'
  refine grid_const_of_hole (W := fun j a c =>
    SquareBatch5C.tableW X b j.val a.val c.val) ?_ ?_ ?_ j a c a' c'
  · intro j a c
    unfold SquareBatch5C.tableW
    exact Int.natCast_nonneg _
  · exact hdiff
  · intro a c
    by_contra hcon
    push_neg at hcon
    have hpos : ∀ j ∈ range q, (1 : ℤ) ≤
        SquareBatch5C.tableW X b j a.val c.val := by
      intro j hj
      have hne : SquareBatch5C.tableW X b j a.val c.val ≠ 0 :=
        hcon ⟨j, mem_range.mp hj⟩
      have hnn : (0 : ℤ) ≤ SquareBatch5C.tableW X b j a.val
          c.val := by
        unfold SquareBatch5C.tableW
        exact Int.natCast_nonneg _
      omega
    have hsum := SquareBatch5C.cube_card_eq_sum_tableW
      (NeZero.pos q) X a.val b c.val
    have hge : (q : ℤ) ≤ ∑ j ∈ range q,
        SquareBatch5C.tableW X b j a.val c.val := by
      calc (q : ℤ) = ∑ _j ∈ range q, (1 : ℤ) := by simp
        _ ≤ _ := sum_le_sum hpos
    have hlt := hsmall a.val a.isLt c.val c.isLt
    omega

/-- **立方基数恒定**（220 §1 `N = k·E·F·D` 网格形）：
上条假设下固定 `b` 切片每立方同基数。 -/
theorem cube_card_const_of_tableW_hole {X : Finset (Sq p q r)}
    {b : ℕ}
    (hsmall : ∀ a < p, ∀ c < r, (cube X a b c).card < q)
    (hdiff : ∀ j j' : Fin q, ∃ const : ℤ, ∀ a : Fin p,
      ∀ c : Fin r, SquareBatch5C.tableW X b j.val a.val c.val -
        SquareBatch5C.tableW X b j'.val a.val c.val = const) :
    ∀ a < p, ∀ a' < p, ∀ c < r, ∀ c' < r,
      (cube X a b c).card = (cube X a' b c').card := by
  intro a ha a' ha' c hc c' hc'
  have hconst := tableW_const_of_hole hsmall hdiff
  have h1 := SquareBatch5C.cube_card_eq_sum_tableW
    (NeZero.pos q) X a b c
  have h2 := SquareBatch5C.cube_card_eq_sum_tableW
    (NeZero.pos q) X a' b c'
  have hsum : (∑ j ∈ range q, SquareBatch5C.tableW X b j a c) =
      ∑ j ∈ range q, SquareBatch5C.tableW X b j a' c' := by
    apply sum_congr rfl
    intro j hj
    exact hconst ⟨j, mem_range.mp hj⟩ ⟨a, ha⟩ ⟨a', ha'⟩
      ⟨c, hc⟩ ⟨c', hc'⟩
  have h3 : ((cube X a b c).card : ℤ) =
      ((cube X a' b c').card : ℤ) := by rw [h1, h2, hsum]
  exact_mod_cast h3

/-- **k=1 网格接收器**：每 `b` 切片孔洞恒定 + 每切片
一立方恰一点 ⇒ 全网格每立方一点 ⇒ `X` 铺砌
（显式 free-top 补集，7C `tilesG_of_grid_one`）。
220 §3 `k=1` 的 X 侧；Y 侧 shear 仍是残余。 -/
theorem tilesG_of_tableW_hole_one {X : Finset (Sq p q r)}
    (hsmall : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card < q)
    (hdiff : ∀ b < q, ∀ j j' : Fin q, ∃ const : ℤ,
      ∀ a : Fin p, ∀ c : Fin r,
        SquareBatch5C.tableW X b j.val a.val c.val -
          SquareBatch5C.tableW X b j'.val a.val c.val = const)
    (hone : ∀ b < q, (cube X 0 b 0).card = 1) :
    SquareMissing.TilesG X := by
  apply SquareBatch7C.tilesG_of_grid_one
  intro a ha b hb c hc
  have hconst := cube_card_const_of_tableW_hole
    (fun a' ha' c' hc' => hsmall a' ha' b hb c' hc')
    (hdiff b hb)
  rw [hconst a ha 0 (NeZero.pos p) c hc 0 (NeZero.pos r)]
  exact hone b hb

/-! ## 2. note-220 §2–3：product 图与显式补集 -/

/-- **product 图集合形**（220 §2 `U_z × V_z`）：交叉
封闭集恰为两投影之积。 -/
theorem eq_prod_of_cross {A B : Type*} {S : Set (A × B)}
    (hcross : ∀ a b a' b', (a, b) ∈ S → (a', b') ∈ S →
      (a, b') ∈ S) :
    S = {a | ∃ b, (a, b) ∈ S} ×ˢ {b | ∃ a, (a, b) ∈ S} := by
  ext ⟨a, b⟩
  simp only [Set.mem_prod, Set.mem_setOf_eq]
  constructor
  · intro h
    exact ⟨⟨b, h⟩, ⟨a, h⟩⟩
  · rintro ⟨⟨b', hb'⟩, ⟨a', ha'⟩⟩
    exact hcross a b' a' b hb' ha'

/-- **图集显式补集铺砌**（220 §3 `k=1` free-top /
§5 binary+F-top shift 的共同形）：每 base 恰一点的
图集以 `{0} × Fiber` 为补集。 -/
theorem graph_tilesG {Base Fiber : Type*} [AddCommGroup Base]
    [AddCommGroup Fiber] {X : Finset (Base × Fiber)}
    (hgraph : ∀ b : Base, ∃! f : Fiber, (b, f) ∈ X) :
    SquareMissing.TilesG X := by
  refine ⟨{z | z.1 = 0}, fun z => ?_⟩
  obtain ⟨f, hf, huniq⟩ := hgraph z.1
  refine ⟨(⟨(z.1, f), hf⟩, ⟨(0, z.2 - f), rfl⟩), ?_, ?_⟩
  · apply Prod.ext <;> simp
  · rintro ⟨⟨x, hx⟩, ⟨c, hc⟩⟩ hsum
    have hc1 : c.1 = 0 := hc
    have hfst : x.1 = z.1 := by
      have h := congrArg Prod.fst hsum
      simp only [Prod.fst_add] at h
      rw [hc1, add_zero] at h
      exact h
    have hxeq : x = (z.1, f) := by
      have h2 : x.2 = f := by
        apply huniq
        have : (z.1, x.2) ∈ X := by
          have hxx : x = (z.1, x.2) := by
            apply Prod.ext
            · exact hfst
            · rfl
          rw [hxx] at hx
          exact hx
        exact this
      apply Prod.ext
      · exact hfst
      · exact h2
    have hceq : c = (0, z.2 - f) := by
      apply Prod.ext
      · exact hc1
      · have h := congrArg Prod.snd hsum
        simp only [Prod.snd_add] at h
        have hxf : x.2 = f := by rw [hxeq]
        rw [← h, hxf]
        exact (add_sub_cancel_left f c.2).symm
    exact Prod.ext (Subtype.ext hxeq) (Subtype.ext hceq)

/-! ## 3. note-220 §4：orientation -/

/-- **orientation**（220 §4 all-slices-D-active）：
graph-pair 族两两至少一坐标图全同 ⇒ 全族共享一整
坐标图（E-oriented 或 F-oriented）。 -/
theorem orientation_of_pairwise {ι G H : Type*} {i₀ : ι}
    {g : ι → G} {h : ι → H}
    (hpair : ∀ i j, g i = g j ∨ h i = h j) :
    (∀ i, g i = g i₀) ∨ (∀ i, h i = h i₀) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcon
  have hhi : h i = h i₀ := (hpair i i₀).resolve_left hi
  have hgj : g j = g i₀ := (hpair j i₀).resolve_right hj
  rcases hpair i j with h1 | h1
  · exact hi (by rw [h1, hgj])
  · exact hj (by rw [← h1, hhi])


/-! ## 3'. note-220 §3：bundle 对齐 -/

/-- **bundle 对齐**（220 §3「Align bundles by one base」）：
每 `δ` 的上层表 `{(g_z(e), h_z(f)) : z}` 与基 `δ₀`
全同，且基点 `(e₀,f₀)` 处 `g_z(e₀)`、`h_z(f₀)` 各
随 `z` 单射 ⇒ 每 `δ` 的每 bundle 与基的某 bundle
两图全同（`(e,f₀)` 钉 `g`、`(e₀,f)` 钉 `h`）。 -/
theorem bundle_align_of_table_eq {ι δT E F A B : Type*}
    [Fintype ι] [DecidableEq A] [DecidableEq B]
    {g : δT → ι → E → A} {h : δT → ι → F → B}
    {δ₀ : δT} {e₀ : E} {f₀ : F}
    (htable : ∀ δ e f,
      Finset.univ.image (fun z => (g δ z e, h δ z f)) =
        Finset.univ.image (fun z => (g δ₀ z e, h δ₀ z f)))
    (hgbase : ∀ δ, Function.Injective fun z => g δ z e₀)
    (hhbase : ∀ δ, Function.Injective fun z => h δ z f₀) :
    ∀ δ z, ∃ z₀, (∀ e, g δ z e = g δ₀ z₀ e) ∧
      ∀ f, h δ z f = h δ₀ z₀ f := by
  intro δ z
  have hmem : (g δ z e₀, h δ z f₀) ∈
      Finset.univ.image (fun z => (g δ₀ z e₀, h δ₀ z f₀)) := by
    rw [← htable δ e₀ f₀]
    exact mem_image.mpr ⟨z, mem_univ z, rfl⟩
  obtain ⟨z₀, -, hz₀⟩ := mem_image.mp hmem
  have hg0 : g δ₀ z₀ e₀ = g δ z e₀ :=
    ((Prod.mk.injEq _ _ _ _).mp hz₀).1
  have hh0 : h δ₀ z₀ f₀ = h δ z f₀ :=
    ((Prod.mk.injEq _ _ _ _).mp hz₀).2
  refine ⟨z₀, fun e => ?_, fun f => ?_⟩
  · have hmem2 : (g δ z e, h δ z f₀) ∈
        Finset.univ.image (fun z => (g δ₀ z e, h δ₀ z f₀)) := by
      rw [← htable δ e f₀]
      exact mem_image.mpr ⟨z, mem_univ z, rfl⟩
    obtain ⟨w, -, hw⟩ := mem_image.mp hmem2
    have hw1 : g δ₀ w e = g δ z e :=
      ((Prod.mk.injEq _ _ _ _).mp hw).1
    have hw2 : h δ₀ w f₀ = h δ z f₀ :=
      ((Prod.mk.injEq _ _ _ _).mp hw).2
    have hww : w = z₀ := hhbase δ₀ (by
      show h δ₀ w f₀ = h δ₀ z₀ f₀; rw [hw2, hh0])
    rw [← hw1, hww]
  · have hmem2 : (g δ z e₀, h δ z f) ∈
        Finset.univ.image (fun z => (g δ₀ z e₀, h δ₀ z f)) := by
      rw [← htable δ e₀ f]
      exact mem_image.mpr ⟨z, mem_univ z, rfl⟩
    obtain ⟨w, -, hw⟩ := mem_image.mp hmem2
    have hw1 : g δ₀ w e₀ = g δ z e₀ :=
      ((Prod.mk.injEq _ _ _ _).mp hw).1
    have hw2 : h δ₀ w f = h δ z f :=
      ((Prod.mk.injEq _ _ _ _).mp hw).2
    have hww : w = z₀ := hgbase δ₀ (by
      show g δ₀ w e₀ = g δ₀ z₀ e₀; rw [hw1, hg0])
    rw [← hw2, hww]

/-! ## 4. note-220 §4：inactive 公共补集组装 -/

/-- **公共切片补集组装**（220 §4 inactive 支）：
`Y ⊆ H × K` 每 `K`-切片以同一补集 `C` 铺砌 `H`
⇒ `Y` 以 `C × {0}` 铺砌。切片补集同一性本身
（两主元公共纯表）是谱输入，不在此假设之外。 -/
theorem tilesWith_of_common_slice_complement {H K : Type*}
    [AddCommGroup H] [AddCommGroup K] [DecidableEq H]
    [DecidableEq K]
    {Y : Finset (H × K)} {C : Set H}
    (hslice : ∀ k : K, SquareMissing.TilesWith
      ((Y.filter fun y => y.2 = k).image Prod.fst) C) :
    SquareMissing.TilesWith Y {z | z.2 = 0 ∧ z.1 ∈ C} := by
  classical
  intro z
  obtain ⟨⟨⟨s, hs⟩, ⟨c, hc⟩⟩, hsum, huniq⟩ := hslice z.2 z.1
  obtain ⟨y, hy, hys⟩ := mem_image.mp hs
  obtain ⟨hyY, hy2⟩ := mem_filter.mp hy
  have hy1 : y.1 = s := hys
  refine ⟨(⟨y, hyY⟩, ⟨(c, 0), rfl, hc⟩), ?_, ?_⟩
  · apply Prod.ext
    · simp only [Prod.fst_add]
      rw [hy1]
      exact hsum
    · simp only [Prod.snd_add, add_zero]
      exact hy2
  · rintro ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ hsum'
    obtain ⟨hc'2, hc'1⟩ := hc'
    have hy'2 : y'.2 = z.2 := by
      have h := congrArg Prod.snd hsum'
      simp only [Prod.snd_add] at h
      rw [hc'2, add_zero] at h
      exact h
    have hfst : y'.1 + c'.1 = z.1 := by
      have h := congrArg Prod.fst hsum'
      simp only [Prod.fst_add] at h
      exact h
    have hmem : y'.1 ∈ (Y.filter fun y => y.2 = z.2).image
        Prod.fst :=
      mem_image.mpr ⟨y', mem_filter.mpr ⟨hy', hy'2⟩, rfl⟩
    have hred := huniq (⟨y'.1, hmem⟩, ⟨c'.1, hc'1⟩) hfst
    have hy'1 : y'.1 = s :=
      congrArg (fun a => a.1.val) hred
    have hc'1eq : c'.1 = c :=
      congrArg (fun a => a.2.val) hred
    have hy'eq : y' = y := by
      apply Prod.ext
      · rw [hy'1, hy1]
      · rw [hy'2, hy2]
    have hc'eq : c' = (c, 0) := by
      apply Prod.ext
      · exact hc'1eq
      · exact hc'2
    exact Prod.ext (Subtype.ext hy'eq) (Subtype.ext hc'eq)

/-! ## 5. note-220 §5：binary incidence 计数结论 -/

/-- **特征二入射计数**（220 §5）：`F` 奇、计数两两
同余 mod 2、总和 `= F` ⇒ 每计数恰 1。纸稿中同余由
模 2 约化 + 沿 exact D 坐标 Fourier 反演给出，
总和 `F` 由每 exact D 坐标恰 `F` 点给出；本引理是
其后的纯计数步。 -/
theorem eq_one_of_congr_two {F : ℕ} (hF : Odd F)
    {c : Fin F → ℕ}
    (hcong : ∀ i j, c i ≡ c j [MOD 2])
    (hsum : ∑ i, c i = F) : ∀ i, c i = 1 := by
  obtain ⟨t, ht⟩ := hF
  have hFpos : 0 < F := by omega
  set i₀ : Fin F := ⟨0, hFpos⟩ with hi₀
  have hodd : ∀ i, c i % 2 = 1 := by
    have hmod : (∑ i, c i) % 2 = 1 := by
      rw [hsum, ht]
      omega
    have hsum_mod : (∑ i, c i) % 2 =
        (∑ _i : Fin F, c i₀ % 2) % 2 := by
      rw [Finset.sum_nat_mod]
      congr 1
      apply sum_congr rfl
      intro i _
      exact hcong i i₀
    rw [hsum_mod, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at hmod
    have hpar : c i₀ % 2 = 1 := by
      have hlt : c i₀ % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases h : c i₀ % 2
      · simp at hmod
      · rfl
    intro i
    have h := hcong i i₀
    unfold Nat.ModEq at h
    omega
  have hge : ∀ i, 1 ≤ c i := by
    intro i
    have h := hodd i
    omega
  intro i
  by_contra hne
  have hgt : 1 < c i := by
    have := hge i
    omega
  have hlt : (∑ _i : Fin F, 1) < ∑ i, c i :=
    sum_lt_sum (fun j _ => hge j) ⟨i, mem_univ i, hgt⟩
  simp at hlt
  omega

/-! ## 6. 真调用例与验收 -/

/-- 真例：§5 计数（`F = 3` 常数表）。 -/
example : ∀ i : Fin 3, (fun _ => 1) i = 1 :=
  eq_one_of_congr_two (by decide) (fun i j => rfl) (by decide)

/-- 真例：§4 orientation（两 bundle 共享 E 图）。 -/
example : (∀ i : Fin 2, (fun _ => (0 : ℕ)) i =
      (fun _ => (0 : ℕ)) 0) ∨
    (∀ i : Fin 2, (fun i : Fin 2 => i.val) i = (fun i : Fin 2 => i.val) 0) :=
  orientation_of_pairwise (fun i j => Or.inl rfl)

/-- 真例：§2 图集铺砌（单点图）。 -/
example : SquareMissing.TilesG
    (Finset.univ.image (fun b : ZMod 2 => (b, (0 : ZMod 3)))) := by
  apply graph_tilesG
  intro b
  refine ⟨0, mem_image.mpr ⟨b, mem_univ b, rfl⟩, ?_⟩
  intro f hf
  obtain ⟨b', -, h⟩ := mem_image.mp hf
  exact ((Prod.mk.injEq _ _ _ _).mp h).2.symm

#check @SquareBatch11C.TilesOfBigCube22011
#check @SquareBatch11C.TilesOfSqDvd22011
#check @SquareBatch11C.BinaryComparator22011
#check @SquareBatch11C.GridTiles220InjectiveSmallCore11
#check @SquareBatch11C.GridTiles220NonInjectiveSmallCore11
#check @diff_const_of_additive_pure
#check @grid_const_of_hole
#check @grid_const_of_additive_pure_hole
#check @tableW_const_of_hole
#check @cube_card_const_of_tableW_hole
#check @tilesG_of_tableW_hole_one
#check @eq_prod_of_cross
#check @graph_tilesG
#check @orientation_of_pairwise
#check @bundle_align_of_table_eq
#check @tilesWith_of_common_slice_complement
#check @eq_one_of_congr_two

#print axioms diff_const_of_additive_pure
#print axioms grid_const_of_hole
#print axioms grid_const_of_additive_pure_hole
#print axioms tableW_const_of_hole
#print axioms cube_card_const_of_tableW_hole
#print axioms tilesG_of_tableW_hole_one
#print axioms eq_prod_of_cross
#print axioms graph_tilesG
#print axioms orientation_of_pairwise
#print axioms bundle_align_of_table_eq
#print axioms tilesWith_of_common_slice_complement
#print axioms eq_one_of_congr_two

end PaqBRC.SquareBatch62B3
