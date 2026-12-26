module

public import PaqBRC.SquareBatch62B3

@[expose] public section

/-!
# 三平方 batch63 项 63B3：note-220 五核心（谱比较 → 数组约束）

派单：batch63 B3/B4 节 220 部分，基线 batch62 `7dfb84d`。
原五核心签名（`SquareBatch11C`，不改）：`TilesOfBigCube22011` /
`TilesOfSqDvd22011` / `BinaryComparator22011` /
`GridTiles220InjectiveSmallCore11` /
`GridTiles220NonInjectiveSmallCore11`。
62B3 已备数组/几何接收器（hole/grid constancy、product 图、
bundle 对齐、orientation、binary 计数）；61B3 defect 公式保留
为诊断：障碍顶位 selected 成立 ⟺ 中心入口为零，本文件绝不
假设中心入口 `C = 0`，只在已证消失/无障碍域消费 selected。

本文件真证的谱比较 → 数组约束步（无 sorry、无新 supply Prop）：

1. **§2 annihilation**（`eq_zero_of_prime_moment_eq_zero_of_missing`）：
   素数阶矩 `∑_j (ζ_q^s)^j M_j = 0`（`q ∤ s`，系数在与 `q`
   互素的分圆域）⇒ 各 `M_j` 全等（5C/分支
   `coeff_eq_of_prime_sum`）；再有缺失顶层 `M_{j₀} = 0`
   （每低位立方 `< q` 点、某顶层空）⇒ 每顶层矩全零——
   纸稿「primitive D relation annihilates each used Dtop's
   individual moment」的接收器形。
2. **§2 graph constancy**（`graph_const_of_phase_eq`）：
   横向相位相等 `ζ_p^{g(e,f)} = ζ_p^{g(e,f')}`（相对素数
   分离的输出形）+ 顶位界 ⇒ `g` 与 `f` 无关，即
   `g_z(e)` 只依赖 `e`；带非零横向系数版
   `graph_const_of_coeff_phase_eq`。
3. **§2/§3 product 图铺砌**（`prodGraph_tilesG`）：
   `U_z × V_z` 形乘积图集（每低位对恰一点）显式铺砌，
   消费 62B3 `graph_tilesG`。
4. **§4 orientation 导出**（`orientation_of_exactly_one_diff`）：
   两 bundle 在每 `(e,f)` 恰一横向坐标不同（D-active 立方
   顶对距离恰 2、无纯顶 D 对）⇒ 两两至少一整图全同
   （`eq_or_eq_of_exactly_one_diff`）⇒ 全族 E-oriented 或
   F-oriented（消费 62B3 `orientation_of_pairwise`）。
5. **§3 bundle 对齐唯一性**（`bundle_align_unique`）：
   62B3 对齐的 `z₀` 由基点单射唯一确定。
6. **§3/§5 shear packing**（`tilesWith_shear_of_diff_avoid`）：
   补集差避开 `Y` 差（纸稿逐案验的 Fourier 避零的差集形）
   + 基数乘积填满 ⇒ shear 补集真铺砌 `Y`；底层
   `tilesWith_of_inj_card`（单射 + 基数 ⇒ 唯一分解）。
7. **§5 binary incidence 图铺砌**
   （`tilesG_of_congr_two_counts`）：计数两两同余 mod 2、
   总和为奇数 `F` ⇒ 每计数恰 1（62B3）⇒ 图集 ⇒ 铺砌。
   模 2 约化本身（素数 2 上方素理想约化）仍是残余，见文末。
8. **61 defect 诊断保留**
   （`selected_ne_of_center_entry_ne_zero`）：障碍顶位下
   中心入口非零 ⇒ selected 入口不等（61B3 iff 的逆否），
   明示不能无条件喂 selected 接收器。

## 精确残余（逐案，不冒充核销）

五核心本体均未在本文件闭合。缺的谱输入（精确表达式）：
* §1 generic hole 比较点存在性与 interior/exceptional 二分
  （⇒ `D² ∣ N` 或 generic hole）未从原假设导出；
  `tableW` 差常数的谱导出在比较点存在时已由 5C
  `regularGrid220_of_comparators` 闭合，比较点本身是残余。
* §2 product 图谱导出：annihilation（本文件 §1）之后，
  「annihilated 矩 ⇒ 横向相位逐 `e` 相等」需 Y_D vs Y_E
  比较点的相对 `D²,E²` 分离，未形式化；本文件只接
  相位相等 ⇒ 图恒定。
* §§3–4 bundle/shear：上层表跨 `δ` 全同的谱导出
  （Y_E vs Y_F 异 Dtop 比较的 mixed moment 恒等）与
  Y 侧 shear 补集差避零的逐案 Fourier 验算未形式化；
  本文件备对齐唯一性、orientation 导出与 shear 接收器。
* §5 binary：模 2 约化（`F¹D²/F¹D¹` 零点 ⇒ 计数同余
  mod 2）未形式化；计数 ⇒ 图 ⇒ 铺砌已闭合（本文件 §7）。
-/

namespace PaqBRC.SquareBatch63B3

open Finset PaqBRC.SquareBranches
open PaqBRC.SquareBatch58B2 (entry)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. note-220 §2：annihilation（缺失顶层 ⇒ 各顶层矩全零） -/

/-- **素数矩分离**（220 §2）：`∑_{j<q} (ζ_q^s)^j M_j = 0`、
`q ∤ s`、系数在 `ℚ(ζ_H)`（`gcd q H = 1`）⇒ 各 `M_j` 全等。
分支 `coeff_eq_of_prime_sum` 的 220 形包装。 -/
theorem eq_of_prime_moment_eq_zero {H : ℕ} [NeZero H]
    (hq : q.Prime) (hcop : Nat.Coprime q H) {M : ℕ → ℂ}
    (hM : ∀ j < q, M j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    {s : ℕ} (hs : ¬ q ∣ s)
    (hz : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ j * M j = 0)
    {j j' : ℕ} (hj : j < q) (hj' : j' < q) : M j = M j' :=
  coeff_eq_of_prime_sum hq hcop M hM s hs hz hj hj'

/-- **annihilation**（220 §2 本体接收器）：上条 + 缺失顶层
`M j₀ = 0`（每立方 `< q` 点 ⇒ 某顶层空）⇒ 每顶层矩全零。 -/
theorem eq_zero_of_prime_moment_eq_zero_of_missing {H : ℕ}
    [NeZero H] (hq : q.Prime) (hcop : Nat.Coprime q H)
    {M : ℕ → ℂ}
    (hM : ∀ j < q, M j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    {s : ℕ} (hs : ¬ q ∣ s)
    (hz : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ j * M j = 0)
    {j₀ : ℕ} (hj₀ : j₀ < q) (hmiss : M j₀ = 0) :
    ∀ j < q, M j = 0 := by
  intro j hj
  rw [eq_of_prime_moment_eq_zero hq hcop hM hs hz hj hj₀, hmiss]

/-! ## 2. note-220 §2：graph constancy（相位相等 ⇒ 图只依赖一坐标） -/

/-- 顶位由相位唯一确定：`ζ_p^a = ζ_p^b`、`a b < p` ⇒ `a = b`。 -/
theorem top_eq_of_phase_eq {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (ZMod.stdAddChar (1 : ZMod p)) ^ a =
      (ZMod.stdAddChar (1 : ZMod p)) ^ b) : a = b :=
  (CoarseChar.prim p).pow_inj ha hb h

/-- **graph constancy**（220 §2 `g_z(e)` 只依赖 `e`）：
每 `e` 处横向相位与 `f` 无关 ⇒ 图值与 `f` 无关，
且存在一元图 `g₀` 使 `g e f = g₀ e`。 -/
theorem graph_const_of_phase_eq {E F : Type*} [Nonempty F]
    {g : E → F → ℕ} (hg : ∀ e f, g e f < p)
    (hphase : ∀ e f f',
      (ZMod.stdAddChar (1 : ZMod p)) ^ g e f =
        (ZMod.stdAddChar (1 : ZMod p)) ^ g e f') :
    ∃ g₀ : E → ℕ, ∀ e f, g e f = g₀ e := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  exact ⟨fun e => g e f₀, fun e f =>
    top_eq_of_phase_eq (hg e f) (hg e f₀) (hphase e f f₀)⟩

/-- 带非零横向系数版：`c_e · ζ_p^{g(e,f)}` 与 `f` 无关
（相对分离输出的带系数形）⇒ 图恒定。 -/
theorem graph_const_of_coeff_phase_eq {E F : Type*} [Nonempty F]
    {g : E → F → ℕ} {c : E → ℂ} (hg : ∀ e f, g e f < p)
    (hc : ∀ e, c e ≠ 0)
    (hphase : ∀ e f f',
      c e * (ZMod.stdAddChar (1 : ZMod p)) ^ g e f =
        c e * (ZMod.stdAddChar (1 : ZMod p)) ^ g e f') :
    ∃ g₀ : E → ℕ, ∀ e f, g e f = g₀ e :=
  graph_const_of_phase_eq hg (fun e f f' =>
    mul_left_cancel₀ (hc e) (hphase e f f'))

/-! ## 3. note-220 §§2–3：product 图显式铺砌 -/

/-- **product 图铺砌**（220 §2 `U_z × V_z` / §3 `k = E` 形）：
每低位对 `(e,f)` 恰一点、顶位为 `(g e, h f)` 的乘积图集
以 free-top 补集铺砌。 -/
theorem prodGraph_tilesG {E F A B : Type*} [AddCommGroup E]
    [AddCommGroup F] [AddCommGroup A] [AddCommGroup B]
    [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    [DecidableEq A] [DecidableEq B] {g : E → A} {h : F → B} :
    SquareMissing.TilesG
      (Finset.univ.image fun ef : E × F => (ef, (g ef.1, h ef.2))) := by
  apply SquareBatch62B3.graph_tilesG
  rintro ⟨e, f⟩
  refine ⟨(g e, h f),
    mem_image.mpr ⟨(e, f), mem_univ _, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ hab
  obtain ⟨⟨e', f'⟩, -, hEq⟩ := mem_image.mp hab
  have h1 : e' = e := congrArg (fun z => z.1.1) hEq
  have h2 : f' = f := congrArg (fun z => z.1.2) hEq
  have h3 : g e' = a := congrArg (fun z => z.2.1) hEq
  have h4 : h f' = b := congrArg (fun z => z.2.2) hEq
  exact Prod.ext (by rw [← h3, h1]) (by rw [← h4, h2])

/-! ## 4. note-220 §4：orientation 导出与 bundle 对齐唯一性 -/

/-- **恰一坐标不同 ⇒ 一整图全同**（220 §4 D-active）：
两 bundle 在每 `(e,f)` 恰一横向坐标相等（顶对距离恰 2）
⇒ `g` 图全同或 `h` 图全同。 -/
theorem eq_or_eq_of_exactly_one_diff {E F A B : Type*}
    [Nonempty E] [Nonempty F]
    {g g' : E → A} {h h' : F → B}
    (hone : ∀ e f, (g e = g' e ∧ h f ≠ h' f) ∨
      (g e ≠ g' e ∧ h f = h' f)) :
    g = g' ∨ h = h' := by
  by_cases hg : g = g'
  · exact Or.inl hg
  · right
    obtain ⟨e₀⟩ := ‹Nonempty E›
    obtain ⟨f₀⟩ := ‹Nonempty F›
    -- 若某 e 处 g 不同，则每 f 处 h 相同
    by_cases hex : ∃ e, g e ≠ g' e
    · obtain ⟨e, he⟩ := hex
      funext f
      rcases hone e f with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 he
      · exact h2
    · push Not at hex
      exact absurd (funext hex) hg

/-- **orientation**（220 §4）：bundle 族两两恰一坐标不同
⇒ 全族共享一整坐标图（E-oriented 或 F-oriented）。 -/
theorem orientation_of_exactly_one_diff {ι E F A B : Type*}
    [Nonempty E] [Nonempty F] {i₀ : ι}
    {g : ι → E → A} {h : ι → F → B}
    (hone : ∀ i j, i ≠ j → ∀ e f,
      (g i e = g j e ∧ h i f ≠ h j f) ∨
        (g i e ≠ g j e ∧ h i f = h j f)) :
    (∀ i, g i = g i₀) ∨ (∀ i, h i = h i₀) :=
  SquareBatch62B3.orientation_of_pairwise (fun i j => by
    by_cases hij : i = j
    · subst hij; exact Or.inl rfl
    · exact eq_or_eq_of_exactly_one_diff (hone i j hij))

/-- **bundle 对齐唯一性**（220 §3）：62B3 对齐存在性 +
基点单射 ⇒ 对齐的基 bundle 唯一。 -/
theorem bundle_align_unique {ι δT E F A B : Type*}
    [Fintype ι] [DecidableEq A] [DecidableEq B]
    {g : δT → ι → E → A} {h : δT → ι → F → B}
    {δ₀ : δT} {e₀ : E} {f₀ : F}
    (htable : ∀ δ e f,
      Finset.univ.image (fun z => (g δ z e, h δ z f)) =
        Finset.univ.image (fun z => (g δ₀ z e, h δ₀ z f)))
    (hgbase : ∀ δ, Function.Injective fun z => g δ z e₀)
    (hhbase : ∀ δ, Function.Injective fun z => h δ z f₀)
    (δ : δT) (z : ι) :
    ∃! z₀, (∀ e, g δ z e = g δ₀ z₀ e) ∧
      ∀ f, h δ z f = h δ₀ z₀ f := by
  obtain ⟨z₀, hz₀⟩ := SquareBatch62B3.bundle_align_of_table_eq
    htable hgbase hhbase δ z
  refine ⟨z₀, hz₀, ?_⟩
  rintro z₁ ⟨hg₁, -⟩
  apply hgbase δ₀
  show g δ₀ z₁ e₀ = g δ₀ z₀ e₀
  rw [← hg₁ e₀, hz₀.1 e₀]

/-! ## 5. note-220 §§3/5：shear packing 接收器 -/

/-- **单射 + 基数填满 ⇒ 唯一分解铺砌**：`Y + C` 映射单射
且 `|Y|·|C| = |G|` ⇒ `Y` 以 `C` 铺砌。 -/
theorem tilesWith_of_inj_card {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {Y C : Finset G}
    (hcard : Y.card * C.card = Fintype.card G)
    (hinj : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ c ∈ C, ∀ c' ∈ C,
      y + c = y' + c' → y = y' ∧ c = c') :
    SquareMissing.TilesWith Y (↑C : Set G) := by
  classical
  have himage : (Y ×ˢ C).image (fun a : G × G => a.1 + a.2) =
      Finset.univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn, card_product, hcard]
    · rintro ⟨y, c⟩ hyc ⟨y', c'⟩ hy'c' hEq
      obtain ⟨hy, hc⟩ := mem_product.mp hyc
      obtain ⟨hy', hc'⟩ := mem_product.mp hy'c'
      obtain ⟨h1, h2⟩ := hinj y hy y' hy' c hc c' hc' hEq
      exact Prod.ext h1 h2
  intro z
  have hz : z ∈ (Y ×ˢ C).image (fun a : G × G => a.1 + a.2) := by
    rw [himage]; exact mem_univ z
  obtain ⟨⟨y, c⟩, hyc, hEq⟩ := mem_image.mp hz
  obtain ⟨hy, hc⟩ := mem_product.mp hyc
  refine ⟨(⟨y, hy⟩, ⟨c, by exact_mod_cast hc⟩), hEq, ?_⟩
  rintro ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ hEq'
  have hc'fin : c' ∈ C := by exact_mod_cast hc'
  obtain ⟨h1, h2⟩ := hinj y' hy' y hy c' hc'fin c hc
    (by rw [hEq', hEq])
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- **shear packing**（220 §3 `k=1` / §5 binary shear 形）：
补集为 shear 像 `φ(ι)`，补集差避开 `Y` 的非零差
（纸稿逐案 Fourier 避零的差集形：`y - y' ≠ φ i' - φ i`
当 `y ≠ y'`），且基数填满 ⇒ `Y` 以 shear 补集铺砌。
避零本身的谱验算是残余，不在此假设之外。 -/
theorem tilesWith_shear_of_diff_avoid {G ι : Type*}
    [AddCommGroup G] [Fintype G] [Fintype ι] [DecidableEq G]
    {Y : Finset G} {φ : ι → G}
    (hφ : Function.Injective φ)
    (hcard : Y.card * Fintype.card ι = Fintype.card G)
    (havoid : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∀ i i' : ι,
      y - y' ≠ φ i' - φ i) :
    SquareMissing.TilesWith Y (Set.range φ) := by
  classical
  have hCcard : (Finset.univ.image φ).card = Fintype.card ι := by
    rw [card_image_of_injective _ hφ, card_univ]
  have h := tilesWith_of_inj_card (Y := Y)
    (C := Finset.univ.image φ)
    (by rw [hCcard]; exact hcard) (by
      intro y hy y' hy' c hc c' hc' hEq
      obtain ⟨i, -, rfl⟩ := mem_image.mp hc
      obtain ⟨i', -, rfl⟩ := mem_image.mp hc'
      by_cases hyy : y = y'
      · subst hyy
        have : φ i = φ i' := by
          have h2 := congrArg (· - y) hEq
          simpa using h2
        exact ⟨rfl, by rw [hφ this]⟩
      · exfalso
        apply havoid y hy y' hy' hyy i i'
        have h2 : y + φ i - y' = φ i' := by
          rw [hEq]; abel
        calc y - y' = y + φ i - y' - φ i := by abel
          _ = φ i' - φ i := by rw [h2])
  have hset : ((Finset.univ.image φ : Finset G) : Set G) =
      Set.range φ := by
    ext z
    simp
  rwa [hset] at h

/-! ## 6. note-220 §5：binary incidence ⇒ 图 ⇒ 铺砌 -/

/-- 每 base 恰一点计数 ⇒ 图形（`∃!` 纤维）。 -/
theorem graph_of_card_filter_eq_one {Base Fiber : Type*}
    [DecidableEq Base] {X : Finset (Base × Fiber)}
    (hone : ∀ b : Base, (X.filter fun x => x.1 = b).card = 1) :
    ∀ b : Base, ∃! f : Fiber, (b, f) ∈ X := by
  intro b
  obtain ⟨x, hx⟩ := card_eq_one.mp (hone b)
  have hxmem : x ∈ X.filter fun x => x.1 = b := by
    rw [hx]; exact mem_singleton_self x
  obtain ⟨hxX, hxb⟩ := mem_filter.mp hxmem
  refine ⟨x.2, ?_, ?_⟩
  · have : x = (b, x.2) := Prod.ext hxb rfl
    rwa [this] at hxX
  · intro f hf
    have hmem : (b, f) ∈ X.filter fun x => x.1 = b :=
      mem_filter.mpr ⟨hf, rfl⟩
    rw [hx] at hmem
    have hEq : (b, f) = x := mem_singleton.mp hmem
    exact congrArg Prod.snd hEq

/-- **binary incidence 图铺砌**（220 §5 计数后段）：
每 exact 坐标计数两两同余 mod 2、总和 `= F`（奇）
⇒ 每计数恰 1 ⇒ `X` 为图集 ⇒ 铺砌。模 2 约化本身
（零点 ⇒ 同余）是残余，见文件头。 -/
theorem tilesG_of_congr_two_counts {F : ℕ} [NeZero F]
    {Fiber : Type*} [AddCommGroup Fiber]
    {X : Finset (Fin F × Fiber)} (hF : Odd F)
    (hcong : ∀ i j : Fin F,
      (X.filter fun x => x.1 = i).card ≡
        (X.filter fun x => x.1 = j).card [MOD 2])
    (hsum : ∑ i : Fin F, (X.filter fun x => x.1 = i).card = F) :
    SquareMissing.TilesG X := by
  apply SquareBatch62B3.graph_tilesG
  apply graph_of_card_filter_eq_one
  exact SquareBatch62B3.eq_one_of_congr_two hF hcong hsum

/-! ## 7. 61 defect 公式保留为诊断（不假设中心入口为零） -/

/-- **defect 诊断**（61B3 `selected_center_obstacle_iff`
逆否）：障碍顶位下中心入口非零 ⇒ selected 入口不等。
故 selected 接收器不能无条件喂入；须先证消失或改走
generic hole 路线。 -/
theorem selected_ne_of_center_entry_ne_zero
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : LowStar Y)
    {x u v : Sq p q r} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hPu : lowP x = lowP u) (hPv : lowP x = lowP v)
    (hQu : lowQ x = lowQ u) (hQv : lowQ x = lowQ v)
    (hRu : lowR x ≠ lowR u) (hRuv : lowR u = lowR v)
    (hpUV : topP u ≠ topP v) (hqUV : topQ u ≠ topQ v)
    (hobsP : topP x = topP u ∨ topP x = topP v)
    (hobsQ : topQ x = topQ u ∨ topQ x = topQ v)
    (hC : entry X (centerCube Y) x u ≠ 0) :
    entry X (armP Y) x u ≠ entry X (armP Y) x v := by
  intro hsel
  exact hC ((SquareBatch61B3.selected_center_obstacle_iff hp hq hr
    hpq hpr hqr hs hY hx hu hv hPu hPv hQu hQv hRu hRuv hpUV hqUV
    hobsP hobsQ).mp hsel)


/-- **tableW Fourier annihilation**（220 §2 在真实表上）：
q 臂点 `y` 与中心点 `z` 比较（5C `fourier_eq_armQ`：
每切片 W 表 Fourier 系数与顶层 `j` 无关）+ 某顶层系数
为零（缺失顶层）⇒ 每顶层系数全零。 -/
theorem fourierW_eq_zero_of_missing (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {y z : Sq p q r} (hy : y ∈ Y) (hz : z ∈ Y)
    (hyP : lowP y = 0) (hyQ : lowQ y ≠ 0) (hyR : lowR y = 0)
    (hzP : lowP z = 0) (hzQ : lowQ z = 0) (hzR : lowR z = 0)
    {b : ℕ} (hb : b < q) {j₀ : ℕ} (hj₀ : j₀ < q)
    (hmiss : SquareBatch5C.fourierW X b j₀
      (topP z + p - topP y) (topR z + r - topR y) = 0) :
    ∀ j < q, SquareBatch5C.fourierW X b j
      (topP z + p - topP y) (topR z + r - topR y) = 0 := by
  intro j hj
  rw [SquareBatch5C.fourier_eq_armQ hp hq hr hpq hpr hqr hs hy hz
    hyP hyQ hyR hzP hzQ hzR hb hj hj₀, hmiss]

/-- **matching 上层表跨 δ 全同**（220 §§3–4）：每 `δ` 上层表
为 0/1 matching 表、与基 `δ₀` 差加性（mixed moment 恒等
的输出形）、边长不同素数 ⇒ 每表与基表全同
（4C `eq_of_matching_additive_diff` 消费）。 -/
theorem matching_tables_eq_of_additive_diff {δT : Type*}
    {E F : ℕ} (hE : E.Prime) (hF : F.Prime) (hEF : E ≠ F)
    {A : δT → Fin E → Fin F → ℤ} {δ₀ : δT}
    (h01 : ∀ δ i j, A δ i j = 0 ∨ A δ i j = 1)
    (hrow : ∀ δ i, ∑ j, A δ i j ≤ 1)
    (hcol : ∀ δ j, ∑ i, A δ i j ≤ 1)
    (hadd : ∀ δ, ∃ α : Fin E → ℤ, ∃ β : Fin F → ℤ,
      ∀ i j, A δ i j - A δ₀ i j = α i + β j) :
    ∀ δ, A δ = A δ₀ := by
  intro δ
  exact (SquareBatch4C.eq_of_matching_additive_diff hE hF hEF
    (h01 δ₀) (h01 δ) (hrow δ₀) (hcol δ₀) (hrow δ) (hcol δ)
    (hadd δ)).symm

/-! ## 8. 真调用例与验收 -/

/-- 真例：§4 orientation（两 bundle 恰一坐标不同）。 -/
example : (∀ i : Fin 2, (fun _ _ : Fin 2 => (0 : ℕ)) i =
      (fun _ _ : Fin 2 => (0 : ℕ)) 0) ∨
    (∀ i : Fin 2, (fun i _ : Fin 2 => i.val) i =
      (fun i _ : Fin 2 => i.val) 0) := by
  apply orientation_of_exactly_one_diff (i₀ := 0)
  intro i j hij e f
  exact Or.inl ⟨rfl, by
    intro hEq
    exact hij (Fin.ext hEq)⟩

/-- 真例：§5 shear packing（`ZMod 6`，`Y = {0,1}`，
shear 补集 `{0,2,4}`）。 -/
example : SquareMissing.TilesWith ({0, 1} : Finset (ZMod 6))
    (Set.range fun i : Fin 3 => (2 * i.val : ZMod 6)) := by
  apply tilesWith_shear_of_diff_avoid
  · decide
  · decide
  · decide

/-- 真例：§6 binary 图铺砌（`F = 3` 对角图）。 -/
example : SquareMissing.TilesG
    (Finset.univ.image fun i : Fin 3 => (i, (0 : ZMod 2))) := by
  apply tilesG_of_congr_two_counts (by decide)
  · intro i j
    have h1 : ∀ k : Fin 3,
        ((Finset.univ.image fun i : Fin 3 => (i, (0 : ZMod 2))).filter
          fun x => x.1 = k).card = 1 := by
      intro k
      fin_cases k <;> decide
    rw [h1 i, h1 j]
  · have h1 : ∀ k : Fin 3,
        ((Finset.univ.image fun i : Fin 3 => (i, (0 : ZMod 2))).filter
          fun x => x.1 = k).card = 1 := by
      intro k
      fin_cases k <;> decide
    rw [sum_congr rfl (fun k _ => h1 k)]
    decide

#check @SquareBatch11C.TilesOfBigCube22011
#check @SquareBatch11C.TilesOfSqDvd22011
#check @SquareBatch11C.BinaryComparator22011
#check @SquareBatch11C.GridTiles220InjectiveSmallCore11
#check @SquareBatch11C.GridTiles220NonInjectiveSmallCore11
#check @eq_of_prime_moment_eq_zero
#check @eq_zero_of_prime_moment_eq_zero_of_missing
#check @top_eq_of_phase_eq
#check @graph_const_of_phase_eq
#check @graph_const_of_coeff_phase_eq
#check @prodGraph_tilesG
#check @eq_or_eq_of_exactly_one_diff
#check @orientation_of_exactly_one_diff
#check @bundle_align_unique
#check @tilesWith_of_inj_card
#check @tilesWith_shear_of_diff_avoid
#check @graph_of_card_filter_eq_one
#check @tilesG_of_congr_two_counts
#check @selected_ne_of_center_entry_ne_zero
#check @fourierW_eq_zero_of_missing
#check @matching_tables_eq_of_additive_diff

#print axioms eq_of_prime_moment_eq_zero
#print axioms eq_zero_of_prime_moment_eq_zero_of_missing
#print axioms top_eq_of_phase_eq
#print axioms graph_const_of_phase_eq
#print axioms graph_const_of_coeff_phase_eq
#print axioms prodGraph_tilesG
#print axioms eq_or_eq_of_exactly_one_diff
#print axioms orientation_of_exactly_one_diff
#print axioms bundle_align_unique
#print axioms tilesWith_of_inj_card
#print axioms tilesWith_shear_of_diff_avoid
#print axioms graph_of_card_filter_eq_one
#print axioms tilesG_of_congr_two_counts
#print axioms selected_ne_of_center_entry_ne_zero
#print axioms fourierW_eq_zero_of_missing
#print axioms matching_tables_eq_of_additive_diff

end PaqBRC.SquareBatch63B3
