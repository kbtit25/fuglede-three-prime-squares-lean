module

public import PaqBRC.SquareBatch54C
public import PaqBRC.SquareBatch2A

@[expose] public section

/-!
# 三平方 batch55 项 55A：三点固定岸共补集 + TOP period 回提

派单：batch55（对方 commit `ed6069a`，基线 batch54 `15a0243`）55A。
与 55B/55C 并行、不重叠。本文件只新增模块，不改根 import、
不改既有定义/命题。

## 结论先行（诚实登记）

1. **三点固定岸完全无条件真证**（§2–§3）：任意
   `ZMod m × ZMod n × ZMod k` 中固定岸 `S`，`|S| = 3`，取
   `S` 中两个真实不同点 `a ≠ b`，字符
   `χ(y) = productChar y (b - a)`（真实差定义、与伙伴无关）。
   对任意真实谱伙伴 `Y`（actual `IsSpectralPair S Y`，故
   `|Y| = 3`），由谱对对称性 `∑_{y∈Y} χ(y) = 0`；三个单位根
   和零 ⇒ `χ` 在 `Y` 上注入、值恰为 `u, αu, α²u`
   （`α² + α + 1 = 0`，即固定三阶子群 `U = {1, α, α²}` 的
   一个陪集）、三值立方相等。补集
   `C = {c | χ(c) = r(χ(c)³)}`，其中 `r` 是与 `Y` 无关的
   固定立方根选择（`r(v) ∈ range χ`、`r(v)³ = v`，即派单
   横截集 `T` 的选择函数形：`T` 对每个 `U`-陪集恰取一元，
   `C = χ⁻¹(T)`）。同一 `C` 铺砌**一切**真伙伴 `Y`
   （`exists_common_complement_card_three`）。不是具体 `Y`、
   不是空真：§6 有含 2 的真实格模型消费例。
2. **通用 TOP period 回提**（§4）：`Sq p q r` 中固定岸 `S`
   沿 `p` 轴整顶周期（`PeriodP S`，即 `S` 是商映射 `quotP`
   下商岸 `S' = S.image quotP` 的整纤维原像，周期子群
   `P = ⟨(p,0,0)⟩` 素阶）。伙伴 `Y` 按对 `P` 的限制字符
   分成 `p` 类——字面即低位片 `lowSliceP Y s`（`lowP y = s`
   决定限制字符）；每类减固定 lift `(s,0,0)` 后由 `resetP`
   （取顶位）识别为对偶 `P^⊥ ≅ (G/P)^` 的元。已证
   `spectralPair_quotP_of_periodP` 给每类重置像与 `S'` 成
   真谱对且基数强迫相等（同类行正交 + 总数计数已在该定理
   内）。若 `S'` 的一切真伙伴共享同一补集 `C'`，则原群
   一切伙伴 `Y` 共享同一补集 `resetComp C'`
   （`topPeriod_common_complement_pullback` /
   `exists_common_of_topPeriod`，经已证
   `tilesWith_resetComp_of_common` 提回）。不把个别伙伴单独
   铺砌冒充共同补集：假设恰是商岸全族共同补集。
3. **确可覆盖残余的核销**（§5）：
   * Odd23 残余基数 `3` 核销：`Red 2 3 p` / `Red 3 2 p`
     固定岸 `|S| = 3` 有全族共补集（§3 直接）；与 54C
     非残余核销（真消费 Uyar `theoremB` 桥 + `smallPackV2`
     普通端点）合并，Odd23 残余基数由 `{3, 6, 3p, 6p}`
     缩到 `{6, 3p, 6p}`。
   * TOP-period 的 `3p` 形核销：`PeriodP S` 且商岸基数 3
     （等价 `|S| = 3p`）⇒ 全族共补集（§4 回提 + §3 三点）。
     这是周期子情形，不冒充 primitive aperiodic `3p/6p` 一般。
4. **明确边界（未证，不冒充）**：primitive aperiodic
   `3p/6p`（Odd23）、`qr/2qr`（BinaryClose）原固定岸共补集
   本体仍未证；六点共补集属 55C；`p = 5` 重例全族同一
   `C'` 未做（54C 只证具体 mate，本文件不冒充）。禁止一律
   `PackingCertificate53`：本文件未用打包证书。双向顶层仍
   条件，不标过 Lean。

Terra 消费：无新增。未公开；未加实质假设（§4 的商岸共同
补集是回提定理的显式输入，不是无根据 Prop 供给）。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch55A

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch2A

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-! ## §1 `productChar` 的加性/非零基本事实（真实字符） -/

theorem productChar_add_left55
    (x t y : ZMod m × ZMod n × ZMod k) :
    productChar (x + t) y = productChar x y * productChar t y := by
  simp only [productChar, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

theorem productChar_add_right55
    (x y t : ZMod m × ZMod n × ZMod k) :
    productChar x (y + t) = productChar x y * productChar x t := by
  simp only [productChar, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

theorem productChar_ne_zero55 (x y : ZMod m × ZMod n × ZMod k) :
    productChar x y ≠ 0 := by
  intro h
  have := productChar_norm x y
  rw [h] at this
  simp at this

theorem star_mul_productChar55 (y a b : ZMod m × ZMod n × ZMod k) :
    star (productChar y a) * productChar y b =
      productChar y (b - a) := by
  have hnorm : star (productChar y a) * productChar y a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, productChar_norm]
    simp
  have hb : productChar y b =
      productChar y a * productChar y (b - a) := by
    rw [← productChar_add_right55]
    congr 1
    exact (add_sub_cancel a b).symm
  rw [hb, ← mul_assoc, hnorm, one_mul]

/-- 固定岸两真实不同点之差定义的字符（与伙伴无关）。 -/
noncomputable def shoreChar (a b y : ZMod m × ZMod n × ZMod k) : ℂ :=
  productChar y (b - a)

theorem shoreChar_norm (a b y : ZMod m × ZMod n × ZMod k) :
    ‖shoreChar a b y‖ = 1 :=
  productChar_norm y (b - a)

theorem shoreChar_ne_zero (a b y : ZMod m × ZMod n × ZMod k) :
    shoreChar a b y ≠ 0 :=
  productChar_ne_zero55 y (b - a)

theorem shoreChar_add (a b x y : ZMod m × ZMod n × ZMod k) :
    shoreChar a b (x + y) = shoreChar a b x * shoreChar a b y :=
  productChar_add_left55 x y (b - a)

theorem shoreChar_sub (a b x y : ZMod m × ZMod n × ZMod k) :
    shoreChar a b (x - y) = shoreChar a b x / shoreChar a b y := by
  have h : shoreChar a b x =
      shoreChar a b y * shoreChar a b (x - y) := by
    rw [← shoreChar_add]
    congr 2
    exact (add_sub_cancel y x).symm
  rw [h, mul_div_cancel_left₀ _ (shoreChar_ne_zero a b y)]

/-! ## §2 三个单位根和零的刚性（纯复数核心） -/

/-- 三个单位根 `u + v + w = 0` ⇒ `v = αu`、`w = α²u`，
`α² + α + 1 = 0`、`α ≠ 1`，三者两两不同。即 `{u,v,w}` 是
唯一三阶子群 `U = {1, α, α²}` 的一个陪集。 -/
theorem cube_rigidity {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (h : u + v + w = 0) :
    ∃ α : ℂ, α ^ 2 + α + 1 = 0 ∧ α ≠ 1 ∧ v = α * u ∧
      w = α ^ 2 * u ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have hu0 : u ≠ 0 := by
    intro e
    rw [e] at hu
    simp at hu
  set α : ℂ := v / u with hαdef
  have hαnorm : ‖α‖ = 1 := by
    rw [hαdef, norm_div, hv, hu, div_one]
  have hα0 : α ≠ 0 := by
    intro e
    rw [e] at hαnorm
    simp at hαnorm
  have hv_eq : v = α * u := by
    rw [hαdef, div_mul_cancel₀ v hu0]
  -- `1 + α + w/u = 0`
  have hsum : 1 + α + w / u = 0 := by
    have h2 : (u + v + w) / u = 0 := by rw [h]; simp
    rw [add_div, add_div, div_self hu0] at h2
    exact h2
  have hβ : w / u = -1 - α := by linear_combination hsum
  have h1αnorm : ‖(1 : ℂ) + α‖ = 1 := by
    have h3 : ‖w / u‖ = 1 := by rw [norm_div, hw, hu, div_one]
    rw [hβ] at h3
    have h4 : (-1 - α : ℂ) = -(1 + α) := by ring
    rw [h4, norm_neg] at h3
    exact h3
  -- 实部：`|α| = 1`、`|1 + α| = 1` ⇒ `Re α = -1/2`
  have hαsq : α.re ^ 2 + α.im ^ 2 = 1 := by
    have h4 : Complex.normSq α = 1 := by
      rw [Complex.normSq_eq_norm_sq, hαnorm]
      norm_num
    rw [Complex.normSq_apply] at h4
    rw [pow_two, pow_two]
    exact h4
  have hre : α.re = -1 / 2 := by
    have h4 : Complex.normSq ((1 : ℂ) + α) = 1 := by
      rw [Complex.normSq_eq_norm_sq, h1αnorm]
      norm_num
    rw [Complex.normSq_apply] at h4
    simp only [Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add] at h4
    nlinarith [h4, hαsq]
  have hαeq : α ^ 2 + α + 1 = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.zero_re,
        pow_two, Complex.mul_re]
      nlinarith [hre, hαsq]
    · simp only [Complex.add_im, Complex.one_im, Complex.zero_im,
        pow_two, Complex.mul_im, add_zero]
      rw [hre]
      ring
  have hα1 : α ≠ 1 := by
    intro e
    rw [e] at hαeq
    norm_num at hαeq
  have hα2 : α ^ 2 = -1 - α := by linear_combination hαeq
  have hw_eq : w = α ^ 2 * u := by
    have h5 : w = (-1 - α) * u := by
      rw [← hβ]
      exact (div_mul_cancel₀ w hu0).symm
    rw [h5, ← hα2]
  refine ⟨α, hαeq, hα1, hv_eq, hw_eq, ?_, ?_, ?_⟩
  · intro e
    apply hα1
    rw [hαdef, ← e]
    exact div_self hu0
  · intro e
    -- `u = α²u` ⇒ `α² = 1` ⇒ 与 `α² + α + 1 = 0`、`|α| = 1` 矛盾
    have h6 : α ^ 2 = 1 := by
      have h7 : α ^ 2 * u = 1 * u := by rw [← hw_eq, ← e]; ring
      exact mul_right_cancel₀ hu0 h7
    rw [h6] at hαeq
    have h8 : α = -2 := by linear_combination hαeq
    rw [h8] at hαnorm
    norm_num at hαnorm
  · intro e
    -- `αu = α²u` ⇒ `α = α²` ⇒ `α = 1`
    have h6 : α = α ^ 2 := by
      have h7 : α * u = α ^ 2 * u := by rw [← hv_eq, ← hw_eq]; exact e
      exact mul_right_cancel₀ hu0 h7
    apply hα1
    have h8 : α * 1 = α * α := by
      rw [mul_one, ← pow_two]
      exact h6
    exact (mul_left_cancel₀ hα0 h8).symm

/-- 立方根分类：`α² + α + 1 = 0`、`z³ = 1` ⇒
`z ∈ {1, α, α²}`（唯一三阶子群）。 -/
theorem cube_root_eq {α z : ℂ} (hα : α ^ 2 + α + 1 = 0)
    (hz : z ^ 3 = 1) : z = 1 ∨ z = α ∨ z = α ^ 2 := by
  have hfact : (z - 1) * (z ^ 2 + z + 1) = 0 := by
    linear_combination hz
  rcases mul_eq_zero.mp hfact with h1 | h2
  · exact Or.inl (by linear_combination h1)
  · have hfact2 : (z - α) * (z + α + 1) = 0 := by
      linear_combination h2 - hα
    rcases mul_eq_zero.mp hfact2 with h3 | h4
    · exact Or.inr (Or.inl (by linear_combination h3))
    · refine Or.inr (Or.inr ?_)
      have hα2 : α ^ 2 = -α - 1 := by linear_combination hα
      rw [hα2]
      linear_combination h4

/-! ## §3 三点固定岸：伙伴刚性与同一共补集 -/

/-- **伙伴刚性**：`|S| = 3`、`a ≠ b ∈ S`、真实谱伙伴 `Y`
⇒ `∑_{y∈Y} χ(y) = 0`（`χ` 由真实差 `b - a` 定义），且
`Y = {y₀, y₁, y₂}` 三点使 `χ` 值恰为陪集
`u, αu, α²u`（`α² + α + 1 = 0`），`χ|Y` 注入。 -/
theorem mate_rigidity_card_three
    {S Y : Finset (ZMod m × ZMod n × ZMod k)}
    (hS : S.card = 3) (hs : IsSpectralPair S Y)
    {a b : ZMod m × ZMod n × ZMod k} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) :
    ∃ y0 y1 y2 : ZMod m × ZMod n × ZMod k,
      y0 ≠ y1 ∧ y0 ≠ y2 ∧ y1 ≠ y2 ∧ Y = {y0, y1, y2} ∧
      ∃ α : ℂ, α ^ 2 + α + 1 = 0 ∧ α ≠ 1 ∧
        shoreChar a b y1 = α * shoreChar a b y0 ∧
        shoreChar a b y2 = α ^ 2 * shoreChar a b y0 ∧
        (∑ y ∈ Y, shoreChar a b y) = 0 ∧
        Set.InjOn (shoreChar a b) ↑Y := by
  have hYcard : Y.card = 3 := by rw [← hs.card_eq, hS]
  obtain ⟨y0, y1, y2, h01, h02, h12, hYeq⟩ :=
    Finset.card_eq_three.mp hYcard
  -- 谱对对称性：`a ≠ b` 两列在 `Y` 上正交 ⇒ `∑ χ = 0`
  have horth := hs.symm.orthogonal a ha b hb hab
  have hsum : (∑ y ∈ Y, shoreChar a b y) = 0 := by
    have h2 : Selector.gram productChar Y a b =
        ∑ y ∈ Y, shoreChar a b y := by
      unfold Selector.gram shoreChar
      exact Finset.sum_congr rfl
        (fun y _ => star_mul_productChar55 y a b)
    rw [h2] at horth
    exact horth
  have hsum3 : shoreChar a b y0 + shoreChar a b y1 +
      shoreChar a b y2 = 0 := by
    rw [hYeq] at hsum
    rwa [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h01, h02⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_singleton]
        exact h12),
      Finset.sum_singleton, ← add_assoc] at hsum
  obtain ⟨α, hαeq, hα1, hv, hw, hne01, hne02, hne12⟩ :=
    cube_rigidity (shoreChar_norm a b y0) (shoreChar_norm a b y1)
      (shoreChar_norm a b y2) hsum3
  refine ⟨y0, y1, y2, h01, h02, h12, hYeq, α, hαeq, hα1, hv, hw,
    hsum, ?_⟩
  intro y hy y' hy' hχ
  rw [hYeq] at hy hy'
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hy hy'
  rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
  · rfl
  · exact absurd hχ hne01
  · exact absurd hχ hne02
  · exact absurd hχ.symm hne01
  · rfl
  · exact absurd hχ hne12
  · exact absurd hχ.symm hne02
  · exact absurd hχ.symm hne12
  · rfl

/-- **三点固定岸共补集（完全无条件）**：`|S| = 3` ⇒ 存在只
依赖 `S` 的同一补集 `C` 铺砌一切真实谱伙伴 `Y`。
`C = {c | χ(c) = r(χ(c)³)}`，`χ` 由 `S` 中两真实不同点之
差定义，`r` 为固定立方根选择（横截集 `T` 的选择函数形，
与 `Y` 无关）。 -/
theorem exists_common_complement_card_three
    {S : Finset (ZMod m × ZMod n × ZMod k)} (hS : S.card = 3) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C := by
  classical
  obtain ⟨a, b, _c, hab, _hac, _hbc, hSeq⟩ := Finset.card_eq_three.mp hS
  have ha : a ∈ S := by rw [hSeq]; simp
  have hb : b ∈ S := by rw [hSeq]; simp
  -- 固定立方根选择 `r`：`v ∈ range (χ³)` 时 `r v ∈ range χ`、
  -- `(r v)³ = v`（横截集 `T = range r` 对每 `U`-陪集恰取一元）
  have hchoice : ∀ v : ℂ, ∃ z : ℂ,
      (∃ t : ZMod m × ZMod n × ZMod k, shoreChar a b t ^ 3 = v) →
        z ∈ Set.range (shoreChar a b) ∧ z ^ 3 = v := by
    intro v
    by_cases hv : ∃ t : ZMod m × ZMod n × ZMod k,
        shoreChar a b t ^ 3 = v
    · obtain ⟨t, ht⟩ := hv
      exact ⟨shoreChar a b t, fun _ => ⟨⟨t, rfl⟩, ht⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose r hr using hchoice
  refine ⟨{c | shoreChar a b c = r (shoreChar a b c ^ 3)},
    fun Y hs => ?_⟩
  obtain ⟨y0, y1, y2, h01, h02, h12, hYeq, α, hαeq, hα1, hv, hw,
    -, hinj⟩ := mate_rigidity_card_three hS hs ha hb hab
  -- 三值立方相等
  have hα3 : α ^ 3 = 1 := by
    have hfact : (α - 1) * (α ^ 2 + α + 1) = α ^ 3 - 1 := by ring
    rw [hαeq, mul_zero] at hfact
    linear_combination -hfact
  have hcube : ∀ y ∈ Y, shoreChar a b y ^ 3 = shoreChar a b y0 ^ 3 := by
    intro y hy
    rw [hYeq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rfl
    · rw [hv, mul_pow, hα3, one_mul]
    · rw [hw, mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hα3,
        one_pow, one_mul]
  intro x
  -- 目标立方值 `θ = χ(x)³ / χ(y₀)³` 与 `y` 无关
  set θ : ℂ := shoreChar a b x ^ 3 / shoreChar a b y0 ^ 3 with hθdef
  have hθrange : ∃ t : ZMod m × ZMod n × ZMod k,
      shoreChar a b t ^ 3 = θ := by
    refine ⟨x - y0, ?_⟩
    rw [shoreChar_sub, div_pow, hθdef]
  obtain ⟨⟨_t, _ht⟩, hr3⟩ := hr θ hθrange
  have hr0 : r θ ≠ 0 := by
    intro e
    rw [e] at hr3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hr3
    rw [hθdef] at hr3
    exact div_ne_zero (pow_ne_zero 3 (shoreChar_ne_zero a b x))
      (pow_ne_zero 3 (shoreChar_ne_zero a b y0)) hr3.symm
  -- `s = χ(x) / r θ` 立方等于 `χ(y₀)³`，故 `s` 是三值之一
  set s : ℂ := shoreChar a b x / r θ with hsdef
  have hs3 : s ^ 3 = shoreChar a b y0 ^ 3 := by
    rw [hsdef, div_pow, hr3, hθdef]
    field_simp [pow_ne_zero 3 (shoreChar_ne_zero a b x),
      pow_ne_zero 3 (shoreChar_ne_zero a b y0)]
    exact mul_div_cancel_left₀ _ (shoreChar_ne_zero a b x)
  have hsu : (s / shoreChar a b y0) ^ 3 = 1 := by
    rw [div_pow, hs3, div_self
      (pow_ne_zero 3 (shoreChar_ne_zero a b y0))]
  have hu0 : shoreChar a b y0 ≠ 0 := shoreChar_ne_zero a b y0
  obtain ⟨yi, hyi, hχyi⟩ : ∃ yi ∈ Y, shoreChar a b yi = s := by
    rcases cube_root_eq hαeq hsu with h1 | h2 | h3
    · refine ⟨y0, by rw [hYeq]; simp, ?_⟩
      have : s = shoreChar a b y0 := by
        rw [div_eq_one_iff_eq hu0] at h1
        exact h1
      rw [this]
    · refine ⟨y1, by rw [hYeq]; simp, ?_⟩
      rw [hv]
      have : s = α * shoreChar a b y0 := by
        rw [div_eq_iff hu0] at h2
        rw [← h2]
      rw [this]
    · refine ⟨y2, by rw [hYeq]; simp, ?_⟩
      rw [hw]
      have : s = α ^ 2 * shoreChar a b y0 := by
        rw [div_eq_iff hu0] at h3
        rw [← h3]
      rw [this]
  -- 存在性：`x = yi + (x - yi)`，且 `x - yi ∈ C`
  have hc_mem : x - yi ∈
      {c | shoreChar a b c = r (shoreChar a b c ^ 3)} := by
    show shoreChar a b (x - yi) = r (shoreChar a b (x - yi) ^ 3)
    have hχc : shoreChar a b (x - yi) = r θ := by
      rw [shoreChar_sub, hχyi, hsdef]
      field_simp [hr0, shoreChar_ne_zero a b x]
    have hθc : shoreChar a b (x - yi) ^ 3 = θ := by
      rw [shoreChar_sub, div_pow, hcube yi hyi, hθdef]
    rw [hθc, hχc]
  refine ⟨(⟨yi, hyi⟩, ⟨x - yi, hc_mem⟩), add_sub_cancel yi x, ?_⟩
  -- 唯一性：任一分解的 `χ(c)` 都等于同一 `r θ`，故 `χ(y)` 相同
  rintro ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ hsum_yx
  have hcy : c = x - y := by
    have h2 : y + c = x := hsum_yx
    rw [← h2]
    exact (add_sub_cancel_left y c).symm
  have hχc : shoreChar a b c = r θ := by
    have hc2 : shoreChar a b c = r (shoreChar a b c ^ 3) := hc
    have hθc : shoreChar a b c ^ 3 = θ := by
      rw [hcy, shoreChar_sub, div_pow, hcube y hy, hθdef]
    rw [hc2, hθc]
  have hχy : shoreChar a b y = s := by
    have h2 : shoreChar a b (x - y) = r θ := by rw [← hcy]; exact hχc
    rw [shoreChar_sub] at h2
    rw [hsdef, eq_div_iff hr0, ← h2]
    field_simp [shoreChar_ne_zero a b y]
  have hy_eq : y = yi := hinj hy hyi (by rw [hχy, hχyi])
  refine Prod.ext (Subtype.ext hy_eq) (Subtype.ext ?_)
  show c = x - yi
  rw [hcy, hy_eq]

/-! ## §4 通用 TOP period 回提（素阶周期子群、正确对偶识别）

`Sq p q r = C_{p²} × C_{q²} × C_{r²}`，周期子群
`P = ⟨(p, 0, 0)⟩`（素阶 `p`）。`PeriodP S` 即 `S` 沿 `P`
整纤维：`S = quotP⁻¹(S')`，`S' = S.image quotP` 为商岸
（`quotP` 保留低位 = 商 `G/P` 坐标）。伙伴 `Y` 的元 `y`
对 `P` 的限制字符由 `lowP y = y₁ mod p` 决定（限制相位
`exp(2πi·lowP y·i/p)`），故限制类字面即低位片
`lowSliceP Y s`；减固定 lift `(s,0,0)` 后元落在
`P^⊥ = {(p·t, ·, ·)}`，`resetP` 取顶位 `t` 给出正确对偶
识别 `P^⊥ ≅ (G/P)^`（不是坐标相等冒充对偶：商坐标是低位、
对偶坐标是顶位）。同类行正交与基数强迫已由
`spectralPair_quotP_of_periodP` 真证：每类重置像与 `S'`
成真谱对、基数 `= |S'|`。 -/

/-- **TOP period 回提（共同补集形）**：`S` 沿 `p` 整顶周期，
商岸 `S' = S.image quotP` 的一切真伙伴共享同一补集 `C'`
⇒ 原群一切真伙伴 `Y` 共享同一补集 `resetComp C'`
（`C'` 经对偶识别插入低位 0）。 -/
theorem topPeriod_common_complement_pullback
    {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime)
    {S : Finset (Sq p q r)} (hS : S.Nonempty) (hper : PeriodP S)
    {C' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hC' : ∀ Z : Finset (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
      IsSpectralPair (S.image quotP) Z → TilesWith Z C') :
    ∀ Y : Finset (Sq p q r), IsSpectralPair S Y →
      TilesWith Y (resetComp C') := by
  intro Y hs
  apply tilesWith_resetComp_of_common hp
  intro s hslt
  have hshift : shiftedReset (p := p) (q := q) (r := r) 0 = resetP := by
    funext y
    simp [shiftedReset, resetP]
  rw [hshift]
  exact hC' _
    (spectralPair_quotP_of_periodP hp hs hS hper hslt).1

/-- **TOP period 回提（存在形）**：商岸有全族共补集 ⇒ 原岸
有全族共补集（同一补集服务一切伙伴）。 -/
theorem exists_common_of_topPeriod
    {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime)
    {S : Finset (Sq p q r)} (hS : S.Nonempty) (hper : PeriodP S)
    (hquot : ∃ C' : Set (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
      ∀ Z : Finset (ZMod p × ZMod (q ^ 2) × ZMod (r ^ 2)),
        IsSpectralPair (S.image quotP) Z → TilesWith Z C') :
    ∃ C : Set (Sq p q r),
      ∀ Y : Finset (Sq p q r), IsSpectralPair S Y → TilesWith Y C := by
  obtain ⟨C', hC'⟩ := hquot
  exact ⟨resetComp C',
    topPeriod_common_complement_pullback hp hS hper hC'⟩

/-- **TOP-period `3p` 形核销**：`PeriodP S` 且商岸基数 3
⇒ 全族共补集（回提 + 三点固定岸）。周期子情形，不冒充
primitive aperiodic `3p` 一般。 -/
theorem exists_common_of_topPeriod_quot_card_three
    {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime)
    {S : Finset (Sq p q r)} (hS : S.Nonempty) (hper : PeriodP S)
    (hcard : (S.image quotP).card = 3) :
    ∃ C : Set (Sq p q r),
      ∀ Y : Finset (Sq p q r), IsSpectralPair S Y → TilesWith Y C :=
  exists_common_of_topPeriod hp hS hper
    (exists_common_complement_card_three hcard)

/-- 同上，`|S| = 3p` 形（周期整纤维计数
`|S| = |S'|·p` 强迫 `|S'| = 3`）。 -/
theorem exists_common_of_topPeriod_card_three_mul
    {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime)
    {S : Finset (Sq p q r)} (hS : S.Nonempty) (hper : PeriodP S)
    (hcard : S.card = 3 * p) :
    ∃ C : Set (Sq p q r),
      ∀ Y : Finset (Sq p q r), IsSpectralPair S Y → TilesWith Y C := by
  have hfiber := card_eq_card_image_quotP_mul hp.pos hper
  have hquot3 : (S.image quotP).card = 3 := by
    apply Nat.mul_right_cancel hp.pos (m := p)
    rw [← hfiber, hcard]
  exact exists_common_of_topPeriod_quot_card_three hp hS hper hquot3

/-! ## §5 Odd23 残余基数 `3` 核销（与 54C 非残余段合并） -/

/-- Odd23（`Red 2 3 p`）残余基数 `3`：三点固定岸直接给
全族共补集，无需 Uyar 分流。 -/
theorem exists_common_odd23_card_three {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)} (hcard : S.card = 3) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y → TilesWith Y C' :=
  exists_common_complement_card_three hcard

/-- Odd23 另一轴序（`Red 3 2 p`）残余基数 `3`，同上。 -/
theorem exists_common_odd32_card_three {p : ℕ} [NeZero p]
    {S : Finset (Red 3 2 p)} (hcard : S.card = 3) :
    ∃ C' : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y → TilesWith Y C' :=
  exists_common_complement_card_three hcard

/-- **Odd23 残余缩减**（`Red 2 3 p`）：54C 非残余核销
（Uyar `theoremB` 桥 + `smallPackV2`）+ 本文件基数 `3`
⇒ 残余基数恰剩 `{6, 3p, 6p}`。 -/
theorem exists_common_odd23_of_card_not_residual55 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 6 ∧ S.card ≠ 3 * p ∧ S.card ≠ 6 * p) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y → TilesWith Y C' := by
  by_cases h3 : S.card = 3
  · exact exists_common_odd23_card_three h3
  · exact SquareBatch54C.exists_common_odd23_of_card_not_residual'
      hp hp2 hp3 hS ⟨h3, hres.1, hres.2.1, hres.2.2⟩

/-- **Odd23 残余缩减**（`Red 3 2 p`）：同上，残余恰剩
`{6, 3p, 6p}`。 -/
theorem exists_common_odd32_of_card_not_residual55 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 3 2 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 6 ∧ S.card ≠ 3 * p ∧ S.card ≠ 6 * p) :
    ∃ C' : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y → TilesWith Y C' := by
  by_cases h3 : S.card = 3
  · exact exists_common_odd32_card_three h3
  · exact SquareBatch54C.exists_common_odd32_of_card_not_residual'
      hp hp2 hp3 hS ⟨h3, hres.1, hres.2.1, hres.2.2⟩

/-! ## §6 含 2 真实非空消费例 -/

/-- 例一数据岸：`{0} × C₃ × {0} ⊂ C₂ × C₃ × C₅`（三点岸，
含 2 轴）。 -/
def ex55ThreeS : Finset (ZMod 2 × ZMod 3 × ZMod 5) :=
  ({0} : Finset (ZMod 2)).product
    (Finset.univ.product ({0} : Finset (ZMod 5)))

theorem ex55ThreeS_card : ex55ThreeS.card = 3 := by
  simp [ex55ThreeS]

theorem ex55Three_spectral : IsSpectralPair ex55ThreeS ex55ThreeS :=
  spectralPair_product (spectralTable_singleton 0)
    SquareBatch2A.spectralTable_univ (spectralTable_singleton 0)

/-- 例一真消费：三点共补集定理对真实伙伴（自身，3 点非空）
给出铺砌；同一 `C` 服务一切伙伴。 -/
theorem example_three_point_common_235 :
    ∃ C : Set (ZMod 2 × ZMod 3 × ZMod 5),
      TilesWith ex55ThreeS C ∧ ex55ThreeS.card = 3 ∧
      (∀ Y : Finset (ZMod 2 × ZMod 3 × ZMod 5),
        IsSpectralPair ex55ThreeS Y → TilesWith Y C) := by
  obtain ⟨C, hC⟩ :=
    exists_common_complement_card_three ex55ThreeS_card
  exact ⟨C, hC ex55ThreeS ex55Three_spectral, ex55ThreeS_card, hC⟩

/-- 例二数据岸：`Sq 2 3 5` 中 `p = 2` 顶线 × `q = 3` 顶线
× 单点（6 点，`PeriodP`，商岸 3 点）。 -/
def ex55PerS : Finset (Sq 2 3 5) :=
  ((range 2).image fun i => ((2 * i : ℕ) : ZMod (2 ^ 2))).product
    (((range 3).image fun i => ((3 * i : ℕ) : ZMod (3 ^ 2))).product
      ({0} : Finset (ZMod (5 ^ 2))))

/-- 例二频率岸：低位 × 低位 × 单点（6 点真实伙伴）。 -/
def ex55PerY : Finset (Sq 2 3 5) :=
  ((range 2).image fun j => ((j : ℕ) : ZMod (2 ^ 2))).product
    (((range 3).image fun j => ((j : ℕ) : ZMod (3 ^ 2))).product
      ({0} : Finset (ZMod (5 ^ 2))))

theorem ex55Per_spectral : IsSpectralPair ex55PerS ex55PerY :=
  spectralPair_product (spectralTable_topLine_low (by decide))
    (spectralTable_topLine_low (by decide))
    (spectralTable_singleton 0)

theorem ex55PerS_card : ex55PerS.card = 6 := by decide

theorem ex55PerY_card : ex55PerY.card = 6 := by decide

theorem ex55PerS_nonempty : ex55PerS.Nonempty :=
  ⟨(0, 0, 0), by decide⟩

theorem ex55PerS_period : PeriodP ex55PerS := by
  intro x hx i hi
  obtain ⟨hx1, hx23⟩ := mem_product.mp hx
  obtain ⟨j, hj, hjx⟩ := mem_image.mp hx1
  rw [mem_range] at hj
  have hlow : lowP x = 0 := by
    unfold lowP
    rw [← hjx, ZMod.val_natCast_of_lt (by omega)]
    omega
  refine mem_product.mpr ⟨mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩, hx23⟩
  unfold shiftTopP
  simp only
  rw [hlow]
  simp

/-- 例二真消费：TOP-period `3p` 形（`p = 2`、`|S| = 6 = 3·2`）
回提 + 三点商岸，对真实 6 点伙伴给出同一补集铺砌。 -/
theorem example_topPeriod_three_mul_235 :
    ∃ C : Set (Sq 2 3 5),
      TilesWith ex55PerY C ∧ ex55PerS.card = 6 ∧
      ex55PerY.card = 6 ∧
      (∀ Y : Finset (Sq 2 3 5),
        IsSpectralPair ex55PerS Y → TilesWith Y C) := by
  obtain ⟨C, hC⟩ := exists_common_of_topPeriod_card_three_mul
    (by decide) ex55PerS_nonempty ex55PerS_period
    (by rw [ex55PerS_card])
  exact ⟨C, hC ex55PerY ex55Per_spectral, ex55PerS_card,
    ex55PerY_card, hC⟩

/-! ## §7 验收：签名与公理 -/

#check @cube_rigidity
#check @cube_root_eq
#check @mate_rigidity_card_three
#check @exists_common_complement_card_three
#check @topPeriod_common_complement_pullback
#check @exists_common_of_topPeriod
#check @exists_common_of_topPeriod_quot_card_three
#check @exists_common_of_topPeriod_card_three_mul
#check @exists_common_odd23_card_three
#check @exists_common_odd23_of_card_not_residual55
#check @exists_common_odd32_of_card_not_residual55
#check @example_three_point_common_235
#check @example_topPeriod_three_mul_235

#print axioms cube_rigidity
#print axioms cube_root_eq
#print axioms mate_rigidity_card_three
#print axioms exists_common_complement_card_three
#print axioms topPeriod_common_complement_pullback
#print axioms exists_common_of_topPeriod
#print axioms exists_common_of_topPeriod_quot_card_three
#print axioms exists_common_of_topPeriod_card_three_mul
#print axioms exists_common_odd23_card_three
#print axioms exists_common_odd23_of_card_not_residual55
#print axioms exists_common_odd32_of_card_not_residual55
#print axioms example_three_point_common_235
#print axioms example_topPeriod_three_mul_235

end PaqBRC.SquareBatch55A
