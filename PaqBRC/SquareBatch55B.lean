module

public import PaqBRC.SquareBatch54A

@[expose] public section

/-!
# 三平方 batch55 项 55B：note-215 §6 行非空的分离/匹配核心

派单：batch55（对方 commit `ed6069a`，基线 batch54 `15a0243`）
55B。目标原签名 `ParallelS3.GraphAtlasUnitlessRow11`
（ParallelS3:683）与 `SquareBatch11A.AtlasCrossPeriodRow11`
（SquareBatch11A:1716），纸稿 `note-215.md` §6
「X old canonical common complement」段（`B<C`，即
`q<r`；镜像 `r<q`）。

## 本批实际结果（诚实登记）

两原签名本体**未全证**。本批把 §6 谱分离段的后半——
相对 `A` 分离、相对 `C` 分离与匹配计数——形式化为
可核定理，并把 unitless 行的匹配结构（每 `(i,b,δ)`
`C` 顶标签唯一、行内标签集基数 `≤ q < r`、同标签异
`B` 低碰撞的显式形状）真证接上 54A 计数：

1. `coeff_eq_zero_of_missing_prime`：相对素数分离——
   系数在 `ℚ(ζ_H)`（`gcd(p,H)=1`）、
   `∑_{i<p} ζ_p^{si} C_i = 0`（`p ∤ s`）且某
   `C_{i₀} = 0` ⇒ 全部 `C_i = 0`。纸稿「If an A-top
   i is absent in that δ, the primitive A relation
   forces the full complex coefficient zero on every
   occupied i」。
2. `matching_coeff_contra`：相对 `C` 分离——系数
   `d_t ∈ ℚ(ζ_q)`、`∑_{t<r} ζ_r^{wt} d_t = 0`
   （`r ∤ w`）时 `d_t` 全相等；故一零一非零不可能。
   纸稿「Relative primitive C forces all those
   coefficients equal; at least one is missing, so
   every coefficient would vanish, impossible」。
3. `rowTopRLabel` 匹配结构：unitless 片行 `(i,δ)` 每
   出现 `B` 低 `b` 有唯一 `C` 顶标签（54A
   `topR_eq_of_shiftQ_closed`）；标签集基数 `≤ q`，
   `q < r` 时必有缺失标签 `t₀ < r`
   （`exists_missing_rowTopRLabel`）；同标签异 `b`
   碰撞给出显式纯 `B` 轴满阶差点对
   （`exists_pureQDiff_of_label_collision`：同 `A`、
   同 `C` 坐标、`B` 顶同、`B` 低异）。
4. `row_nonempty_of_coeff_eqs`：把 1+2+3 组装——
   若 §6 比较给出的系数方程成立（`C_i` 为行系数、
   缺行 `C_{i₀}=0`、占据行系数写成匹配根和
   `∑_t ζ_r^{wt} d_t` 且 `d` 在缺失标签处为零、
   在某出现标签处非零），则行非空。这是已证蕴含，
   方程本身是下述卡点，不冒充已从谱比较导出。
5. 真消费例（含 `2`）：`p=2,q=3,r=5` 相对分离与
   54A 缺行⇒重行路由的数值/结构调用。

## 精确卡点（未核销，不冒充；纸稿节/输入/失败式）

* **比较存在性与系数方程导出**（note-215 §6 第 2 段）：
  输入为对岸正确一元单位图 `Y_s`（`C` 低一元）；
  若 `Y` 全局 `C` 低一元，纸稿走 coindex 出口
  （`_207 §A`），但原签名结论仍是行非空、无出口
  形状，须另证该情形行非空或把出口接回图册；
  否则取异 `C` 低真点 `y'`（异 `A` 低 `s'`）与
  `Y_s` 中同 `B` 低的 `y`，比较 `y'-y`（`A²`、
  `C²` 满阶、`B` 阶 `≤ B`）的正交和
  `∑_{x∈X} χ(x, y'-y) = 0` 须经相对 `A/C`
  分离化为本批 `row_nonempty_of_coeff_eqs` 的
  系数方程（固定 `(u,δ)` 前缀、行系数 `C_i`、
  匹配根展开）。现有库有 `foldMoment_eq_zero_of_unit_anchor`
  （同 `A` 低锚比较）与 `coeff_eq_of_prime_sum`，
  但无此异 `A` 低比较的双重相对分离引理；
  这是形式化未完成，非纸面缺失。
* **匹配注入**（§6 同段）：同 `C` 顶异 `B` 低
  碰撞被纸稿以「true pure full B² comparison in X
  (impossible since Y already has B¹ and v_B(N)=1)」
  排除。本批只证碰撞的显式形状
  （`exists_pureQDiff_of_label_collision`）；由谱
  预算排除之（`q² ∤ p²qr` 与 `Y` 的 `B¹` 标记
  如何合流）库内无现成引理，未证。
* **`Y` 侧行（`q<r` 时）与交叉周期图册**：
  `GraphAtlasUnitlessRow11` 两岸行在同一签名内；
  `q<r` 时 `Y` unitless 行属 §6 后两段
  （`m_(s,b)=1` 计数 + 全 `A²B²`/顶 `C` 比较
  存在与否两支的图册收尾/直接打包），
  `AtlasCrossPeriodRow11` 的周期行同源、交叉侧
  `CrossAnchor ⇒ AtlasSlice` 亦在该两段，均未
  形式化。`r<q` 镜像同理。

顶层正反仍条件，不标过 Lean。不改命题、不加实质
假设；下述条件定理的方程假设逐字登记如上。
-/

namespace PaqBRC.SquareBatch55B

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch54A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 相对素数分离（215 §6 谱分离后半） -/

/-- **相对 `A` 分离**：系数 `C i ∈ ℚ(ζ_H)`
（`gcd(p,H)=1`）、`∑_{i<p} (ζ_p^s)^i C i = 0`
（`p ∤ s`）且某 `C i₀ = 0` ⇒ 全部系数为零。
纸稿 §6「the primitive A relation forces the full
complex coefficient zero on every occupied i」。 -/
theorem coeff_eq_zero_of_missing_prime {p H : ℕ}
    [NeZero p] [NeZero H] (hp : p.Prime)
    (hcop : Nat.Coprime p H) {C : ℕ → ℂ}
    (hC : ∀ i < p, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
    {s : ℕ} (hs : ¬ p ∣ s)
    (hz : ∑ i ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i * C i = 0)
    {i₀ : ℕ} (hi₀ : i₀ < p) (hzero : C i₀ = 0)
    {i : ℕ} (hi : i < p) : C i = 0 := by
  have h := coeff_eq_of_prime_sum hp hcop C hC s hs hz hi hi₀
  rw [hzero] at h
  exact h

/-- **相对 `C` 分离/匹配否决**：系数
`d t ∈ ℚ(ζ_q)`（`q ≠ r` 素数）、
`∑_{t<r} (ζ_r^w)^t d t = 0`（`r ∤ w`）时系数
全相等；一零一非零不可能。纸稿 §6「Relative
primitive C forces all those coefficients equal;
at least one is missing, so every coefficient
would vanish, impossible」。 -/
theorem matching_coeff_contra {q r : ℕ} [NeZero q]
    [NeZero r] (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {d : ℕ → ℂ}
    (hd : ∀ t < r, d t ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ))
    {w : ℕ} (hw : ¬ r ∣ w)
    (hz : ∑ t ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t * d t = 0)
    {t₀ t₁ : ℕ} (ht₀ : t₀ < r) (ht₁ : t₁ < r)
    (hzero : d t₀ = 0) (hne : d t₁ ≠ 0) : False := by
  have hcop : Nat.Coprime r q :=
    (Nat.coprime_primes hr hq).mpr (Ne.symm hqr)
  have h := coeff_eq_of_prime_sum hr hcop d hd w hw hz ht₁ ht₀
  rw [hzero] at h
  exact hne h

/-! ## 2. unitless 行匹配结构（接 54A 计数） -/

/-- 行 `(u,i,δ)` 出现的 `B` 低标签集（54A 计数
的同一集合）。 -/
def presentB (X : Finset (Sq p q r)) (u i δ : ℕ) :
    Finset ℕ :=
  (range q).filter fun b => ∃ x ∈ X, lowP x = u ∧
    topP x = i ∧ lowR x = δ ∧ lowQ x = b

/-- 行 `(u,i,δ)` 在 `B` 低 `b` 处的 `C` 顶标签：
出现时取任一真点的 `topR`（54A 已证唯一，
见 `rowTopRLabel_eq_topR`），否则 `0`。 -/
noncomputable def rowTopRLabel (X : Finset (Sq p q r))
    (u i δ b : ℕ) : ℕ :=
  if h : ∃ x ∈ X, lowP x = u ∧ topP x = i ∧
      lowR x = δ ∧ lowQ x = b then
    topR (Classical.choose h)
  else 0

/-- **标签唯一性**：行内任一真点的 `topR` 等于
标签（54A `topR_eq_of_shiftQ_closed` 真消费）。 -/
theorem rowTopRLabel_eq_topR (hq : 0 < q)
    {X : Finset (Sq p q r)} {u i δ : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    {x : Sq p q r} (hx : x ∈ X) (hxu : lowP x = u)
    (hxi : topP x = i) (hxδ : lowR x = δ) :
    rowTopRLabel X u i δ (lowQ x) = topR x := by
  classical
  unfold rowTopRLabel
  rw [dif_pos ⟨x, hx, hxu, hxi, hxδ, rfl⟩]
  obtain ⟨hy, hyu, hyi, hyδ, hyb⟩ :=
    Classical.choose_spec
      (⟨x, hx, hxu, hxi, hxδ, rfl⟩ :
        ∃ y ∈ X, lowP y = u ∧ topP y = i ∧
          lowR y = δ ∧ lowQ y = lowQ x)
  exact topR_eq_of_shiftQ_closed hq hnR hshift hy hx
    hyu hxu hyb (by rw [hyδ, hxδ])
    (by rw [hyi, hxi])

/-- **行标签集基数 `≤ q`**：标签至多 `q` 个
（每 `B` 低至多一个）。 -/
theorem card_rowTopRLabels_le (X : Finset (Sq p q r))
    (u i δ : ℕ) :
    ((presentB X u i δ).image
      (rowTopRLabel X u i δ)).card ≤ q := by
  refine le_trans card_image_le ?_
  unfold presentB
  exact le_trans (card_filter_le _ _) (le_of_eq (card_range q))

/-- **缺失标签存在**（`q < r`）：行标签集不满
`range r`，必有 `t₀ < r` 不出现。纸稿 §6
「at most B<C possible Ctop labels」。 -/
theorem exists_missing_rowTopRLabel (hqr : q < r)
    (X : Finset (Sq p q r)) (u i δ : ℕ) :
    ∃ t₀ < r, t₀ ∉ (presentB X u i δ).image
      (rowTopRLabel X u i δ) := by
  by_contra hcon
  push Not at hcon
  have hsub : range r ⊆ (presentB X u i δ).image
      (rowTopRLabel X u i δ) := by
    intro t ht
    exact hcon t (mem_range.mp ht)
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  have := card_rowTopRLabels_le X u i δ
  omega

/-- **同标签异 `B` 低碰撞的显式形状**：行内两
真点同 `C` 顶标签、`B` 低不同 ⇒ 平移对齐
`B` 顶后得纯 `B` 轴满阶差点对（同 `A`、同
`C` 坐标、`B` 顶同、`B` 低异），皆在 `X` 内。
纸稿 §6 以谱预算排除此形（见文件头卡点）。 -/
theorem exists_pureQDiff_of_label_collision
    (hq : 0 < q) {X : Finset (Sq p q r)} {u i δ : ℕ}
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hxu : lowP x = u) (hx'u : lowP x' = u)
    (hxi : topP x = i) (hx'i : topP x' = i)
    (hxδ : lowR x = δ) (hx'δ : lowR x' = δ)
    (htop : topR x = topR x') (hlow : lowQ x ≠ lowQ x') :
    ∃ z ∈ X, ∃ z' ∈ X, z.1 = z'.1 ∧ z.2.2 = z'.2.2 ∧
      topQ z = topQ z' ∧ lowQ z ≠ lowQ z' := by
  refine ⟨shiftTopQ x 0, hshift x hx hxu 0 hq,
    shiftTopQ x' 0, hshift x' hx' hx'u 0 hq, ?_, ?_, ?_, ?_⟩
  · show x.1 = x'.1
    rw [coordP_eq_cast x, coordP_eq_cast x', hxu, hx'u,
      hxi, hx'i]
  · show x.2.2 = x'.2.2
    rw [coordR_eq_cast x, coordR_eq_cast x', hxδ, hx'δ,
      htop]
  · rw [topQ_shiftTopQ hq x hq, topQ_shiftTopQ hq x' hq]
  · rw [lowQ_shiftTopQ hq x hq, lowQ_shiftTopQ hq x' hq]
    exact hlow

/-! ## 3. 系数方程 ⇒ 行非空（§6 分离段组装） -/

/-- **行非空（系数方程形）**：固定 `(u,δ)`，
行系数 `C i ∈ ℚ(ζ_{q²r²})` 满足相对 `A`
方程 `∑_{i<p} (ζ_p^s)^i C i = 0`（`p ∤ s`），
且每个占据行 `i` 的系数有匹配根展开
`C i = ∑_{t<r} (ζ_r^w)^t d i t`
（`d i t ∈ ℚ(ζ_q)`，`r ∤ w`），其中 `d i`
在行标签集外为零、在某出现标签处非零；
则每行 `(i,δ)` 非空。证明：若行 `i₀` 空，
`C i₀ = 0`（展开中 `d i₀` 全零须由调用方
以 `hd0` 给出——空行无出现标签），相对 `A`
分离给占据行 `C i₁ = 0`，相对 `C` 分离与
缺失标签（`q<r`）矛盾。方程导出本身是
文件头登记的卡点，此为已证蕴含。 -/
theorem row_nonempty_of_coeff_eqs (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q < r)
    {X : Finset (Sq p q r)} {u δ : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (hmass : SquareBatch9A.massLowR X u δ = q)
    (hδ : δ < r)
    {C : ℕ → ℂ} {d : ℕ → ℕ → ℂ} {s w : ℕ}
    (hs : ¬ p ∣ s) (hw : ¬ r ∣ w)
    (hCmem : ∀ i < p, C i ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r ^ 2))} :
        Set ℂ))
    (hAeq : ∑ i ∈ range p,
      (ZMod.stdAddChar (1 : ZMod p) ^ s) ^ i * C i = 0)
    (hexpand : ∀ i < p, C i = ∑ t ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t * d i t)
    (hdmem : ∀ i < p, ∀ t < r,
      d i t ∈ IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ))
    (hd0 : ∀ i < p,
      (¬ ∃ x ∈ X, lowP x = u ∧ topP x = i ∧
        lowR x = δ) → ∀ t < r, d i t = 0)
    (hdne : ∀ i < p,
      (∃ x ∈ X, lowP x = u ∧ topP x = i ∧
        lowR x = δ) →
      ∃ t₁ ∈ (presentB X u i δ).image
        (rowTopRLabel X u i δ), d i t₁ ≠ 0)
    (hdout : ∀ i < p, ∀ t < r,
      t ∉ (presentB X u i δ).image
        (rowTopRLabel X u i δ) → d i t = 0)
    {i₀ : ℕ} (hi₀ : i₀ < p) :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  by_contra hmissing
  -- 缺行系数为零
  have hCi₀ : C i₀ = 0 := by
    rw [hexpand i₀ hi₀]
    apply sum_eq_zero
    intro t ht
    rw [hd0 i₀ hi₀ hmissing t (mem_range.mp ht),
      mul_zero]
  -- 54A：缺行 ⇒ 存在占据行（重行存在，取其一）
  obtain ⟨i₁, hi₁, -, hdoubled⟩ :=
    exists_doubled_row_of_missing_rowX hp.pos hq.pos
      hr.pos hδ hi₀ hnR hshift hmass hmissing
  have hocc : ∃ x ∈ X, lowP x = u ∧ topP x = i₁ ∧
      lowR x = δ := by
    have hne : ((range q).filter fun b =>
        ∃ x ∈ X, lowP x = u ∧ topP x = i₁ ∧
          lowR x = δ ∧ lowQ x = b).Nonempty := by
      rw [← card_pos]
      omega
    obtain ⟨b, hb⟩ := hne
    obtain ⟨-, x, hx, hxu, hxi, hxδ, -⟩ :=
      mem_filter.mp hb
    exact ⟨x, hx, hxu, hxi, hxδ⟩
  -- 相对 A 分离：占据行系数为零
  have hcop : Nat.Coprime p (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right 2)
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2)
  have hCi₁ : C i₁ = 0 :=
    coeff_eq_zero_of_missing_prime hp hcop hCmem hs
      hAeq hi₀ hCi₀ hi₁
  -- 相对 C 分离与缺失标签矛盾
  obtain ⟨t₀, ht₀, ht₀out⟩ :=
    exists_missing_rowTopRLabel hqr X u i₁ δ
  obtain ⟨t₁, ht₁mem, ht₁ne⟩ := hdne i₁ hi₁ hocc
  have ht₁ : t₁ < r := by
    obtain ⟨b, hb, hbt⟩ := mem_image.mp ht₁mem
    obtain ⟨hbq, x, hx, hxu, hxi, hxδ, hxb⟩ :=
      mem_filter.mp hb
    rw [mem_range] at hbq
    have hlab : rowTopRLabel X u i₁ δ b = topR x := by
      have := rowTopRLabel_eq_topR hq.pos hnR hshift
        hx hxu hxi hxδ
      rwa [hxb] at this
    rw [← hbt, hlab]
    exact topR_lt hr.pos x
  have hCeq : ∑ t ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t *
        d i₁ t = 0 := by
    rw [← hexpand i₁ hi₁, hCi₁]
  exact matching_coeff_contra hq hr (ne_of_lt hqr)
    (hdmem i₁ hi₁) hw hCeq ht₀ ht₁
    (hdout i₁ hi₁ t₀ ht₀ ht₀out) ht₁ne

/-! ## 4. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2`）：相对 `A` 分离在
`(p,H) = (2, 225)`、系数全零时真调用。 -/
theorem example_coeff_sep_2 :
    (0 : ℂ) = 0 :=
  coeff_eq_zero_of_missing_prime (p := 2) (H := 225)
    (by norm_num) (by norm_num)
    (C := fun _ => 0)
    (fun _ _ => IntermediateField.zero_mem _)
    (s := 1) (by decide)
    (by simp) (i₀ := 0) (by norm_num) rfl (i := 1)
    (by norm_num)

/-- 例（含 `q = 3 < r = 5`）：空集行标签必有
缺失（匹配计数真调用）。 -/
theorem example_missing_label_35 :
    ∃ t₀ < 5, t₀ ∉ (presentB (p := 2) (q := 3)
      (r := 5) ∅ 0 0 0).image
      (rowTopRLabel (p := 2) (q := 3) (r := 5)
        ∅ 0 0 0) :=
  exists_missing_rowTopRLabel (by norm_num) ∅ 0 0 0

/-- 例：54A 路由真消费（原签名形状不改，
顶层仍条件）。 -/
theorem example_routing54
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  atlasSupply215_of_rows54 hS3 hCross

#check @coeff_eq_zero_of_missing_prime
#check @matching_coeff_contra
#check @rowTopRLabel_eq_topR
#check @exists_missing_rowTopRLabel
#check @exists_pureQDiff_of_label_collision
#check @row_nonempty_of_coeff_eqs
#check @example_coeff_sep_2
#check @example_missing_label_35
#check @example_routing54

#print axioms coeff_eq_zero_of_missing_prime
#print axioms matching_coeff_contra
#print axioms rowTopRLabel_eq_topR
#print axioms exists_missing_rowTopRLabel
#print axioms exists_pureQDiff_of_label_collision
#print axioms row_nonempty_of_coeff_eqs
#print axioms example_coeff_sep_2
#print axioms example_missing_label_35
#print axioms example_routing54

end PaqBRC.SquareBatch55B
