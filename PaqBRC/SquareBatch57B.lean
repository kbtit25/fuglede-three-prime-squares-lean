module

public import PaqBRC.SquareBatch56B

@[expose] public section

/-!
# 三平方 batch57 项 57B：note-215 §6 异 A 低比较双相对分离

派单：batch57（对方 commit `1313739`，基线 batch56
`afc98d2`）57B。目标原签名
`ParallelS3.GraphAtlasUnitlessRow11` 与
`SquareBatch11A.AtlasCrossPeriodRow11`（note-215 §6），
及 note-219/220/221。消费 56B 碰撞预算/匹配注入
（`rowTopRLabel_injOn_presentB`），不重复；55B 接收器
`row_nonempty_of_coeff_eqs` 的系数方程在此由真实比较
导出（等价的双相对分离形，见下）。

## 本批实际结果

**异 A 低比较的双相对 A/C 分离真证闭合**（55B/56B
登记的「比较存在性与系数方程导出」中方程导出半边）：

设对岸有真实比较点对 `y, y' ∈ Y`，`lowP` 异、
`lowQ` 同、`lowR` 异（即差 `Δ = y'-y` 在 `A²`、`C²`
满阶、`B` 阶 `≤ B`，纸稿 §6 第 2 段的比较形状）。
则 unitless 片 `u`（`B` 顶平移封闭、`¬PureTopR X`、
谱对、`PureTopQ X`、`|X| = p²qr`、`q < r`）的每行
`(i₀, δ)`（`δ < r`）只要同片同 `δ` 有另一占据行，
该行必非空（`row_nonempty_of_cross_comparison`）。

机制即纸稿双重相对分离的形式化：
1. 相对 `A` 分离（`HeightSeparation.
   equal_top_digit_coefficients`，`D = 1`，
   `ω = ζ_{p²}^{Δ_A}` 本原、系数
   `χ_B·χ_C ∈ ℚ(ζ_{q²r²})` 与 `p` 互素）：正交和
   `∑_{x∈X} conj χ(x,y) χ(x,y') = 0` 给固定 `A` 低
   `u` 的行系数 `C_i = ∑_{x: lowP=u, topP=i} χ_B χ_C`
   对一切 `i` 全相等——这正是 55B 接收器系数方程的
   等价形（缺行系数与占据行系数相等，而非几何和形）。
2. 相对 `C` 分离（同引理 `D = 1`，`ω = ζ_{r²}^{Δ_C}`、
   系数 `±ζ_q^{w·lowQ} ∈ ℚ(ζ_q)`，`w` 为 `Δ_B` 的
   顶位）：`C_{i₁} - C_{i₀} = 0` 的展开给固定 `C` 低
   `δ` 的行相位和 `F_{i₁}(δ,t) - F_{i₀}(δ,t)` 对
   `C` 顶标签 `t` 全相等。`B` 相位因 `lowQ` 同而化为
   `ζ_q^{w·lowQ x}`（`bphase_eq_of_lowQ_eq`），只依赖
   `B` 低。
3. 匹配收尾：56B 注入使占据行在出现标签 `t₁` 处
   `F_{i₁}(δ,t₁) = q·ζ_q^{w·b₁} ≠ 0`（整条 `B` 线
   `q` 点同相位）；缺失标签 `t₀`（55B
   `exists_missing_rowTopRLabel`，`q < r`）处
   `F_{i₁}(δ,t₀) = 0`；缺行 `F_{i₀} ≡ 0`。与 2 矛盾。

镜像 `Y` 岸行（`r < q`，`B/C` 互换）经 `swap23`
真实搬运同一核心（`row_nonemptyY_of_cross_comparison`）：
`PureTopR Y` 搬为搬运集的 `PureTopQ`、`¬PureTopQ Y`
搬为 `¬PureTopR`、`shiftTopR` 封闭搬为 `shiftTopQ`
封闭、比较点对在 `X` 侧取 `lowP` 异/`lowR` 同/
`lowQ` 异。`mass` 形推论
（`row_nonemptyX_of_mass_and_comparison` /
`row_nonemptyY_of_mass_and_comparison`）以
`massLowR = q`（resp. `massLowQ = r`）经 54A 基数
公式给出占据行，接回原签名中 `q < r`（resp.
`r < q`）的质量假设形状。

## 精确残余（未核销，不冒充）

* **比较点对存在性**（note-215 §6 第 1–2 段）：原签名
  上下文（`Y` 图册片 `Y_s` 为 `C` 低一元单位图、
  `¬CrossAnchor`、`NoCrossAnchor`、线并、质量）下
  尚无引理给出 `y, y' ∈ Y` 使 `lowP` 异、`lowQ` 同、
  `lowR` 异；纸稿的全局 `C` 低一元 coindex 出口
  （_207 §A）与原签名行非空结论的接回亦未形式化。
  本批核心定理的比较假设是真实点对的低位条件
  （非条件别名供给），存在性是剩余本体。
* **`AtlasCrossPeriodRow11` 周期行与交叉图册**：
  `PeriodQ X →` 行、`PeriodR Y →` 行、
  `CrossAnchor ⇒ AtlasSlice` 两侧未在本批形式化
  （周期片是 unitless 片的特例形状，但原签名周期行
  无质量假设、比较存在性同上卡点）。
* **219/220/221**：`Modal219CubeCore11` offblock 零 +
  压缩特征向量、220/221 命名核心本体未证，本批
  资源优先 §6 分离，未以通用假设兜底。

两原签名本体仍未全证，顶层正反仍条件，不标过 Lean。
不改命题、不加实质假设。
-/

namespace PaqBRC.SquareBatch57B

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch55B
  PaqBRC.SquareBatch56B

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 相位基础：同低位差的低位为零、B 相位化简 -/

/-- 同低位两坐标之差的低位为零。 -/
theorem sub_val_mod_eq_zero_of_eq {m : ℕ} [NeZero m]
    {u v : ZMod (m ^ 2)} (h : u.val % m = v.val % m) :
    (v - u).val % m = 0 := by
  have hm : 0 < m := NeZero.pos m
  have hadd := ZMod.val_add (v - u) u
  rw [sub_add_cancel] at hadd
  have h2 : v.val % m = ((v - u).val + u.val) % m := by
    rw [hadd]
    exact Nat.mod_mod_of_dvd _
      (dvd_pow_self m (by norm_num : (2 : ℕ) ≠ 0))
  have hmodeq : u.val + (v - u).val ≡ u.val + 0 [MOD m] := by
    unfold Nat.ModEq
    rw [add_zero, add_comm u.val]
    exact h2.symm.trans h.symm
  have hres := Nat.ModEq.add_left_cancel' u.val hmodeq
  unfold Nat.ModEq at hres
  simpa using hres

/-- `(ζ_Δ)^{z.val} = stdAddChar (z * Δ)`。 -/
theorem stdAddChar_pow_val {m : ℕ} [NeZero m]
    (z Δ : ZMod m) :
    (ZMod.stdAddChar Δ) ^ z.val =
      ZMod.stdAddChar (z * Δ) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

/-- **B 相位化简**：`lowQ y = lowQ y'` 时比较的
`B` 相位只依赖 `lowQ x`：
`stdAddChar (x_B · (y'_B - y_B)) = ζ_q^{w · lowQ x}`，
`w` 为差的顶位。纸稿 §6「`B` 阶 `≤ B`」。 -/
theorem bphase_eq_of_lowQ_eq {x y y' : Sq p q r}
    (h : lowQ y = lowQ y') :
    ZMod.stdAddChar (x.2.1 * (y'.2.1 - y.2.1)) =
      (ZMod.stdAddChar (1 : ZMod q)) ^
        (((y'.2.1 - y.2.1).val / q) * lowQ x) := by
  have hmod : (y'.2.1 - y.2.1).val % q = 0 :=
    sub_val_mod_eq_zero_of_eq h
  have hqpos : 0 < q := NeZero.pos q
  have hΔ : y'.2.1 - y.2.1 =
      ((q * ((y'.2.1 - y.2.1).val / q) : ℕ) :
        ZMod (q ^ 2)) := by
    calc y'.2.1 - y.2.1 =
          ((y'.2.1 - y.2.1).val : ZMod (q ^ 2)) :=
        (ZMod.natCast_zmod_val _).symm
      _ = ((q * ((y'.2.1 - y.2.1).val / q) : ℕ) :
          ZMod (q ^ 2)) := by
        rw [Nat.mul_div_cancel'
          (Nat.dvd_of_mod_eq_zero hmod)]
  rw [hΔ, mul_comm x.2.1, stdAddChar_top_mul]
  have hw : (y'.2.1 - y.2.1).val / q < q := by
    apply Nat.div_lt_of_lt_mul
    have hlt := ZMod.val_lt (y'.2.1 - y.2.1)
    simpa [pow_two] using hlt
  have hval : (((q * ((y'.2.1 - y.2.1).val / q) : ℕ) :
        ZMod (q ^ 2))).val =
      q * ((y'.2.1 - y.2.1).val / q) :=
    ZMod.val_natCast_of_lt (by
      have := (Nat.mul_lt_mul_left hqpos).mpr hw
      simpa [pow_two] using this)
  rw [hval, Nat.mul_div_cancel_left _ hqpos]
  simp only [lowQ]

/-- Gram 项分解：`conj χ(x,y) χ(x,y')` =
`B` 相位 × `C` 相位 × `(ζ_{Δ_A})^{x_A.val}`。 -/
theorem gram_term_factor (x y y' : Sq p q r) :
    star (productChar x y) * productChar x y' =
      (ZMod.stdAddChar (x.2.1 * (y'.2.1 - y.2.1)) *
        ZMod.stdAddChar (x.2.2 * (y'.2.2 - y.2.2))) *
        (ZMod.stdAddChar (y'.1 - y.1)) ^ x.1.val := by
  simp only [productChar, ← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul, ZMod.natCast_zmod_val, mul_sub]
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj, star_mul, Complex.star_def]
  ring

/-! ## 2. 行相位和：出现标签非零、缺失标签为零 -/

/-- 行 `(u,i,δ)` 在 `C` 顶标签 `t` 处的 `B` 相位和
`F_i(δ,t) = ∑ ζ_q^{w·lowQ x}`（相对 `C` 分离的
系数）。 -/
noncomputable def rowPhaseSum (X : Finset (Sq p q r))
    (w u i δ t : ℕ) : ℂ :=
  ∑ x ∈ X.filter (fun x => lowP x = u ∧ topP x = i ∧
      lowR x = δ ∧ topR x = t),
    (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x)

/-- 缺行（或空纤维）的行相位和为零。 -/
theorem rowPhaseSum_eq_zero_of_forall_not
    {X : Finset (Sq p q r)} {w u i δ t : ℕ}
    (h : ∀ x ∈ X, ¬ (lowP x = u ∧ topP x = i ∧
      lowR x = δ ∧ topR x = t)) :
    rowPhaseSum X w u i δ t = 0 := by
  unfold rowPhaseSum
  rw [Finset.sum_eq_zero]
  intro x hx
  exact absurd (mem_filter.mp hx).2 (h x (mem_filter.mp hx).1)

/-- **缺失标签处行相位和为零**：`t` 不在行标签像中
⇒ 无真点带标签 `t`。 -/
theorem rowPhaseSum_eq_zero_of_missing_label
    (hq : 0 < q) {X : Finset (Sq p q r)} {u i δ t w : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (ht : t ∉ (presentB X u i δ).image
      (rowTopRLabel X u i δ)) :
    rowPhaseSum X w u i δ t = 0 := by
  apply rowPhaseSum_eq_zero_of_forall_not
  intro x hx ⟨hxu, hxi, hxδ, hxt⟩
  apply ht
  apply mem_image.mpr
  refine ⟨lowQ x, ?_, ?_⟩
  · unfold presentB
    exact mem_filter.mpr ⟨mem_range.mpr (lowQ_lt hq x),
      x, hx, hxu, hxi, hxδ, rfl⟩
  · rw [rowTopRLabel_eq_topR hq hnR hshift hx hxu hxi hxδ,
      hxt]

/-- **出现标签处行相位和**：56B 匹配注入下，带标签
`t = topR x₁` 的真点恰为整条 `B` 线
`{shiftTopQ x₁ j}`，相位和 `= q · ζ_q^{w·lowQ x₁}`。 -/
theorem rowPhaseSum_present (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hcard : X.card = p ^ 2 * q * r)
    {u i δ w : ℕ}
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    {x₁ : Sq p q r} (hx₁ : x₁ ∈ X) (hx₁u : lowP x₁ = u)
    (hx₁i : topP x₁ = i) (hx₁δ : lowR x₁ = δ) :
    rowPhaseSum X w u i δ (topR x₁) =
      q * (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x₁) := by
  classical
  have hinj := rowTopRLabel_injOn_presentB (u := u) (i := i)
    (δ := δ) hp hq hr hpq hqr hs hQX hcard hnR hshift
  have hpresent : ∀ x ∈ X, lowP x = u → topP x = i →
      lowR x = δ → lowQ x ∈ presentB X u i δ := by
    intro x hx hxu hxi hxδ
    unfold presentB
    exact mem_filter.mpr ⟨mem_range.mpr (lowQ_lt hq.pos x),
      x, hx, hxu, hxi, hxδ, rfl⟩
  have hfilter : X.filter (fun x => lowP x = u ∧
        topP x = i ∧ lowR x = δ ∧ topR x = topR x₁) =
      (range q).image (shiftTopQ x₁) := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hxX, hxu, hxi, hxδ, hxt⟩ := mem_filter.mp hx
      -- 注入 ⇒ lowQ x = lowQ x₁
      have hlab : rowTopRLabel X u i δ (lowQ x) =
          rowTopRLabel X u i δ (lowQ x₁) := by
        rw [rowTopRLabel_eq_topR hq.pos hnR hshift hxX hxu
            hxi hxδ,
          rowTopRLabel_eq_topR hq.pos hnR hshift hx₁ hx₁u
            hx₁i hx₁δ, hxt]
      have hb : lowQ x = lowQ x₁ :=
        hinj (hpresent x hxX hxu hxi hxδ)
          (hpresent x₁ hx₁ hx₁u hx₁i hx₁δ) hlab
      apply mem_image.mpr
      refine ⟨topQ x, mem_range.mpr (topQ_lt hq.pos x), ?_⟩
      apply eq_of_low_top
      · show lowP x₁ = lowP x
        rw [hx₁u, hxu]
      · show topP x₁ = topP x
        rw [hx₁i, hxi]
      · show lowQ (shiftTopQ x₁ (topQ x)) = lowQ x
        rw [lowQ_shiftTopQ hq.pos x₁ (topQ_lt hq.pos x)]
        exact hb.symm
      · show topQ (shiftTopQ x₁ (topQ x)) = topQ x
        rw [topQ_shiftTopQ hq.pos x₁ (topQ_lt hq.pos x)]
      · show lowR x₁ = lowR x
        rw [hx₁δ, hxδ]
      · show topR x₁ = topR x
        exact hxt.symm
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      rw [mem_range] at hj
      apply mem_filter.mpr
      refine ⟨hshift x₁ hx₁ hx₁u j hj, ?_, ?_, ?_, ?_⟩
      · show lowP (shiftTopQ x₁ j) = u
        exact hx₁u
      · show topP (shiftTopQ x₁ j) = i
        exact hx₁i
      · show lowR (shiftTopQ x₁ j) = δ
        exact hx₁δ
      · show topR (shiftTopQ x₁ j) = topR x₁
        rfl
  unfold rowPhaseSum
  rw [hfilter, sum_image]
  · rw [sum_congr rfl (g := fun _ =>
        (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x₁))
      (fun j hj => by
        rw [mem_range] at hj
        rw [lowQ_shiftTopQ hq.pos x₁ hj])]
    rw [sum_const, card_range, nsmul_eq_mul]
  · intro j hj j' hj' hEq
    have hjq : j < q := by simpa using hj
    have hj'q : j' < q := by simpa using hj'
    have := congrArg topQ hEq
    rwa [topQ_shiftTopQ hq.pos x₁ hjq,
      topQ_shiftTopQ hq.pos x₁ hj'q] at this

/-! ## 3. 双相对分离主定理（X 岸，`q < r`） -/

/-- 坐标值分解：`x_A.val = u + p*i ↔ lowP = u ∧ topP = i`。 -/
theorem valP_eq_iff {x : Sq p q r} {u i : ℕ}
    (hu : u < p) (hi : i < p) :
    x.1.val = u + p * i ↔ lowP x = u ∧ topP x = i := by
  constructor
  · intro h
    constructor
    · show x.1.val % p = u
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    · show x.1.val / p = i
      rw [h, Nat.add_mul_div_left _ _ (lt_of_le_of_lt
        (Nat.zero_le u) hu), Nat.div_eq_of_lt hu, zero_add]
  · rintro ⟨h1, h2⟩
    have h := Nat.mod_add_div x.1.val p
    rw [← h]
    show lowP x + p * topP x = u + p * i
    rw [h1, h2]

/-- 坐标值分解（C 轴）。 -/
theorem valR_eq_iff {x : Sq p q r} {δ t : ℕ}
    (hδ : δ < r) (ht : t < r) :
    x.2.2.val = δ + r * t ↔ lowR x = δ ∧ topR x = t := by
  constructor
  · intro h
    constructor
    · show x.2.2.val % r = δ
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hδ]
    · show x.2.2.val / r = t
      rw [h, Nat.add_mul_div_left _ _ (lt_of_le_of_lt
        (Nat.zero_le δ) hδ), Nat.div_eq_of_lt hδ, zero_add]
  · rintro ⟨h1, h2⟩
    have h := Nat.mod_add_div x.2.2.val r
    rw [← h]
    show lowR x + r * topR x = δ + r * t
    rw [h1, h2]

/-- **§6 双相对分离核心（X 岸行非空）**：真实比较点对
`y, y' ∈ Y`（`lowP` 异、`lowQ` 同、`lowR` 异）+
unitless 片 `u` 封闭 + 同片同 `δ` 另一占据行
⇒ 行 `(i₀, δ)` 非空。相对 `A` 分离给行系数全相等，
相对 `C` 分离作用于占据行与缺行之差，56B 匹配注入
+ 缺失标签收尾。 -/
theorem row_nonempty_of_cross_comparison (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hqrlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hcard : X.card = p ^ 2 * q * r)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    {x₁ : Sq p q r} (hx₁ : x₁ ∈ X) (hx₁u : lowP x₁ = u)
    (hx₁δ : lowR x₁ = δ) (hx₁i : topP x₁ ≠ i₀)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hQ : lowQ y = lowQ y')
    (hR : lowR y ≠ lowR y') :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  classical
  by_contra hmiss
  set i₁ := topP x₁ with hi₁def
  have hi₁ : i₁ < p := topP_lt hp.pos x₁
  set w := (y'.2.1 - y.2.1).val / q with hwdef
  -- B/C 相位与行相位
  set φ : Sq p q r → ℂ := fun x =>
    (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x) with hφdef
  set BC : Sq p q r → ℂ := fun x =>
    ZMod.stdAddChar (x.2.1 * (y'.2.1 - y.2.1)) *
      ZMod.stdAddChar (x.2.2 * (y'.2.2 - y.2.2)) with hBCdef
  have hB : ∀ x : Sq p q r,
      ZMod.stdAddChar (x.2.1 * (y'.2.1 - y.2.1)) = φ x :=
    fun x => bphase_eq_of_lowQ_eq hQ
  have hgram : ∑ x ∈ X, star (productChar x y) *
      productChar x y' = 0 :=
    hs.orthogonal y hy y' hy' (fun e => hP (by rw [e]))
  -- 相对 A 分离：行系数全相等
  have hcopA : Nat.Coprime p (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hp hq).mpr hpq).pow_right 2)
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right 2)
  have hzA : ∑ x : X, BC x.val *
      (ZMod.stdAddChar (y'.1 - y.1)) ^ x.val.1.val = 0 := by
    rw [Finset.sum_coe_sort X (fun x => BC x *
      (ZMod.stdAddChar (y'.1 - y.1)) ^ x.1.val), ← hgram]
    exact sum_congr rfl fun x _ => (gram_term_factor x y y').symm
  have hA := HeightSeparation.equal_top_digit_coefficients
    p 1 (q ^ 2 * r ^ 2) hp hcopA
    (ZMod.stdAddChar (y'.1 - y.1))
    (ZMod.stdAddChar (1 : ZMod (q ^ 2 * r ^ 2)))
    (CoarseChar.diffPrim (D := 1) hp y.1 y'.1 hP)
    (CoarseChar.prim _)
    (fun x : X => ⟨x.val.1.val, by
      simpa using ZMod.val_lt x.val.1⟩)
    (fun x : X => ⟨BC x.val, mul_mem
      (CoarseChar.memField (dvd_mul_right _ _) _)
      (CoarseChar.memField (dvd_mul_left _ _) _)⟩)
    hzA u i₁ i₀ (by simpa using hu) hi₁ hi₀
  have hA' : ∑ x ∈ X, (if x.1.val = u + p * i₁ then BC x
        else 0) =
      ∑ x ∈ X, (if x.1.val = u + p * i₀ then BC x else 0) := by
    rw [← Finset.sum_coe_sort X (fun x =>
        if x.1.val = u + p * i₁ then BC x else 0),
      ← Finset.sum_coe_sort X (fun x =>
        if x.1.val = u + p * i₀ then BC x else 0)]
    have hv := congrArg
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q ^ 2 * r ^ 2))} :
          Set ℂ)).val hA
    simp only [map_sum, apply_ite, map_zero, pow_one] at hv
    refine Eq.trans ?_ (Eq.trans hv ?_) <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;>
      split_ifs <;> simp
  -- 相对 C 分离：占据行与缺行之差
  obtain ⟨t₀, ht₀, ht₀out⟩ :=
    exists_missing_rowTopRLabel hqrlt X u i₁ δ
  have hcopC : Nat.Coprime r q :=
    (Nat.coprime_primes hr hq).mpr (Ne.symm hqr)
  have hφmem : ∀ x : Sq p q r, φ x ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) :=
    fun x => pow_mem (IntermediateField.subset_adjoin _ _
      (Set.mem_singleton _)) _
  have hzC : ∑ x : X,
      (if lowP x.val = u ∧ topP x.val = i₁ then φ x.val
        else if lowP x.val = u ∧ topP x.val = i₀ then
          -φ x.val else 0) *
        (ZMod.stdAddChar (y'.2.2 - y.2.2)) ^ x.val.2.2.val
      = 0 := by
    rw [Finset.sum_coe_sort X (fun x =>
      (if lowP x = u ∧ topP x = i₁ then φ x
        else if lowP x = u ∧ topP x = i₀ then -φ x else 0) *
        (ZMod.stdAddChar (y'.2.2 - y.2.2)) ^ x.2.2.val)]
    have hterm : ∀ x ∈ X,
        (if lowP x = u ∧ topP x = i₁ then φ x
          else if lowP x = u ∧ topP x = i₀ then -φ x
            else 0) *
          (ZMod.stdAddChar (y'.2.2 - y.2.2)) ^ x.2.2.val =
        (if x.1.val = u + p * i₁ then BC x else 0) -
          (if x.1.val = u + p * i₀ then BC x else 0) := by
      intro x _
      rw [stdAddChar_pow_val]
      by_cases h1 : lowP x = u ∧ topP x = i₁
      · have h2 : ¬ (lowP x = u ∧ topP x = i₀) := by
          rintro ⟨-, htop⟩
          exact hx₁i (by rw [← h1.2, htop])
        rw [if_pos h1, if_pos ((valP_eq_iff hu hi₁).mpr h1),
          if_neg (fun hv => h2 ((valP_eq_iff hu hi₀).mp hv)),
          sub_zero]
        show φ x * _ = BC x
        rw [hBCdef]
        simp only [hB x]
      · by_cases h2 : lowP x = u ∧ topP x = i₀
        · rw [if_neg h1, if_pos h2,
            if_neg (fun hv => h1 ((valP_eq_iff hu hi₁).mp hv)),
            if_pos ((valP_eq_iff hu hi₀).mpr h2), zero_sub]
          show -φ x * _ = -BC x
          rw [hBCdef, neg_mul]
          simp only [hB x]
        · rw [if_neg h1, if_neg h2,
            if_neg (fun hv => h1 ((valP_eq_iff hu hi₁).mp hv)),
            if_neg (fun hv => h2 ((valP_eq_iff hu hi₀).mp hv)),
            sub_self, zero_mul]
    rw [sum_congr rfl hterm, Finset.sum_sub_distrib, hA',
      sub_self]
  have hcoeffmem : ∀ x : Sq p q r,
      (if lowP x = u ∧ topP x = i₁ then φ x
        else if lowP x = u ∧ topP x = i₀ then -φ x else 0) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) := by
    intro x
    split_ifs
    · exact hφmem _
    · exact neg_mem (hφmem _)
    · exact zero_mem _
  have hC := HeightSeparation.equal_top_digit_coefficients
    r 1 q hr hcopC
    (ZMod.stdAddChar (y'.2.2 - y.2.2))
    (ZMod.stdAddChar (1 : ZMod q))
    (CoarseChar.diffPrim (D := 1) hr y.2.2 y'.2.2 hR)
    (CoarseChar.prim _)
    (fun x : X => ⟨x.val.2.2.val, by
      simpa using ZMod.val_lt x.val.2.2⟩)
    (fun x : X => ⟨(if lowP x.val = u ∧ topP x.val = i₁
        then φ x.val
        else if lowP x.val = u ∧ topP x.val = i₀ then
          -φ x.val else 0), hcoeffmem x.val⟩)
    hzC δ (topR x₁) t₀ (by simpa using hδ)
    (topR_lt hr.pos x₁) ht₀
  have hC' : ∀ t < r,
      ∑ x ∈ X, (if x.2.2.val = δ + r * t then
          (if lowP x = u ∧ topP x = i₁ then φ x
            else if lowP x = u ∧ topP x = i₀ then -φ x
              else 0) else 0) =
        rowPhaseSum X w u i₁ δ t -
          rowPhaseSum X w u i₀ δ t := by
    intro t ht
    unfold rowPhaseSum
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hδt : lowR x = δ ∧ topR x = t
    · rw [if_pos ((valR_eq_iff hδ ht).mpr hδt)]
      by_cases h1 : lowP x = u ∧ topP x = i₁
      · have h2 : ¬ (lowP x = u ∧ topP x = i₀ ∧
            lowR x = δ ∧ topR x = t) := by
          rintro ⟨-, htop, -, -⟩
          exact hx₁i (by rw [← h1.2, htop])
        rw [if_pos h1,
          if_pos ⟨h1.1, h1.2, hδt.1, hδt.2⟩, if_neg h2,
          sub_zero]
      · by_cases h2 : lowP x = u ∧ topP x = i₀
        · rw [if_neg h1, if_pos h2,
            if_neg (fun h => h1 ⟨h.1, h.2.1⟩),
            if_pos ⟨h2.1, h2.2, hδt.1, hδt.2⟩, zero_sub]
        · rw [if_neg h1, if_neg h2,
            if_neg (fun h => h1 ⟨h.1, h.2.1⟩),
            if_neg (fun h => h2 ⟨h.1, h.2.1⟩), sub_self]
    · rw [if_neg (fun hv => hδt ((valR_eq_iff hδ ht).mp hv)),
        if_neg (fun h => hδt ⟨h.2.2.1, h.2.2.2⟩),
        if_neg (fun h => hδt ⟨h.2.2.1, h.2.2.2⟩), sub_self]
  have hv : (∑ x ∈ X, (if x.2.2.val = δ + r * topR x₁ then
        (if lowP x = u ∧ topP x = i₁ then φ x
          else if lowP x = u ∧ topP x = i₀ then -φ x
            else 0) else 0)) =
      ∑ x ∈ X, (if x.2.2.val = δ + r * t₀ then
        (if lowP x = u ∧ topP x = i₁ then φ x
          else if lowP x = u ∧ topP x = i₀ then -φ x
            else 0) else 0) := by
    rw [← Finset.sum_coe_sort X (fun x =>
        if x.2.2.val = δ + r * topR x₁ then
          (if lowP x = u ∧ topP x = i₁ then φ x
            else if lowP x = u ∧ topP x = i₀ then -φ x
              else 0) else 0),
      ← Finset.sum_coe_sort X (fun x =>
        if x.2.2.val = δ + r * t₀ then
          (if lowP x = u ∧ topP x = i₁ then φ x
            else if lowP x = u ∧ topP x = i₀ then -φ x
              else 0) else 0)]
    have hvv := congrArg
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ)).val hC
    rw [map_sum, map_sum] at hvv
    simp only [pow_one] at hvv
    refine Eq.trans ?_ (Eq.trans hvv ?_) <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;>
      split_ifs <;> rfl
  rw [hC' (topR x₁) (topR_lt hr.pos x₁), hC' t₀ ht₀] at hv
  -- 收尾：出现标签非零 vs 缺失标签为零
  have hmiss0 : ∀ t, rowPhaseSum X w u i₀ δ t = 0 := by
    intro t
    apply rowPhaseSum_eq_zero_of_forall_not
    intro x hx ⟨hxu, hxi, hxδ, _⟩
    exact hmiss ⟨x, hx, hxu, hxi, hxδ⟩
  have hpresent : rowPhaseSum X w u i₁ δ (topR x₁) =
      q * φ x₁ :=
    rowPhaseSum_present hp hq hr hpq hqr hs hQX hcard hnR
      hshift hx₁ hx₁u rfl hx₁δ
  have hmissing : rowPhaseSum X w u i₁ δ t₀ = 0 :=
    rowPhaseSum_eq_zero_of_missing_label hq.pos hnR hshift
      ht₀out
  rw [hpresent, hmiss0, hmissing, hmiss0, sub_zero,
    sub_self] at hv
  have hne : (q : ℂ) * φ x₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hq.pos.ne')
      (pow_ne_zero _ (stdAddChar_ne_zero _))
  exact hne hv

/-! ## 4. 镜像 Y 岸（`r < q`，swap23 搬运） -/

/-- **§6 双相对分离镜像（Y 岸行非空）**：比较点对在
`X` 侧（`lowP` 异、`lowR` 同、`lowQ` 异），`Y` 片
`s` 沿 `C` 顶平移封闭、`¬PureTopQ Y`、`PureTopR Y`，
同片同 `b` 另一占据行 ⇒ 行 `(i₀, b)` 非空。
经 `swap23` 把 `B/C` 互换后消费 X 岸核心。 -/
theorem row_nonemptyY_of_cross_comparison (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hrqlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hRY : PureTopR Y) (hcard : X.card = p ^ 2 * q * r)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hnQ : ¬ PureTopQ Y)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    {y₁ : Sq p q r} (hy₁ : y₁ ∈ Y) (hy₁s : lowP y₁ = s)
    (hy₁b : lowQ y₁ = b) (hy₁i : topP y₁ ≠ i₀)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hR : lowR x = lowR x')
    (hQ : lowQ x ≠ lowQ x') :
    ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b := by
  classical
  -- 搬运 PureTopR Y ⇒ PureTopQ (Y.image swap23)
  have hQ' : PureTopQ (Y.image swap23) := by
    obtain ⟨y, hy, y', hy', h1, h2, hlow, htop⟩ := hRY
    refine ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      swap23 y', mem_image.mpr ⟨y', hy', rfl⟩, h1, h2,
      hlow, htop⟩
  have hnR' : ¬ PureTopR (Y.image swap23) := by
    rintro ⟨z, hz, z', hz', h1, h2, hlow, htop⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    exact hnQ ⟨y, hy, y', hy', h1, h2, hlow, htop⟩
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn,
      ← hs.card_eq, hcard]
    ring
  have hshift' : ∀ z ∈ Y.image swap23, lowP z = s →
      ∀ j < r, shiftTopQ z j ∈ Y.image swap23 := by
    intro z hz hzs j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hys : lowP y = s := hzs
    apply mem_image.mpr
    refine ⟨shiftTopR y j, hshift y hy hys j hj, ?_⟩
    rfl
  obtain ⟨z, hz, hzs, hzi, hzb⟩ :=
    row_nonempty_of_cross_comparison (p := p) (q := r)
      (r := q) hp hr hq hpr hpq (Ne.symm hqr) hrqlt
      (spectralPair_swap23 hs.symm) hQ' hcard' hslt hb hi₀ hnR'
      hshift' (mem_image.mpr ⟨y₁, hy₁, rfl⟩) hy₁s hy₁b hy₁i
      (mem_image.mpr ⟨x, hx, rfl⟩)
      (mem_image.mpr ⟨x', hx', rfl⟩) hP hR hQ
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  exact ⟨y, hy, hzs, hzi, hzb⟩

/-! ## 5. mass 形推论（接原签名质量假设形状） -/

/-- X 岸：`massLowR X u δ = q` 给占据行，比较点对
存在时行 `(i₀, δ)` 非空。 -/
theorem row_nonemptyX_of_mass_and_comparison (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hqrlt : q < r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hcard : X.card = p ^ 2 * q * r)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hnR : ¬ PureTopR X)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (hmass : SquareBatch9A.massLowR X u δ = q)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hQ : lowQ y = lowQ y')
    (hR : lowR y ≠ lowR y') :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  classical
  by_cases hocc : ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧
      lowR x = δ
  · exact hocc
  · -- mass 给同片同 δ 的真点，其行异于 i₀
    rw [SquareBatch54A.massLowR_eq_card_div hp.pos hq.pos
      hr.pos X u δ hδ] at hmass
    have hcardpos : 0 < (X.filter fun x => lowP x = u ∧
        lowR x = δ).card := by
      by_contra h0
      push Not at h0
      interval_cases hcc : (X.filter fun x => lowP x = u ∧
          lowR x = δ).card
      · simp only [Nat.cast_zero, zero_div] at hmass
        exact absurd hmass.symm
          (by exact_mod_cast hq.pos.ne')
    obtain ⟨x₁, hx₁⟩ := card_pos.mp hcardpos
    obtain ⟨hx₁X, hx₁u, hx₁δ⟩ := mem_filter.mp hx₁
    exact row_nonempty_of_cross_comparison hp hq hr hpq hpr
      hqr hqrlt hs hQX hcard hu hδ hi₀ hnR hshift hx₁X
      hx₁u hx₁δ
      (fun htop => hocc ⟨x₁, hx₁X, hx₁u, htop, hx₁δ⟩)
      hy hy' hP hQ hR

/-- Y 岸镜像：`massLowQ Y s b = r` + `X` 侧比较点对
⇒ 行 `(i₀, b)` 非空。 -/
theorem row_nonemptyY_of_mass_and_comparison (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hrqlt : r < q)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hRY : PureTopR Y) (hcard : X.card = p ^ 2 * q * r)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hnQ : ¬ PureTopQ Y)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    (hmass : SquareBatch9A.massLowQ Y s b = r)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hR : lowR x = lowR x')
    (hQ : lowQ x ≠ lowQ x') :
    ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b := by
  classical
  by_cases hocc : ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧
      lowQ y = b
  · exact hocc
  · rw [SquareBatch54A.massLowQ_eq_card_div hp.pos hq.pos
      hr.pos Y s b hb] at hmass
    have hcardpos : 0 < (Y.filter fun y => lowP y = s ∧
        lowQ y = b).card := by
      by_contra h0
      push Not at h0
      interval_cases hcc : (Y.filter fun y => lowP y = s ∧
          lowQ y = b).card
      · simp only [Nat.cast_zero, zero_div] at hmass
        exact absurd hmass.symm
          (by exact_mod_cast hr.pos.ne')
    obtain ⟨y₁, hy₁⟩ := card_pos.mp hcardpos
    obtain ⟨hy₁Y, hy₁s, hy₁b⟩ := mem_filter.mp hy₁
    exact row_nonemptyY_of_cross_comparison hp hq hr hpq hpr
      hqr hrqlt hs hRY hcard hslt hb hi₀ hnQ hshift hy₁Y
      hy₁s hy₁b
      (fun htop => hocc ⟨y₁, hy₁Y, hy₁s, htop, hy₁b⟩)
      hx hx' hP hR hQ

/-! ## 6. 真调用例（含 `2`）与验收 -/

/-- 例（含 `p = 2, q = 3 < r = 5`）：B 相位化简在
具体坐标真调用。 -/
theorem example_bphase_235 :
    ZMod.stdAddChar ((7 : ZMod (3 ^ 2)) *
        ((4 : ZMod (3 ^ 2)) - (1 : ZMod (3 ^ 2)))) =
      (ZMod.stdAddChar (1 : ZMod 3)) ^ (1 * 1) := by
  have h := bphase_eq_of_lowQ_eq (p := 2) (q := 3) (r := 5)
    (x := (0, 7, 0)) (y := (0, 1, 0)) (y' := (0, 4, 0))
    (by decide)
  rw [h]
  congr 1

/-- 例：54A 路由真消费（原签名形状不改，顶层仍条件；
本批核心给出比较存在时的行非空，存在性为残余）。 -/
theorem example_routing57
    (hS3 : ParallelS3.GraphAtlasUnitlessRow11)
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  SquareBatch54A.atlasSupply215_of_rows54 hS3 hCross

#check @bphase_eq_of_lowQ_eq
#check @rowPhaseSum_present
#check @rowPhaseSum_eq_zero_of_missing_label
#check @row_nonempty_of_cross_comparison
#check @row_nonemptyY_of_cross_comparison
#check @row_nonemptyX_of_mass_and_comparison
#check @row_nonemptyY_of_mass_and_comparison
#check @example_bphase_235
#check @example_routing57

#print axioms bphase_eq_of_lowQ_eq
#print axioms rowPhaseSum_present
#print axioms rowPhaseSum_eq_zero_of_missing_label
#print axioms row_nonempty_of_cross_comparison
#print axioms row_nonemptyY_of_cross_comparison
#print axioms row_nonemptyX_of_mass_and_comparison
#print axioms row_nonemptyY_of_mass_and_comparison
#print axioms example_bphase_235
#print axioms example_routing57


end PaqBRC.SquareBatch57B
