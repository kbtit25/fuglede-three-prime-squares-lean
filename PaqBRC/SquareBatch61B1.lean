module

public import PaqBRC.SquareBatch60B1

@[expose] public section

/-!
# 三平方 batch61 项 61B1：note-215 无全比较支 + S3 原供给

派单：batch61 61B1（基线 batch60 `b9e3e17`）。目标原签名
`ParallelS3.GraphAtlasUnitlessRow11` 与
`SquareBatch11A.AtlasCrossPeriodRow11`（note-215 §6）。
60B1 已把残余缩到无全比较打包支的行结论与交叉侧图册。
不新造 supply/axiom，不改原签名/定义，骨架先编、
边写边编（Modal 单模块迭代）。

## 本批实际结果

1. **行相位恒定 + 顶位相等比较行**（§1–§2）：
   `rowPhaseSum_diff_const`（57B 双相对分离一般形）；
   `rowY_of_mass_topEq_comparison` 及镜像：质量
   `massLowQ = r`（即 `m = 1`）+ 比较对顶位相等
   （`w = 0`）也给行——行相位和差恒定 + 出现标签值
   `r` 迫使占据行恰 `q·r` 点，与 bin 总量 `p·r`
   给 `q ∣ p` 矛盾。不必先证一般 `m` 整性 DFT 块迹。
2. **图顶恒定 ⇒ 质量均匀**（§3）：
   `massLowQ_eq_r_of_graph_const` 及镜像：单位图顶
   函数恒定时图两单位差为纯顶频率，锚矩零给
   `massLowQ Y s b = r`（`m_(s,b) = 1` 本体在
   图顶恒定支真证）。
3. **无全比较 + 图顶非常定 ⇒ direct packing 行**
   （§4–§5，纸稿 §6）：整层 `lowR = c₀` 的 `X` 点
   `lowQ` 一元（`lowQ_eq_of_noFull_graph_varying`）；
   混合 `B¹C²` 零被层计数排除
   （`fourier_ne_zero_of_layer`：相对 `C` 分离 +
   层基数 `p²q` 给 `r ∣ p²q` 矛盾）；`Y` 与自由
   `B` 顶 × `C` 低补集打包单射（碰撞或
   `¬PureTopQ Y` 纯顶对、或混合零），满射提取每行
   非空（`rowY_of_noFull_graph_varying` 及镜像）。
   60B1 决策点（打包支是否给 `A` 顶覆盖）由此
   肯定关闭：打包满射直接给行，不只是铺砌。
4. **`GraphAtlasUnitlessRow11` 真证**（§6，
   `graphAtlasUnitlessRow11_proved61`）：小岸 59B1；
   大岸 60B1 行/无全比较二分，无全比较时图顶恒定
   走 2 + 58B 比较/全局二分（全比较 59B1、顶位
   相等 §2、全局纤维饱和），图顶非常定走 3。
   **S3 第一原本体 supply 真正消去**，原签名不改、
   无新假设；`example_routing61` 真消费进
   `AtlasSupply215` 路由（只剩 `AtlasCrossPeriodRow11`
   输入）。
5. **`AtlasCrossPeriodRow11` 分量推进**（§7）：
   一般行全覆盖 `rowX_of_not_crossY` /
   `rowY_of_not_crossX`（shift 参数化，周期行在
   对岸无交叉时关闭）；周期常顶图
   `graphX_const_of_periodQ` / `graphY_const_of_periodR`
   （9A 常顶加强）；双周期行
   `rowX_of_periodQ_periodR_not_crossY` 及镜像；
   交叉图册分量 `atlasY_of_crossY_periodR_not_crossX`
   及镜像（消费 60B1 `periodQ_X_of_crossAnchorY` /
   dual：交叉给对岸周期，周期 + no-cross 给单位图，
   行 + 11A shift 饱和给图册）。

## 精确残余（未核销，不冒充）

* **`AtlasCrossPeriodRow11` 本体仍未全证**。已关闭：
  周期行（对岸 `¬CrossAnchor`）、交叉图册
  （本岸周期 + 对岸 `¬CrossAnchor`，即双周期
  析取支单交叉情形）。残余精确为：
  (a) `CrossAnchor Y ∧ ¬PeriodR Y`（析取第二支）
  的 `AtlasSliceY`，及镜像 `CrossAnchor X ∧
  ¬PeriodQ X` 的 `AtlasSliceX`——无本岸 shift
  封闭，打包横截只给 `lowR` 随 `topR` 的函数、
  不给行常数，未找到反例也不硬改签名；
  (b) 双交叉 `CrossAnchor X ∧ CrossAnchor Y`
  的两岸图册；
  (c) `PeriodQ X` 行在 `CrossAnchor Y` 时、
  `PeriodR Y` 行在 `CrossAnchor X` 时
  （58B 比较/全局二分需对岸无交叉，图册横截
  不直接给对岸行）。
  须 GPT 决定补纸面论证（如交叉片分类迫使
  正确一元、或周期出口 canonical 补集）或改路由。
* 一般 `m_(s,b) = 1` 整性（图顶非常定支）未证；
  行路由已不需要（打包支绕过）。
* 顶层正反仍条件（`AtlasCrossPeriodRow11` 残余
  如上），不标过 Lean。
-/

namespace PaqBRC.SquareBatch61B1

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B
  PaqBRC.SquareBatch5A PaqBRC.SquareBatch6A
  PaqBRC.SquareBatch8A PaqBRC.SquareBatch9A
  PaqBRC.SquareBatch54A PaqBRC.SquareBatch55B
  PaqBRC.SquareBatch56B PaqBRC.SquareBatch57B
  PaqBRC.SquareBatch58B PaqBRC.SquareBatch59B1
  PaqBRC.SquareBatch60B1 PaqBRC.ParallelS3

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 1. 行相位和差对顶标签恒定（57B 双相对分离一般形） -/

/-- **行相位和差恒定**：对岸真实比较点对（`lowP` 异、
`lowQ` 同、`lowR` 异）⇒ 任意两行 `i₁ ≠ i₀` 的行相位和
之差对 `C` 顶标签 `t` 恒定。57B
`row_nonempty_of_cross_comparison` 的双相对分离半边
抽为一般形（不假设占据/缺失/大小序）。 -/
theorem rowPhaseSum_diff_const (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {u i₁ i₀ δ : ℕ} (hu : u < p) (hi₁ : i₁ < p)
    (hi₀ : i₀ < p) (hδ : δ < r) (hi10 : i₁ ≠ i₀)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hQ : lowQ y = lowQ y')
    (hR : lowR y ≠ lowR y') :
    ∀ t < r, ∀ t' < r,
      rowPhaseSum X (((y'.2.1 - y.2.1).val / q)) u i₁ δ t -
        rowPhaseSum X (((y'.2.1 - y.2.1).val / q)) u i₀ δ t =
      rowPhaseSum X (((y'.2.1 - y.2.1).val / q)) u i₁ δ t' -
        rowPhaseSum X (((y'.2.1 - y.2.1).val / q)) u i₀ δ t' := by
  classical
  set w := (y'.2.1 - y.2.1).val / q with hwdef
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
          exact hi10 (by rw [← h1.2, htop])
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
  intro t ht t' ht'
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
    hzC δ t t' (by simpa using hδ) ht ht'
  have hC' : ∀ t'' < r,
      ∑ x ∈ X, (if x.2.2.val = δ + r * t'' then
          (if lowP x = u ∧ topP x = i₁ then φ x
            else if lowP x = u ∧ topP x = i₀ then -φ x
              else 0) else 0) =
        rowPhaseSum X w u i₁ δ t'' -
          rowPhaseSum X w u i₀ δ t'' := by
    intro t'' ht''
    unfold rowPhaseSum
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hδt : lowR x = δ ∧ topR x = t''
    · rw [if_pos ((valR_eq_iff hδ ht'').mpr hδt)]
      by_cases h1 : lowP x = u ∧ topP x = i₁
      · have h2 : ¬ (lowP x = u ∧ topP x = i₀ ∧
            lowR x = δ ∧ topR x = t'') := by
          rintro ⟨-, htop, -, -⟩
          exact hi10 (by rw [← h1.2, htop])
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
    · rw [if_neg (fun hv => hδt ((valR_eq_iff hδ ht'').mp hv)),
        if_neg (fun h => hδt ⟨h.2.2.1, h.2.2.2⟩),
        if_neg (fun h => hδt ⟨h.2.2.1, h.2.2.2⟩), sub_self]
  have hv : (∑ x ∈ X, (if x.2.2.val = δ + r * t then
        (if lowP x = u ∧ topP x = i₁ then φ x
          else if lowP x = u ∧ topP x = i₀ then -φ x
            else 0) else 0)) =
      ∑ x ∈ X, (if x.2.2.val = δ + r * t' then
        (if lowP x = u ∧ topP x = i₁ then φ x
          else if lowP x = u ∧ topP x = i₀ then -φ x
            else 0) else 0) := by
    rw [← Finset.sum_coe_sort X (fun x =>
        if x.2.2.val = δ + r * t then
          (if lowP x = u ∧ topP x = i₁ then φ x
            else if lowP x = u ∧ topP x = i₀ then -φ x
              else 0) else 0),
      ← Finset.sum_coe_sort X (fun x =>
        if x.2.2.val = δ + r * t' then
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
  rw [hC' t ht, hC' t' ht'] at hv
  exact hv


/-! ## 2. 质量 `m=1` + 顶位相等比较 ⇒ 行非空（无全比较支计数） -/

/-- **`Y` 行：`massLowQ = r`（即 `m_(s,b)=1`）+ `X` 比较
点对顶位相等 ⇒ 行非空**。59B1 全比较行要求 `topR` 异；
此处顶位相等（`w=0`）时行相位和差恒定 + 出现标签值
迫使每个占据行恰 `qr` 点，bin 总量 `pr` 给 `q ∣ p`，
矛盾。经 `swap23` 消费 §1 恒定引理与 57B 出现标签值。 -/
theorem rowY_of_mass_topEq_comparison (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hRY : PureTopR Y) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    {s b i₀ : ℕ} (hslt : s < p) (hb : b < q) (hi₀ : i₀ < p)
    (hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y)
    (hmass : SquareBatch9A.massLowQ Y s b = r)
    {x x' : Sq p q r} (hx : x ∈ X) (hx' : x' ∈ X)
    (hP : lowP x ≠ lowP x') (hR : lowR x = lowR x')
    (hQ : lowQ x ≠ lowQ x') (htop : topR x = topR x') :
    ∃ y ∈ Y, lowP y = s ∧ topP y = i₀ ∧ lowQ y = b := by
  classical
  by_contra hmiss
  -- swap23 搬运后的数据/谱
  have hQ' : PureTopQ (Y.image swap23) := by
    obtain ⟨y, hy, y', hy', h1, h2, hlow, htop'⟩ := hRY
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      swap23 y', mem_image.mpr ⟨y', hy', rfl⟩, h1, h2,
      hlow, htop'⟩
  have hnR' : ¬ PureTopR (Y.image swap23) := by
    rintro ⟨z, hz, z', hz', h1, h2, hlow, htop'⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    exact hnQY ⟨y, hy, y', hy', h1, h2, hlow, htop'⟩
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn,
      ← hs.card_eq, hcard]
    ring
  have hshift' : ∀ z ∈ Y.image swap23, lowP z = s →
      ∀ j < r, shiftTopQ z j ∈ Y.image swap23 := by
    intro z hz hzs j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨shiftTopR y j, hshift y hy hzs j hj,
      rfl⟩
  have hw0 : ((swap23 x').2.1 - (swap23 x).2.1).val / r = 0 := by
    have hcoord : x'.2.2 = x.2.2 := by
      rw [coordR_eq_cast x', coordR_eq_cast x, hR, htop]
    simp [swap23, hcoord]
  -- 缺行相位和为零
  have hF0 : ∀ j : ℕ,
      rowPhaseSum (Y.image swap23) 0 s i₀ b j = 0 := by
    intro j
    apply rowPhaseSum_eq_zero_of_forall_not
    intro z hz ⟨hzs, hzi, hzb, _⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact hmiss ⟨y, hy, hzs, hzi, hzb⟩
  -- 每行基数被 qr 整除
  have hrowdvd : ∀ i < p,
      q * r ∣ ((Y.image swap23).filter
        fun z => lowP z = s ∧ topP z = i ∧ lowR z = b).card := by
    intro i hi
    by_cases hocc : ∃ z ∈ Y.image swap23, lowP z = s ∧
        topP z = i ∧ lowR z = b
    · obtain ⟨z₁, hz₁, hz₁s, hz₁i, hz₁b⟩ := hocc
      by_cases hii : i = i₀
      · subst hii
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz₁
        exact absurd ⟨y, hy, hz₁s, hz₁i, hz₁b⟩ hmiss
      · -- 出现标签值 + 恒定 ⇒ 每标签相位和 = r
        have hpresent : rowPhaseSum (Y.image swap23) 0 s i b
            (topR z₁) = r := by
          have h := rowPhaseSum_present (p := p) (q := r) (w := 0)
            (r := q) hp hr hq hpr (Ne.symm hqr)
            (spectralPair_swap23 hs.symm) hQ' hcard' hnR'
            hshift' hz₁ hz₁s hz₁i hz₁b
          simpa using h
        have hconst : ∀ j < q,
            rowPhaseSum (Y.image swap23) 0 s i b j = r := by
          intro j hj
          have h := rowPhaseSum_diff_const (p := p) (q := r)
            (r := q) hp hr hq hpr hpq (Ne.symm hqr)
            (spectralPair_swap23 hs.symm) hslt hi hi₀ hb hii
            (mem_image.mpr ⟨x, hx, rfl⟩)
            (mem_image.mpr ⟨x', hx', rfl⟩) hP hR hQ
            j hj (topR z₁) (topR_lt hq.pos z₁)
          rw [hw0, hF0 j, hF0 (topR z₁), hpresent,
            sub_zero, sub_zero] at h
          exact h
        -- 行基数 = Σ_j 纤维基数 = q * r
        have hrowcard : ((Y.image swap23).filter
            fun z => lowP z = s ∧ topP z = i ∧
              lowR z = b).card = q * r := by
          rw [card_eq_sum_card_fiberwise
            (s := (Y.image swap23).filter
              fun z => lowP z = s ∧ topP z = i ∧ lowR z = b)
            (t := range q) (f := topR)
            (fun z _ => mem_range.mpr (topR_lt hq.pos z))]
          rw [Finset.sum_congr rfl (g := fun _ => r)
            (fun j hj => ?_), Finset.sum_const, card_range,
            smul_eq_mul]
          rw [mem_range] at hj
          have hfiber : (((Y.image swap23).filter
              fun z => lowP z = s ∧ topP z = i ∧
                lowR z = b).filter
              fun z => topR z = j).card = r := by
            have hcast : ((((Y.image swap23).filter
                fun z => lowP z = s ∧ topP z = i ∧
                  lowR z = b).filter
                fun z => topR z = j).card : ℂ) = r := by
              have hF := hconst j hj
              unfold rowPhaseSum at hF
              rw [← hF]
              rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
                (fun z _ => by simp), Finset.sum_const,
                nsmul_eq_mul, mul_one]
              congr 1
              congr 1
              ext z
              simp only [mem_filter]
              tauto
            exact_mod_cast hcast
          rw [hfiber]
        rw [hrowcard]
    · have hempty : ((Y.image swap23).filter
          fun z => lowP z = s ∧ topP z = i ∧
            lowR z = b).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hzi
        exact hocc ⟨z, hz, hzi⟩
      rw [hempty]
      exact dvd_zero _
  -- bin 总量 pr 与整除矛盾
  have hbincard : ((Y.image swap23).filter
      fun z => lowP z = s ∧ lowR z = b).card = p * r := by
    have h1 : ((Y.image swap23).filter
        fun z => lowP z = s ∧ lowR z = b).card =
        (Y.filter fun y => lowP y = s ∧ lowQ y = b).card := by
      have hfilter : (Y.image swap23).filter
          (fun z => lowP z = s ∧ lowR z = b) =
          (Y.filter fun y => lowP y = s ∧
            lowQ y = b).image swap23 := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzY, hzs, hzb⟩ := mem_filter.mp hz
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hzY
          exact mem_image.mpr ⟨y, mem_filter.mpr
            ⟨hy, hzs, hzb⟩, rfl⟩
        · intro hz
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
          obtain ⟨hyY, hys, hyb⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨mem_image.mpr ⟨y, hyY, rfl⟩,
            hys, hyb⟩
      rw [hfilter, card_image_of_injOn swap23_injective.injOn]
    rw [h1]
    rw [massLowQ_eq_card_div hp.pos hq.pos hr.pos Y s b hb]
      at hmass
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hcast : ((Y.filter fun y => lowP y = s ∧
        lowQ y = b).card : ℚ) = p * r := by
      field_simp at hmass
      linarith [hmass]
    exact_mod_cast hcast
  have hsum : ((Y.image swap23).filter
      fun z => lowP z = s ∧ lowR z = b).card =
      ∑ i ∈ range p, ((Y.image swap23).filter
        fun z => lowP z = s ∧ topP z = i ∧ lowR z = b).card := by
    rw [card_eq_sum_card_fiberwise
      (s := (Y.image swap23).filter
        fun z => lowP z = s ∧ lowR z = b)
      (t := range p) (f := topP)
      (fun z _ => mem_range.mpr (topP_lt hp.pos z))]
    apply sum_congr rfl
    intro i _
    congr 1
    ext z
    simp only [mem_filter]
    tauto
  have hdvd : q * r ∣ p * r := by
    rw [← hbincard, hsum]
    exact dvd_sum (fun i hi =>
      hrowdvd i (mem_range.mp hi))
  have hqp : q ∣ p :=
    (Nat.mul_dvd_mul_iff_right hr.pos).mp hdvd
  exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm

/-- **`X` 行镜像：`massLowR = q` + `Y` 比较顶位相等 ⇒
行非空**（`swap23` 搬运上一引理）。 -/
theorem rowX_of_mass_topEq_comparison (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hQX : PureTopQ X) (hnRX : ¬ PureTopR X)
    (hcard : X.card = p ^ 2 * q * r)
    {u δ i₀ : ℕ} (hu : u < p) (hδ : δ < r) (hi₀ : i₀ < p)
    (hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X)
    (hmass : SquareBatch9A.massLowR X u δ = q)
    {y y' : Sq p q r} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hP : lowP y ≠ lowP y') (hQ : lowQ y = lowQ y')
    (hR : lowR y ≠ lowR y') (htop : topQ y = topQ y') :
    ∃ x ∈ X, lowP x = u ∧ topP x = i₀ ∧ lowR x = δ := by
  classical
  have hR' : PureTopR (X.image swap23) := by
    obtain ⟨x, hx, x', hx', h1, h2, hlow, htop'⟩ := hQX
    exact ⟨swap23 x, mem_image.mpr ⟨x, hx, rfl⟩,
      swap23 x', mem_image.mpr ⟨x', hx', rfl⟩, h1, h2,
      hlow, htop'⟩
  have hnQ' : ¬ PureTopQ (X.image swap23) := by
    rintro ⟨z, hz, z', hz', h1, h2, hlow, htop'⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hz'
    exact hnRX ⟨x, hx, x', hx', h1, h2, hlow, htop'⟩
  have hcard' : (X.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn, hcard]
    ring
  have hshift' : ∀ z ∈ X.image swap23, lowP z = u →
      ∀ t < q, shiftTopR z t ∈ X.image swap23 := by
    intro z hz hzu t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨shiftTopQ x t, hshift x hx hzu t ht,
      rfl⟩
  have hmass' : SquareBatch9A.massLowQ (X.image swap23) u δ =
      q := by
    rw [massLowQ_eq_card_div hp.pos hr.pos hq.pos _ u δ hδ]
    rw [massLowR_eq_card_div hp.pos hq.pos hr.pos X u δ hδ]
      at hmass
    congr 1
    have hfilter : (X.image swap23).filter
        (fun z => lowP z = u ∧ lowQ z = δ) =
        (X.filter fun x => lowP x = u ∧
          lowR x = δ).image swap23 := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzX, hzu, hzδ⟩ := mem_filter.mp hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hzX
        exact mem_image.mpr ⟨x, mem_filter.mpr
          ⟨hx, hzu, hzδ⟩, rfl⟩
      · intro hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        obtain ⟨hxX, hxu, hxδ⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxX, rfl⟩,
          hxu, hxδ⟩
    rw [hfilter, card_image_of_injOn swap23_injective.injOn]
    exact hmass
  have hcardY' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn,
      ← hs.card_eq, hcard]
    ring
  obtain ⟨z, hz, hzu, hzi, hzδ⟩ :=
    rowY_of_mass_topEq_comparison (p := p) (q := r) (r := q)
      hp hr hq hpr hpq (Ne.symm hqr)
      (spectralPair_swap23 hs.symm) hR' hnQ' hcardY' hu hδ hi₀
      hshift' hmass' (mem_image.mpr ⟨y, hy, rfl⟩)
      (mem_image.mpr ⟨y', hy', rfl⟩) hP hQ hR htop
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact ⟨x, hx, hzu, hzi, hzδ⟩


/-! ## 3. 图顶函数恒定 ⇒ 质量均匀 `m=1` -/

/-- **图顶恒定 ⇒ `massLowQ Y s b = r`**：`X` 单位图顶
函数恒为 `t₀` 时，图两单位差频率为纯顶 `B` 频率，
锚矩零 + 顶位频率分组 + 素数根均匀给质量均匀
（60B1 空行排除同 `C` 顶支抽出）。 -/
theorem massLowQ_eq_r_of_graph_const (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hcard : X.card = p ^ 2 * q * r)
    {u b₀ c₀ t₀ : ℕ} (hu : u < p) (hb₀ : b₀ < q)
    (hc₀ : c₀ < r) (ht₀ : t₀ < r)
    (hgraph : ∀ j < q, foldWeight X u
      (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) = 1)
    {s b : ℕ} (hslt : s < p) (hb : b < q) :
    SquareBatch9A.massLowQ Y s b = r := by
  classical
  obtain ⟨x, hx, hxlow, hxaddr, hxline⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (hgraph 0 hq.pos)
  obtain ⟨x', hx', hx'low, hx'addr, -⟩ :=
    exists_mem_of_foldWeight_eq_one hp.pos
      (hgraph 1 hq.one_lt)
  have hne2 : x'.2 ≠ x.2 := by
    intro h
    have hval := congrArg (fun h : Haddr q r => h.1.val) h
    rw [hx'addr, hxaddr] at hval
    simp only [Prod.fst] at hval
    rw [val_mkCoord hb₀ hq.one_lt, val_mkCoord hb₀ hq.pos]
      at hval
    omega
  have hfold : foldMoment Y s (x'.2 - x.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs
      hx' (hx'low.trans hxlow.symm) hxline hne2 hslt
  have hfreq : x'.2 - x.2 =
      (((q * 1 : ℕ) : ZMod (q ^ 2)),
        ((r * 0 : ℕ) : ZMod (r ^ 2))) := by
    rw [hx'addr, hxaddr]
    refine Prod.ext ?_ ?_
    · show ((b₀ + q * 1 : ℕ) : ZMod (q ^ 2)) -
          ((b₀ + q * 0 : ℕ) : ZMod (q ^ 2)) =
        ((q * 1 : ℕ) : ZMod (q ^ 2))
      rw [mkCoord_sub hq.pos b₀ 0 1 hq.pos]
      have h1 : q * (1 + q - 0) = q + q ^ 2 := by
        rw [show 1 + q - 0 = q + 1 by omega]; ring
      rw [h1, Nat.cast_add, ZMod.natCast_self, add_zero]
      simp
    · show ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2)) -
          ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2)) =
        ((r * 0 : ℕ) : ZMod (r ^ 2))
      simp
  rw [hfreq,
    SquareBatch10A.foldMoment_topQ_freq_eq_sum_massLowQ]
    at hfold
  have hconst : ∀ b' < q, SquareBatch9A.massLowQ Y s b' =
      SquareBatch9A.massLowQ Y s 0 :=
    fun b' hb' => eq_const_of_sum_zeta_eq_zero hq
      hq.not_dvd_one hfold hb'
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hsumQ : ∑ b' ∈ range q, SquareBatch9A.massLowQ Y s b' =
      (q : ℚ) * r := by
    rw [sum_massLowQ,
      slice_mass_eq_of_card hp hs.symm hPX hcardY hslt]
  have hsum' : ∑ b' ∈ range q, SquareBatch9A.massLowQ Y s b' =
      q * SquareBatch9A.massLowQ Y s 0 := by
    rw [Finset.sum_congr rfl (fun b' hb' =>
      hconst b' (mem_range.mp hb')), Finset.sum_const,
      card_range, nsmul_eq_mul]
  rw [hsum'] at hsumQ
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hval0 : SquareBatch9A.massLowQ Y s 0 = r := by
    field_simp at hsumQ
    linarith
  rw [hconst b hb, hval0]

/-- **`X` 图顶恒定镜像 ⇒ `massLowR X u δ = q`**。 -/
theorem massLowR_eq_q_of_graph_const (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hcard : X.card = p ^ 2 * q * r)
    {s b₀ c₀ j₀ : ℕ} (hslt : s < p) (hb₀ : b₀ < q)
    (hc₀ : c₀ < r) (hj₀ : j₀ < q)
    (hgraph : ∀ t < r, foldWeight Y s
      (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    {u δ : ℕ} (hu : u < p) (hδ : δ < r) :
    SquareBatch9A.massLowR X u δ = q := by
  classical
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hPY' : PureTopP (Y.image swap23) := by
    obtain ⟨y, hy, y', hy', h2, hlow, htop⟩ := hPY
    exact ⟨swap23 y, mem_image.mpr ⟨y, hy, rfl⟩,
      swap23 y', mem_image.mpr ⟨y', hy', rfl⟩,
      Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2),
      hlow, htop⟩
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn, hcardY]
    ring
  have hgraph' : ∀ t < r, foldWeight (Y.image swap23) s
      (((c₀ + r * t : ℕ) : ZMod (r ^ 2)),
        ((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2))) = 1 := by
    intro t ht
    rw [ParallelS3.foldWeight_image_swap23]
    exact hgraph t ht
  have hmass := massLowQ_eq_r_of_graph_const (p := p)
    (q := r) (r := q) hp hr hq hpr hpq
    (spectralPair_swap23 hs.symm) hPY' hcard' hslt hc₀ hb₀
    hj₀ hgraph' hu hδ
  rw [massLowQ_eq_card_div hp.pos hr.pos hq.pos _ u δ hδ]
    at hmass
  rw [massLowR_eq_card_div hp.pos hq.pos hr.pos X u δ hδ]
  have hfilter : (X.image swap23).filter
      (fun z => lowP z = u ∧ lowQ z = δ) =
      (X.filter fun x => lowP x = u ∧
        lowR x = δ).image swap23 := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzX, hzu, hzδ⟩ := mem_filter.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hzX
      exact mem_image.mpr ⟨x, mem_filter.mpr
        ⟨hx, hzu, hzδ⟩, rfl⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨hxX, hxu, hxδ⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x, hxX, rfl⟩,
        hxu, hxδ⟩
  rw [hfilter, card_image_of_injOn swap23_injective.injOn]
    at hmass
  exact hmass

/-! ## 4. 无全比较 + 图顶非常定：层一元与混合零排除 -/

/-- **无全比较 + 图顶非常定 ⇒ 整层 `lowR = c₀` 的 `X`
点 `B` 低一元**（纸稿 direct packing 第一步）。 -/
theorem lowQ_eq_of_noFull_graph_varying (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    {u b₀ c₀ : ℕ} (hu : u < p) (hb₀ : b₀ < q)
    (hc₀ : c₀ < r) {g : ℕ → ℕ}
    (hg : ∀ j < q, g j < r ∧ foldWeight X u
      (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * g j : ℕ) : ZMod (r ^ 2))) = 1)
    (hvar : ∃ j₁ < q, ∃ j₂ < q, g j₁ ≠ g j₂)
    {s₁ b₁ c₁ : ℕ} (hs₁ : s₁ < p) (hb₁ : b₁ < q)
    (hc₁ : c₁ < r)
    (hgraphY : ∀ t < r, ∃ j < q, foldWeight Y s₁
      (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hnofull : ∀ x ∈ X, ∀ x' ∈ X, lowP x ≠ lowP x' →
      lowQ x ≠ lowQ x' → lowR x = lowR x' →
      topR x = topR x') :
    ∀ x ∈ X, lowR x = c₀ → lowQ x = b₀ := by
  classical
  intro x hx hxR
  by_contra hxQ
  by_cases hxu : lowP x = u
  · have hunary : SliceLowQUnary X u b₀ :=
      sliceLowQUnary_of_graph hp hq hr hqr hs hcard
        hncrossX hu hb₀ hc₀
        (fun j hj => ⟨g j, (hg j hj).1, (hg j hj).2⟩)
        hs₁ hb₁ hc₁ hgraphY
    exact hxQ (hunary x hx hxu)
  · obtain ⟨j₁, hj₁, j₂, hj₂, hgg⟩ := hvar
    -- 取图顶异于 topR x 的图单位
    obtain ⟨j, hj, hgj⟩ : ∃ j < q, g j ≠ topR x := by
      by_cases h1 : g j₁ = topR x
      · exact ⟨j₂, hj₂, fun h => hgg (h1.trans h.symm)⟩
      · exact ⟨j₁, hj₁, h1⟩
    obtain ⟨xg, hxg, hxglow, hxgaddr, -⟩ :=
      exists_mem_of_foldWeight_eq_one hp.pos (hg j hj).2
    have hxgQ : lowQ xg = b₀ := by
      show lowQ xg = b₀
      unfold lowQ
      rw [congrArg Prod.fst hxgaddr]
      simp only [val_mkCoord hb₀ hj,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb₀]
    have hxgR : lowR xg = c₀ := by
      show lowR xg = c₀
      unfold lowR
      rw [congrArg Prod.snd hxgaddr]
      simp only [val_mkCoord hc₀ (hg j hj).1,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀]
    have hxgtop : topR xg = g j := by
      show topR xg = g j
      unfold topR
      rw [congrArg Prod.snd hxgaddr]
      simp only [val_mkCoord hc₀ (hg j hj).1,
        Nat.add_mul_div_left _ _ hr.pos,
        Nat.div_eq_of_lt hc₀, zero_add]
    have htopEq := hnofull xg hxg x hx
      (by rw [hxglow]; exact Ne.symm hxu)
      (by rw [hxgQ]; exact Ne.symm hxQ)
      (by rw [hxgR, hxR])
    rw [hxgtop] at htopEq
    exact hgj htopEq

/-- **混合 `B¹C²` 零排除**：层 `lowR = c₀` 上 `B` 低
一元且层基数 `p²q` 时，`A` 平凡、`B` 阶 ≤ `q`、
`C` 满阶频率的 `X` Fourier 和非零（相对 `C` 分离给
层内 `C` 顶计数全相等，与 `r ∤ p²q` 矛盾）。 -/
theorem fourier_ne_zero_of_layer (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hqr : q ≠ r)
    {X : Finset (Sq p q r)} {b₀ c₀ : ℕ} (hc₀ : c₀ < r)
    (hlayer : ∀ x ∈ X, lowR x = c₀ → lowQ x = b₀)
    (hcount : (X.filter fun x => lowR x = c₀).card =
      p ^ 2 * q)
    {d : Sq p q r} (hdA : d.1 = 0)
    (hdB : q ∣ d.2.1.val) (hdC : ¬ r ∣ d.2.2.val) :
    ∑ x ∈ X, productChar d x ≠ 0 := by
  classical
  intro hsum
  set w := d.2.1.val / q with hwdef
  have hdBcast : d.2.1 = ((q * w : ℕ) : ZMod (q ^ 2)) := by
    rw [hwdef, Nat.mul_div_cancel' hdB]
    exact (ZMod.natCast_zmod_val d.2.1).symm
  have hterm : ∀ x : Sq p q r, productChar d x =
      (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x) *
        (ZMod.stdAddChar d.2.2) ^ x.2.2.val := by
    intro x
    unfold productChar
    rw [hdA, zero_mul, AddChar.map_zero_eq_one, one_mul,
      hdBcast, stdAddChar_top_mul, stdAddChar_pow_val,
      mul_comm d.2.2 x.2.2]
    rfl
  have hz : ∑ x : X,
      (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x.val) *
        (ZMod.stdAddChar d.2.2) ^ x.val.2.2.val = 0 := by
    rw [Finset.sum_coe_sort X (fun x =>
      (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x) *
        (ZMod.stdAddChar d.2.2) ^ x.2.2.val), ← hsum]
    exact sum_congr rfl fun x _ => (hterm x).symm
  have hcop : Nat.Coprime r q :=
    (Nat.coprime_primes hr hq).mpr (Ne.symm hqr)
  have hcoeffmem : ∀ x : Sq p q r,
      (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) :=
    fun x => pow_mem (IntermediateField.subset_adjoin _ _
      (Set.mem_singleton _)) _
  -- 层内各 C 顶系数全相等
  have hcoeff : ∀ t < r, ∀ t' < r,
      (∑ x ∈ X, if x.2.2.val = c₀ + r * t then
          (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x)
        else 0) =
      ∑ x ∈ X, if x.2.2.val = c₀ + r * t' then
          (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x)
        else 0 := by
    intro t ht t' ht'
    have hprim : IsPrimitiveRoot (ZMod.stdAddChar d.2.2)
        (r ^ (1 + 1)) := by
      have hne : (0 : ZMod (r ^ 2)).val % r ≠
          d.2.2.val % r := by
        simp only [ZMod.val_zero, Nat.zero_mod]
        exact fun h => hdC (Nat.dvd_of_mod_eq_zero h.symm)
      simpa using CoarseChar.diffPrim (D := 1) hr 0 d.2.2 hne
    have hC := HeightSeparation.equal_top_digit_coefficients
      r 1 q hr hcop (ZMod.stdAddChar d.2.2)
      (ZMod.stdAddChar (1 : ZMod q)) hprim
      (CoarseChar.prim _)
      (fun x : X => ⟨x.val.2.2.val, by
        simpa using ZMod.val_lt x.val.2.2⟩)
      (fun x : X => ⟨(ZMod.stdAddChar (1 : ZMod q)) ^
        (w * lowQ x.val), hcoeffmem x.val⟩)
      hz c₀ t t' (by simpa using hc₀) ht ht'
    have hv := congrArg
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ)).val hC
    rw [map_sum, map_sum] at hv
    simp only [pow_one] at hv
    rw [← Finset.sum_coe_sort X (fun x =>
        if x.2.2.val = c₀ + r * t then
          (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x)
        else 0),
      ← Finset.sum_coe_sort X (fun x =>
        if x.2.2.val = c₀ + r * t' then
          (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x)
        else 0)]
    refine Eq.trans ?_ (Eq.trans hv ?_) <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;>
      split_ifs <;> rfl
  -- 系数 = 层顶计数 × 公共相位
  have hcount_t : ∀ t < r,
      ((X.filter fun x => lowR x = c₀ ∧
        topR x = t).card : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (w * b₀) =
      ∑ x ∈ X, if x.2.2.val = c₀ + r * t then
          (ZMod.stdAddChar (1 : ZMod q)) ^ (w * lowQ x)
        else 0 := by
    intro t ht
    have hfilter : X.filter (fun x => x.2.2.val = c₀ + r * t) =
        X.filter (fun x => lowR x = c₀ ∧ topR x = t) := by
      apply Finset.filter_congr
      intro x _
      exact valR_eq_iff hc₀ ht
    rw [← Finset.sum_filter, hfilter]
    rw [Finset.sum_congr rfl (g := fun _ =>
      (ZMod.stdAddChar (1 : ZMod q)) ^ (w * b₀))
      (fun x hx => by
        obtain ⟨hxX, hxR, -⟩ := mem_filter.mp hx
        rw [hlayer x hxX hxR]), Finset.sum_const,
      nsmul_eq_mul]
  have hcard_eq : ∀ t < r,
      (X.filter fun x => lowR x = c₀ ∧ topR x = t).card =
      (X.filter fun x => lowR x = c₀ ∧ topR x = 0).card := by
    intro t ht
    have h := hcoeff t ht 0 hr.pos
    rw [← hcount_t t ht, ← hcount_t 0 hr.pos] at h
    have hphase : (ZMod.stdAddChar (1 : ZMod q)) ^
        (w * b₀) ≠ 0 :=
      pow_ne_zero _ (stdAddChar_ne_zero _)
    have hcast : ((X.filter fun x => lowR x = c₀ ∧
        topR x = t).card : ℂ) =
        ((X.filter fun x => lowR x = c₀ ∧
          topR x = 0).card : ℂ) :=
      mul_right_cancel₀ hphase h
    exact_mod_cast hcast
  have hsum : ∑ t ∈ range r,
      (X.filter fun x => lowR x = c₀ ∧ topR x = t).card =
      p ^ 2 * q := by
    rw [← hcount, card_eq_sum_card_fiberwise
      (s := X.filter fun x => lowR x = c₀)
      (t := range r) (f := topR)
      (fun x _ => mem_range.mpr (topR_lt hr.pos x))]
    apply sum_congr rfl
    intro t _
    congr 1
    ext x
    simp only [mem_filter]
    tauto
  rw [Finset.sum_congr rfl (g := fun _ =>
    (X.filter fun x => lowR x = c₀ ∧ topR x = 0).card)
    (fun t ht => hcard_eq t (mem_range.mp ht)),
    Finset.sum_const, card_range, smul_eq_mul] at hsum
  have hdvd : r ∣ p ^ 2 * q := ⟨_, hsum.symm⟩
  rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
  · have h2 : r ∣ p :=
      (Nat.Prime.dvd_of_dvd_pow hr h)
    exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h2).symm
  · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm


/-! ## 5. Direct packing：无全比较 + 图顶非常定 ⇒ 行全覆盖 -/

/-- 顶位平移不改变低位（值模素数）。 -/
theorem val_add_top_mod {m : ℕ} [NeZero m]
    (a : ZMod (m ^ 2)) (j : ℕ) :
    (a + ((m * j : ℕ) : ZMod (m ^ 2))).val % m =
      a.val % m := by
  rw [ZMod.val_add, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (dvd_pow_self m (by norm_num)),
    Nat.add_mod,
    Nat.mod_mod_of_dvd _ (dvd_pow_self m (by norm_num)),
    Nat.mul_mod_right, add_zero, Nat.mod_mod]

/-- **`Y` direct packing 行全覆盖**：无全比较 + `X` 图顶
非常定 ⇒ `Y` 与自由 `B` 顶 × `C` 低补集打包（碰撞或
为 `¬PureTopQ Y` 纯顶对、或混合零被层计数排除），
满射给每行 `(s,i,b)` 非空。纸稿 §6 direct packing。 -/
theorem rowY_of_noFull_graph_varying (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hRY : PureTopR Y)
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    {u b₀ c₀ : ℕ} (hu : u < p) (hb₀ : b₀ < q)
    (hc₀ : c₀ < r) {g : ℕ → ℕ}
    (hg : ∀ j < q, g j < r ∧ foldWeight X u
      (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * g j : ℕ) : ZMod (r ^ 2))) = 1)
    (hvar : ∃ j₁ < q, ∃ j₂ < q, g j₁ ≠ g j₂)
    {s₁ b₁ c₁ : ℕ} (hs₁ : s₁ < p) (hb₁ : b₁ < q)
    (hc₁ : c₁ < r)
    (hgraphY : ∀ t < r, ∃ j < q, foldWeight Y s₁
      (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hnofull : ∀ x ∈ X, ∀ x' ∈ X, lowP x ≠ lowP x' →
      lowQ x ≠ lowQ x' → lowR x = lowR x' →
      topR x = topR x') :
    ∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b := by
  classical
  have hlayer : ∀ x ∈ X, lowR x = c₀ → lowQ x = b₀ :=
    lowQ_eq_of_noFull_graph_varying hp hq hr hqr hs hcard
      hncrossX hu hb₀ hc₀ hg hvar hs₁ hb₁ hc₁ hgraphY
      hnofull
  have hcount : (X.filter fun x => lowR x = c₀).card =
      p ^ 2 * q := by
    have heq : ∀ δ < r,
        (X.filter fun x => lowR x = δ).card =
        (X.filter fun x => lowR x = 0).card :=
      fun δ hδ => lowR_card_eq_of_pureTopR hr hs.symm hRY
        hδ hr.pos
    have hsum : ∑ δ ∈ range r,
        (X.filter fun x => lowR x = δ).card =
        p ^ 2 * q * r := by
      rw [← hcard, card_eq_sum_card_fiberwise
        (s := X) (t := range r) (f := lowR)
        (fun x _ => mem_range.mpr (lowR_lt hr.pos x))]
    rw [Finset.sum_congr rfl (g := fun _ =>
      (X.filter fun x => lowR x = 0).card)
      (fun δ hδ => heq δ (mem_range.mp hδ)),
      Finset.sum_const, card_range, smul_eq_mul] at hsum
    have h0 : (X.filter fun x => lowR x = 0).card =
        p ^ 2 * q := by
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      rw [hsum]; ring
    rw [heq c₀ hc₀, h0]
  -- 补集 T：自由 B 顶 × C 低
  set T : Finset (Sq p q r) := (range q ×ˢ range r).image
    (fun jc => (0, ((q * jc.1 : ℕ) : ZMod (q ^ 2)),
      ((jc.2 : ℕ) : ZMod (r ^ 2)))) with hTdef
  have hTcard : T.card = q * r := by
    rw [hTdef, card_image_of_injOn, card_product, card_range,
      card_range]
    intro jc hjc jc' hjc' heq
    obtain ⟨hj, hc⟩ := mem_product.mp hjc
    obtain ⟨hj', hc'⟩ := mem_product.mp hjc'
    rw [mem_range] at hj hc hj' hc'
    have hB := congrArg (fun z : Sq p q r => z.2.1.val) heq
    have hC := congrArg (fun z : Sq p q r => z.2.2.val) heq
    simp only at hB hC
    rw [ZMod.val_natCast_of_lt (by
        have : q * jc.1 < q * q :=
          (Nat.mul_lt_mul_left hq.pos).mpr hj
        simpa [pow_two] using this),
      ZMod.val_natCast_of_lt (by
        have : q * jc'.1 < q * q :=
          (Nat.mul_lt_mul_left hq.pos).mpr hj'
        simpa [pow_two] using this)] at hB
    rw [ZMod.val_natCast_of_lt (by
        have : jc.2 < r * r := by
          nlinarith [hr.pos, hc]
        simpa [pow_two] using this),
      ZMod.val_natCast_of_lt (by
        have : jc'.2 < r * r := by
          nlinarith [hr.pos, hc']
        simpa [pow_two] using this)] at hC
    exact Prod.ext (Nat.mul_left_cancel hq.pos hB) hC
  -- 打包单射
  have hinj : Set.InjOn (fun yt : Sq p q r × Sq p q r =>
      yt.1 + yt.2) ↑(Y ×ˢ T) := by
    intro yt hyt yt' hyt' heq
    obtain ⟨hy, ht⟩ := mem_product.mp hyt
    obtain ⟨hy', ht'⟩ := mem_product.mp hyt'
    obtain ⟨jc, hjc, hjc_eq⟩ := mem_image.mp ht
    obtain ⟨jc', hjc', hjc'_eq⟩ := mem_image.mp ht'
    obtain ⟨hj, hc⟩ := mem_product.mp hjc
    obtain ⟨hj', hc'⟩ := mem_product.mp hjc'
    rw [mem_range] at hj hc hj' hc'
    change yt.1 + yt.2 = yt'.1 + yt'.2 at heq
    rw [← hjc_eq, ← hjc'_eq] at heq
    -- 坐标方程
    have hA : yt.1.1 = yt'.1.1 := by
      have h := congrArg (fun z : Sq p q r => z.1) heq
      simpa using h
    have hBeq : yt.1.2.1 + ((q * jc.1 : ℕ) : ZMod (q ^ 2)) =
        yt'.1.2.1 + ((q * jc'.1 : ℕ) : ZMod (q ^ 2)) := by
      have h := congrArg (fun z : Sq p q r => z.2.1) heq
      simpa using h
    have hCeq : yt.1.2.2 + ((jc.2 : ℕ) : ZMod (r ^ 2)) =
        yt'.1.2.2 + ((jc'.2 : ℕ) : ZMod (r ^ 2)) := by
      have h := congrArg (fun z : Sq p q r => z.2.2) heq
      simpa using h
    by_cases hcc : jc.2 = jc'.2
    · -- C 低同：纯顶对或平凡
      have hC : yt.1.2.2 = yt'.1.2.2 := by
        rw [hcc] at hCeq
        exact add_right_cancel hCeq
      by_cases hjj : jc.1 = jc'.1
      · have hyy : yt.1 = yt'.1 := by
          have hB : yt.1.2.1 = yt'.1.2.1 := by
            rw [hjj] at hBeq
            exact add_right_cancel hBeq
          exact Prod.ext hA (Prod.ext hB hC)
        refine Prod.ext hyy ?_
        rw [← hjc_eq, ← hjc'_eq]
        exact Prod.ext rfl (Prod.ext (by rw [hjj])
          (by rw [hcc]))
      · exfalso
        apply hnQY
        refine ⟨yt.1, hy, yt'.1, hy', hA, hC, ?_, ?_⟩
        · show lowQ yt.1 = lowQ yt'.1
          unfold lowQ
          have h := congrArg (fun z : ZMod (q ^ 2) =>
            z.val % q) hBeq
          rwa [val_add_top_mod, val_add_top_mod] at h
        · intro htop
          apply hjj
          have hlow : lowQ yt.1 = lowQ yt'.1 := by
            unfold lowQ
            have h := congrArg (fun z : ZMod (q ^ 2) =>
              z.val % q) hBeq
            rwa [val_add_top_mod, val_add_top_mod] at h
          have hB : yt.1.2.1 = yt'.1.2.1 := by
            rw [coordQ_eq_cast yt.1, coordQ_eq_cast yt'.1,
              hlow, htop]
          rw [hB] at hBeq
          have hcast : ((q * jc.1 : ℕ) : ZMod (q ^ 2)) =
              ((q * jc'.1 : ℕ) : ZMod (q ^ 2)) :=
            add_left_cancel hBeq
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt (by
              have : q * jc.1 < q * q :=
                (Nat.mul_lt_mul_left hq.pos).mpr hj
              simpa [pow_two] using this),
            ZMod.val_natCast_of_lt (by
              have : q * jc'.1 < q * q :=
                (Nat.mul_lt_mul_left hq.pos).mpr hj'
              simpa [pow_two] using this)] at hval
          exact Nat.mul_left_cancel hq.pos hval
    · -- C 低异：混合零排除
      exfalso
      have hyy : yt.1 ≠ yt'.1 := by
        intro h
        apply hcc
        rw [h] at hCeq
        have hcast : ((jc.2 : ℕ) : ZMod (r ^ 2)) =
            ((jc'.2 : ℕ) : ZMod (r ^ 2)) :=
          add_left_cancel hCeq
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt (by
            have : jc.2 < r * r := by nlinarith [hr.pos, hc]
            simpa [pow_two] using this),
          ZMod.val_natCast_of_lt (by
            have : jc'.2 < r * r := by
              nlinarith [hr.pos, hc']
            simpa [pow_two] using this)] at hval
        exact hval
      set d : Sq p q r := yt'.1 - yt.1 with hddef
      have hdA : d.1 = 0 := by
        show yt'.1.1 - yt.1.1 = 0
        rw [← hA, sub_self]
      have hdB : q ∣ d.2.1.val := by
        have hdeq : d.2.1 = ((q * jc.1 : ℕ) : ZMod (q ^ 2)) -
            ((q * jc'.1 : ℕ) : ZMod (q ^ 2)) := by
          show yt'.1.2.1 - yt.1.2.1 = _
          rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← hBeq]
          abel
        rw [hdeq]
        have hcast : ((q * jc.1 : ℕ) : ZMod (q ^ 2)) -
            ((q * jc'.1 : ℕ) : ZMod (q ^ 2)) =
            ((q * (jc.1 + q - jc'.1) : ℕ) : ZMod (q ^ 2)) := by
          have h1 : q * (jc.1 + q - jc'.1) + q * jc'.1 =
              q * jc.1 + q ^ 2 := by
            have h2 : jc.1 + q - jc'.1 + jc'.1 = jc.1 + q := by
              omega
            calc q * (jc.1 + q - jc'.1) + q * jc'.1
                = q * (jc.1 + q - jc'.1 + jc'.1) := by ring
              _ = q * (jc.1 + q) := by rw [h2]
              _ = q * jc.1 + q ^ 2 := by ring
          apply sub_eq_iff_eq_add.mpr
          rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff,
            h1]
          exact (Nat.ModEq.symm (by
            rw [Nat.ModEq, Nat.add_mod_right]))
        rw [hcast, ZMod.val_natCast]
        exact Nat.dvd_of_mod_eq_zero (by
          rw [Nat.mod_mod_of_dvd _
            (dvd_pow_self q (by norm_num)), Nat.mul_mod_right])
      have hdC : ¬ r ∣ d.2.2.val := by
        have hdeq : d.2.2 = ((jc.2 : ℕ) : ZMod (r ^ 2)) -
            ((jc'.2 : ℕ) : ZMod (r ^ 2)) := by
          show yt'.1.2.2 - yt.1.2.2 = _
          rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← hCeq]
          abel
        intro hdvd
        rw [hdeq] at hdvd
        have hmod : (((jc.2 : ℕ) : ZMod (r ^ 2)) -
            ((jc'.2 : ℕ) : ZMod (r ^ 2))).val % r ≠ 0 := by
          apply sub_val_mod_ne_zero
          rw [ZMod.val_natCast_of_lt (by
              have : jc'.2 < r * r := by
                nlinarith [hr.pos, hc']
              simpa [pow_two] using this),
            ZMod.val_natCast_of_lt (by
              have : jc.2 < r * r := by
                nlinarith [hr.pos, hc]
              simpa [pow_two] using this),
            Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hc]
          exact Ne.symm hcc
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      have hsum0 : ∑ x ∈ X, productChar d x = 0 := by
        have hgram := hs.orthogonal yt.1 hy yt'.1 hy' hyy
        unfold Selector.gram at hgram
        rw [← hgram]
        apply sum_congr rfl
        intro x _
        rw [hddef, SquareStar.productChar_sub_left,
          SquareStar.productChar_comm yt'.1 x,
          SquareStar.productChar_comm yt.1 x]
      exact fourier_ne_zero_of_layer hp hq hr hpr hqr hc₀
        hlayer hcount hdA hdB hdC hsum0
  -- 满射给行
  intro s hslt i hi b hb
  have himage : (Y ×ˢ T).image (fun yt => yt.1 + yt.2) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_image_of_injOn hinj, card_product, hTcard]
    have hYcard : Y.card = p ^ 2 * q * r := by
      rw [← hs.card_eq, hcard]
    rw [hYcard]
    simp [Fintype.card_prod, ZMod.card]
    ring
  set z : Sq p q r := (((s + p * i : ℕ) : ZMod (p ^ 2)),
    ((b : ℕ) : ZMod (q ^ 2)), 0) with hzdef
  have hzmem : z ∈ (Y ×ˢ T).image (fun yt => yt.1 + yt.2) := by
    rw [himage]; exact mem_univ z
  obtain ⟨yt, hyt, heq⟩ := mem_image.mp hzmem
  obtain ⟨hy, ht⟩ := mem_product.mp hyt
  obtain ⟨jc, hjc, hjc_eq⟩ := mem_image.mp ht
  obtain ⟨hj, hc⟩ := mem_product.mp hjc
  rw [mem_range] at hj hc
  rw [← hjc_eq] at heq
  refine ⟨yt.1, hy, ?_, ?_, ?_⟩
  · have h := congrArg (fun w : Sq p q r => w.1) heq
    simp only [hzdef] at h
    show lowP yt.1 = s
    unfold lowP
    rw [show yt.1.1 = ((s + p * i : ℕ) : ZMod (p ^ 2)) by
      simpa using h, val_mkCoord hslt hi,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hslt]
  · have h := congrArg (fun w : Sq p q r => w.1) heq
    simp only [hzdef] at h
    show topP yt.1 = i
    unfold topP
    rw [show yt.1.1 = ((s + p * i : ℕ) : ZMod (p ^ 2)) by
      simpa using h, val_mkCoord hslt hi,
      Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hslt,
      zero_add]
  · have hB : yt.1.2.1 +
        ((q * jc.1 : ℕ) : ZMod (q ^ 2)) =
        ((b : ℕ) : ZMod (q ^ 2)) := by
      have h := congrArg (fun w : Sq p q r => w.2.1) heq
      simpa [hzdef] using h
    show lowQ yt.1 = b
    unfold lowQ
    have h2 := congrArg (fun w : ZMod (q ^ 2) => w.val % q) hB
    rw [val_add_top_mod] at h2
    rw [h2, ZMod.val_natCast_of_lt (by
      have hlt : b < q * q :=
        lt_of_lt_of_le hb (Nat.le_mul_of_pos_left q hq.pos)
      simpa [pow_two] using hlt), Nat.mod_eq_of_lt hb]


/-- **`X` direct packing 行全覆盖**（`swap23` 镜像上一
引理）：无全比较 + `Y` 图顶非常定 ⇒ `X` 每行
`(s,i,δ)` 非空。 -/
theorem rowX_of_noFull_graph_varying (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPY : PureTopP Y) (hQX : PureTopQ X)
    (hnRX : ¬ PureTopR X) (hcard : Y.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    {u c₀ b₀ : ℕ} (hu : u < p) (hc₀ : c₀ < r)
    (hb₀ : b₀ < q) {g : ℕ → ℕ}
    (hg : ∀ t < r, g t < q ∧ foldWeight Y u
      (((b₀ + q * g t : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hvar : ∃ t₁ < r, ∃ t₂ < r, g t₁ ≠ g t₂)
    {s₁ c₁ b₁ : ℕ} (hs₁ : s₁ < p) (hc₁ : c₁ < r)
    (hb₁ : b₁ < q)
    (hgraphX : ∀ j < q, ∃ t < r, foldWeight X s₁
      (((b₁ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₁ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hnofull : ∀ y ∈ Y, ∀ y' ∈ Y, lowP y ≠ lowP y' →
      lowR y ≠ lowR y' → lowQ y = lowQ y' →
      topQ y = topQ y') :
    ∀ s < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = s ∧ topP x = i ∧ lowR x = δ := by
  classical
  have hP' : PureTopP (Y.image swap23) :=
    pureTopP_image_swap23_iff.mpr hPY
  have hR' : PureTopR (X.image swap23) :=
    pureTopR_image_swap23_iff.mpr hQX
  have hnQ' : ¬ PureTopQ (X.image swap23) :=
    fun h => hnRX (pureTopQ_image_swap23_iff.mp h)
  have hcard' : (Y.image swap23).card = p ^ 2 * r * q := by
    rw [card_image_of_injOn swap23_injective.injOn, hcard]
    ring
  have hncross' : ¬ CrossAnchor (Y.image swap23) := by
    rintro ⟨z₀, hz₀, z', hz', hline, hP, hQ, hR⟩
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hz₀
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    refine hncrossY ⟨y₀, hy₀, y', hy', ?_, hP, hR, hQ⟩
    intro i hi
    have h := hline i hi
    obtain ⟨y, hy, hyy⟩ := mem_image.mp h
    have : y = shiftTopP y₀ i := by
      apply swap23_injective
      exact hyy
    rw [← this]
    exact hy
  have hg' : ∀ t < r, g t < q ∧
      foldWeight (Y.image swap23) u
        (((c₀ + r * t : ℕ) : ZMod (r ^ 2)),
          ((b₀ + q * g t : ℕ) : ZMod (q ^ 2))) = 1 := by
    intro t ht
    obtain ⟨hgt, hw⟩ := hg t ht
    exact ⟨hgt, by rw [ParallelS3.foldWeight_image_swap23]; exact hw⟩
  have hgraph' : ∀ j < q, ∃ t < r,
      foldWeight (X.image swap23) s₁
        (((c₁ + r * t : ℕ) : ZMod (r ^ 2)),
          ((b₁ + q * j : ℕ) : ZMod (q ^ 2))) = 1 := by
    intro j hj
    obtain ⟨t, ht, hw⟩ := hgraphX j hj
    exact ⟨t, ht, by rw [ParallelS3.foldWeight_image_swap23]; exact hw⟩
  have hnofull' : ∀ z ∈ Y.image swap23,
      ∀ z' ∈ Y.image swap23, lowP z ≠ lowP z' →
      lowQ z ≠ lowQ z' → lowR z = lowR z' →
      topR z = topR z' := by
    intro z hz z' hz' hP hQ hR
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    exact hnofull y hy y' hy' hP hQ hR
  intro s hslt i hi δ hδ
  obtain ⟨z, hz, h1, h2, h3⟩ :=
    rowY_of_noFull_graph_varying (p := p) (q := r) (r := q)
      hp hr hq hpr hpq (Ne.symm hqr)
      (spectralPair_swap23 hs.symm) hP' hR' hnQ' hcard'
      hncross' hu hc₀ hb₀ hg' hvar hs₁ hc₁ hb₁ hgraph'
      hnofull' s hslt i hi δ hδ
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact ⟨x, hx, h1, h2, h3⟩


/-! ## 6. 组装：`GraphAtlasUnitlessRow11` 真证 -/

/-- **`GraphAtlasUnitlessRow11` 真证**（S3 原供给消去）：
小岸 59B1；大岸 60B1 行/无全比较二分，无全比较时
图顶恒定支走质量 `m=1` + 58B 比较/全局二分（全比较
59B1、顶位相等本批 §2、全局纤维饱和），图顶非常定
支走本批 §5 direct packing。 -/
theorem graphAtlasUnitlessRow11_proved61 :
    ParallelS3.GraphAtlasUnitlessRow11 := by
  classical
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs _hLUx
    _hLUy hPX hPY hQX hRY hnRX hnQY hcard _hncX _hncY
    hncrossX hncrossY hgraphX hgraphY hmassR hmassQ
  constructor
  · -- X 行
    intro u hu hunit i hi δ hδ
    have hshift := hunit.2
    rcases lt_trichotomy q r with hqrlt | heq | hrqlt
    · exact rowX_of_lt59 hp hq hr hpq hpr hqr hqrlt hs
        hPX hQX hnRX hnQY hcard hncrossY hgraphX hgraphY
        hu hδ hi hshift (hmassR hqrlt u hu δ hδ)
    · exact absurd heq hqr
    · rcases rowX_or_noFullComparisonY hp hq hr hpq hpr
        hqr hs hPY hQX hnRX hcard hgraphY hu hδ hi
        hshift with hrow | hnofull
      · exact hrow
      · obtain ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, hgY⟩ := hgraphY
        obtain ⟨u₁, hu₁, b₁, hb₁, c₁, hc₁, hgX⟩ := hgraphX
        have hex : ∀ t, ∃ j, t < r → j < q ∧
            foldWeight Y s₁
              (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
          intro t
          by_cases ht : t < r
          · obtain ⟨j, hj, hw⟩ := hgY t ht
            exact ⟨j, fun _ => ⟨hj, hw⟩⟩
          · exact ⟨0, fun h => absurd h ht⟩
        choose g hg0 using hex
        have hg : ∀ t < r, g t < q ∧
            foldWeight Y s₁
              (((b₀ + q * g t : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 :=
          fun t ht => hg0 t ht
        by_cases hconst : ∀ t < r, ∀ t' < r, g t = g t'
        · have hmass : SquareBatch9A.massLowR X u δ = q :=
            massLowR_eq_q_of_graph_const hp hq hr hpq hpr
              hqr hs hPY hcard hs₁ hb₀ hc₀ (hg 0 hr.pos).1
              (fun t ht => by
                have hw := (hg t ht).2
                rwa [hconst t ht 0 hr.pos] at hw) hu hδ
          rcases exists_comparisonY_or_globalLowR hp hq hr
              hqr hs hPX hnQY hcard hncrossY
              ⟨u₁, hu₁, b₁, hb₁, c₁, hc₁, hgX⟩
              ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, hgY⟩ with
            ⟨y, hy, y', hy', hP, hQeq, hRne⟩ | hglobal
          · by_cases htop : topQ y = topQ y'
            · exact rowX_of_mass_topEq_comparison hp hq hr
                hpq hpr hqr hs hQX hnRX hcard hu hδ hi
                hshift hmass hy hy' hP hQeq hRne htop
            · obtain ⟨x₁, hx₁, hx₁u, hx₁δ⟩ :=
                binX_nonempty_of_graphY hp hq hr hpq hpr hqr
                  hs hPY hcard
                  ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, hgY⟩ hu hδ
                  hshift
              by_cases hx₁i : topP x₁ = i
              · exact ⟨x₁, hx₁, hx₁u, hx₁i, hx₁δ⟩
              · exact rowX_of_occupied_and_fullComparison
                  hp hq hr hpq hpr hqr hs hQX hnRX hcard
                  hu hδ hi hshift hx₁ hx₁u hx₁δ hx₁i hy hy'
                  hP hRne hQeq htop
          · exact rowX_of_globalLowR hp hq hr hpq hqr hs
              hQX hnRX hcard hglobal u hu i hi δ hδ
        · push_neg at hconst
          obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hconst
          have hcardY : Y.card = p ^ 2 * q * r := by
            rw [← hs.card_eq, hcard]
          exact rowX_of_noFull_graph_varying hp hq hr hpq
            hpr hqr hs hPY hQX hnRX hcardY hncrossY hs₁
            hc₀ hb₀ hg ⟨t₁, ht₁, t₂, ht₂, hne⟩ hu₁ hc₁ hb₁
            hgX hnofull u hu i hi δ hδ
  · -- Y 行
    intro s hslt hunit i hi b hb
    have hshift := hunit.2
    rcases lt_trichotomy r q with hrqlt | heq | hqrlt
    · exact rowY_of_lt59 hp hq hr hpq hpr hqr hrqlt hs
        hPY hRY hnRX hnQY hcard hncrossX hgraphX hgraphY
        hslt hb hi hshift (hmassQ hrqlt s hslt b hb)
    · exact absurd heq (Ne.symm hqr)
    · rcases rowY_or_noFullComparisonX hp hq hr hpq hpr
        hqr hs hPX hRY hnQY hcard hgraphX hslt hb hi
        hshift with hrow | hnofull
      · exact hrow
      · obtain ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, hgX⟩ := hgraphX
        obtain ⟨s₁, hs₁, b₁, hb₁, c₁, hc₁, hgY⟩ := hgraphY
        have hex : ∀ j, ∃ t, j < q → t < r ∧
            foldWeight X u₁
              (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
          intro j
          by_cases hj : j < q
          · obtain ⟨t, ht, hw⟩ := hgX j hj
            exact ⟨t, fun _ => ⟨ht, hw⟩⟩
          · exact ⟨0, fun h => absurd h hj⟩
        choose g hg0 using hex
        have hg : ∀ j < q, g j < r ∧
            foldWeight X u₁
              (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
                ((c₀ + r * g j : ℕ) : ZMod (r ^ 2))) = 1 :=
          fun j hj => hg0 j hj
        by_cases hconst : ∀ j < q, ∀ j' < q, g j = g j'
        · have hmass : SquareBatch9A.massLowQ Y s b = r :=
            massLowQ_eq_r_of_graph_const hp hq hr hpq hpr
              hs hPX hcard hu₁ hb₀ hc₀ (hg 0 hq.pos).1
              (fun j hj => by
                have hw := (hg j hj).2
                rwa [hconst j hj 0 hq.pos] at hw) hslt hb
          rcases exists_comparisonX_or_globalLowQ hp hq hr
              hqr hs hPY hnRX hcard hncrossX
              ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, hgX⟩
              ⟨s₁, hs₁, b₁, hb₁, c₁, hc₁, hgY⟩ with
            ⟨x, hx, x', hx', hP, hReq, hQne⟩ | hglobal
          · by_cases htop : topR x = topR x'
            · exact rowY_of_mass_topEq_comparison hp hq hr
                hpq hpr hqr hs hRY hnQY hcard hslt hb hi
                hshift hmass hx hx' hP hReq hQne htop
            · obtain ⟨y₁, hy₁, hy₁s, hy₁b⟩ :=
                binY_nonempty_of_graphX hp hq hr hpq hpr hqr
                  hs hPX hcard
                  ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, hgX⟩ hslt hb
                  hshift
              by_cases hy₁i : topP y₁ = i
              · exact ⟨y₁, hy₁, hy₁s, hy₁i, hy₁b⟩
              · exact rowY_of_occupied_and_fullComparison
                  hp hq hr hpq hpr hqr hs hRY hnQY hcard
                  hslt hb hi hshift hy₁ hy₁s hy₁b hy₁i hx hx'
                  hP hQne hReq htop
          · exact rowY_of_globalLowQ hp hq hr hpr hqr hs
              hRY hnQY hcard hglobal s hslt i hi b hb
        · push_neg at hconst
          obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := hconst
          exact rowY_of_noFull_graph_varying hp hq hr hpq
            hpr hqr hs hPX hRY hnQY hcard hncrossX hu₁
            hb₀ hc₀ hg ⟨j₁, hj₁, j₂, hj₂, hne⟩ hs₁ hb₁ hc₁
            hgY hnofull s hslt i hi b hb


/-! ## 7. `AtlasCrossPeriodRow11` 部分组装（精确残余见文件头） -/

/-- **`X` 行全覆盖（`¬CrossAnchor Y`）**：§6 组装 `X`
分支的一般形，shift 由调用方给（unitless 片或
`PeriodQ X`）。 -/
theorem rowX_of_not_crossY (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossY : ¬ CrossAnchor Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hmassR : q < r → ∀ u < p, ∀ c < r,
      SquareBatch9A.massLowR X u c = q) :
    ∀ u < p, (∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X) → ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ := by
  classical
  intro u hu hshift i hi δ hδ
  rcases lt_trichotomy q r with hqrlt | heq | hrqlt
  · exact rowX_of_lt59 hp hq hr hpq hpr hqr hqrlt hs
      hPX hQX hnRX hnQY hcard hncrossY hgraphX hgraphY
      hu hδ hi hshift (hmassR hqrlt u hu δ hδ)
  · exact absurd heq hqr
  · rcases rowX_or_noFullComparisonY hp hq hr hpq hpr
      hqr hs hPY hQX hnRX hcard hgraphY hu hδ hi
      hshift with hrow | hnofull
    · exact hrow
    · obtain ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, hgY⟩ := hgraphY
      obtain ⟨u₁, hu₁, b₁, hb₁, c₁, hc₁, hgX⟩ := hgraphX
      have hex : ∀ t, ∃ j, t < r → j < q ∧
          foldWeight Y s₁
            (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
        intro t
        by_cases ht : t < r
        · obtain ⟨j, hj, hw⟩ := hgY t ht
          exact ⟨j, fun _ => ⟨hj, hw⟩⟩
        · exact ⟨0, fun h => absurd h ht⟩
      choose g hg0 using hex
      have hg : ∀ t < r, g t < q ∧
          foldWeight Y s₁
            (((b₀ + q * g t : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 :=
        fun t ht => hg0 t ht
      by_cases hconst : ∀ t < r, ∀ t' < r, g t = g t'
      · have hmass : SquareBatch9A.massLowR X u δ = q :=
          massLowR_eq_q_of_graph_const hp hq hr hpq hpr
            hqr hs hPY hcard hs₁ hb₀ hc₀ (hg 0 hr.pos).1
            (fun t ht => by
              have hw := (hg t ht).2
              rwa [hconst t ht 0 hr.pos] at hw) hu hδ
        rcases exists_comparisonY_or_globalLowR hp hq hr
            hqr hs hPX hnQY hcard hncrossY
            ⟨u₁, hu₁, b₁, hb₁, c₁, hc₁, hgX⟩
            ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, hgY⟩ with
          ⟨y, hy, y', hy', hP, hQeq, hRne⟩ | hglobal
        · by_cases htop : topQ y = topQ y'
          · exact rowX_of_mass_topEq_comparison hp hq hr
              hpq hpr hqr hs hQX hnRX hcard hu hδ hi
              hshift hmass hy hy' hP hQeq hRne htop
          · obtain ⟨x₁, hx₁, hx₁u, hx₁δ⟩ :=
              binX_nonempty_of_graphY hp hq hr hpq hpr hqr
                hs hPY hcard
                ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, hgY⟩ hu hδ
                hshift
            by_cases hx₁i : topP x₁ = i
            · exact ⟨x₁, hx₁, hx₁u, hx₁i, hx₁δ⟩
            · exact rowX_of_occupied_and_fullComparison
                hp hq hr hpq hpr hqr hs hQX hnRX hcard
                hu hδ hi hshift hx₁ hx₁u hx₁δ hx₁i hy hy'
                hP hRne hQeq htop
        · exact rowX_of_globalLowR hp hq hr hpq hqr hs
            hQX hnRX hcard hglobal u hu i hi δ hδ
      · push_neg at hconst
        obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hconst
        have hcardY : Y.card = p ^ 2 * q * r := by
          rw [← hs.card_eq, hcard]
        exact rowX_of_noFull_graph_varying hp hq hr hpq
          hpr hqr hs hPY hQX hnRX hcardY hncrossY hs₁
          hc₀ hb₀ hg ⟨t₁, ht₁, t₂, ht₂, hne⟩ hu₁ hc₁ hb₁
          hgX hnofull u hu i hi δ hδ

/-- **`Y` 行全覆盖（`¬CrossAnchor X`，镜像）**。 -/
theorem rowY_of_not_crossX (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncrossX : ¬ CrossAnchor X)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hmassQ : r < q → ∀ s < p, ∀ b < q,
      SquareBatch9A.massLowQ Y s b = r) :
    ∀ s < p, (∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y) → ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b := by
  classical
  intro s hslt hshift i hi b hb
  rcases lt_trichotomy r q with hrqlt | heq | hqrlt
  · exact rowY_of_lt59 hp hq hr hpq hpr hqr hrqlt hs
      hPY hRY hnRX hnQY hcard hncrossX hgraphX hgraphY
      hslt hb hi hshift (hmassQ hrqlt s hslt b hb)
  · exact absurd heq (Ne.symm hqr)
  · rcases rowY_or_noFullComparisonX hp hq hr hpq hpr
      hqr hs hPX hRY hnQY hcard hgraphX hslt hb hi
      hshift with hrow | hnofull
    · exact hrow
    · obtain ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, hgX⟩ := hgraphX
      obtain ⟨s₁, hs₁, b₁, hb₁, c₁, hc₁, hgY⟩ := hgraphY
      have hex : ∀ j, ∃ t, j < q → t < r ∧
          foldWeight X u₁
            (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
        intro j
        by_cases hj : j < q
        · obtain ⟨t, ht, hw⟩ := hgX j hj
          exact ⟨t, fun _ => ⟨ht, hw⟩⟩
        · exact ⟨0, fun h => absurd h hj⟩
      choose g hg0 using hex
      have hg : ∀ j < q, g j < r ∧
          foldWeight X u₁
            (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
              ((c₀ + r * g j : ℕ) : ZMod (r ^ 2))) = 1 :=
        fun j hj => hg0 j hj
      by_cases hconst : ∀ j < q, ∀ j' < q, g j = g j'
      · have hmass : SquareBatch9A.massLowQ Y s b = r :=
          massLowQ_eq_r_of_graph_const hp hq hr hpq hpr
            hs hPX hcard hu₁ hb₀ hc₀ (hg 0 hq.pos).1
            (fun j hj => by
              have hw := (hg j hj).2
              rwa [hconst j hj 0 hq.pos] at hw) hslt hb
        rcases exists_comparisonX_or_globalLowQ hp hq hr
            hqr hs hPY hnRX hcard hncrossX
            ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, hgX⟩
            ⟨s₁, hs₁, b₁, hb₁, c₁, hc₁, hgY⟩ with
          ⟨x, hx, x', hx', hP, hReq, hQne⟩ | hglobal
        · by_cases htop : topR x = topR x'
          · exact rowY_of_mass_topEq_comparison hp hq hr
              hpq hpr hqr hs hRY hnQY hcard hslt hb hi
              hshift hmass hx hx' hP hReq hQne htop
          · obtain ⟨y₁, hy₁, hy₁s, hy₁b⟩ :=
              binY_nonempty_of_graphX hp hq hr hpq hpr hqr
                hs hPX hcard
                ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, hgX⟩ hslt hb
                hshift
            by_cases hy₁i : topP y₁ = i
            · exact ⟨y₁, hy₁, hy₁s, hy₁i, hy₁b⟩
            · exact rowY_of_occupied_and_fullComparison
                hp hq hr hpq hpr hqr hs hRY hnQY hcard
                hslt hb hi hshift hy₁ hy₁s hy₁b hy₁i hx hx'
                hP hQne hReq htop
        · exact rowY_of_globalLowQ hp hq hr hpr hqr hs
            hRY hnQY hcard hglobal s hslt i hi b hb
      · push_neg at hconst
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := hconst
        exact rowY_of_noFull_graph_varying hp hq hr hpq
          hpr hqr hs hPX hRY hnQY hcard hncrossX hu₁
          hb₀ hc₀ hg ⟨j₁, hj₁, j₂, hj₂, hne⟩ hs₁ hb₁ hc₁
          hgY hnofull s hslt i hi b hb



/-- **周期 + no-cross 锚 ⇒ 常顶单位图（`Y`）**：
9A `exists_unitGraphY_of_periodR` 的常顶加强形。 -/
theorem graphY_const_of_periodR (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)}
    (hnc : NoCrossAnchor S) (hper : PeriodR S) :
    ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∃ j₀ < q, ∀ t < r,
      foldWeight S s (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨y₀, hy₀, hline₀, -⟩ := hnc
  refine ⟨lowP y₀, lowP_lt hp y₀, lowQ y₀, lowQ_lt hq y₀,
    lowR y₀, lowR_lt hr y₀, topQ y₀, topQ_lt hq y₀,
    fun t ht => ?_⟩
  have hz : shiftTopR y₀ t ∈ S := hper y₀ hy₀ t ht
  have hline : ∀ i < p, shiftTopP (shiftTopR y₀ t) i ∈ S := by
    intro i hi
    have heq : shiftTopP (shiftTopR y₀ t) i =
        shiftTopR (shiftTopP y₀ i) t := rfl
    rw [heq]
    exact hper _ (hline₀ i hi) t ht
  have h := (foldWeight_eq_one_iff_line hp hz).mpr hline
  have haddr : (shiftTopR y₀ t).2 =
      (((lowQ y₀ + q * topQ y₀ : ℕ) : ZMod (q ^ 2)),
        ((lowR y₀ + r * t : ℕ) : ZMod (r ^ 2))) :=
    Prod.ext (coordQ_eq_cast y₀) rfl
  rwa [haddr] at h

/-- **周期 + no-cross 锚 ⇒ 常顶单位图（`X`，镜像）**。 -/
theorem graphX_const_of_periodQ (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {S : Finset (Sq p q r)}
    (hnc : NoCrossAnchor S) (hper : PeriodQ S) :
    ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∃ t₀ < r, ∀ j < q,
      foldWeight S u (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  obtain ⟨x₀, hx₀, hline₀, -⟩ := hnc
  refine ⟨lowP x₀, lowP_lt hp x₀, lowQ x₀, lowQ_lt hq x₀,
    lowR x₀, lowR_lt hr x₀, topR x₀, topR_lt hr x₀,
    fun j hj => ?_⟩
  have hz : shiftTopQ x₀ j ∈ S := hper x₀ hx₀ j hj
  have hline : ∀ i < p, shiftTopP (shiftTopQ x₀ j) i ∈ S := by
    intro i hi
    have heq : shiftTopP (shiftTopQ x₀ j) i =
        shiftTopQ (shiftTopP x₀ i) j := rfl
    rw [heq]
    exact hper _ (hline₀ i hi) j hj
  have h := (foldWeight_eq_one_iff_line hp hz).mpr hline
  have haddr : (shiftTopQ x₀ j).2 =
      (((lowQ x₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((lowR x₀ + r * topR x₀ : ℕ) : ZMod (r ^ 2))) :=
    Prod.ext rfl (coordR_eq_cast x₀)
  rwa [haddr] at h

/-- **`X` 行全覆盖（双周期 + `¬CrossAnchor Y`）**：
`PeriodR Y` 常顶图给质量 `massLowR = q`，58B
比较/全局二分（全比较 59B1、顶位相等 §2、全局
纤维饱和），无大小序。 -/
theorem rowX_of_periodQ_periodR_not_crossY (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncY : NoCrossAnchor Y) (hncrossY : ¬ CrossAnchor Y)
    (hperX : PeriodQ X) (hperY : PeriodR Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ u < p, ∀ i < p, ∀ δ < r,
      ∃ x ∈ X, lowP x = u ∧ topP x = i ∧ lowR x = δ := by
  classical
  intro u hu i hi δ hδ
  have hshift : ∀ x ∈ X, lowP x = u → ∀ j < q,
      shiftTopQ x j ∈ X :=
    fun x hx _ j hj => hperX x hx j hj
  obtain ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, j₀, hj₀, hgconst⟩ :=
    graphY_const_of_periodR hp.pos hq.pos hr.pos hncY hperY
  have hmass : SquareBatch9A.massLowR X u δ = q :=
    massLowR_eq_q_of_graph_const hp hq hr hpq hpr hqr hs
      hPY hcard hs₁ hb₀ hc₀ hj₀ hgconst hu hδ
  rcases exists_comparisonY_or_globalLowR hp hq hr hqr hs
      hPX hnQY hcard hncrossY hgraphX hgraphY with
    ⟨y, hy, y', hy', hP, hQeq, hRne⟩ | hglobal
  · by_cases htop : topQ y = topQ y'
    · exact rowX_of_mass_topEq_comparison hp hq hr hpq hpr
        hqr hs hQX hnRX hcard hu hδ hi hshift hmass hy hy'
        hP hQeq hRne htop
    · obtain ⟨x₁, hx₁, hx₁u, hx₁δ⟩ :=
        binX_nonempty_of_graphY hp hq hr hpq hpr hqr hs hPY
          hcard hgraphY hu hδ hshift
      by_cases hx₁i : topP x₁ = i
      · exact ⟨x₁, hx₁, hx₁u, hx₁i, hx₁δ⟩
      · exact rowX_of_occupied_and_fullComparison hp hq hr
          hpq hpr hqr hs hQX hnRX hcard hu hδ hi hshift
          hx₁ hx₁u hx₁δ hx₁i hy hy' hP hRne hQeq htop
  · exact rowX_of_globalLowR hp hq hr hpq hqr hs hQX hnRX
      hcard hglobal u hu i hi δ hδ

/-- **`Y` 行全覆盖（双周期 + `¬CrossAnchor X`，镜像）**。 -/
theorem rowY_of_periodR_periodQ_not_crossX (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncX : NoCrossAnchor X) (hncrossX : ¬ CrossAnchor X)
    (hperX : PeriodQ X) (hperY : PeriodR Y)
    (hgraphX : ∃ u < p, ∃ b₀ < q, ∃ c₀ < r, ∀ j < q,
      ∃ t < r, foldWeight X u
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1)
    (hgraphY : ∃ s < p, ∃ b₀ < q, ∃ c₀ < r, ∀ t < r,
      ∃ j < q, foldWeight Y s
        (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1) :
    ∀ s < p, ∀ i < p, ∀ b < q,
      ∃ y ∈ Y, lowP y = s ∧ topP y = i ∧ lowQ y = b := by
  classical
  intro s hslt i hi b hb
  have hshift : ∀ y ∈ Y, lowP y = s → ∀ t < r,
      shiftTopR y t ∈ Y :=
    fun y hy _ t ht => hperY y hy t ht
  obtain ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, t₀, ht₀, hgconst⟩ :=
    graphX_const_of_periodQ hp.pos hq.pos hr.pos hncX hperX
  have hmass : SquareBatch9A.massLowQ Y s b = r :=
    massLowQ_eq_r_of_graph_const hp hq hr hpq hpr hs hPX
      hcard hu₁ hb₀ hc₀ ht₀ hgconst hslt hb
  rcases exists_comparisonX_or_globalLowQ hp hq hr hqr hs
      hPY hnRX hcard hncrossX hgraphX hgraphY with
    ⟨x, hx, x', hx', hP, hReq, hQne⟩ | hglobal
  · by_cases htop : topR x = topR x'
    · exact rowY_of_mass_topEq_comparison hp hq hr hpq hpr
        hqr hs hRY hnQY hcard hslt hb hi hshift hmass hx hx'
        hP hReq hQne htop
    · obtain ⟨y₁, hy₁, hy₁s, hy₁b⟩ :=
        binY_nonempty_of_graphX hp hq hr hpq hpr hqr hs hPX
          hcard hgraphX hslt hb hshift
      by_cases hy₁i : topP y₁ = i
      · exact ⟨y₁, hy₁, hy₁s, hy₁i, hy₁b⟩
      · exact rowY_of_occupied_and_fullComparison hp hq hr
          hpq hpr hqr hs hRY hnQY hcard hslt hb hi hshift
          hy₁ hy₁s hy₁b hy₁i hx hx' hP hQne hReq htop
  · exact rowY_of_globalLowQ hp hq hr hpr hqr hs hRY hnQY
      hcard hglobal s hslt i hi b hb


/-- **`CrossAnchor Y` 图册分量（`PeriodR Y` +
`¬CrossAnchor X`）**：60B1 `periodQ_X_of_crossAnchorY`
给 `PeriodQ X`，周期 + no-cross 给两岸单位图，
§7 行全覆盖 + 11A shift 行计数饱和给每片图册。
`AtlasCrossPeriodRow11` 交叉分量在此情形真证；
残余为 `CrossY ∧ ¬PeriodR Y` 与双交叉（见文件头）。 -/
theorem atlasY_of_crossY_periodR_not_crossX (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncX : NoCrossAnchor X) (hncY : NoCrossAnchor Y)
    (hcrossY : CrossAnchor Y) (hperY : PeriodR Y)
    (hncrossX : ¬ CrossAnchor X) :
    ∀ s < p, AtlasSliceY Y s := by
  classical
  have hperX : PeriodQ X :=
    periodQ_X_of_crossAnchorY hp hq hr hpq hpr hqr hs
      hLUx hLUy hPX hPY hQX hRY hnRX hnQY hcrossY
  have hgraphX := exists_unitGraphX_of_periodQ hp.pos
    hq.pos hr.pos hncX hperX
  have hgraphY := exists_unitGraphY_of_periodR hp.pos
    hq.pos hr.pos hncY hperY
  obtain ⟨u₁, hu₁, b₀, hb₀, c₀, hc₀, t₀, ht₀, hgconst⟩ :=
    graphX_const_of_periodQ hp.pos hq.pos hr.pos hncX hperX
  have hmassQ : r < q → ∀ s < p, ∀ b < q,
      SquareBatch9A.massLowQ Y s b = r :=
    fun _ s hslt b hb => massLowQ_eq_r_of_graph_const hp
      hq hr hpq hpr hs hPX hcard hu₁ hb₀ hc₀ ht₀ hgconst
      hslt hb
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  intro s hslt
  refine SquareBatch11A.atlasSliceY_of_shiftR_row hp hq hr
    hslt (fun y hy _ t ht => hperY y hy t ht)
    (slice_mass_eq_of_card hp hs.symm hPX hcardY hslt)
    (fun i hi b hb => ?_)
  exact rowY_of_not_crossX hp hq hr hpq hpr hqr hs hPX hPY
    hQX hRY hnRX hnQY hcard hncrossX hgraphX hgraphY
    hmassQ s hslt (fun y hy _ t ht => hperY y hy t ht)
    i hi b hb

/-- **`CrossAnchor X` 图册分量（`PeriodQ X` +
`¬CrossAnchor Y`，镜像）**：消费 60B1
`periodR_Y_of_crossAnchorX`。 -/
theorem atlasX_of_crossX_periodQ_not_crossY (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hLUx : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    (hLUy : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    (hPX : PureTopP X) (hPY : PureTopP Y)
    (hQX : PureTopQ X) (hRY : PureTopR Y)
    (hnRX : ¬ PureTopR X) (hnQY : ¬ PureTopQ Y)
    (hcard : X.card = p ^ 2 * q * r)
    (hncX : NoCrossAnchor X) (hncY : NoCrossAnchor Y)
    (hcrossX : CrossAnchor X) (hperX : PeriodQ X)
    (hncrossY : ¬ CrossAnchor Y) :
    ∀ u < p, AtlasSliceX X u := by
  classical
  have hperY : PeriodR Y :=
    periodR_Y_of_crossAnchorX hp hq hr hpq hpr hqr hs
      hLUx hLUy hPX hPY hQX hRY hnRX hnQY hcrossX
  have hgraphX := exists_unitGraphX_of_periodQ hp.pos
    hq.pos hr.pos hncX hperX
  have hgraphY := exists_unitGraphY_of_periodR hp.pos
    hq.pos hr.pos hncY hperY
  obtain ⟨s₁, hs₁, b₀, hb₀, c₀, hc₀, j₀, hj₀, hgconst⟩ :=
    graphY_const_of_periodR hp.pos hq.pos hr.pos hncY hperY
  have hmassR : q < r → ∀ u < p, ∀ c < r,
      SquareBatch9A.massLowR X u c = q :=
    fun _ u hu c hc => massLowR_eq_q_of_graph_const hp
      hq hr hpq hpr hqr hs hPY hcard hs₁ hb₀ hc₀ hj₀
      hgconst hu hc
  intro u hu
  refine SquareBatch11A.atlasSliceX_of_shiftQ_row hp hq hr
    hu (fun x hx _ j hj => hperX x hx j hj)
    (slice_mass_eq_of_card hp hs hPY hcard hu)
    (fun i hi δ hδ => ?_)
  exact rowX_of_not_crossY hp hq hr hpq hpr hqr hs hPX hPY
    hQX hRY hnRX hnQY hcard hncrossY hgraphX hgraphY
    hmassR u hu (fun x hx _ j hj => hperX x hx j hj)
    i hi δ hδ

/-- **路由真消费**：S3 原本体已由
`graphAtlasUnitlessRow11_proved61` 消去，
`AtlasSupply215` 只剩 `AtlasCrossPeriodRow11` 输入。 -/
theorem example_routing61
    (hCross : SquareBatch11A.AtlasCrossPeriodRow11) :
    SquareBatch5A.AtlasSupply215 :=
  example_routing60 graphAtlasUnitlessRow11_proved61 hCross

#check @rowPhaseSum_diff_const
#check @rowY_of_mass_topEq_comparison
#check @rowX_of_mass_topEq_comparison
#check @massLowQ_eq_r_of_graph_const
#check @massLowR_eq_q_of_graph_const
#check @lowQ_eq_of_noFull_graph_varying
#check @fourier_ne_zero_of_layer
#check @val_add_top_mod
#check @rowY_of_noFull_graph_varying
#check @rowX_of_noFull_graph_varying
#check @graphAtlasUnitlessRow11_proved61
#check @rowX_of_not_crossY
#check @rowY_of_not_crossX
#check @graphY_const_of_periodR
#check @graphX_const_of_periodQ
#check @rowX_of_periodQ_periodR_not_crossY
#check @rowY_of_periodR_periodQ_not_crossX
#check @atlasY_of_crossY_periodR_not_crossX
#check @atlasX_of_crossX_periodQ_not_crossY
#check @example_routing61
#print axioms rowPhaseSum_diff_const
#print axioms rowY_of_mass_topEq_comparison
#print axioms rowX_of_mass_topEq_comparison
#print axioms massLowQ_eq_r_of_graph_const
#print axioms massLowR_eq_q_of_graph_const
#print axioms lowQ_eq_of_noFull_graph_varying
#print axioms fourier_ne_zero_of_layer
#print axioms val_add_top_mod
#print axioms rowY_of_noFull_graph_varying
#print axioms rowX_of_noFull_graph_varying
#print axioms graphAtlasUnitlessRow11_proved61
#print axioms rowX_of_not_crossY
#print axioms rowY_of_not_crossX
#print axioms graphY_const_of_periodR
#print axioms graphX_const_of_periodQ
#print axioms rowX_of_periodQ_periodR_not_crossY
#print axioms rowY_of_periodR_periodQ_not_crossX
#print axioms atlasY_of_crossY_periodR_not_crossX
#print axioms atlasX_of_crossX_periodQ_not_crossY
#print axioms example_routing61

end PaqBRC.SquareBatch61B1
