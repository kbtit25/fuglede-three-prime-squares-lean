module

public import PaqBRC.ThresholdStatement
public import PaqBRC.CRTBridge
public import PaqBRC.PrefixRankNorm

@[expose] public section

/-!
# 反向（铺砌 ⇒ 谱）：可达子结论与外部依赖接口

来源：私稿 `threshold.tex` 引言反向段（Łaba–Londner splitting +
Coven–Meyerowitz 分圆条件 ⇒ 谱）；外部依赖的逐项核对见 `DEPENDENCIES.md`。

输入：现有定义 `IsSpectralPair` / `CRTBox.Tiles` / `CRTBox.PureZero` /
`PrefixRankNorm.PureMark` / `ThresholdTilingSpectral`，以及 `CRTBridge`
的字面循环群桥（本文件只在 CRT 三轴形式内工作，搬运由该桥负责）。

产物（全部真证明，无 sorry、无自定义公理；外部定理只以显式假设参数
出现在条件组装定理中，绝不作公理或 typeclass）：

1. `fourier` 与谱对的 Fourier 零点刻画 `isSpectralPair_iff_fourier`：
   Gram 正交 ⟺ 谱侧差集落在 `X` 的 Fourier 零点集内。
2. 铺砌的 Fourier 分裂 `exists_complement_of_tiles`：补集可取为 Finset、
   两边都铺砌、基数乘积等于群阶，且每个非零频率至少在一个因子上
   Fourier 消失。这是 Coven–Meyerowitz / Łaba–Londner 分圆分裂
   （`Φ_s` 整除两个 mask 多项式之一）的有限群 Fourier 形式。
3. 纯阶分裂 `exists_complement_pureZero_or`：每个轴、每个层级
   `1 ≤ k ≤ 指数`，`PureZero X i k ∨ PureZero T i k`；第三轴版
   `exists_complement_pureMark_or` 与 `PrefixRankNorm.PureMark` 对接。
4. 有限群版 (T1)/(T2) 的精确定义 `FiniteT1` / `FiniteT2`；
   标准谱集构造 `spectralOfFiniteT1T2_proved` 真证明
   `FiniteT1 + FiniteT2 ⇒ 谱`（Łaba 2002 Thm 1.5(i) 的有限群适配，
   不再是外部缺口）；剩下两个未形式化外部输入写成显式 `Prop` 参数
   （`T1NecessaryThreshold`、`T2NecessaryThreshold`），
   条件组装 `thresholdTilingSpectral_of_T1_T2_gaps` 由此得到
   `ThresholdTilingSpectral`。这两个 `Prop` 本身**未证明**，
   是反向剩余缺口的最小签名清单。
5. 两素数终端的 Song–Wang 签名 `SongWangTwoPrime`（仅声明，未证；
   它阻断的是正向终端组装，不是反向）。

下一站：形式化 mask 多项式桥（`FiniteT1`/`FiniteT2` ⟺ Coven–Meyerowitz
(T1)/(T2)）、Coven–Meyerowitz B1（⇒ `T1NecessaryThreshold`）、
splitting 本体（⇒ `T2NecessaryThreshold`）。
-/

namespace PaqBRC.ReverseDirection

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

/-! ## Fourier 和与谱对刻画 -/

/-- `X` 在频率 `y` 处的 Fourier 和（未归一化 mask 变换）。 -/
noncomputable def fourier (X : Finset (ZMod m × ZMod n × ZMod k))
    (y : ZMod m × ZMod n × ZMod k) : ℂ :=
  ∑ x ∈ X, productChar x y

theorem productChar_add_left (x t y : ZMod m × ZMod n × ZMod k) :
    productChar (x + t) y = productChar x y * productChar t y := by
  simp only [productChar, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

private theorem star_stdAddChar_mul {N : ℕ} [NeZero N] (u v : ZMod N) :
    star (ZMod.stdAddChar u) * ZMod.stdAddChar v
      = ZMod.stdAddChar (v - u) := by
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem star_productChar_mul (x y z : ZMod m × ZMod n × ZMod k) :
    star (productChar x y) * productChar x z = productChar x (z - y) := by
  have e1 : x.1 * (z - y).1 = x.1 * z.1 - x.1 * y.1 := by
    show x.1 * (z.1 - y.1) = _; ring
  have e2 : x.2.1 * (z - y).2.1 = x.2.1 * z.2.1 - x.2.1 * y.2.1 := by
    show x.2.1 * (z.2.1 - y.2.1) = _; ring
  have e3 : x.2.2 * (z - y).2.2 = x.2.2 * z.2.2 - x.2.2 * y.2.2 := by
    show x.2.2 * (z.2.2 - y.2.2) = _; ring
  have h1 : ZMod.stdAddChar (x.1 * z.1 - x.1 * y.1)
      = star (ZMod.stdAddChar (x.1 * y.1))
        * ZMod.stdAddChar (x.1 * z.1) :=
    (star_stdAddChar_mul _ _).symm
  have h2 : ZMod.stdAddChar (x.2.1 * z.2.1 - x.2.1 * y.2.1)
      = star (ZMod.stdAddChar (x.2.1 * y.2.1))
        * ZMod.stdAddChar (x.2.1 * z.2.1) :=
    (star_stdAddChar_mul _ _).symm
  have h3 : ZMod.stdAddChar (x.2.2 * z.2.2 - x.2.2 * y.2.2)
      = star (ZMod.stdAddChar (x.2.2 * y.2.2))
        * ZMod.stdAddChar (x.2.2 * z.2.2) :=
    (star_stdAddChar_mul _ _).symm
  simp only [productChar, star_mul, e1, e2, e3, h1, h2, h3]
  ring

/-- Gram 元就是差频率处的 Fourier 和。 -/
theorem gram_eq_fourier (X : Finset (ZMod m × ZMod n × ZMod k))
    (y z : ZMod m × ZMod n × ZMod k) :
    Selector.gram productChar X y z = fourier X (z - y) :=
  Finset.sum_congr rfl fun x _ => star_productChar_mul x y z

/-- 谱对 ⟺ 等势且谱侧两两之差都是 `X` 的 Fourier 零点。
这是 (T1)+(T2) ⇒ 谱构造真正要供给的接口形状。 -/
theorem isSpectralPair_iff_fourier
    {X Y : Finset (ZMod m × ZMod n × ZMod k)} :
    IsSpectralPair X Y ↔
      X.card = Y.card ∧
        ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → fourier X (z - y) = 0 := by
  constructor
  · intro h
    refine ⟨h.card_eq, fun y hy z hz hne => ?_⟩
    rw [← gram_eq_fourier]
    exact h.orthogonal y hy z hz hne
  · intro h
    refine ⟨h.1, fun y hy z hz hne => ?_⟩
    rw [gram_eq_fourier]
    exact h.2 y hy z hz hne

theorem fourier_zero (X : Finset (ZMod m × ZMod n × ZMod k)) :
    fourier X 0 = X.card := by
  simp [fourier, productChar]

/-- 全群在非零频率处 Fourier 消失（平移论证）。 -/
theorem sum_univ_productChar_eq_zero {y : ZMod m × ZMod n × ZMod k}
    (hy : y ≠ 0) : ∑ z, productChar z y = 0 := by
  have hex : ∃ u : ZMod m × ZMod n × ZMod k, productChar u y ≠ 1 := by
    by_cases h1 : y.1 = 0
    · by_cases h2 : y.2.1 = 0
      · have h3 : y.2.2 ≠ 0 := by
          intro h3
          apply hy
          exact Prod.ext h1 (Prod.ext h2 h3)
        refine ⟨(0, 0, 1), ?_⟩
        simp only [productChar, zero_mul, one_mul,
          AddChar.map_zero_eq_one, one_mul, mul_one]
        intro h
        apply h3
        exact ZMod.injective_stdAddChar (a₁ := y.2.2) (a₂ := 0) (by
          rw [h, AddChar.map_zero_eq_one])
      · refine ⟨(0, 1, 0), ?_⟩
        simp only [productChar, zero_mul, one_mul,
          AddChar.map_zero_eq_one, one_mul, mul_one]
        intro h
        apply h2
        exact ZMod.injective_stdAddChar (a₁ := y.2.1) (a₂ := 0) (by
          rw [h, AddChar.map_zero_eq_one])
    · refine ⟨(1, 0, 0), ?_⟩
      simp only [productChar, zero_mul, one_mul,
        AddChar.map_zero_eq_one, mul_one]
      intro h
      apply h1
      exact ZMod.injective_stdAddChar (a₁ := y.1) (a₂ := 0) (by
        rw [h, AddChar.map_zero_eq_one])
  obtain ⟨u, hu⟩ := hex
  have hshift : (∑ z, productChar z y)
      = productChar u y * ∑ z, productChar z y := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight u)
      (fun z => productChar z y)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    show productChar (z + u) y = productChar u y * productChar z y
    rw [productChar_add_left, mul_comm]
  have hzero : (1 - productChar u y) * (∑ z, productChar z y) = 0 := by
    rw [sub_mul, one_mul]
    nth_rewrite 1 [hshift]
    exact sub_self _
  exact (mul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr (Ne.symm hu))

/-! ## 铺砌的 Fourier 分裂 -/

/-- **铺砌因子分裂（有限群版）。** 若 `X` 在三轴群中平移铺砌，则存在
Finset 补集 `T` 使：`T` 也铺砌、`|X|·|T|` 等于群阶，且每个非零频率
`y` 至少满足 `fourier X y = 0` 或 `fourier T y = 0`。

最后一项是分圆分裂的 Fourier 形式：周期铺砌中每个 `Φ_s (s ∣ 群阶,
s > 1)` 至少整除两个 mask 多项式之一。由它还不能直接得到 (T2)
（需要 splitting 本体控制同一素数的不同层级如何分配），见
`DEPENDENCIES.md`。 -/
theorem exists_complement_of_tiles
    {X : Finset (ZMod m × ZMod n × ZMod k)}
    (h : ReflectDigit.Tiles X) :
    ∃ T : Finset (ZMod m × ZMod n × ZMod k),
      ReflectDigit.Tiles T ∧ X.card * T.card = m * n * k ∧
        ∀ y : ZMod m × ZMod n × ZMod k, y ≠ 0 →
          fourier X y = 0 ∨ fourier T y = 0 := by
  classical
  obtain ⟨Tset, hT⟩ := h
  have hbij := ReflectDigit.bijective_sum_of_tiles hT
  refine ⟨Tset.toFinset, ?_, ?_, ?_⟩
  · -- 补集也铺砌：交换因子并把 `↥Tset.toFinset` 换回 `↥Tset`。
    apply ReflectDigit.tiles_of_bijective_sum (T := X)
    let e : Tset.toFinset × X ≃ X × Tset :=
      (Equiv.prodComm _ _).trans
        (Equiv.prodCongr (Equiv.refl X)
          (Equiv.subtypeEquivRight (fun z => Set.mem_toFinset)))
    have hfun : (fun a : Tset.toFinset × X => a.1.val + a.2.val)
        = (fun b : X × Tset => b.1.val + b.2.val) ∘ e := by
      funext a
      simp [e, add_comm]
    rw [hfun]
    exact hbij.comp e.bijective
  · -- 基数乘积 = 群阶。
    calc X.card * Tset.toFinset.card
        = Fintype.card (X × Tset) := by
          rw [Fintype.card_prod, Set.toFinset_card, Fintype.card_coe]
      _ = Fintype.card (ZMod m × ZMod n × ZMod k) :=
          Fintype.card_congr (Equiv.ofBijective _ hbij)
      _ = m * n * k := by
          simp [Fintype.card_prod, ZMod.card, mul_assoc]
  · -- Fourier 分裂：全群和分解为两因子 Fourier 和之积。
    intro y hy
    have hfact : fourier X y * fourier Tset.toFinset y = 0 := by
      have hsum : (∑ z, productChar z y)
          = fourier X y * fourier Tset.toFinset y := by
        calc (∑ z, productChar z y)
            = ∑ a : X × Tset, productChar (a.1.val + a.2.val) y :=
              (Equiv.sum_comp (Equiv.ofBijective _ hbij)
                (fun z => productChar z y)).symm
          _ = ∑ x : X, ∑ t : Tset,
                productChar x.val y * productChar t.val y := by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun t _ =>
                  productChar_add_left x.val t.val y
          _ = fourier X y * fourier Tset.toFinset y := by
              rw [fourier, fourier, Finset.sum_mul_sum,
                ← Finset.sum_coe_sort X
                  (fun x => ∑ t ∈ Tset.toFinset,
                    productChar x y * productChar t y)]
              apply Finset.sum_congr rfl
              intro x _
              rw [← Finset.sum_coe_sort Tset.toFinset
                (fun t => productChar x.val y * productChar t y)]
              exact (Equiv.sum_comp
                (Equiv.subtypeEquivRight (fun z => Set.mem_toFinset))
                (fun t : Tset => productChar x.val y *
                  productChar t.val y)).symm
      rw [← hsum]
      exact sum_univ_productChar_eq_zero hy
    exact mul_eq_zero.mp hfact

/-! ## CRT 三轴特化：基数、纯阶分裂 -/

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- `CRTBox.Tiles` 版补集分裂（与 `ReflectDigit.Tiles` 同形）。 -/
theorem exists_complement_crt {X : Finset (CRTBox.Crt p q r a b c)}
    (h : CRTBox.Tiles X) :
    ∃ T : Finset (CRTBox.Crt p q r a b c),
      CRTBox.Tiles T ∧ X.card * T.card = p ^ a * q ^ b * r ^ c ∧
        ∀ y : CRTBox.Crt p q r a b c, y ≠ 0 →
          fourier X y = 0 ∨ fourier T y = 0 :=
  exists_complement_of_tiles h

/-- 铺砌集基数整除群阶。 -/
theorem card_dvd_of_tiles {X : Finset (CRTBox.Crt p q r a b c)}
    (h : CRTBox.Tiles X) : X.card ∣ p ^ a * q ^ b * r ^ c := by
  obtain ⟨T, -, hcard, -⟩ := exists_complement_crt h
  exact ⟨T.card, hcard.symm⟩

/-- 铺砌集非空（`ThresholdTilingSpectral` 中的非空假设其实冗余）。 -/
theorem nonempty_of_tiles {X : Finset (CRTBox.Crt p q r a b c)}
    (h : CRTBox.Tiles X) : X.Nonempty := by
  obtain ⟨T, -, hcard, -⟩ := exists_complement_crt h
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · rw [h0, zero_mul] at hcard
    have hpos2 : 0 < p ^ a * q ^ b * r ^ c :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (NeZero.pos p) _)
        (pow_pos (NeZero.pos q) _)) (pow_pos (NeZero.pos r) _)
    omega
  · exact Finset.card_pos.mp hpos

/-- 纯频率恒等式：`stdAddChar (x · s^(e-k))` 只依赖 `x.val mod s^k`。 -/
theorem stdAddChar_mul_pow_cast {s e k : ℕ} [NeZero s] (hk : k ≤ e)
    (x : ZMod (s ^ e)) :
    ZMod.stdAddChar (x * ((s ^ (e - k) : ℕ) : ZMod (s ^ e)))
      = ZMod.stdAddChar ((x.val : ℕ) : ZMod (s ^ k)) := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have h1 : x * ((s ^ (e - k) : ℕ) : ZMod (s ^ e))
      = (((x.val * s ^ (e - k) : ℕ) : ℤ) : ZMod (s ^ e)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast
    ring
  have h2 : ((x.val : ℕ) : ZMod (s ^ k))
      = ((x.val : ℤ) : ZMod (s ^ k)) := by
    push_cast
    ring
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hpow : (s : ℂ) ^ e = (s : ℂ) ^ k * (s : ℂ) ^ (e - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  push_cast
  rw [hpow]
  field_simp

private theorem pow_cast_ne_zero {s e k : ℕ} (hs : s.Prime)
    (hk1 : 1 ≤ k) (hk : k ≤ e) :
    ((s ^ (e - k) : ℕ) : ZMod (s ^ e)) ≠ 0 := by
  intro hzero
  have hdvd : s ^ e ∣ s ^ (e - k) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hlt : s ^ (e - k) < s ^ e :=
    pow_lt_pow_right₀ hs.one_lt (by omega)
  have hle : s ^ e ≤ s ^ (e - k) :=
    Nat.le_of_dvd (pow_pos hs.pos _) hdvd
  omega

/-- **纯阶分裂。** 铺砌 `X ⊕ T` 中，每个轴 `i`、每个层级
`1 ≤ k ≤ 轴指数`，纯零点至少落在一边：
`CRTBox.PureZero X i k ∨ CRTBox.PureZero T i k`。
这是 `Φ_{素数^k}` 分裂在三轴上的逐层形式；(T2) 还需要跨轴乘积层级
的同时消失，那正是 splitting 本体要补的。 -/
theorem exists_complement_pureZero_or
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : CRTBox.Tiles X) :
    ∃ T : Finset (CRTBox.Crt p q r a b c),
      CRTBox.Tiles T ∧ X.card * T.card = p ^ a * q ^ b * r ^ c ∧
        ∀ (i : Fin 3) (k : ℕ), 1 ≤ k → k ≤ CRTBox.axes a b c i →
          CRTBox.PureZero X i k ∨ CRTBox.PureZero T i k := by
  obtain ⟨T, hT, hcard, hsplit⟩ := exists_complement_crt h
  refine ⟨T, hT, hcard, fun i k hk1 hk => ?_⟩
  fin_cases i
  · -- p 轴
    simp only [CRTBox.axes] at hk
    have hy : (((p ^ (a - k) : ℕ) : ZMod (p ^ a)), 0, 0)
        ≠ (0 : CRTBox.Crt p q r a b c) := by
      intro hy
      exact pow_cast_ne_zero hp hk1 hk (congrArg Prod.fst hy)
    have hfourier : ∀ Z : Finset (CRTBox.Crt p q r a b c),
        fourier Z (((p ^ (a - k) : ℕ) : ZMod (p ^ a)), 0, 0)
          = ∑ z ∈ Z, ZMod.stdAddChar ((z.1.val : ℕ) : ZMod (p ^ k)) := by
      intro Z
      apply Finset.sum_congr rfl
      intro z _
      simp only [productChar, mul_zero, AddChar.map_zero_eq_one, mul_one]
      exact stdAddChar_mul_pow_cast hk z.1
    rcases hsplit _ hy with hX | hT'
    · left
      rw [CRTBox.pureZero_iff]
      exact (hfourier X).symm.trans hX
    · right
      rw [CRTBox.pureZero_iff]
      exact (hfourier T).symm.trans hT'
  · -- q 轴
    simp only [CRTBox.axes] at hk
    have hy : ((0 : ZMod (p ^ a)), ((q ^ (b - k) : ℕ) : ZMod (q ^ b)), 0)
        ≠ (0 : CRTBox.Crt p q r a b c) := by
      intro hy
      exact pow_cast_ne_zero hq hk1 hk (congrArg (fun z => z.2.1) hy)
    have hfourier : ∀ Z : Finset (CRTBox.Crt p q r a b c),
        fourier Z ((0 : ZMod (p ^ a)),
            ((q ^ (b - k) : ℕ) : ZMod (q ^ b)), 0)
          = ∑ z ∈ Z, ZMod.stdAddChar ((z.2.1.val : ℕ) : ZMod (q ^ k)) := by
      intro Z
      apply Finset.sum_congr rfl
      intro z _
      simp only [productChar, mul_zero, AddChar.map_zero_eq_one, one_mul,
        mul_one]
      exact stdAddChar_mul_pow_cast hk z.2.1
    rcases hsplit _ hy with hX | hT'
    · left
      rw [CRTBox.pureZero_iff]
      exact (hfourier X).symm.trans hX
    · right
      rw [CRTBox.pureZero_iff]
      exact (hfourier T).symm.trans hT'
  · -- r 轴
    simp only [CRTBox.axes] at hk
    have hy : ((0 : ZMod (p ^ a)), (0 : ZMod (q ^ b)),
          ((r ^ (c - k) : ℕ) : ZMod (r ^ c)))
        ≠ (0 : CRTBox.Crt p q r a b c) := by
      intro hy
      exact pow_cast_ne_zero hr hk1 hk (congrArg (fun z => z.2.2) hy)
    have hfourier : ∀ Z : Finset (CRTBox.Crt p q r a b c),
        fourier Z ((0 : ZMod (p ^ a)), (0 : ZMod (q ^ b)),
            ((r ^ (c - k) : ℕ) : ZMod (r ^ c)))
          = ∑ z ∈ Z, ZMod.stdAddChar ((z.2.2.val : ℕ) : ZMod (r ^ k)) := by
      intro Z
      apply Finset.sum_congr rfl
      intro z _
      simp only [productChar, mul_zero, AddChar.map_zero_eq_one, one_mul]
      exact stdAddChar_mul_pow_cast hk z.2.2
    rcases hsplit _ hy with hX | hT'
    · left
      rw [CRTBox.pureZero_iff]
      exact (hfourier X).symm.trans hX
    · right
      rw [CRTBox.pureZero_iff]
      exact (hfourier T).symm.trans hT'

/-- 第三轴 `PureZero` 与 `PrefixRankNorm.PureMark` 是同一条件。 -/
theorem pureZero_two_iff_pureMark (X : Finset (CRTBox.Crt p q r a b c))
    (k : ℕ) :
    CRTBox.PureZero X 2 k ↔
      PrefixRankNorm.PureMark (m := p ^ a) (n := q ^ b) (r := r)
        (B := c) X k := by
  rw [CRTBox.pureZero_iff]
  exact Iff.rfl

/-- 纯阶分裂的第三轴 `PureMark` 形式，与正向侧纯阶表语言对接。 -/
theorem exists_complement_pureMark_or
    {X : Finset (CRTBox.Crt p q r a b c)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : CRTBox.Tiles X) :
    ∃ T : Finset (CRTBox.Crt p q r a b c),
      CRTBox.Tiles T ∧ X.card * T.card = p ^ a * q ^ b * r ^ c ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ c →
          PrefixRankNorm.PureMark (m := p ^ a) (n := q ^ b) (r := r)
              (B := c) X k ∨
            PrefixRankNorm.PureMark (m := p ^ a) (n := q ^ b) (r := r)
              (B := c) T k := by
  obtain ⟨T, hT, hcard, hpure⟩ :=
    exists_complement_pureZero_or hp hq hr h
  refine ⟨T, hT, hcard, fun k hk1 hk => ?_⟩
  have hk' : k ≤ CRTBox.axes a b c 2 := by
    simpa [CRTBox.axes] using hk
  rcases hpure 2 k hk1 hk' with hX | hT'
  · exact Or.inl ((pureZero_two_iff_pureMark X k).mp hX)
  · exact Or.inr ((pureZero_two_iff_pureMark T k).mp hT')

/-! ## 无条件极端情形 -/

/-- 单点集（基数 1）恒为谱集，谱取 `{0}`。 -/
theorem exists_spectralPair_of_card_eq_one
    {X : Finset (ZMod m × ZMod n × ZMod k)} (hX : X.card = 1) :
    ∃ Y : Finset (ZMod m × ZMod n × ZMod k),
      Y.Nonempty ∧ IsSpectralPair X Y := by
  refine ⟨{0}, Finset.singleton_nonempty 0, ?_⟩
  rw [isSpectralPair_iff_fourier]
  refine ⟨by simp [hX], fun y hy z hz hne => ?_⟩
  simp only [Finset.mem_singleton] at hy hz
  exact absurd (hy.trans hz.symm) hne

/-- 全群以自身为谱。 -/
theorem isSpectralPair_univ_univ :
    IsSpectralPair (Finset.univ : Finset (ZMod m × ZMod n × ZMod k))
      Finset.univ := by
  rw [isSpectralPair_iff_fourier]
  refine ⟨rfl, fun y _ z _ hne => ?_⟩
  have hne' : z - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  exact sum_univ_productChar_eq_zero hne'

/-! ## 有限群版 (T1)/(T2) 与反向缺口签名

下面前两个 `Prop` 是反向剩余缺口的最小签名清单，第三个
`SpectralOfFiniteT1T2` 已在下文真证明。它们是**声明**，
不是公理：任何使用都必须把未证者作为显式假设传入（见组装定理），
或在将来真正证明后替换。来源对应（详见 `DEPENDENCIES.md`）：

* `T1NecessaryThreshold`：Coven–Meyerowitz Thm B1 的有限群形式
  （铺砌 ⇒ (T1)），经 mask 多项式桥翻译到 `FiniteT1`。
* `T2NecessaryThreshold`：Łaba–Londner Thm 1.2 + Cor 1.5 第一项
  （门槛下铺砌 ⇒ (T2)），经同一桥翻译到 `FiniteT2`。
  注意门槛三素数情形是 Cor **1.5**，不是 Cor 1.4（后者是更一般的
  `M*` 形状，见 `DEPENDENCIES.md` 核对记录）。
* `SpectralOfFiniteT1T2`：Łaba 2002（J. Lond. Math. Soc. 65,
  Thm 1.5(i)）的 (T1)+(T2) ⇒ 谱构造，有限群形式，下文已证。
  私稿引言把这一步归于「Coven–Meyerowitz implication」，
  严格说 Coven–Meyerowitz 本人只证 (T1)+(T2) ⇒ 铺砌 ℤ。 -/

/-- `X` 在轴 `i` 上的纯零点层级集（`1 ≤ k ≤ 轴指数`）。 -/
noncomputable def pureLevels (X : Finset (CRTBox.Crt p q r a b c))
    (i : Fin 3) : Finset ℕ :=
  letI := Classical.decPred (CRTBox.PureZero X i)
  (Finset.Icc 1 (CRTBox.axes a b c i)).filter (CRTBox.PureZero X i)

/-- 有限群版 (T1)：`|X| = ∏_轴 素数^(该轴纯零点层级数)`。
对应 mask 形式 `|A| = ∏_{s ∈ S_A} Φ_s(1)`，其中 `s = 素数^k`
时 `Φ_s(1) = 素数`；两者等价性是 mask 桥的一部分（未形式化）。 -/
def FiniteT1 (X : Finset (CRTBox.Crt p q r a b c)) : Prop :=
  X.card = ∏ i, (CRTBox.axes p q r i) ^ (pureLevels X i).card

/-- 有限群版 (T2)：若三轴纯零点层级分别为 `α β γ`（`0` 表示该轴
无条件），则一切轴阶恰为 `p^α, q^β, r^γ` 的混合频率都是 `X` 的
Fourier 零点。对应 mask 形式
`Φ_{p^α} , Φ_{q^β} , Φ_{r^γ} ∣ A(X) ⇒ Φ_{p^α q^β r^γ} ∣ A(X)`；
混合频率全消失与分圆整除的等价性是 mask 桥的一部分（未形式化）。
注意结论取「一切同阶频率」强形式：单个本原频率消失不足以
供给谱构造所需的差集零点。 -/
def FiniteT2 (X : Finset (CRTBox.Crt p q r a b c)) : Prop :=
  ∀ α β γ : ℕ, α ≤ a → β ≤ b → γ ≤ c →
    (α = 0 ∨ CRTBox.PureZero X 0 α) →
    (β = 0 ∨ CRTBox.PureZero X 1 β) →
    (γ = 0 ∨ CRTBox.PureZero X 2 γ) →
    ∀ y : CRTBox.Crt p q r a b c,
      addOrderOf y.1 = p ^ α → addOrderOf y.2.1 = q ^ β →
      addOrderOf y.2.2 = r ^ γ → fourier X y = 0

/-- 缺口 1（未证明）：门槛下铺砌 ⇒ `FiniteT1`。
外部来源：Coven–Meyerowitz Thm B1 + mask 桥。 -/
def T1NecessaryThreshold : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    ∀ X : Finset (CRTBox.Crt p q r a b c),
      X.Nonempty → CRTBox.Tiles X → FiniteT1 X

/-- 缺口 2（未证明）：门槛下铺砌 ⇒ `FiniteT2`。
外部来源：Łaba–Londner Thm 1.2 / Cor 1.5（splitting 本体）+ mask 桥。
这是反向最硬的一块；本文件只证了逐层纯分裂
`exists_complement_pureZero_or`，跨轴乘积层级未得。 -/
def T2NecessaryThreshold : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    ∀ X : Finset (CRTBox.Crt p q r a b c),
      X.Nonempty → CRTBox.Tiles X → FiniteT2 X

/-- 接口（下文 `spectralOfFiniteT1T2_proved` 已证）：
`FiniteT1 + FiniteT2` ⇒ 存在谱。外部来源是 Łaba 2002 的
分圆条件 ⇒ 谱构造（标准谱集）；有限群形式在此直接形式化，
谱侧基数由 `FiniteT1` 控制，差集零点由 `FiniteT2` 经
`isSpectralPair_iff_fourier` 供给。 -/
def SpectralOfFiniteT1T2 : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    ∀ X : Finset (CRTBox.Crt p q r a b c),
      X.Nonempty → FiniteT1 X → FiniteT2 X →
      ∃ Y : Finset (CRTBox.Crt p q r a b c),
        Y.Nonempty ∧ IsSpectralPair X Y


/-! ## 标准谱集构造：`FiniteT1 + FiniteT2 ⇒ 谱`（真证明）

这是 Łaba 2002 Thm 1.5(i) 的有限群适配：谱侧取 digit 集
`Y = { (∑_{α∈L_p} ε_α p^(a-α), ∑_{β∈L_q} ε_β q^(b-β),
        ∑_{γ∈L_r} ε_γ r^(c-γ)) : ε_· ∈ [0, 素数) }`，
其中 `L_p` 等是纯零点层级集。`|Y| = |X|` 由 `FiniteT1` 给出；
`Y` 两点之差在每轴上的阶是该轴最高不同 digit 的层级
（或 `0`），故由 `FiniteT2` 差是 `X` 的 Fourier 零点，
再由 `isSpectralPair_iff_fourier` 得谱对。因此缺口 3
`SpectralOfFiniteT1T2` 不是外部依赖，下文直接证明。 -/

/-- 单轴 digit 和的自然数代表 `∑_{α∈L} ε_α s^(e-α)`，`ε_α < s`。 -/
def digitNat {s : ℕ} {L : Finset ℕ} (e : ℕ) (ε : L → Fin s) : ℕ :=
  ∑ α : L, (ε α : ℕ) * s ^ (e - α.val)

/-- 单轴标准谱坐标（`digitNat` 在 `ZMod (s^e)` 中的像）。 -/
def digitSum {s : ℕ} {L : Finset ℕ} (e : ℕ) (ε : L → Fin s) :
    ZMod (s ^ e) :=
  (digitNat e ε : ZMod (s ^ e))

theorem digitNat_lt {s e : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) (ε : L → Fin s) :
    digitNat e ε < s ^ e := by
  calc digitNat e ε
      ≤ ∑ α : L, (s - 1) * s ^ (e - α.val) :=
        Finset.sum_le_sum fun α _ =>
          Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (ε α).isLt)
    _ = ∑ j ∈ Finset.univ.image (fun α : L => e - α.val),
          (s - 1) * s ^ j := by
        rw [Finset.sum_image]
        intro α _ β _ h
        have hα := (hL α.val α.property).2
        have hβ := (hL β.val β.property).2
        change e - α.val = e - β.val at h
        exact Subtype.ext (by omega)
    _ ≤ ∑ j ∈ Finset.range e, (s - 1) * s ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hj
          have hα := hL α.val α.property
          exact Finset.mem_range.mpr (by show e - α.val < e; omega)
        · intro j _ _
          exact Nat.zero_le _
    _ = s ^ e - 1 := by
        rw [← Finset.mul_sum, mul_comm]
        exact geom_sum_mul_of_one_le hs.one_le e
    _ < s ^ e := Nat.sub_lt (pow_pos hs.pos e) one_pos

/-- 两个不同 digit 向量有最高不同层级。 -/
theorem exists_max_differing {s : ℕ} {L : Finset ℕ}
    {ε δ : L → Fin s} (h : ε ≠ δ) :
    ∃ α : L, ε α ≠ δ α ∧ ∀ β : L, α.val < β.val → ε β = δ β := by
  classical
  have hne : (Finset.univ.filter (fun α : L => ε α ≠ δ α)).Nonempty := by
    obtain ⟨α, hα⟩ : ∃ α, ε α ≠ δ α := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩⟩
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image _ (fun α : L => α.val) hne
  refine ⟨α, (Finset.mem_filter.mp hα).2, fun β hβ => ?_⟩
  by_contra hneβ
  have hβmem : β ∈ Finset.univ.filter (fun α : L => ε α ≠ δ α) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ β, hneβ⟩
  have := hmax β hβmem
  omega

/-- 素数不整除两个不同 digit 之差。 -/
theorem prime_not_dvd_fin_sub {s : ℕ} (hs : s.Prime)
    {x y : Fin s} (h : x ≠ y) :
    ¬ (s : ℤ) ∣ ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ) := by
  intro hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hdiffne : ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ) ≠ 0 := by
    intro hd
    apply h
    apply Fin.ext
    have hxy : ((x : ℕ) : ℤ) = ((y : ℕ) : ℤ) := sub_eq_zero.mp hd
    exact_mod_cast hxy
  have htne : t ≠ 0 := fun ht0 => hdiffne (by rw [ht, ht0, mul_zero])
  have hlt : |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)| < (s : ℤ) := by
    have h1 : ((x : ℕ) : ℤ) < s := by exact_mod_cast x.isLt
    have h2 : ((y : ℕ) : ℤ) < s := by exact_mod_cast y.isLt
    have h3 : (0 : ℤ) ≤ ((x : ℕ) : ℤ) := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ ((y : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [abs_lt]
    constructor <;> omega
  have hge : (s : ℤ) ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)| := by
    rw [ht, abs_mul, abs_of_pos (show (0 : ℤ) < s by exact_mod_cast hs.pos)]
    calc (s : ℤ) = (s : ℤ) * 1 := (mul_one _).symm
      _ ≤ (s : ℤ) * |t| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Int.one_le_abs htne
  omega

/-- digit 差的整数展开。 -/
theorem digitNat_sub_eq_sum {s e : ℕ} {L : Finset ℕ}
    (ε δ : L → Fin s) :
    (digitNat e ε : ℤ) - (digitNat e δ : ℤ)
      = ∑ β : L, (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ)) * (s : ℤ) ^ (e - β.val) := by
  rw [digitNat, digitNat]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- digit 展开唯一：`digitNat` 单射（看最高不同层级模 `s^(e-α+1)`）。 -/
theorem digitNat_injective {s e : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) :
    Function.Injective (digitNat (s := s) (L := L) e) := by
  intro ε δ hsum
  by_contra hne
  obtain ⟨α, hαdiff, hαmax⟩ := exists_max_differing hne
  have hcast : ((∑ β : L, (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ))
        * (s : ℤ) ^ (e - β.val) : ℤ) : ZMod (s ^ (e - α.val + 1))) = 0 := by
    rw [← digitNat_sub_eq_sum, hsum, sub_self]
    exact Int.cast_zero
  have hsingle : ((∑ β : L, (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ))
        * (s : ℤ) ^ (e - β.val) : ℤ) : ZMod (s ^ (e - α.val + 1)))
      = (((((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ))
        * (s : ℤ) ^ (e - α.val) : ℤ) : ZMod (s ^ (e - α.val + 1))) := by
    rw [Int.cast_sum]
    apply Finset.sum_eq_single α
    · intro β _ hβα
      rcases lt_trichotomy β.val α.val with hlt | heq | hgt
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        have hαe := (hL α.val α.property).2
        have hβe := (hL β.val β.property).2
        obtain ⟨t, ht⟩ : ∃ t, e - β.val = (e - α.val + 1) + t :=
          ⟨e - β.val - (e - α.val + 1), by omega⟩
        refine ⟨(((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ)) * (s : ℤ) ^ t, ?_⟩
        push_cast
        rw [ht, pow_add]
        ring
      · exact absurd (Subtype.ext heq) hβα
      · have hβeq : ε β = δ β := hαmax β hgt
        simp [hβeq]
    · intro hαmem
      exact absurd (Finset.mem_univ α) hαmem
  rw [hsingle] at hcast
  have hdvd : ((s ^ (e - α.val + 1) : ℕ) : ℤ)
      ∣ (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ)) * (s : ℤ) ^ (e - α.val) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hdvd2 : (s : ℤ) ∣ ((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ) := by
    have hpow : ((s ^ (e - α.val + 1) : ℕ) : ℤ)
        = (s : ℤ) * (s : ℤ) ^ (e - α.val) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hpow] at hdvd
    exact (mul_dvd_mul_iff_right
      (pow_ne_zero _ (show (s : ℤ) ≠ 0 by
        exact_mod_cast hs.pos.ne'))).mp hdvd
  exact prime_not_dvd_fin_sub hs hαdiff hdvd2

theorem digitSum_injective {s e : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) :
    Function.Injective (digitSum (s := s) (L := L) e) := by
  intro ε δ h
  apply digitNat_injective hs hL
  exact Nat.ModEq.eq_of_lt_of_lt
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
    (digitNat_lt hs hL ε) (digitNat_lt hs hL δ)

/-- digit 差在单轴上的阶：最高不同层级 `α` 给出阶 `s^α`，
相同向量给出阶 `1 = s^0`。 -/
theorem digitSum_sub_addOrderOf {s e : ℕ} {L : Finset ℕ} (hs : s.Prime)
    (hL : ∀ α ∈ L, 1 ≤ α ∧ α ≤ e) (ε δ : L → Fin s) :
    ∃ α : ℕ, (α = 0 ∨ α ∈ L) ∧
      addOrderOf (digitSum e ε - digitSum e δ) = s ^ α := by
  by_cases h : ε = δ
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [h, sub_self, pow_zero]
    simp
  obtain ⟨α, hαdiff, hαmax⟩ := exists_max_differing h
  refine ⟨α.val, Or.inr α.property, ?_⟩
  have hα := hL α.val α.property
  have hw : digitSum e ε - digitSum e δ
      = ((((digitNat e ε : ℤ) - (digitNat e δ : ℤ)) : ℤ)
          : ZMod (s ^ e)) := by
    show ((digitNat e ε : ℕ) : ZMod (s ^ e))
        - ((digitNat e δ : ℕ) : ZMod (s ^ e)) = _
    simp only [Int.cast_sub, Int.cast_natCast]
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (pow_pos hs.pos α.val)
  · -- `s^α • w = 0`：每项指数 `α + (e - β) ≥ e` 或系数为零。
    have hform : (s ^ α.val) • (digitSum e ε - digitSum e δ)
        = ((((s : ℤ) ^ α.val
            * ∑ β : L, (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ))
              * (s : ℤ) ^ (e - β.val)) : ℤ) : ZMod (s ^ e)) := by
      rw [hw, nsmul_eq_mul, ← digitNat_sub_eq_sum]
      push_cast
      ring
    rw [hform, ZMod.intCast_zmod_eq_zero_iff_dvd, Finset.mul_sum]
    apply Finset.dvd_sum
    intro β _
    by_cases hβ : β.val ≤ α.val
    · have hβe := (hL β.val β.property).2
      obtain ⟨t, ht⟩ : ∃ t, α.val + (e - β.val) = e + t :=
        ⟨α.val - β.val, by omega⟩
      refine ⟨(((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ)) * (s : ℤ) ^ t, ?_⟩
      push_cast
      have hpow : (s : ℤ) ^ α.val * (s : ℤ) ^ (e - β.val)
          = (s : ℤ) ^ e * (s : ℤ) ^ t := by
        rw [← pow_add, ← pow_add, ht]
      linear_combination
        (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ)) * hpow
    · have hβeq : ε β = δ β := hαmax β (by omega)
      simp [hβeq]
  · intro ℓ hℓ hdvdℓ
    have hℓs : ℓ = s :=
      (Nat.prime_dvd_prime_iff_eq hℓ hs).mp
        (hℓ.prime.dvd_of_dvd_pow hdvdℓ)
    rw [hℓs]
    have hdiv : s ^ α.val / s = s ^ (α.val - 1) := by
      conv_lhs => rw [show α.val = (α.val - 1) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ hs.pos
    rw [hdiv]
    -- `s^(α-1) • w` 等于 `s^(e-1) * (ε_α - δ_α)` 的像，非零。
    have hdvdiff : ((s ^ e : ℕ) : ℤ)
        ∣ (s : ℤ) ^ (α.val - 1)
            * (∑ β : L, (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ))
              * (s : ℤ) ^ (e - β.val))
          - (s : ℤ) ^ (e - 1)
            * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ)) := by
      have hexpand : (s : ℤ) ^ (α.val - 1)
            * (∑ β : L, (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ))
              * (s : ℤ) ^ (e - β.val))
          - (s : ℤ) ^ (e - 1)
            * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ))
        = ∑ β : L, ((s : ℤ) ^ (α.val - 1)
              * ((((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ))
                * (s : ℤ) ^ (e - β.val))
            - if β = α then (s : ℤ) ^ (e - 1)
                * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ)) else 0) := by
        rw [Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_ite_eq' Finset.univ α
          (fun _ => (s : ℤ) ^ (e - 1)
            * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ)))]
        simp
      rw [hexpand]
      apply Finset.dvd_sum
      intro β _
      by_cases hβα : β = α
      · simp only [hβα, ↓reduceIte]
        have hexp : α.val - 1 + (e - α.val) = e - 1 := by omega
        have hpow : (s : ℤ) ^ (α.val - 1) * (s : ℤ) ^ (e - α.val)
            = (s : ℤ) ^ (e - 1) := by
          rw [← pow_add, hexp]
        have hterm : (s : ℤ) ^ (α.val - 1)
              * ((((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ))
                * (s : ℤ) ^ (e - α.val))
            = (s : ℤ) ^ (e - 1)
              * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ)) := by
          linear_combination
            (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ)) * hpow
        rw [hterm, sub_self]
        exact dvd_zero _
      · simp only [hβα, ↓reduceIte, sub_zero]
        have hβe := (hL β.val β.property).2
        rcases lt_or_gt_of_ne
            (fun he : β.val = α.val => hβα (Subtype.ext he)) with hlt | hgt
        · obtain ⟨t, ht⟩ : ∃ t, (α.val - 1) + (e - β.val) = e + t :=
            ⟨α.val - 1 - β.val, by omega⟩
          refine ⟨(((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ)) * (s : ℤ) ^ t, ?_⟩
          push_cast
          have hpow : (s : ℤ) ^ (α.val - 1) * (s : ℤ) ^ (e - β.val)
              = (s : ℤ) ^ e * (s : ℤ) ^ t := by
            rw [← pow_add, ← pow_add, ht]
          linear_combination
            (((ε β : ℕ) : ℤ) - ((δ β : ℕ) : ℤ)) * hpow
        · have hβeq : ε β = δ β := hαmax β hgt
          simp [hβeq]
    have hform : (s ^ (α.val - 1)) • (digitSum e ε - digitSum e δ)
        = ((((s : ℤ) ^ (e - 1)
            * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ))) : ℤ)
            : ZMod (s ^ e)) := by
      have hsub : (s ^ (α.val - 1)) • (digitSum e ε - digitSum e δ)
          - ((((s : ℤ) ^ (e - 1)
              * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ))) : ℤ)
              : ZMod (s ^ e))
          = 0 := by
        rw [hw, nsmul_eq_mul, digitNat_sub_eq_sum]
        have e1 : ((s ^ (α.val - 1) : ℕ) : ZMod (s ^ e))
            = ((((s : ℤ) ^ (α.val - 1)) : ℤ) : ZMod (s ^ e)) := by
          push_cast
          ring
        rw [e1, ← Int.cast_mul, ← Int.cast_sub,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hdvdiff
      exact sub_eq_zero.mp hsub
    rw [hform, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hdvd2 : (s : ℤ) ∣ ((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ) := by
      have hpow : ((s ^ e : ℕ) : ℤ) = (s : ℤ) * (s : ℤ) ^ (e - 1) := by
        push_cast
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow] at hdvd
      have hdvd' : (s : ℤ) ^ (e - 1) * (s : ℤ)
          ∣ (s : ℤ) ^ (e - 1)
            * (((ε α : ℕ) : ℤ) - ((δ α : ℕ) : ℤ)) := by
        convert hdvd using 1
        ring
      exact (mul_dvd_mul_iff_left
        (pow_ne_zero _ (show (s : ℤ) ≠ 0 by
          exact_mod_cast hs.pos.ne'))).mp hdvd'
    exact prime_not_dvd_fin_sub hs hαdiff hdvd2

/-- **缺口 3 已证**：`FiniteT1 + FiniteT2` 给出标准谱集。
注意门槛与素数排序假设在此其实用不上（构造对任意三轴成立），
签名保留与 `ThresholdTilingSpectral` 对齐的形状。 -/
theorem spectralOfFiniteT1T2_proved : SpectralOfFiniteT1T2 := by
  intro p q r a b c _ _ _ hp hq hr _ _ _ _ _ _ X _ hT1 hT2
  classical
  have hLp : ∀ α ∈ pureLevels X 0, 1 ≤ α ∧ α ≤ a := by
    intro α hα
    simp only [pureLevels, Finset.mem_filter, Finset.mem_Icc,
      CRTBox.axes, Matrix.cons_val_zero] at hα
    exact ⟨hα.1.1, hα.1.2⟩
  have hLq : ∀ α ∈ pureLevels X 1, 1 ≤ α ∧ α ≤ b := by
    intro α hα
    simp only [pureLevels, Finset.mem_filter, Finset.mem_Icc,
      CRTBox.axes, Matrix.cons_val_one] at hα
    exact ⟨hα.1.1, hα.1.2⟩
  have hLr : ∀ α ∈ pureLevels X 2, 1 ≤ α ∧ α ≤ c := by
    intro α hα
    simp only [pureLevels, Finset.mem_filter, Finset.mem_Icc,
      CRTBox.axes, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hα
    exact ⟨hα.1.1, hα.1.2⟩
  have hPure0 : ∀ α ∈ pureLevels X 0, CRTBox.PureZero X 0 α :=
    fun α hα => (Finset.mem_filter.mp hα).2
  have hPure1 : ∀ α ∈ pureLevels X 1, CRTBox.PureZero X 1 α :=
    fun α hα => (Finset.mem_filter.mp hα).2
  have hPure2 : ∀ α ∈ pureLevels X 2, CRTBox.PureZero X 2 α :=
    fun α hα => (Finset.mem_filter.mp hα).2
  let Y : Finset (CRTBox.Crt p q r a b c) := Finset.univ.image
    (fun ε : (pureLevels X 0 → Fin p) × (pureLevels X 1 → Fin q)
        × (pureLevels X 2 → Fin r) =>
      (digitSum a ε.1, digitSum b ε.2.1, digitSum c ε.2.2))
  have hYinj : Function.Injective
      (fun ε : (pureLevels X 0 → Fin p) × (pureLevels X 1 → Fin q)
          × (pureLevels X 2 → Fin r) =>
        (digitSum a ε.1, digitSum b ε.2.1, digitSum c ε.2.2)) := by
    intro ε δ h
    have h1 : digitSum a ε.1 = digitSum a δ.1 := congrArg Prod.fst h
    have h2 : digitSum b ε.2.1 = digitSum b δ.2.1 :=
      congrArg (fun z => z.2.1) h
    have h3 : digitSum c ε.2.2 = digitSum c δ.2.2 :=
      congrArg (fun z => z.2.2) h
    exact Prod.ext (digitSum_injective hp hLp h1)
      (Prod.ext (digitSum_injective hq hLq h2)
        (digitSum_injective hr hLr h3))
  refine ⟨Y, Finset.Nonempty.image Finset.univ_nonempty _, ?_⟩
  rw [isSpectralPair_iff_fourier]
  constructor
  · have hcardY : Y.card
        = p ^ (pureLevels X 0).card * q ^ (pureLevels X 1).card
          * r ^ (pureLevels X 2).card := by
      rw [Finset.card_image_of_injective _ hYinj, Finset.card_univ]
      simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, mul_assoc]
    rw [hcardY, hT1, Fin.prod_univ_three]
    simp [CRTBox.axes, mul_assoc]
  · intro y hy z hz _
    obtain ⟨ε, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨α, hα, hoα⟩ := digitSum_sub_addOrderOf hp hLp δ.1 ε.1
    obtain ⟨β, hβ, hoβ⟩ := digitSum_sub_addOrderOf hq hLq δ.2.1 ε.2.1
    obtain ⟨γ, hγ, hoγ⟩ := digitSum_sub_addOrderOf hr hLr δ.2.2 ε.2.2
    apply hT2 α β γ
    · rcases hα with rfl | hαmem
      · exact Nat.zero_le a
      · exact (hLp α hαmem).2
    · rcases hβ with rfl | hβmem
      · exact Nat.zero_le b
      · exact (hLq β hβmem).2
    · rcases hγ with rfl | hγmem
      · exact Nat.zero_le c
      · exact (hLr γ hγmem).2
    · rcases hα with rfl | hαmem
      · exact Or.inl rfl
      · exact Or.inr (hPure0 α hαmem)
    · rcases hβ with rfl | hβmem
      · exact Or.inl rfl
      · exact Or.inr (hPure1 β hβmem)
    · rcases hγ with rfl | hγmem
      · exact Or.inl rfl
      · exact Or.inr (hPure2 γ hγmem)
    · exact hoα
    · exact hoβ
    · exact hoγ

/-- **反向条件组装（真证明）。** 三个输入 `Prop` 一旦供给，
`ThresholdTilingSpectral` 立即成立；组装本身无额外数学内容。
其中第三个输入已证，见两缺口版
`thresholdTilingSpectral_of_T1_T2_gaps`。
不得把本定理读作反向已形式化。 -/
theorem thresholdTilingSpectral_of_finiteT1T2_gaps
    (hT1 : T1NecessaryThreshold) (hT2 : T2NecessaryThreshold)
    (hSpec : SpectralOfFiniteT1T2) : ThresholdTilingSpectral := by
  intro p q r a b c _ _ _ hp hq hr hpq hqr ha hb hc hthr X hX hTiles
  exact hSpec p q r a b c hp hq hr hpq hqr ha hb hc hthr X hX
    (hT1 p q r a b c hp hq hr hpq hqr ha hb hc hthr X hX hTiles)
    (hT2 p q r a b c hp hq hr hpq hqr ha hb hc hthr X hX hTiles)

/-- **反向条件组装（两缺口版，真证明）。** 因
`spectralOfFiniteT1T2_proved` 已证，反向只剩两个外部缺口：
`T1NecessaryThreshold`（Coven–Meyerowitz B1 + mask 桥）与
`T2NecessaryThreshold`（Łaba–Londner splitting + mask 桥）。
不得把本定理读作反向已形式化。 -/
theorem thresholdTilingSpectral_of_T1_T2_gaps
    (hT1 : T1NecessaryThreshold) (hT2 : T2NecessaryThreshold) :
    ThresholdTilingSpectral :=
  thresholdTilingSpectral_of_finiteT1T2_gaps hT1 hT2
    spectralOfFiniteT1T2_proved

/-- 两素数终端签名（仅声明，未证明）：Song–Wang
arXiv:2611.38476v1 的谱 ⇒ 铺砌，字面循环群形式。
它在私稿中用于正向的两素数终端，不参与反向组装；
阻断的是正向顶层组装的终端分支。经 `CRTBridge` 搬运到
三轴形式是接线工作，不是新数学。 -/
def SongWangTwoPrime : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q],
    p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ X Y : Finset (ZMod (p ^ a * q ^ b)),
      X.Nonempty → Y.Nonempty →
      CRTBridge.IsCyclicSpectralPair X Y →
      ReflectDigit.Tiles X ∧ ReflectDigit.Tiles Y

#check @fourier
#check @gram_eq_fourier
#check @isSpectralPair_iff_fourier
#check @sum_univ_productChar_eq_zero
#check @exists_complement_of_tiles
#check @exists_complement_crt
#check @card_dvd_of_tiles
#check @nonempty_of_tiles
#check @stdAddChar_mul_pow_cast
#check @exists_complement_pureZero_or
#check @pureZero_two_iff_pureMark
#check @exists_complement_pureMark_or
#check @exists_spectralPair_of_card_eq_one
#check @isSpectralPair_univ_univ
#check @FiniteT1
#check @FiniteT2
#check @T1NecessaryThreshold
#check @T2NecessaryThreshold
#check @SpectralOfFiniteT1T2
#check @digitNat_lt
#check @digitNat_injective
#check @digitSum_injective
#check @digitSum_sub_addOrderOf
#check @spectralOfFiniteT1T2_proved
#check @thresholdTilingSpectral_of_finiteT1T2_gaps
#check @thresholdTilingSpectral_of_T1_T2_gaps
#check @SongWangTwoPrime

#print axioms gram_eq_fourier
#print axioms isSpectralPair_iff_fourier
#print axioms sum_univ_productChar_eq_zero
#print axioms exists_complement_of_tiles
#print axioms exists_complement_crt
#print axioms card_dvd_of_tiles
#print axioms nonempty_of_tiles
#print axioms stdAddChar_mul_pow_cast
#print axioms exists_complement_pureZero_or
#print axioms pureZero_two_iff_pureMark
#print axioms exists_complement_pureMark_or
#print axioms exists_spectralPair_of_card_eq_one
#print axioms isSpectralPair_univ_univ
#print axioms digitNat_lt
#print axioms digitNat_injective
#print axioms digitSum_injective
#print axioms digitSum_sub_addOrderOf
#print axioms spectralOfFiniteT1T2_proved
#print axioms thresholdTilingSpectral_of_finiteT1T2_gaps
#print axioms thresholdTilingSpectral_of_T1_T2_gaps

attribute [deprecated "旧 FiniteT2 不可满足，空真，改用 FiniteT2' / exists_spectralPair_of_finiteT1_finiteT2'" (since := "2026-12-19")] spectralOfFiniteT1T2_proved
attribute [deprecated "旧 FiniteT2 不可满足，空真，改用 FiniteT2' / exists_spectralPair_of_finiteT1_finiteT2'" (since := "2026-12-19")] FiniteT2
attribute [deprecated "旧 FiniteT2 不可满足，空真，改用 FiniteT2' / exists_spectralPair_of_finiteT1_finiteT2'" (since := "2026-12-19")] T2NecessaryThreshold

end PaqBRC.ReverseDirection
