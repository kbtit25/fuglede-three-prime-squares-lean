module

public import PaqBRC.SquareBatch11A

@[expose] public section

/-!
# 三平方支线第十二批 A 路：note-215 S2 单 B 顶支合并算子

纸稿：`note-215.md` 文末 dependency-removal 补证（GPT 2026-12-20
修订版）单顶位支。分支图第十一批剩余最小卡点
`WrongUnarySingleTop215`（`SquareBatch11A`）：错误一元片
全单位同 `B` 顶（镜像同 `C` 顶）+ 已证求和 `λ` 均匀输入
⇒ 该片无单位。

## 本批结果：S2 核销（`WrongUnarySingleTop215` 无条件证明）

按 GPT 补证形式化，`p = A`、`q = B`、`r = C`：

1. **去行相位 + 平方根权重不交叠单位行压缩的范数步**
   （`lamPrimeX_le_one_of_singleTopY`，镜像
   `lamPrimeY_le_one_of_singleTopX`）：源片 `ν_s` 精确 `B`
   坐标固定为 `β₀` 时，合并权重
   `λ'(c,t) = ∑_b lamX X u b c t = ∑_β μ_u(β, ↑(c+rt))`
   满足 `λ' ≤ 1`。形式化走等价的 Bessel 形：数据行
   `χ(x, ·)`（`x` 在合并类内）在源片上以单位模行因子
   去掉固定源 `B` 指标的相位后同向，合并行范数平方
   `= λ'`（计数形：合并类点数 `≤ p`，`λ' = 点数 / p`），
   故 `λ' ≤ 1`，无新增谱/秩假设。抽象 Bessel 步单列
   `bessel_gram_le`（Gram `= N·δ` ⇒ 系数平方和
   `≤ N·‖w‖²`）。
2. **分数质量不冒单位**
   （`exists_unit_of_lamPrimeX_eq_one`，镜像 `Y`）：
   `λ' = 1` 的合并类必含真实旧单位；否则每 bin 分数项
   `G_b(t)` 使 `λ' = ∑_b q·G_b(t)`、`p·G_b(t) = k_b ∈ ℕ`，
   得 `p = q·∑k_b`，与 `p ≠ q` 不同素数矛盾
   （纸稿 `A = B∑k_i`）。
3. **真实旧单位鸽巢**（`false_of_lamPrimeX_cycle`，镜像
   `Y`）：旧单位使 `λ'` 在其 `C` 低位取 `1`，求和均匀
   （11A 已证输入）给整条 `C` 顶周期全 `1`，每顶位一
   真实旧单位；两单位 `B` 低位不同则片落入两十字交
   ⇒ `C` 低一元，与 cap `n = qr > q²` 矛盾
   （`not_lowR_unary_of_mass`）；故同 `B` 低位，
   `r > q` 鸽巢同 `B` 顶，得被排除的纯 `C` 顶比较。
4. 组装 `wrongUnarySingleTop215_proved :
   WrongUnarySingleTop215`，经 11A
   `wrongUnaryLambda215_of_singleTop` 亦得
   `wrongUnaryLambda215_proved : WrongUnaryLambda215`。

含真调用例（含 `p = 2`）：全集合并权重
`lamPrimeX/lamPrimeY` 计算 + 分数质量算术核心。
-/

namespace PaqBRC.SquareBatch12A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch6A PaqBRC.SquareBatch7A PaqBRC.SquareBatch8A
  PaqBRC.SquareBatch9A PaqBRC.SquareBatch10A PaqBRC.SquareBatch11A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 合并权重 `λ'` 与抽象 Bessel 步 -/

/-- 合并权重（忘全部 `B` 地址、只留精确 `C`，纸稿
dependency-removal 单顶位支的 `λ'_u`）：
`lamPrimeX S u c t = ∑_b lamX S u b c t
= ∑_β μ_u(β, ↑(c+rt))`。 -/
def lamPrimeX (S : Finset (Sq p q r)) (u c t : ℕ) : ℚ :=
  ∑ b ∈ range q, lamX S u b c t

/-- 合并权重镜像（忘全部 `C` 地址、只留精确 `B`）。 -/
def lamPrimeY (S : Finset (Sq p q r)) (s b j : ℕ) : ℚ :=
  ∑ c ∈ range r, lamY S s b c j

/-- **抽象 Bessel 步（合并算子范数核心）**：行族 `v i`
Gram 为 `N·δ`（`N > 0`）⇒ 对任意 `w`，
`∑_i ‖∑_k conj(v i k)·w k‖² ≤ N·∑_k ‖w k‖²`。
即归一化行族标准正交、压缩算子范数 `≤ 1`。 -/
theorem bessel_gram_le {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : Finset ι) (v : ι → κ → ℂ) (w : κ → ℂ) {N : ℝ}
    (hN : 0 < N)
    (hgram : ∀ i ∈ s, ∀ j ∈ s,
      ∑ k : κ, (starRingEnd ℂ) (v i k) * v j k =
        if i = j then (N : ℂ) else 0) :
    ∑ i ∈ s, ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ ^ 2 ≤
      N * ∑ k : κ, ‖w k‖ ^ 2 := by
  classical
  set a : ℝ := (Real.sqrt N)⁻¹ with ha
  have ha_pos : 0 < a :=
    inv_pos.mpr (Real.sqrt_pos.mpr hN)
  have ha_sq : a ^ 2 = N⁻¹ := by
    rw [ha, inv_pow, Real.sq_sqrt hN.le]
  let V : s → EuclideanSpace ℂ κ :=
    fun i => WithLp.toLp 2 (fun k => (a : ℂ) * v i.1 k)
  let W : EuclideanSpace ℂ κ := WithLp.toLp 2 w
  have horth : Orthonormal ℂ V := by
    rw [orthonormal_iff_ite]
    intro i j
    have hterm : ∀ k : κ, inner ℂ (V i k) (V j k) =
        ((a ^ 2 : ℝ) : ℂ) *
          ((starRingEnd ℂ) (v i.1 k) * v j.1 k) := by
      intro k
      show inner ℂ ((a : ℂ) * v i.1 k) ((a : ℂ) * v j.1 k) = _
      rw [RCLike.inner_apply]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rw [PiLp.inner_apply,
      Finset.sum_congr rfl (fun k _ => hterm k),
      ← Finset.mul_sum, hgram i.1 i.2 j.1 j.2]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      have : ((a ^ 2 : ℝ) : ℂ) * (N : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ha_sq, inv_mul_cancel₀ hN.ne']
        exact Complex.ofReal_one
      exact this
    · have hij' : i.1 ≠ j.1 :=
        fun h => hij (Subtype.ext h)
      rw [if_neg hij', if_neg hij, mul_zero]
  have hb := horth.sum_inner_products_le (s := Finset.univ) W
  have hinner : ∀ i : s, inner ℂ (V i) W =
      (a : ℂ) * ∑ k : κ, (starRingEnd ℂ) (v i.1 k) * w k := by
    intro i
    rw [PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    show inner ℂ ((a : ℂ) * v i.1 k) (w k) = _
    rw [RCLike.inner_apply]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have hnormW : ‖W‖ ^ 2 = ∑ k : κ, ‖w k‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  rw [hnormW] at hb
  have hsum_eq : ∑ i ∈ s,
        ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ ^ 2 =
      N * ∑ i : s, ‖inner ℂ (V i) W‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort s
      (fun i => ‖∑ k : κ, (starRingEnd ℂ) (v i k) * w k‖ ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hinner i, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha_pos, mul_pow,
      ha_sq, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left hb hN.le

/-- 单位模复数的共轭乘自身为 `1`。 -/
theorem conj_mul_self_eq_one_of_norm_eq_one {z : ℂ}
    (hz : ‖z‖ = 1) : (starRingEnd ℂ) z * z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- 标准加性字符取值单位模。 -/
theorem norm_stdAddChar {n : ℕ} [NeZero n] (z : ZMod n) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

theorem productChar_comm12 (x y : Sq p q r) :
    productChar x y = productChar y x := by
  unfold productChar
  rw [mul_comm x.1 y.1, mul_comm x.2.1 y.2.1,
    mul_comm x.2.2 y.2.2]

/-! ## 1. 合并算子范数：`λ' ≤ 1`（去行相位 + Bessel） -/

/-- **单 `B` 顶合并界（`X` 侧）**：源片 `Y_s` 精确 `B`
坐标固定（单顶位）、片基数 `pqr` ⇒ 合并权重
`λ'(u,c,t) ≤ 1`。纸稿 norm step：固定源 `B` 指标的
`B` 字符是单位模行因子，去相位后同精确 `C` 类的行
同向，平方根权重不交叠压缩的合并行范数平方 `= λ'`；
此处以等价 Bessel 计数形实现（合并类点数 `≤ p`）。 -/
theorem lamPrimeX_le_one_of_singleTopY {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hYcard : Y.card = p ^ 2 * q * r)
    {s b₀ j₀ : ℕ}
    (hslice : (Y.filter fun y => lowP y = s).card = p * q * r)
    (hsupp : ∀ y ∈ Y, lowP y = s →
      y.2.1 = ((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)))
    {u c t : ℕ} (hu : u < p) (hc : c < r) (ht : t < r) :
    lamPrimeX X u c t ≤ 1 := by
  classical
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le u) hu
  have hq : 0 < q := NeZero.pos q
  have hr : 0 < r := NeZero.pos r
  set γ : ZMod (r ^ 2) := ((c + r * t : ℕ) : ZMod (r ^ 2)) with hγ
  set β₀ : ZMod (q ^ 2) := ((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)) with hβ₀
  set Sclass : Finset (Sq p q r) :=
    X.filter fun x => lowP x = u ∧ x.2.2 = γ with hSclass
  -- `λ'` 的计数形：合并类点数除以 `p`
  have hcount : lamPrimeX X u c t = (Sclass.card : ℚ) / p := by
    have hnat : ∑ b ∈ range q, ∑ j ∈ range q,
          foldCount X u (((b + q * j : ℕ) : ZMod (q ^ 2)), γ) =
        Sclass.card := by
      rw [← sum_zmod_sq (fun β => foldCount X u (β, γ)),
        hSclass, card_eq_sum_card_fiberwise
          (s := X.filter fun x => lowP x = u ∧ x.2.2 = γ)
          (t := (univ : Finset (ZMod (q ^ 2))))
          (f := fun x => x.2.1) (fun x _ => mem_univ x.2.1)]
      apply Finset.sum_congr rfl
      intro β _
      unfold foldCount
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hxX, hxu, hx2⟩
        exact ⟨⟨hxX, hxu, congrArg Prod.snd hx2⟩,
          congrArg Prod.fst hx2⟩
      · rintro ⟨⟨hxX, hxu, hxγ⟩, hxβ⟩
        exact ⟨hxX, hxu, Prod.ext hxβ hxγ⟩
    unfold lamPrimeX lamX foldWeight
    rw [Finset.sum_congr rfl (fun b _ => (Finset.sum_div (range q) _ (p : ℚ)).symm),
      ← Finset.sum_div]
    congr 1
    have hcast : (∑ b ∈ range q, ∑ j ∈ range q,
          (foldCount X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℚ)) =
        ((∑ b ∈ range q, ∑ j ∈ range q,
          foldCount X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Nat.cast_sum]
    rw [hcast]
    congr 1
  -- Bessel：合并类点数 `≤ p`
  have hcard_le : Sclass.card ≤ p := by
    set w : Y → ℂ := fun y =>
      if lowP y.1 = s then
        ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1.1) *
          ZMod.stdAddChar (γ * y.1.2.2)
      else 0 with hw
    have hYpos : (0 : ℝ) < Y.card := by
      rw [hYcard]
      positivity
    have hgram : ∀ x ∈ Sclass, ∀ x' ∈ Sclass,
        ∑ y : Y, (starRingEnd ℂ) (productChar x y.1) *
            productChar x' y.1 =
          if x = x' then (Y.card : ℂ) else 0 := by
      intro x hx x' hx'
      have hxX : x ∈ X := (mem_filter.mp hx).1
      have hx'X : x' ∈ X := (mem_filter.mp hx').1
      rw [Finset.sum_coe_sort Y
        (fun y => (starRingEnd ℂ) (productChar x y) *
          productChar x' y)]
      by_cases hxx' : x = x'
      · subst hxx'
        rw [if_pos rfl,
          Finset.sum_congr rfl (fun y _ =>
            conj_mul_self_eq_one_of_norm_eq_one
              (productChar_norm x y)),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      · rw [if_neg hxx']
        have horth := hs.symm.orthogonal x hxX x' hx'X hxx'
        unfold Selector.gram at horth
        rw [← horth]
        apply Finset.sum_congr rfl
        intro y _
        rw [productChar_comm12 y x, productChar_comm12 y x']
        rfl
    have hb := bessel_gram_le Sclass
      (fun x (y : Y) => productChar x y.1) w hYpos hgram
    -- 去相位：每行内积为片基数乘单位模相位
    have hterm : ∀ x ∈ Sclass, ∀ y ∈ Y,
        (starRingEnd ℂ) (productChar x y) *
            (if lowP y = s then
              ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1) *
                ZMod.stdAddChar (γ * y.2.2)
            else 0) =
          if lowP y = s then
            (starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s)) *
              (starRingEnd ℂ) (ZMod.stdAddChar (x.2.1 * β₀))
          else 0 := by
      intro x hx y hy
      obtain ⟨-, hxu, hxγ⟩ := mem_filter.mp hx
      by_cases hys : lowP y = s
      · rw [if_pos hys, if_pos hys]
        have hyβ : y.2.1 = β₀ := hsupp y hy hys
        have hx1 : x.1 = (u : ZMod (p ^ 2)) +
            ((p * topP x : ℕ) : ZMod (p ^ 2)) := by
          rw [coordP_eq_cast x, hxu]
          push_cast
          ring
        have hA : ZMod.stdAddChar (x.1 * y.1) =
            ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1) *
              (ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) := by
          rw [hx1, add_mul, AddChar.map_add_eq_mul]
          congr 1
          rw [stdAddChar_top_mul p (topP x) y.1,
            show y.1.val % p = s from hys]
        have hC : ZMod.stdAddChar (x.2.2 * y.2.2) =
            ZMod.stdAddChar (γ * y.2.2) := by rw [hxγ]
        unfold productChar
        rw [hA, hC, hyβ]
        simp only [map_mul]
        have hAu := conj_mul_self_eq_one_of_norm_eq_one
          (norm_stdAddChar ((u : ZMod (p ^ 2)) * y.1))
        have hCu := conj_mul_self_eq_one_of_norm_eq_one
          (norm_stdAddChar (γ * y.2.2))
        calc (starRingEnd ℂ)
                (ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1)) *
              (starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s)) *
              (starRingEnd ℂ) (ZMod.stdAddChar (x.2.1 * β₀)) *
              (starRingEnd ℂ) (ZMod.stdAddChar (γ * y.2.2)) *
              (ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1) *
                ZMod.stdAddChar (γ * y.2.2))
            = ((starRingEnd ℂ)
                  ((ZMod.stdAddChar (1 : ZMod p)) ^
                    (topP x * s)) *
                (starRingEnd ℂ)
                  (ZMod.stdAddChar (x.2.1 * β₀))) *
              (((starRingEnd ℂ)
                  (ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1)) *
                ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1)) *
              ((starRingEnd ℂ) (ZMod.stdAddChar (γ * y.2.2)) *
                ZMod.stdAddChar (γ * y.2.2))) := by ring
          _ = (starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s)) *
              (starRingEnd ℂ)
                (ZMod.stdAddChar (x.2.1 * β₀)) := by
              rw [hAu, hCu]
              ring
      · rw [if_neg hys, if_neg hys, mul_zero]
    have hrow : ∀ x ∈ Sclass,
        ‖∑ y : Y, (starRingEnd ℂ) (productChar x y.1) *
            w y‖ ^ 2 = ((p * q * r : ℕ) : ℝ) ^ 2 := by
      intro x hx
      have hsum : ∑ y : Y, (starRingEnd ℂ)
            (productChar x y.1) * w y =
          ((p * q * r : ℕ) : ℂ) *
            ((starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s)) *
              (starRingEnd ℂ)
                (ZMod.stdAddChar (x.2.1 * β₀))) := by
        rw [Finset.sum_coe_sort Y
          (fun y => (starRingEnd ℂ) (productChar x y) *
            (if lowP y = s then
              ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1) *
                ZMod.stdAddChar (γ * y.2.2)
            else 0)),
          Finset.sum_congr rfl (fun y hy => hterm x hx y hy),
          ← Finset.sum_filter, Finset.sum_const, hslice,
          nsmul_eq_mul]
      rw [hsum, norm_mul, Complex.norm_natCast]
      have hφ : ‖(starRingEnd ℂ)
            ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s)) *
          (starRingEnd ℂ)
            (ZMod.stdAddChar (x.2.1 * β₀))‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, Complex.norm_conj,
          norm_pow, norm_stdAddChar, norm_stdAddChar]
        norm_num
      rw [hφ, mul_one]
    have hwnorm : ∑ y : Y, ‖w y‖ ^ 2 =
        ((p * q * r : ℕ) : ℝ) := by
      rw [Finset.sum_coe_sort Y (fun y => ‖(if lowP y = s then
          ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1) *
            ZMod.stdAddChar (γ * y.2.2)
        else 0)‖ ^ 2)]
      have hterm' : ∀ y ∈ Y, ‖(if lowP y = s then
            ZMod.stdAddChar ((u : ZMod (p ^ 2)) * y.1) *
              ZMod.stdAddChar (γ * y.2.2)
          else 0)‖ ^ 2 =
          if lowP y = s then (1 : ℝ) else 0 := by
        intro y _
        by_cases hys : lowP y = s
        · rw [if_pos hys, if_pos hys, norm_mul,
            norm_stdAddChar, norm_stdAddChar]
          norm_num
        · rw [if_neg hys, if_neg hys]
          simp
      rw [Finset.sum_congr rfl hterm', ← Finset.sum_filter,
        Finset.sum_const, hslice, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const,
      nsmul_eq_mul, hwnorm, hYcard] at hb
    have hApos : (0 : ℝ) < ((p * q * r : ℕ) : ℝ) := by
      positivity
    have hb' : (Sclass.card : ℝ) *
          ((p * q * r : ℕ) : ℝ) ^ 2 ≤
        (p : ℝ) * ((p * q * r : ℕ) : ℝ) ^ 2 := by
      have := hb
      push_cast at this ⊢
      nlinarith [this]
    have hle := le_of_mul_le_mul_right hb'
      (pow_pos hApos 2)
    exact_mod_cast hle
  rw [hcount, div_le_one (by exact_mod_cast hp : (0 : ℚ) < p)]
  exact_mod_cast hcard_le

/-- **单 `C` 顶合并界（`Y` 侧镜像）**：源片 `X_u` 精确
`C` 坐标固定、片基数 `pqr` ⇒ `lamPrimeY Y s b j ≤ 1`。 -/
theorem lamPrimeY_le_one_of_singleTopX {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hXcard : X.card = p ^ 2 * q * r)
    {u c₀ t₀ : ℕ}
    (hslice : (X.filter fun x => lowP x = u).card = p * q * r)
    (hsupp : ∀ x ∈ X, lowP x = u →
      x.2.2 = ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2)))
    {s b j : ℕ} (hslt : s < p) (_hb : b < q) (_hj : j < q) :
    lamPrimeY Y s b j ≤ 1 := by
  classical
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le s) hslt
  have hq : 0 < q := NeZero.pos q
  have hr : 0 < r := NeZero.pos r
  set β : ZMod (q ^ 2) := ((b + q * j : ℕ) : ZMod (q ^ 2)) with hβ
  set γ₀ : ZMod (r ^ 2) := ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2)) with hγ₀
  set Sclass : Finset (Sq p q r) :=
    Y.filter fun y => lowP y = s ∧ y.2.1 = β with hSclass
  have hcount : lamPrimeY Y s b j = (Sclass.card : ℚ) / p := by
    have hnat : ∑ c ∈ range r, ∑ t ∈ range r,
          foldCount Y s (β, ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        Sclass.card := by
      rw [← sum_zmod_sq (fun γ => foldCount Y s (β, γ)),
        hSclass, card_eq_sum_card_fiberwise
          (s := Y.filter fun y => lowP y = s ∧ y.2.1 = β)
          (t := (univ : Finset (ZMod (r ^ 2))))
          (f := fun y => y.2.2) (fun y _ => mem_univ y.2.2)]
      apply Finset.sum_congr rfl
      intro γ _
      unfold foldCount
      congr 1
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨hyY, hys, hy2⟩
        exact ⟨⟨hyY, hys, congrArg Prod.fst hy2⟩,
          congrArg Prod.snd hy2⟩
      · rintro ⟨⟨hyY, hys, hyβ⟩, hyγ⟩
        exact ⟨hyY, hys, Prod.ext hyβ hyγ⟩
    unfold lamPrimeY lamY foldWeight
    rw [Finset.sum_congr rfl (fun c _ => (Finset.sum_div (range r) _ (p : ℚ)).symm),
      ← Finset.sum_div]
    congr 1
    have hcast : (∑ c ∈ range r, ∑ t ∈ range r,
          (foldCount Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℚ)) =
        ((∑ c ∈ range r, ∑ t ∈ range r,
          foldCount Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [Nat.cast_sum]
    rw [hcast]
    congr 1
  have hcard_le : Sclass.card ≤ p := by
    set w : X → ℂ := fun x =>
      if lowP x.1 = u then
        ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1.1) *
          ZMod.stdAddChar (β * x.1.2.1)
      else 0 with hw
    have hXpos : (0 : ℝ) < X.card := by
      rw [hXcard]
      positivity
    have hgram : ∀ y ∈ Sclass, ∀ y' ∈ Sclass,
        ∑ x : X, (starRingEnd ℂ) (productChar y x.1) *
            productChar y' x.1 =
          if y = y' then (X.card : ℂ) else 0 := by
      intro y hy y' hy'
      have hyY : y ∈ Y := (mem_filter.mp hy).1
      have hy'Y : y' ∈ Y := (mem_filter.mp hy').1
      rw [Finset.sum_coe_sort X
        (fun x => (starRingEnd ℂ) (productChar y x) *
          productChar y' x)]
      by_cases hyy' : y = y'
      · subst hyy'
        rw [if_pos rfl,
          Finset.sum_congr rfl (fun x _ =>
            conj_mul_self_eq_one_of_norm_eq_one
              (productChar_norm y x)),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      · rw [if_neg hyy']
        have horth := hs.orthogonal y hyY y' hy'Y hyy'
        unfold Selector.gram at horth
        rw [← horth]
        apply Finset.sum_congr rfl
        intro x _
        rw [productChar_comm12 x y, productChar_comm12 x y',
          Complex.star_def]
    have hb := bessel_gram_le Sclass
      (fun y (x : X) => productChar y x.1) w hXpos hgram
    have hterm : ∀ y ∈ Sclass, ∀ x ∈ X,
        (starRingEnd ℂ) (productChar y x) *
            (if lowP x = u then
              ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1) *
                ZMod.stdAddChar (β * x.2.1)
            else 0) =
          if lowP x = u then
            (starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * u)) *
              (starRingEnd ℂ) (ZMod.stdAddChar (y.2.2 * γ₀))
          else 0 := by
      intro y hy x hx
      obtain ⟨-, hys, hyβ⟩ := mem_filter.mp hy
      by_cases hxu : lowP x = u
      · rw [if_pos hxu, if_pos hxu]
        have hxγ : x.2.2 = γ₀ := hsupp x hx hxu
        have hy1 : y.1 = (s : ZMod (p ^ 2)) +
            ((p * topP y : ℕ) : ZMod (p ^ 2)) := by
          rw [coordP_eq_cast y, hys]
          push_cast
          ring
        have hA : ZMod.stdAddChar (y.1 * x.1) =
            ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1) *
              (ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * u) := by
          rw [hy1, add_mul, AddChar.map_add_eq_mul]
          congr 1
          rw [stdAddChar_top_mul p (topP y) x.1,
            show x.1.val % p = u from hxu]
        have hB : ZMod.stdAddChar (y.2.1 * x.2.1) =
            ZMod.stdAddChar (β * x.2.1) := by rw [hyβ]
        unfold productChar
        rw [hA, hB, hxγ]
        simp only [map_mul]
        have hAu := conj_mul_self_eq_one_of_norm_eq_one
          (norm_stdAddChar ((s : ZMod (p ^ 2)) * x.1))
        have hBu := conj_mul_self_eq_one_of_norm_eq_one
          (norm_stdAddChar (β * x.2.1))
        calc (starRingEnd ℂ)
                (ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1)) *
              (starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * u)) *
              (starRingEnd ℂ) (ZMod.stdAddChar (β * x.2.1)) *
              (starRingEnd ℂ) (ZMod.stdAddChar (y.2.2 * γ₀)) *
              (ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1) *
                ZMod.stdAddChar (β * x.2.1))
            = ((starRingEnd ℂ)
                  ((ZMod.stdAddChar (1 : ZMod p)) ^
                    (topP y * u)) *
                (starRingEnd ℂ)
                  (ZMod.stdAddChar (y.2.2 * γ₀))) *
              (((starRingEnd ℂ)
                  (ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1)) *
                ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1)) *
              ((starRingEnd ℂ) (ZMod.stdAddChar (β * x.2.1)) *
                ZMod.stdAddChar (β * x.2.1))) := by ring
          _ = (starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * u)) *
              (starRingEnd ℂ)
                (ZMod.stdAddChar (y.2.2 * γ₀)) := by
              rw [hAu, hBu]
              ring
      · rw [if_neg hxu, if_neg hxu, mul_zero]
    have hrow : ∀ y ∈ Sclass,
        ‖∑ x : X, (starRingEnd ℂ) (productChar y x.1) *
            w x‖ ^ 2 = ((p * q * r : ℕ) : ℝ) ^ 2 := by
      intro y hy
      have hsum : ∑ x : X, (starRingEnd ℂ)
            (productChar y x.1) * w x =
          ((p * q * r : ℕ) : ℂ) *
            ((starRingEnd ℂ)
                ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * u)) *
              (starRingEnd ℂ)
                (ZMod.stdAddChar (y.2.2 * γ₀))) := by
        rw [Finset.sum_coe_sort X
          (fun x => (starRingEnd ℂ) (productChar y x) *
            (if lowP x = u then
              ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1) *
                ZMod.stdAddChar (β * x.2.1)
            else 0)),
          Finset.sum_congr rfl (fun x hx => hterm y hy x hx),
          ← Finset.sum_filter, Finset.sum_const, hslice,
          nsmul_eq_mul]
      rw [hsum, norm_mul, Complex.norm_natCast]
      have hφ : ‖(starRingEnd ℂ)
            ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP y * u)) *
          (starRingEnd ℂ)
            (ZMod.stdAddChar (y.2.2 * γ₀))‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, Complex.norm_conj,
          norm_pow, norm_stdAddChar, norm_stdAddChar]
        norm_num
      rw [hφ, mul_one]
    have hwnorm : ∑ x : X, ‖w x‖ ^ 2 =
        ((p * q * r : ℕ) : ℝ) := by
      rw [Finset.sum_coe_sort X (fun x => ‖(if lowP x = u then
          ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1) *
            ZMod.stdAddChar (β * x.2.1)
        else 0)‖ ^ 2)]
      have hterm' : ∀ x ∈ X, ‖(if lowP x = u then
            ZMod.stdAddChar ((s : ZMod (p ^ 2)) * x.1) *
              ZMod.stdAddChar (β * x.2.1)
          else 0)‖ ^ 2 =
          if lowP x = u then (1 : ℝ) else 0 := by
        intro x _
        by_cases hxu : lowP x = u
        · rw [if_pos hxu, if_pos hxu, norm_mul,
            norm_stdAddChar, norm_stdAddChar]
          norm_num
        · rw [if_neg hxu, if_neg hxu]
          simp
      rw [Finset.sum_congr rfl hterm', ← Finset.sum_filter,
        Finset.sum_const, hslice, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const,
      nsmul_eq_mul, hwnorm, hXcard] at hb
    have hApos : (0 : ℝ) < ((p * q * r : ℕ) : ℝ) := by
      positivity
    have hb' : (Sclass.card : ℝ) *
          ((p * q * r : ℕ) : ℝ) ^ 2 ≤
        (p : ℝ) * ((p * q * r : ℕ) : ℝ) ^ 2 := by
      have := hb
      push_cast at this ⊢
      nlinarith [this]
    have hle := le_of_mul_le_mul_right hb'
      (pow_pos hApos 2)
    exact_mod_cast hle
  rw [hcount, div_le_one (by exact_mod_cast hp : (0 : ℚ) < p)]
  exact_mod_cast hcard_le

/-! ## 2. 分数质量不冒单位：`λ' = 1` 类含真实旧单位 -/

/-- 分数质量算术核心：不同素数 `a ≠ b` 时 `a ≠ b·K`
（纸稿 `A = B∑k_i` 与不同素数矛盾）。 -/
theorem prime_ne_mul_of_ne {a b : ℕ} (ha : a.Prime)
    (hb : b.Prime) (h : a ≠ b) (K : ℕ) : a ≠ b * K := by
  intro he
  apply h
  have hdvd : b ∣ a := ⟨K, he⟩
  exact ((Nat.prime_dvd_prime_iff_eq hb ha).mp hdvd).symm

/-- **分数质量不冒单位（`X` 侧）**：`lamPrimeX = 1` 的
合并类含真实旧单位。否则每 bin 分数项使整轮分数质量
为 `∑_b qk_b/p`，`λ' = 1` 给 `p = q·∑k_b`，矛盾。 -/
theorem exists_unit_of_lamPrimeX_eq_one (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    {X : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    {u c t : ℕ} (hu : u < p) (hc : c < r) (ht : t < r)
    (hlam : lamPrimeX X u c t = 1) :
    ∃ b < q, ∃ j < q,
      foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hbin : ∀ b, ∃ k : ℕ, b < q →
      lamX X u b c t = (q : ℚ) * k / p := by
    intro b
    by_cases hb : b < q
    · obtain ⟨G, hG⟩ := exists_fracPQ hp.pos hq.pos hr.pos
        hu hb hc (hLU u hu b hb c hc)
      have hunit0 : ∀ j < q, unitInd X u
            (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
        intro j hj
        unfold unitInd
        rw [if_neg (hcon b hb j hj)]
      have hlamX : lamX X u b c t = q * G t := by
        unfold lamX
        rw [Finset.sum_congr rfl (fun j hj => by
          rw [hG j (mem_range.mp hj) t ht,
            hunit0 j (mem_range.mp hj), zero_add]),
          Finset.sum_const, card_range, nsmul_eq_mul]
      refine ⟨foldCount X u (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))), fun _ => ?_⟩
      have hG0 : G t = foldWeight X u
          (((b + q * 0 : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) := by
        have h := hG 0 hq.pos t ht
        rw [hunit0 0 hq.pos, zero_add] at h
        exact h.symm
      rw [hlamX, hG0]
      unfold foldWeight
      ring
    · exact ⟨0, fun h => absurd h hb⟩
  choose k hk using hbin
  unfold lamPrimeX at hlam
  rw [Finset.sum_congr rfl
    (fun b hb => hk b (mem_range.mp hb))] at hlam
  rw [← Finset.sum_div, ← Finset.mul_sum] at hlam
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : (p : ℚ) = q * ∑ b ∈ range q, (k b : ℚ) := by
    field_simp at hlam
    linarith [hlam]
  rw [← Nat.cast_sum] at heq
  have heqnat : p = q * ∑ b ∈ range q, k b := by
    exact_mod_cast heq
  exact prime_ne_mul_of_ne hp hq hpq _ heqnat

/-- **分数质量不冒单位（`Y` 侧镜像）**：`p = r·∑k_c`
与 `p ≠ r` 矛盾。 -/
theorem exists_unit_of_lamPrimeY_eq_one (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {Y : Finset (Sq p q r)}
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    {s b j : ℕ} (hslt : s < p) (hb : b < q) (hj : j < q)
    (hlam : lamPrimeY Y s b j = 1) :
    ∃ c < r, ∃ t < r,
      foldWeight Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hbin : ∀ c, ∃ k : ℕ, c < r →
      lamY Y s b c j = (r : ℚ) * k / p := by
    intro c
    by_cases hc : c < r
    · obtain ⟨F, hF⟩ := exists_fracPR hp.pos hq.pos hr.pos
        hslt hb hc (hLU s hslt b hb c hc)
      have hunit0 : ∀ t < r, unitInd Y s
            (((b + q * j : ℕ) : ZMod (q ^ 2)),
              ((c + r * t : ℕ) : ZMod (r ^ 2))) = 0 := by
        intro t ht
        unfold unitInd
        rw [if_neg (hcon c hc t ht)]
      have hlamY : lamY Y s b c j = r * F j := by
        unfold lamY
        rw [Finset.sum_congr rfl (fun t ht => by
          rw [hF j hj t (mem_range.mp ht),
            hunit0 t (mem_range.mp ht), zero_add]),
          Finset.sum_const, card_range, nsmul_eq_mul]
      refine ⟨foldCount Y s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * 0 : ℕ) : ZMod (r ^ 2))), fun _ => ?_⟩
      have hF0 : F j = foldWeight Y s
          (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * 0 : ℕ) : ZMod (r ^ 2))) := by
        have h := hF j hj 0 hr.pos
        rw [hunit0 0 hr.pos, zero_add] at h
        exact h.symm
      rw [hlamY, hF0]
      unfold foldWeight
      ring
    · exact ⟨0, fun h => absurd h hc⟩
  choose k hk using hbin
  unfold lamPrimeY at hlam
  rw [Finset.sum_congr rfl
    (fun c hc => hk c (mem_range.mp hc))] at hlam
  rw [← Finset.sum_div, ← Finset.mul_sum] at hlam
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : (p : ℚ) = r * ∑ c ∈ range r, (k c : ℚ) := by
    field_simp at hlam
    linarith [hlam]
  rw [← Nat.cast_sum] at heq
  have heqnat : p = r * ∑ c ∈ range r, k c := by
    exact_mod_cast heq
  exact prime_ne_mul_of_ne hp hr hpr _ heqnat

/-! ## 3. 真实旧单位鸽巢：整周期单位 ⇒ 纯顶比较 -/

/-- **旧单位整周期鸽巢（`X` 侧）**：锚单位 + `λ' ≤ 1`
+ `λ'` 顶位均匀 ⇒ 每 `C` 顶一真实旧单位（同 `C` 低位）；
`B` 低位不同则片 `C` 低一元与 cap 矛盾，故同 `B` 低位，
`r > q` 鸽巢同 `B` 顶，得纯 `C` 顶比较，矛盾。 -/
theorem false_of_lamPrimeX_cycle (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hlt : q < r)
    {X : Finset (Sq p q r)} (hnRX : ¬ PureTopR X)
    (hncross : ¬ CrossAnchor X)
    {u₀ : ℕ} (hu₀ : u₀ < p)
    (hmass : ∑ h : Haddr q r, foldWeight X u₀ h = (q : ℚ) * r)
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPQ (cube X a b c))
    {ba ja c₀ t₀ : ℕ} (hba : ba < q) (hja : ja < q)
    (hc₀ : c₀ < r) (ht₀ : t₀ < r)
    (hanchor : foldWeight X u₀
      (((ba + q * ja : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))) = 1)
    (hle : ∀ t < r, lamPrimeX X u₀ c₀ t ≤ 1)
    (hunif : ∀ t < r, ∀ t' < r,
      lamPrimeX X u₀ c₀ t = lamPrimeX X u₀ c₀ t') :
    False := by
  classical
  have hge : (1 : ℚ) ≤ lamPrimeX X u₀ c₀ t₀ := by
    have h1 : (1 : ℚ) ≤ lamX X u₀ ba c₀ t₀ := by
      unfold lamX
      rw [← hanchor]
      apply Finset.single_le_sum
        (f := fun j => foldWeight X u₀
          (((ba + q * j : ℕ) : ZMod (q ^ 2)),
            ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2))))
      · intro j _
        exact foldWeight_nonneg X u₀ _
      · exact mem_range.mpr hja
    have h2 : lamX X u₀ ba c₀ t₀ ≤ lamPrimeX X u₀ c₀ t₀ := by
      unfold lamPrimeX
      apply Finset.single_le_sum
        (f := fun b => lamX X u₀ b c₀ t₀)
      · intro b _
        unfold lamX
        exact Finset.sum_nonneg
          fun j _ => foldWeight_nonneg X u₀ _
      · exact mem_range.mpr hba
    linarith
  have hlam_eq : ∀ t < r, lamPrimeX X u₀ c₀ t = 1 := by
    intro t ht
    apply le_antisymm (hle t ht)
    rw [hunif t ht t₀ ht₀]
    exact hge
  have hchoice : ∀ t, ∃ b, ∃ j, ∃ x : Sq p q r, t < r →
      (b < q ∧ j < q ∧ x ∈ X ∧ lowP x = u₀ ∧ lowQ x = b ∧
        topQ x = j ∧ lowR x = c₀ ∧ topR x = t ∧
        ∀ i < p, shiftTopP x i ∈ X) := by
    intro t
    by_cases ht : t < r
    · obtain ⟨b, hb, j, hj, hw⟩ :=
        exists_unit_of_lamPrimeX_eq_one hp hq hr hpq hLU
          hu₀ hc₀ ht (hlam_eq t ht)
      obtain ⟨x, hx, hlow, hx2, hline⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hw
      refine ⟨b, j, x, fun _ => ⟨hb, hj, hx, hlow, ?_, ?_,
        ?_, ?_, hline⟩⟩
      · unfold lowQ
        rw [congrArg Prod.fst hx2, val_mkCoord hb hj,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      · unfold topQ
        rw [congrArg Prod.fst hx2, val_mkCoord hb hj,
          Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt hb,
          zero_add]
      · unfold lowR
        rw [congrArg Prod.snd hx2, val_mkCoord hc₀ ht,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀]
      · unfold topR
        rw [congrArg Prod.snd hx2, val_mkCoord hc₀ ht,
          Nat.add_mul_div_left _ _ hr.pos, Nat.div_eq_of_lt hc₀,
          zero_add]
    · exact ⟨0, 0, (0, 0, 0), fun h => absurd h ht⟩
  choose! b j x hdata using hchoice
  have hsame : ∀ t < r, b t = b 0 := by
    intro t ht
    by_contra hne
    have ht0' : 0 < r := hr.pos
    obtain ⟨-, -, hx0, hlow0, hlowQ0, -, hlowR0, -, hline0⟩ :=
      hdata 0 ht0'
    obtain ⟨-, -, hxt, hlowt, hlowQt, -, hlowRt, -, hlinet⟩ :=
      hdata t ht
    have hunary : SliceLowRUnary X u₀ c₀ := by
      intro x' hx' hlow'
      by_contra hlowRne
      by_cases hbx : lowQ x' = b t
      · exact hncross ⟨x 0, hx0, x', hx', hline0,
          hlow'.trans hlow0.symm,
          by rw [hbx, hlowQ0]; exact hne,
          by rw [hlowR0]; exact hlowRne⟩
      · exact hncross ⟨x t, hxt, x', hx', hlinet,
          hlow'.trans hlowt.symm,
          by rw [hlowQt]; exact hbx,
          by rw [hlowRt]; exact hlowRne⟩
    exact not_lowR_unary_of_mass hp.pos hq.pos hr.pos hnRX
      hc₀ hmass hlt hunary
  obtain ⟨t, ht, t', ht', htt', hj_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range r) (t := range q) (f := j)
      (by rw [card_range, card_range]; exact hlt)
      (fun t ht => mem_range.mpr (hdata t (mem_range.mp ht)).2.1)
  rw [mem_range] at ht ht'
  obtain ⟨-, -, hxt, hlowt, hlowQt, htopQt, hlowRt, htopRt,
    hlinet⟩ := hdata t ht
  obtain ⟨-, -, hxt', hlowt', hlowQt', htopQt', hlowRt',
    htopRt', hlinet'⟩ := hdata t' ht'
  have hb_eq : b t = b t' := (hsame t ht).trans (hsame t' ht').symm
  apply hnRX
  refine ⟨shiftTopP (x t) 0, hlinet 0 hp.pos,
    shiftTopP (x t') 0, hlinet' 0 hp.pos, ?_, ?_, ?_, ?_⟩
  · show ((lowP (x t) + p * 0 : ℕ) : ZMod (p ^ 2)) =
      ((lowP (x t') + p * 0 : ℕ) : ZMod (p ^ 2))
    rw [hlowt, hlowt']
  · show (x t).2.1 = (x t').2.1
    rw [coordQ_eq_cast, coordQ_eq_cast, hlowQt, hlowQt',
      htopQt, htopQt', hb_eq, hj_eq]
  · show lowR (x t) = lowR (x t')
    rw [hlowRt, hlowRt']
  · show topR (x t) ≠ topR (x t')
    rw [htopRt, htopRt']
    exact htt'

/-- **旧单位整周期鸽巢（`Y` 侧镜像）**：同 `B` 低位整条
`B` 顶周期单位；`C` 低位不同则片 `B` 低一元与 cap
矛盾，`q > r` 鸽巢同 `C` 顶，得纯 `B` 顶比较，矛盾。 -/
theorem false_of_lamPrimeY_cycle (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hlt : r < q)
    {Y : Finset (Sq p q r)} (hnQY : ¬ PureTopQ Y)
    (hncross : ¬ CrossAnchor Y)
    {s₀ : ℕ} (hs₀ : s₀ < p)
    (hmass : ∑ h : Haddr q r, foldWeight Y s₀ h = (q : ℚ) * r)
    (hLU : ∀ a < p, ∀ b < q, ∀ c < r,
      LineUnionPR (cube Y a b c))
    {b₀ j₀ ca ta : ℕ} (hb₀ : b₀ < q) (hj₀ : j₀ < q)
    (hca : ca < r) (hta : ta < r)
    (hanchor : foldWeight Y s₀
      (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
        ((ca + r * ta : ℕ) : ZMod (r ^ 2))) = 1)
    (hle : ∀ j < q, lamPrimeY Y s₀ b₀ j ≤ 1)
    (hunif : ∀ j < q, ∀ j' < q,
      lamPrimeY Y s₀ b₀ j = lamPrimeY Y s₀ b₀ j') :
    False := by
  classical
  have hge : (1 : ℚ) ≤ lamPrimeY Y s₀ b₀ j₀ := by
    have h1 : (1 : ℚ) ≤ lamY Y s₀ b₀ ca j₀ := by
      unfold lamY
      rw [← hanchor]
      apply Finset.single_le_sum
        (f := fun t => foldWeight Y s₀
          (((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)),
            ((ca + r * t : ℕ) : ZMod (r ^ 2))))
      · intro t _
        exact foldWeight_nonneg Y s₀ _
      · exact mem_range.mpr hta
    have h2 : lamY Y s₀ b₀ ca j₀ ≤ lamPrimeY Y s₀ b₀ j₀ := by
      unfold lamPrimeY
      apply Finset.single_le_sum
        (f := fun c => lamY Y s₀ b₀ c j₀)
      · intro c _
        unfold lamY
        exact Finset.sum_nonneg
          fun t _ => foldWeight_nonneg Y s₀ _
      · exact mem_range.mpr hca
    linarith
  have hlam_eq : ∀ j < q, lamPrimeY Y s₀ b₀ j = 1 := by
    intro j hj
    apply le_antisymm (hle j hj)
    rw [hunif j hj j₀ hj₀]
    exact hge
  have hchoice : ∀ j, ∃ c, ∃ t, ∃ y : Sq p q r, j < q →
      (c < r ∧ t < r ∧ y ∈ Y ∧ lowP y = s₀ ∧ lowQ y = b₀ ∧
        topQ y = j ∧ lowR y = c ∧ topR y = t ∧
        ∀ i < p, shiftTopP y i ∈ Y) := by
    intro j
    by_cases hj : j < q
    · obtain ⟨c, hc, t, ht, hw⟩ :=
        exists_unit_of_lamPrimeY_eq_one hp hq hr hpr hLU
          hs₀ hb₀ hj (hlam_eq j hj)
      obtain ⟨y, hy, hlow, hy2, hline⟩ :=
        exists_mem_of_foldWeight_eq_one hp.pos hw
      refine ⟨c, t, y, fun _ => ⟨hc, ht, hy, hlow, ?_, ?_,
        ?_, ?_, hline⟩⟩
      · unfold lowQ
        rw [congrArg Prod.fst hy2, val_mkCoord hb₀ hj,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb₀]
      · unfold topQ
        rw [congrArg Prod.fst hy2, val_mkCoord hb₀ hj,
          Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt hb₀,
          zero_add]
      · unfold lowR
        rw [congrArg Prod.snd hy2, val_mkCoord hc ht,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      · unfold topR
        rw [congrArg Prod.snd hy2, val_mkCoord hc ht,
          Nat.add_mul_div_left _ _ hr.pos, Nat.div_eq_of_lt hc,
          zero_add]
    · exact ⟨0, 0, (0, 0, 0), fun h => absurd h hj⟩
  choose! c t y hdata using hchoice
  have hsame : ∀ j < q, c j = c 0 := by
    intro j hj
    by_contra hne
    have hj0' : 0 < q := hq.pos
    obtain ⟨-, -, hy0, hlow0, hlowQ0, -, hlowR0, -, hline0⟩ :=
      hdata 0 hj0'
    obtain ⟨-, -, hyj, hlowj, hlowQj, -, hlowRj, -, hlinej⟩ :=
      hdata j hj
    have hunary : SliceLowQUnary Y s₀ b₀ := by
      intro y' hy' hlow'
      by_contra hlowQne
      by_cases hcy : lowR y' = c j
      · exact hncross ⟨y 0, hy0, y', hy', hline0,
          hlow'.trans hlow0.symm,
          by rw [hlowQ0]; exact hlowQne,
          by rw [hcy, hlowR0]; exact hne⟩
      · exact hncross ⟨y j, hyj, y', hy', hlinej,
          hlow'.trans hlowj.symm,
          by rw [hlowQj]; exact hlowQne,
          by rw [hlowRj]; exact hcy⟩
    exact not_lowQ_unary_of_mass hp.pos hq.pos hr.pos hnQY
      hb₀ hmass hlt hunary
  obtain ⟨j, hj, j', hj', hjj', ht_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range q) (t := range r) (f := t)
      (by rw [card_range, card_range]; exact hlt)
      (fun j hj => mem_range.mpr (hdata j (mem_range.mp hj)).2.1)
  rw [mem_range] at hj hj'
  obtain ⟨-, -, hyj, hlowj, hlowQj, htopQj, hlowRj, htopRj,
    hlinej⟩ := hdata j hj
  obtain ⟨-, -, hyj', hlowj', hlowQj', htopQj', hlowRj',
    htopRj', hlinej'⟩ := hdata j' hj'
  have hc_eq : c j = c j' := (hsame j hj).trans (hsame j' hj').symm
  apply hnQY
  refine ⟨shiftTopP (y j) 0, hlinej 0 hp.pos,
    shiftTopP (y j') 0, hlinej' 0 hp.pos, ?_, ?_, ?_, ?_⟩
  · show ((lowP (y j) + p * 0 : ℕ) : ZMod (p ^ 2)) =
      ((lowP (y j') + p * 0 : ℕ) : ZMod (p ^ 2))
    rw [hlowj, hlowj']
  · show (y j).2.2 = (y j').2.2
    rw [coordR_eq_cast, coordR_eq_cast, hlowRj, hlowRj',
      htopRj, htopRj', hc_eq, ht_eq]
  · show lowQ (y j) = lowQ (y j')
    rw [hlowQj, hlowQj']
  · show topQ (y j) ≠ topQ (y j')
    rw [htopQj, htopQj']
    exact hjj'

/-! ## 4. 单顶位片精确坐标固定 + S2 组装核销 -/

/-- 普通 bin + 单 `B` 顶 ⇒ 源片精确 `B` 坐标固定
（合并算子的去相位前提，纸稿「exact B coordinate is
fixed」）。 -/
theorem exactQ_of_ordinary_singleY (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {Y : Finset (Sq p q r)} {s b₀ j₀ : ℕ}
    (_hb₀ : b₀ < q) (_hj₀ : j₀ < q)
    (hunary : SliceLowQUnary Y s b₀)
    (hord : ∀ c < r,
      (∀ j < q, ∀ t < r,
        foldWeight Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) = q)
    (hsingle : ∀ c < r, ∀ j < q, ∀ t < r,
      unitInd Y s (((b₀ + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) = 1 → j = j₀) :
    ∀ y ∈ Y, lowP y = s →
      y.2.1 = ((b₀ + q * j₀ : ℕ) : ZMod (q ^ 2)) := by
  classical
  intro y hy hlow
  have hlowQ : lowQ y = b₀ := hunary y hy hlow
  have htopQ : topQ y = j₀ := by
    by_contra htop
    have haddr : y.2 =
        (((b₀ + q * topQ y : ℕ) : ZMod (q ^ 2)),
          ((lowR y + r * topR y : ℕ) : ZMod (r ^ 2))) :=
      Prod.ext (by rw [coordQ_eq_cast y, hlowQ])
        (coordR_eq_cast y)
    have hpos : 0 < foldWeight Y s y.2 := by
      unfold foldWeight foldCount
      apply div_pos _ (by exact_mod_cast hp : (0 : ℚ) < p)
      exact_mod_cast (card_pos.mpr
        ⟨y, mem_filter.mpr ⟨hy, hlow, rfl⟩⟩ :
        0 < (Y.filter fun x => lowP x = s ∧ x.2 = y.2).card)
    have hEq := (hord (lowR y) (lowR_lt hr y)).1
      (topQ y) (topQ_lt hq y) (topR y) (topR_lt hr y)
    rw [← haddr] at hEq
    rcases unitInd_eq_zero_or_one Y s y.2 with h0 | h1
    · rw [h0] at hEq
      linarith [hpos, hEq]
    · rw [haddr] at h1
      exact htop (hsingle (lowR y) (lowR_lt hr y)
        (topQ y) (topQ_lt hq y) (topR y) (topR_lt hr y) h1)
  rw [coordQ_eq_cast y, hlowQ, htopQ]

/-- 普通 bin + 单 `C` 顶 ⇒ 源片精确 `C` 坐标固定
（镜像）。 -/
theorem exactR_of_ordinary_singleX (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) {X : Finset (Sq p q r)} {u c₀ t₀ : ℕ}
    (_hc₀ : c₀ < r) (_ht₀ : t₀ < r)
    (hunary : SliceLowRUnary X u c₀)
    (hord : ∀ b < q,
      (∀ j < q, ∀ t < r,
        foldWeight X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) =
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2)))) ∧
      ∑ j ∈ range q, ∑ t ∈ range r,
        unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = r)
    (hsingle : ∀ b < q, ∀ j < q, ∀ t < r,
      unitInd X u (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c₀ + r * t : ℕ) : ZMod (r ^ 2))) = 1 → t = t₀) :
    ∀ x ∈ X, lowP x = u →
      x.2.2 = ((c₀ + r * t₀ : ℕ) : ZMod (r ^ 2)) := by
  classical
  intro x hx hlow
  have hlowR : lowR x = c₀ := hunary x hx hlow
  have htopR : topR x = t₀ := by
    by_contra htop
    have haddr : x.2 =
        (((lowQ x + q * topQ x : ℕ) : ZMod (q ^ 2)),
          ((c₀ + r * topR x : ℕ) : ZMod (r ^ 2))) :=
      Prod.ext (coordQ_eq_cast x)
        (by rw [coordR_eq_cast x, hlowR])
    have hpos : 0 < foldWeight X u x.2 := by
      unfold foldWeight foldCount
      apply div_pos _ (by exact_mod_cast hp : (0 : ℚ) < p)
      exact_mod_cast (card_pos.mpr
        ⟨x, mem_filter.mpr ⟨hx, hlow, rfl⟩⟩ :
        0 < (X.filter fun y => lowP y = u ∧ y.2 = x.2).card)
    have hEq := (hord (lowQ x) (lowQ_lt hq x)).1
      (topQ x) (topQ_lt hq x) (topR x) (topR_lt hr x)
    rw [← haddr] at hEq
    rcases unitInd_eq_zero_or_one X u x.2 with h0 | h1
    · rw [h0] at hEq
      linarith [hpos, hEq]
    · rw [haddr] at h1
      exact htop (hsingle (lowQ x) (lowQ_lt hq x)
        (topQ x) (topQ_lt hq x) (topR x) (topR_lt hr x) h1)
  rw [coordR_eq_cast x, hlowR, htopR]

/-- **S2 核销**：`WrongUnarySingleTop215` 无条件证明。
单顶位合并 `λ' ≤ 1`（去行相位 Bessel）+ 分数质量
不冒单位（`p = q∑k` / `p = r∑k` 矛盾）+ 真实旧单位
鸽巢（同低位整周期、同顶纯比较），两岸镜像。 -/
theorem wrongUnarySingleTop215_proved :
    WrongUnarySingleTop215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY hncrossX
    hncrossY
  have hYcard : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  constructor
  · intro hlt s hslt b₀ hb₀ hunary _hmass hord _hpair
      hsingle hunif y _hy _hylow _hline
    exfalso
    obtain ⟨j₀, hj₀, hsingle'⟩ := hsingle
    obtain ⟨u₀, hu₀, ba, hba, ja, hja, c₀, hc₀, t₀, ht₀,
      hanchor⟩ := exists_unit_bin_of_noCrossAnchor hp hq hr hncX
    have hsliceY : (Y.filter fun y => lowP y = s).card =
        p * q * r := by
      have h := slice_card_mul_eq hp hs.symm hPX hslt
      rw [hYcard] at h
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [h]
      ring
    have hsupp := exactQ_of_ordinary_singleY hp.pos hq.pos
      hr.pos hb₀ hj₀ hunary hord hsingle'
    have hle : ∀ t < r, lamPrimeX X u₀ c₀ t ≤ 1 :=
      fun t ht => lamPrimeX_le_one_of_singleTopY hs hYcard
        hsliceY hsupp hu₀ hc₀ ht
    have hunif' : ∀ t < r, ∀ t' < r,
        lamPrimeX X u₀ c₀ t = lamPrimeX X u₀ c₀ t' :=
      fun t ht t' ht' => hunif u₀ hu₀ c₀ hc₀ t ht t' ht'
    exact false_of_lamPrimeX_cycle hp hq hr hpq hlt hnRX
      hncrossX hu₀
      (slice_mass_eq_of_card hp hs hPY hcard hu₀) hLUx
      hba hja hc₀ ht₀ hanchor hle hunif'
  · intro hlt u hu c₀ hc₀ hunary _hmass hord _hpair
      hsingle hunif x _hx _hxlow _hline
    exfalso
    obtain ⟨t₀, ht₀, hsingle'⟩ := hsingle
    obtain ⟨s₀, hs₀, b₀, hb₀, j₀, hj₀, ca, hca, ta, hta,
      hanchor⟩ := exists_unit_bin_of_noCrossAnchor hp hq hr hncY
    have hsliceX : (X.filter fun x => lowP x = u).card =
        p * q * r := by
      have h := slice_card_mul_eq hp hs hPY hu
      rw [hcard] at h
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [h]
      ring
    have hsupp := exactR_of_ordinary_singleX hp.pos hq.pos
      hr.pos hc₀ ht₀ hunary hord hsingle'
    have hle : ∀ j < q, lamPrimeY Y s₀ b₀ j ≤ 1 :=
      fun j hj => lamPrimeY_le_one_of_singleTopX hs hcard
        hsliceX hsupp hs₀ hb₀ hj
    have hunif' : ∀ j < q, ∀ j' < q,
        lamPrimeY Y s₀ b₀ j = lamPrimeY Y s₀ b₀ j' :=
      fun j hj j' hj' => hunif s₀ hs₀ b₀ hb₀ j hj j' hj'
    exact false_of_lamPrimeY_cycle hp hq hr hpr hlt hnQY
      hncrossY hs₀
      (slice_mass_eq_of_card hp hs.symm hPX hYcard hs₀) hLUy
      hb₀ hj₀ hca hta hanchor hle hunif'

/-- 经 11A 缩减蕴含，`WrongUnaryLambda215` 亦无条件
核销。 -/
theorem wrongUnaryLambda215_proved : WrongUnaryLambda215 :=
  wrongUnaryLambda215_of_singleTop
    wrongUnarySingleTop215_proved

/-! ## 5. 真调用例（含 `p = 2`）与验收 -/

/-- 例一（含 `p = 2`，`Sq 2 3 5`）：全集合并权重
`lamPrimeX = 9`，经新入口 `lamPrimeX` + `foldWeight_univ`
真调用（每地址单位权重，`3×3` 地址求和）。 -/
theorem example_lamPrimeX_univ_235 :
    lamPrimeX (Finset.univ : Finset (Sq 2 3 5)) 0 0 0 = 9 := by
  unfold lamPrimeX lamX
  rw [Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun j _ =>
      foldWeight_univ (p := 2) (q := 3) (r := 5) (by norm_num)
        (by norm_num) _))]
  norm_num

/-- 例二（含 `p = 2`，`Sq 2 5 3` 镜像）：全集合并权重
`lamPrimeY = 9`，经新入口 `lamPrimeY` 真调用；并分数
质量算术核心 `2 ≠ 3·K` 经 `prime_ne_mul_of_ne` 真调用
（`A = B∑k` 型矛盾在 `p = 2, q = 3` 的实例）。 -/
theorem example_lamPrimeY_univ_253 :
    lamPrimeY (Finset.univ : Finset (Sq 2 5 3)) 0 0 0 = 9 ∧
      ∀ K : ℕ, 2 ≠ 3 * K := by
  constructor
  · unfold lamPrimeY lamY
    rw [Finset.sum_congr rfl (fun c _ =>
      Finset.sum_congr rfl (fun t _ =>
        foldWeight_univ (p := 2) (q := 5) (r := 3) (by norm_num)
          (by norm_num) _))]
    norm_num
  · intro K
    exact prime_ne_mul_of_ne (by norm_num) (by norm_num)
      (by norm_num) K

#check @lamPrimeX
#check @lamPrimeY
#check @bessel_gram_le
#check @lamPrimeX_le_one_of_singleTopY
#check @lamPrimeY_le_one_of_singleTopX
#check @exists_unit_of_lamPrimeX_eq_one
#check @exists_unit_of_lamPrimeY_eq_one
#check @false_of_lamPrimeX_cycle
#check @false_of_lamPrimeY_cycle
#check @wrongUnarySingleTop215_proved
#check @wrongUnaryLambda215_proved
#check @example_lamPrimeX_univ_235
#check @example_lamPrimeY_univ_253

#print axioms bessel_gram_le
#print axioms lamPrimeX_le_one_of_singleTopY
#print axioms lamPrimeY_le_one_of_singleTopX
#print axioms exists_unit_of_lamPrimeX_eq_one
#print axioms exists_unit_of_lamPrimeY_eq_one
#print axioms false_of_lamPrimeX_cycle
#print axioms false_of_lamPrimeY_cycle
#print axioms wrongUnarySingleTop215_proved
#print axioms wrongUnaryLambda215_proved
#print axioms example_lamPrimeX_univ_235
#print axioms example_lamPrimeY_univ_253

end PaqBRC.SquareBatch12A
