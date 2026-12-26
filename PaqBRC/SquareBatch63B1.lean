module

public import PaqBRC.SquareBatch11B
public import PaqBRC.SquareBatch54C

@[expose] public section

/-!
# 三平方 batch63 项 63B1：两素数 canonical 共补集接收器（C4×C9 scoped 闭合）

派单 batch63 B1（基线 batch62 `7dfb84d`）。目标
`TwoPrimeCanonicalSupply22` 真单补集对所有 mate；任意两素数
本体仍是 Song–Wang/support 核心（4D–11B 链已缩到六支），
本文件按派单 fallback 先闭 `C₄×C₉` scoped supply
（`TwoPrimeCanonicalSupply22 2 3` 与镜像 `3 2` 无条件），
再接 4D odd-absence 删除与 54C 残余基数核销，把
odd23 FKMS 依赖精确缩到商基数 `3p / 6p`（即 `p ∣ |S|`
的残余支），六点商无条件。绝不造 FKMS 桥。

## 路线

核心情形（5B `twoPrimeCanonicalSupply22_of_core`）下
`3 ∣ N ≤ 12`，故 `N ∈ {3,6,9,12}`：

* `N = 9, 12`：Uyar theoremB（vendored 本体真消费）经
  两轴 CRT 点/频率双对偶桥给同一共用补集
  （`36 = 2²·9·1`、`36 = 3²·4·1`，`2^{v₂(w)} < ℓ` 成立）。
* `N = 3, 6`：no-both-unmarked 分裂引理（本文件新证）：
  `A ⊂ C₄×C₉`、`|A| ∈ {3,6}`、混合频率差
  `(d₁,d₂)` 阶 `(2^k, 3^l)` 处 Fourier 和为零，则
  `PureZeroQ22 A k ∨ PureZeroR22 A l`。机制：按次坐标
  模 `3^l` 分组得系数 `A_j ∈ ℤ[i]`；Galois 共轭
  （`ζ₃₆ ↦ ζ₃₆^u`，`u ≡ 1 mod 4` 保首轴、次轴乘单位）
  平均抽出模 3 类系数相等；奇偶 + 基数 `3/6` 计数迫使
  次坐标纤维等分布（纯 R 零）或系数和为零（纯 Q 零）。
  于是 mate 无混合坏对，support 成立，数字补集
  （只依赖固定岸）铺砌一切 mate。

## 精确残余

* 任意两素数 `TwoPrimeCanonicalSupply22 q r` 本体未证
  （六支 support 核心，11B 形原样保留）。
* odd23：`Red 2 3 p / Red 3 2 p` 共补集除商基数
  `|S| ∈ {3p, 6p}` 外全部无条件；该残余登记为
  `Odd23Residual63`，它 + 本文件 ⇒ `FKMSOdd23`
  （经 52A 等价 + 13A 小包真消费），不冒充已证。
* binary-only 周期不经 odd 删除，未触碰。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch63B1

open Finset Polynomial
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch5B
open PaqBRC.SquareBatch6B
open PaqBRC.SquareBatch10B
open PaqBRC.PrefixRankNorm


/-! ## 1. Galois 输送与混合零的系数分组 -/

/-- 整系数幂和的圆分输送（机制同 27C
`intCoeff_pow_sum_transfer`，此处自备以免拉入其链）：
同一阶两本原根处整系数幂和同时为零。 -/
theorem intCoeff_pow_sum_transfer63 {ι : Type*} [Fintype ι]
    {N : ℕ} [NeZero N] {ω Ω : ℂ}
    (hω : IsPrimitiveRoot ω N) (hΩ : IsPrimitiveRoot Ω N)
    (c : ι → ℤ) (n : ι → ℕ)
    (hzero : ∑ i, (c i : ℂ) * ω ^ n i = 0) :
    ∑ i, (c i : ℂ) * Ω ^ n i = 0 := by
  classical
  let p : Polynomial ℚ :=
    ∑ i : ι, Polynomial.C (c i : ℚ) * Polynomial.X ^ n i
  have heval : Polynomial.aeval ω p = 0 := by
    simp only [p, map_sum, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, map_pow]
    exact hzero
  have hmin : minpoly ℚ ω = Polynomial.cyclotomic N ℚ :=
    (hω.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).symm
  have hd : Polynomial.cyclotomic N ℚ ∣ p := by
    rw [← hmin]
    exact minpoly.dvd ℚ ω heval
  obtain ⟨s, hs⟩ := hd
  have hc : Polynomial.aeval Ω (Polynomial.cyclotomic N ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map,
      Polynomial.map_cyclotomic]
    exact hΩ.isRoot_cyclotomic (NeZero.pos N)
  have hp : Polynomial.aeval Ω p = 0 := by
    rw [hs, map_mul, hc, zero_mul]
  have := hp
  simp only [p, map_sum, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, map_pow] at this
  exact this

/-- 首轴字符项 `ζ₄^{(x₁d₁).val}`。 -/
noncomputable def alphaTerm63 (d₁ : ZMod 4)
    (x : ZMod 4 × ZMod 9) : ℂ :=
  zeta 4 ^ (x.1 * d₁).val

/-- 次轴基根 `β = ζ₉^{d₂.val}`。 -/
noncomputable def betaRoot63 (d₂ : ZMod 9) : ℂ :=
  zeta 9 ^ d₂.val

/-- 两轴字符的 α/β 幂表示。 -/
theorem productChar₂_eq_alpha_beta
    (x d : ZMod 4 × ZMod 9) :
    CRTBridge.productChar₂ x d =
      alphaTerm63 d.1 x * (betaRoot63 d.2) ^ x.2.val := by
  unfold CRTBridge.productChar₂ alphaTerm63 betaRoot63
  rw [stdChar_eq_zeta_pow, stdChar_eq_zeta_pow, ← pow_mul]
  congr 1
  apply zeta_pow_modEq (by norm_num)
  rw [ZMod.val_mul]
  exact (Nat.mod_modEq _ _).trans (by unfold Nat.ModEq; rw [mul_comm])

/-- `ζ₃₆^{9a+4b} = ζ₄^a · ζ₉^b`。 -/
theorem zeta36_pow_split (a b : ℕ) :
    zeta 36 ^ (9 * a + 4 * b) = zeta 4 ^ a * zeta 9 ^ b := by
  rw [pow_add]
  have h1 : zeta 36 ^ (9 * a) = zeta 4 ^ a := by
    have h := zeta_pow_mul_div (s := 4) (t := 9) (k := a)
      (by norm_num) (by norm_num)
    rwa [show (4 : ℕ) * 9 = 36 from rfl, mul_comm a 9] at h
  have h2 : zeta 36 ^ (4 * b) = zeta 9 ^ b := by
    have h := zeta_pow_mul_div (s := 9) (t := 4) (k := b)
      (by norm_num) (by norm_num)
    rwa [show (9 : ℕ) * 4 = 36 from rfl, mul_comm b 4] at h
  rw [h1, h2]

/-- **Galois 共轭混合零**：混合频率 `d` 处 Fourier 和为零，
则对一切与 36 互素、`u ≡ 1 [MOD 4]` 的 `u`，次轴根换成
`β^u`（首轴不变）后和仍为零。经 `ζ₃₆ ↦ ζ₃₆^u` 输送。 -/
theorem sum_alpha_beta_pow_eq_zero_of_galois
    {X₀ : Finset (ZMod 4 × ZMod 9)} {d : ZMod 4 × ZMod 9}
    (hzero : ∑ x ∈ X₀, CRTBridge.productChar₂ x d = 0)
    {u : ℕ} (hu : Nat.Coprime u 36) (hu4 : u % 4 = 1) :
    ∑ x ∈ X₀, alphaTerm63 d.1 x *
      ((betaRoot63 d.2) ^ u) ^ x.2.val = 0 := by
  classical
  -- 指数 e_x = 9·(x₁d₁).val + 4·d₂.val·x₂.val
  set e : X₀ → ℕ := fun x =>
    9 * (x.1.1 * d.1).val + 4 * (d.2.val * x.1.2.val) with he
  have hterm : ∀ x : X₀,
      ((1 : ℤ) : ℂ) * zeta 36 ^ e x =
        CRTBridge.productChar₂ x.1 d := by
    intro x
    rw [he]
    simp only [Int.cast_one, one_mul]
    rw [zeta36_pow_split, productChar₂_eq_alpha_beta]
    unfold alphaTerm63 betaRoot63
    rw [← pow_mul]
  have hcoe : ∀ f : ZMod 4 × ZMod 9 → ℂ,
      ∑ x : X₀, f x.1 = ∑ x ∈ X₀, f x := by
    intro f
    exact Finset.sum_attach X₀ f
  have hzero' : ∑ x : X₀, ((1 : ℤ) : ℂ) * zeta 36 ^ e x = 0 := by
    rw [Finset.sum_congr rfl (fun x _ => hterm x),
      hcoe (fun y => CRTBridge.productChar₂ y d)]
    exact hzero
  have htrans := intCoeff_pow_sum_transfer63
    (zeta_primitive (by norm_num : (36 : ℕ) ≠ 0))
    ((zeta_primitive (by norm_num : (36 : ℕ) ≠ 0)).pow_of_coprime
      u hu)
    (fun _ => 1) e hzero'
  rw [← htrans, ← hcoe (fun y => alphaTerm63 d.1 y *
      ((betaRoot63 d.2) ^ u) ^ y.2.val)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Int.cast_one, one_mul]
  -- (ζ₃₆^u)^{e_x} = α 项 · (β^u)^{x₂.val}
  have hpow : (zeta 36 ^ u) ^ e x =
      zeta 36 ^ (9 * (u * (x.1.1 * d.1).val) +
        4 * (u * (d.2.val * x.1.2.val))) := by
    rw [← pow_mul, he]
    congr 1
    ring
  rw [hpow, zeta36_pow_split]
  unfold alphaTerm63 betaRoot63
  congr 1
  · -- ζ₄^{u·a} = ζ₄^a（u ≡ 1 mod 4）
    apply zeta_pow_modEq (by norm_num)
    have : u ≡ 1 [MOD 4] := hu4
    calc (x.1.1 * d.1).val
        = 1 * (x.1.1 * d.1).val := (one_mul _).symm
      _ ≡ u * (x.1.1 * d.1).val [MOD 4] :=
          Nat.ModEq.mul_right _ this.symm
  · rw [← pow_mul, ← pow_mul]
    congr 1
    ring

/-- 按次坐标模 `3^l` 分组的系数 `A_j`。 -/
noncomputable def coeff63 (X₀ : Finset (ZMod 4 × ZMod 9))
    (d₁ : ZMod 4) (l j : ℕ) : ℂ :=
  ∑ x ∈ X₀.filter (fun x => x.2.val % 3 ^ l = j),
    alphaTerm63 d₁ x

/-- 次坐标纤维基数 `s_j`。 -/
def fiberCard63 (X₀ : Finset (ZMod 4 × ZMod 9)) (l j : ℕ) : ℕ :=
  (X₀.filter (fun x => x.2.val % 3 ^ l = j)).card

/-- **分组恒等式**：Galois 共轭和按次坐标模 `3^l` 分组，
`β^{3^l} = 1` 时 `(β^u)^{x₂.val} = (β^u)^j`（`j = x₂.val % 3^l`）。 -/
theorem sum_eq_sum_coeff63
    {X₀ : Finset (ZMod 4 × ZMod 9)} {d : ZMod 4 × ZMod 9}
    {l u : ℕ} (hβ : (betaRoot63 d.2) ^ 3 ^ l = 1) :
    ∑ x ∈ X₀, alphaTerm63 d.1 x *
        ((betaRoot63 d.2) ^ u) ^ x.2.val =
      ∑ j ∈ Finset.range (3 ^ l),
        coeff63 X₀ d.1 l j * ((betaRoot63 d.2) ^ u) ^ j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x : ZMod 4 × ZMod 9 => x.2.val % 3 ^ l)
    (t := Finset.range (3 ^ l))
    (fun x _ => Finset.mem_range.mpr
      (Nat.mod_lt _ (pow_pos (by norm_num) l)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff63, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_filter] at hx
  congr 1
  -- (β^u)^{x₂.val} = (β^u)^j
  have hdecomp : x.2.val = j + 3 ^ l * (x.2.val / 3 ^ l) := by
    rw [← hx.2]
    exact (Nat.mod_add_div _ _).symm
  conv_lhs => rw [hdecomp]
  rw [pow_add, pow_mul]
  have hone : ((betaRoot63 d.2) ^ u) ^ 3 ^ l = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hβ, one_pow]
  rw [hone, one_pow, mul_one]

/-- 按次坐标模 `3^l` 的纤维分解。 -/
theorem sum_fiberwise63 {β : Type*} [AddCommMonoid β]
    (X₀ : Finset (ZMod 4 × ZMod 9)) (l : ℕ)
    (f : ZMod 4 × ZMod 9 → β) :
    ∑ j ∈ Finset.range (3 ^ l),
        ∑ x ∈ X₀.filter (fun x => x.2.val % 3 ^ l = j), f x =
      ∑ x ∈ X₀, f x :=
  Finset.sum_fiberwise_of_maps_to
    (g := fun x : ZMod 4 × ZMod 9 => x.2.val % 3 ^ l)
    (t := Finset.range (3 ^ l))
    (fun x _ => Finset.mem_range.mpr
      (Nat.mod_lt _ (pow_pos (show 0 < 3 by norm_num) l))) f

/-- 纤维基数和 = 总基数。 -/
theorem sum_fiberCard63 (X₀ : Finset (ZMod 4 × ZMod 9)) (l : ℕ) :
    ∑ j ∈ Finset.range (3 ^ l), fiberCard63 X₀ l j = X₀.card := by
  classical
  calc ∑ j ∈ Finset.range (3 ^ l), fiberCard63 X₀ l j
      = ∑ j ∈ Finset.range (3 ^ l),
          ∑ _x ∈ X₀.filter (fun x => x.2.val % 3 ^ l = j), 1 := by
        simp [fiberCard63]
    _ = ∑ _x ∈ X₀, 1 := sum_fiberwise63 X₀ l _
    _ = X₀.card := by simp

/-- 系数和 = 首轴字符和。 -/
theorem sum_coeff63 (X₀ : Finset (ZMod 4 × ZMod 9))
    (d₁ : ZMod 4) (l : ℕ) :
    ∑ j ∈ Finset.range (3 ^ l), coeff63 X₀ d₁ l j =
      ∑ x ∈ X₀, alphaTerm63 d₁ x := by
  exact sum_fiberwise63 X₀ l _

/-! ## 2. 系数奇偶与纯零点分组 -/

theorem zeta_four_eq_I : zeta 4 = Complex.I := by
  rw [zeta]
  have h : (2 * Real.pi * Complex.I / ((4 : ℕ) : ℂ)) =
      Real.pi / 2 * Complex.I := by
    rw [div_eq_iff (by norm_num)]
    push_cast
    ring
  rw [h]
  exact Complex.exp_pi_div_two_mul_I

theorem zeta_two_eq_neg_one : zeta 2 = -1 := by
  rw [zeta]
  have h : (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) =
      Real.pi * Complex.I := by
    rw [div_eq_iff (by norm_num)]
    push_cast
    ring
  rw [h]
  exact Complex.exp_pi_mul_I

/-- 首轴字符项取值于 `{1, i, -1, -i}`。 -/
theorem alphaTerm63_mem (d₁ : ZMod 4) (x : ZMod 4 × ZMod 9) :
    alphaTerm63 d₁ x = 1 ∨ alphaTerm63 d₁ x = Complex.I ∨
      alphaTerm63 d₁ x = -1 ∨ alphaTerm63 d₁ x = -Complex.I := by
  unfold alphaTerm63
  rw [zeta_four_eq_I]
  have hv : (x.1 * d₁).val < 4 := ZMod.val_lt _
  interval_cases h : (x.1 * d₁).val <;> simp [pow_succ]

/-- 高斯整数和的奇偶：`{1,i,-1,-i}` 项和的实部+虚部
与项数同奇偶。 -/
theorem gauss_parity {ι : Type*} [DecidableEq ι] (F : Finset ι) (t : ι → ℂ)
    (ht : ∀ x ∈ F, t x = 1 ∨ t x = Complex.I ∨
      t x = -1 ∨ t x = -Complex.I) :
    ∃ π m : ℤ, (∑ x ∈ F, t x).re + (∑ x ∈ F, t x).im = π ∧
      (F.card : ℤ) = π + 2 * m := by
  induction F using Finset.induction with
  | empty => exact ⟨0, 0, by simp⟩
  | insert a F ha ih =>
    obtain ⟨π, m, hπ, hm⟩ :=
      ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    have hsum : ∑ x ∈ insert a F, t x = t a + ∑ x ∈ F, t x :=
      Finset.sum_insert ha
    have hcard : ((insert a F).card : ℤ) = F.card + 1 := by
      rw [Finset.card_insert_of_notMem ha]
      push_cast
      ring
    have hterm : (t a).re + (t a).im = 1 ∨
        (t a).re + (t a).im = -1 := by
      rcases ht a (Finset.mem_insert_self a F) with h | h | h | h <;>
        rw [h] <;> simp
    have hreim : (∑ x ∈ insert a F, t x).re +
        (∑ x ∈ insert a F, t x).im =
        ((t a).re + (t a).im) +
          ((∑ x ∈ F, t x).re + (∑ x ∈ F, t x).im) := by
      rw [hsum]
      simp only [Complex.add_re, Complex.add_im]
      ring
    rcases hterm with h | h
    · exact ⟨π + 1, m, by rw [hreim, h, hπ]; push_cast; ring,
        by rw [hcard, hm]; ring⟩
    · exact ⟨π - 1, m + 1, by rw [hreim, h, hπ]; push_cast; ring,
        by rw [hcard, hm]; ring⟩

/-- 系数奇偶数据：`π_j = Re A_j + Im A_j ∈ ℤ`，
`s_j = π_j + 2m_j`；`A_j ≠ 0 ⇒ s_j ≥ 1`。 -/
theorem coeff63_parity (X₀ : Finset (ZMod 4 × ZMod 9))
    (d₁ : ZMod 4) (l j : ℕ) :
    ∃ π m : ℤ, (coeff63 X₀ d₁ l j).re +
        (coeff63 X₀ d₁ l j).im = π ∧
      (fiberCard63 X₀ l j : ℤ) = π + 2 * m := by
  unfold coeff63 fiberCard63
  exact gauss_parity _ _ (fun x _ => alphaTerm63_mem d₁ x)

theorem fiberCard63_pos_of_coeff_ne_zero
    {X₀ : Finset (ZMod 4 × ZMod 9)} {d₁ : ZMod 4} {l j : ℕ}
    (h : coeff63 X₀ d₁ l j ≠ 0) : 1 ≤ fiberCard63 X₀ l j := by
  by_contra hlt
  push Not at hlt
  interval_cases h0 : fiberCard63 X₀ l j
  unfold fiberCard63 at h0
  rw [Finset.card_eq_zero] at h0
  unfold coeff63 at h
  rw [h0] at h
  simp at h

/-- `ZMod 4` 中阶 2 元恰为 2，阶 4 元 val 为 1 或 3。 -/
theorem eq_two_of_addOrderOf_eq_two {d₁ : ZMod 4}
    (h : addOrderOf d₁ = 2) : d₁ = 2 := by
  have hv : d₁.val < 4 := ZMod.val_lt _
  have hord : addOrderOf d₁ = 4 / Nat.gcd 4 d₁.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val d₁]
    exact ZMod.addOrderOf_coe _ (by norm_num)
  interval_cases hval : d₁.val
  · rw [h] at hord; norm_num at hord
  · rw [h] at hord; norm_num at hord
  · exact ZMod.val_injective 4 (by rw [hval]; rfl)
  · rw [h] at hord; norm_num at hord

theorem val_eq_one_or_three_of_addOrderOf_eq_four {d₁ : ZMod 4}
    (h : addOrderOf d₁ = 4) : d₁.val = 1 ∨ d₁.val = 3 := by
  have hv : d₁.val < 4 := ZMod.val_lt _
  have hord : addOrderOf d₁ = 4 / Nat.gcd 4 d₁.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val d₁]
    exact ZMod.addOrderOf_coe _ (by norm_num)
  interval_cases hval : d₁.val
  · rw [h] at hord; norm_num at hord
  · exact Or.inl rfl
  · rw [h] at hord; norm_num at hord
  · exact Or.inr rfl

/-- 纯 Q 零点 ⟺ 首轴字符和为零（`d₁` 阶 `2^k`）。 -/
theorem pureZeroQ22_iff_sum_alphaTerm_eq_zero
    {X₀ : Finset (ZMod 4 × ZMod 9)} {d₁ : ZMod 4} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hord : addOrderOf d₁ = 2 ^ k) :
    PureZeroQ22 (q := 2) (r := 3) X₀ k ↔ ∑ x ∈ X₀, alphaTerm63 d₁ x = 0 := by
  interval_cases k
  · -- k = 1：d₁ = 2，两边皆 Σ (-1)^{x₁.val}
    have hd₁ : d₁ = 2 := eq_two_of_addOrderOf_eq_two (by
      simpa using hord)
    have hterm : ∀ x : ZMod 4 × ZMod 9,
        ZMod.stdAddChar ((x.1.val : ZMod (2 ^ 1))) =
          alphaTerm63 d₁ x := by
      intro x
      rw [stdChar_eq_zeta_pow, ZMod.val_natCast,
        show (2 : ℕ) ^ 1 = 2 from rfl, zeta_two_eq_neg_one]
      unfold alphaTerm63
      rw [hd₁, zeta_four_eq_I]
      have hv : x.1.val < 4 := ZMod.val_lt _
      have hmul : (x.1 * 2).val = x.1.val * 2 % 4 := by
        rw [ZMod.val_mul]
        rfl
      interval_cases h : x.1.val <;> simp [hmul, h]
    unfold PureZeroQ22
    exact Finset.sum_congr rfl (fun x _ => hterm x) ▸ Iff.rfl
  · -- k = 2：d₁.val = 1 或 3
    have hval := val_eq_one_or_three_of_addOrderOf_eq_four (by
      simpa using hord)
    have hterm : ∀ x : ZMod 4 × ZMod 9,
        alphaTerm63 d₁ x = zeta 4 ^ (x.1.val * d₁.val) := by
      intro x
      unfold alphaTerm63
      apply zeta_pow_modEq (by norm_num)
      rw [ZMod.val_mul]
      exact Nat.mod_modEq _ _
    have hpure : PureZeroQ22 (q := 2) (r := 3) X₀ 2 =
        (∑ x ∈ X₀, zeta 4 ^ x.1.val = 0) := by
      unfold PureZeroQ22
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [stdChar_eq_zeta_pow]
      have hval2 : ((x.1.val : ZMod (2 ^ 2))).val = x.1.val := by
        rw [ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [hval2]
      norm_num
    rw [hpure]
    rcases hval with hv | hv
    · rw [Finset.sum_congr rfl (fun x _ => by
        rw [hterm x, hv, mul_one] : ∀ x ∈ X₀,
          alphaTerm63 d₁ x = zeta 4 ^ x.1.val)]
    · -- α 项 = 纯项的共轭
      have hconj : ∀ x : ZMod 4 × ZMod 9,
          alphaTerm63 d₁ x = starRingEnd ℂ (zeta 4 ^ x.1.val) := by
        intro x
        rw [hterm x, hv, zeta_four_eq_I]
        have hvx : x.1.val < 4 := ZMod.val_lt _
        interval_cases h : x.1.val <;> simp [h, pow_succ]
      rw [Finset.sum_congr rfl (fun x _ => hconj x),
        ← map_sum]
      constructor
      · intro h
        rw [h]
        simp
      · intro h
        have := congrArg (starRingEnd ℂ) h
        simpa using this

/-- 纯 R 零点的纤维分组形式。 -/
theorem pureZeroR22_eq_sum_fiberCard
    (X₀ : Finset (ZMod 4 × ZMod 9)) (l : ℕ) :
    PureZeroR22 (q := 2) (r := 3) X₀ l ↔
      ∑ j ∈ Finset.range (3 ^ l),
        (fiberCard63 X₀ l j : ℂ) * zeta (3 ^ l) ^ j = 0 := by
  classical
  have heq : (∑ x ∈ X₀,
        ZMod.stdAddChar ((x.2.val : ZMod (3 ^ l)))) =
      ∑ j ∈ Finset.range (3 ^ l),
        (fiberCard63 X₀ l j : ℂ) * zeta (3 ^ l) ^ j := by
    rw [(sum_fiberwise63 X₀ l _).symm]
    apply Finset.sum_congr rfl
    intro j _
    have hterm : ∀ x ∈ X₀.filter (fun x => x.2.val % 3 ^ l = j),
        ZMod.stdAddChar ((x.2.val : ZMod (3 ^ l))) =
          zeta (3 ^ l) ^ j := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [stdChar_eq_zeta_pow, ZMod.val_natCast, hx.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rfl
  unfold PureZeroR22
  exact ⟨fun h => heq.symm.trans h, fun h => heq.trans h⟩

theorem zeta_nine_pow_three : zeta 9 ^ 3 = zeta 3 := by
  have h := zeta_pow_mul_div (s := 3) (t := 3) (k := 1)
    (by norm_num) (by norm_num)
  simpa using h

/-- `l = 1` 纤维等分布 ⇒ 纯 R 零。 -/
theorem pureZeroR22_one_of_fiberCard_eq
    {X₀ : Finset (ZMod 4 × ZMod 9)}
    (h : fiberCard63 X₀ 1 0 = fiberCard63 X₀ 1 1 ∧
      fiberCard63 X₀ 1 1 = fiberCard63 X₀ 1 2) :
    PureZeroR22 (q := 2) (r := 3) X₀ 1 := by
  rw [pureZeroR22_eq_sum_fiberCard]
  norm_num [Finset.sum_range_succ]
  rw [← h.2, ← h.1]
  have hc := cube_root_sum_zeta3
  linear_combination (fiberCard63 X₀ 1 0 : ℂ) * hc

/-- `l = 2` 纤维模 3 类等分布 ⇒ 纯 R 零。 -/
theorem pureZeroR22_two_of_fiberCard_eq
    {X₀ : Finset (ZMod 4 × ZMod 9)}
    (h : fiberCard63 X₀ 2 0 = fiberCard63 X₀ 2 3 ∧
      fiberCard63 X₀ 2 3 = fiberCard63 X₀ 2 6 ∧
      fiberCard63 X₀ 2 1 = fiberCard63 X₀ 2 4 ∧
      fiberCard63 X₀ 2 4 = fiberCard63 X₀ 2 7 ∧
      fiberCard63 X₀ 2 2 = fiberCard63 X₀ 2 5 ∧
      fiberCard63 X₀ 2 5 = fiberCard63 X₀ 2 8) :
    PureZeroR22 (q := 2) (r := 3) X₀ 2 := by
  rw [pureZeroR22_eq_sum_fiberCard]
  norm_num [Finset.sum_range_succ]
  rw [← h.2.2.2.2.2, ← h.2.2.2.2.1, ← h.2.2.2.1, ← h.2.2.1,
    ← h.2.1, ← h.1]
  have hc := cube_root_sum_zeta3
  have h9 : zeta 9 ^ 3 - zeta 3 = 0 := by
    rw [zeta_nine_pow_three]; ring
  linear_combination
    ((fiberCard63 X₀ 2 0 : ℂ) +
      (fiberCard63 X₀ 2 1 : ℂ) * zeta 9 +
      (fiberCard63 X₀ 2 2 : ℂ) * zeta 9 ^ 2) * hc +
    ((fiberCard63 X₀ 2 0 : ℂ) +
      (fiberCard63 X₀ 2 1 : ℂ) * zeta 9 +
      (fiberCard63 X₀ 2 2 : ℂ) * zeta 9 ^ 2) *
      (1 + zeta 9 ^ 3 + zeta 3) * h9


/-! ## 3. 分裂引理：`|X₀| ∈ {3,6}` 时混合零必纯 -/

/-- 本原三次根的立方和。 -/
theorem cube_sum_eq_zero63 {ω : ℂ} (h3 : ω ^ 3 = 1)
    (h1 : ω ≠ 1) : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h1)

/-- 三次根两共轭方程 ⇒ 三系数相等。 -/
theorem coeff_eq_of_cube_eqns63 {A₀ A₁ A₂ ω : ℂ}
    (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (h0 : ω ≠ 0)
    (heq1 : A₀ + A₁ * ω + A₂ * ω ^ 2 = 0)
    (heq2 : A₀ + A₁ * ω ^ 2 + A₂ * ω = 0) :
    A₀ = A₁ ∧ A₁ = A₂ := by
  have hcube : 1 + ω + ω ^ 2 = 0 := cube_sum_eq_zero63 h3 h1
  have hdiff : (A₁ - A₂) * (ω - ω ^ 2) = 0 := by
    linear_combination heq1 - heq2
  have hωne : ω - ω ^ 2 ≠ 0 := by
    intro h
    have h' : ω * (1 - ω) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact h0 h''
    · exact h1 (by linear_combination -h'')
  have hA12 : A₁ = A₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hωne)
  have hA01 : A₀ - A₁ = 0 := by
    linear_combination heq1 - A₁ * hcube + ω ^ 2 * hA12
  exact ⟨sub_eq_zero.mp hA01, hA12⟩


/-- 单类纤维相等：同奇偶且（偶类和 0 或正类和 3/6）。 -/
theorem class_eq63 {a b c : ℕ} (hpar1 : a % 2 = b % 2)
    (hpar2 : b % 2 = c % 2)
    (h : (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ a + b + c = 0) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ (a + b + c = 3 ∨ a + b + c = 6))) :
    a = b ∧ b = c := by
  rcases h with h | h <;> omega

/-- 三类和的取值：每类或偶或（≥3 且 ≠4），总和 3/6，
至少一类后者，则每类和 ∈ {0,3,6}。 -/
theorem c_values63 {C0 C1 C2 : ℕ}
    (h0 : C0 % 2 = 0 ∨ (3 ≤ C0 ∧ C0 ≠ 4))
    (h1 : C1 % 2 = 0 ∨ (3 ≤ C1 ∧ C1 ≠ 4))
    (h2 : C2 % 2 = 0 ∨ (3 ≤ C2 ∧ C2 ≠ 4))
    (htot : C0 + C1 + C2 = 3 ∨ C0 + C1 + C2 = 6)
    (hsome : (3 ≤ C0 ∧ C0 ≠ 4) ∨ (3 ≤ C1 ∧ C1 ≠ 4) ∨
      (3 ≤ C2 ∧ C2 ≠ 4)) :
    (C0 = 0 ∨ C0 = 3 ∨ C0 = 6) ∧ (C1 = 0 ∨ C1 = 3 ∨ C1 = 6) ∧
      (C2 = 0 ∨ C2 = 3 ∨ C2 = 6) := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases htot with htot | htot <;>
    rcases hsome with hsome | hsome | hsome
  all_goals
    have hCv0 : C0 = 0 ∨ C0 = 3 ∨ C0 = 6 := by
      by_cases h : C0 = 0
      · exact Or.inl h
      · by_cases h' : C0 = 3
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (by omega))
    have hCv1 : C1 = 0 ∨ C1 = 3 ∨ C1 = 6 := by
      by_cases h : C1 = 0
      · exact Or.inl h
      · by_cases h' : C1 = 3
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (by omega))
    have hCv2 : C2 = 0 ∨ C2 = 3 ∨ C2 = 6 := by
      by_cases h : C2 = 0
      · exact Or.inl h
      · by_cases h' : C2 = 3
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (by omega))
    exact ⟨hCv0, hCv1, hCv2⟩

/-- 纤维等分布的纯算术核心：三模 3 类各同奇偶 π，每类或
π=0（偶纤维）或三纤维皆 ≥1，至少一类后者，总数 3/6，
则类内纤维相等。 -/
theorem fiber_class_eq_of_parity63
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 : ℕ}
    {π0 π1 π2 m0 m1 m2 m3 m4 m5 m6 m7 m8 : ℤ}
    (hm0 : (s0 : ℤ) = π0 + 2 * m0) (hm1 : (s1 : ℤ) = π1 + 2 * m1)
    (hm2 : (s2 : ℤ) = π2 + 2 * m2) (hm3 : (s3 : ℤ) = π0 + 2 * m3)
    (hm4 : (s4 : ℤ) = π1 + 2 * m4) (hm5 : (s5 : ℤ) = π2 + 2 * m5)
    (hm6 : (s6 : ℤ) = π0 + 2 * m6) (hm7 : (s7 : ℤ) = π1 + 2 * m7)
    (hm8 : (s8 : ℤ) = π2 + 2 * m8)
    (htot : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 = 3 ∨
      s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 = 6)
    (hc0 : π0 = 0 ∨ (1 ≤ s0 ∧ 1 ≤ s3 ∧ 1 ≤ s6))
    (hc1 : π1 = 0 ∨ (1 ≤ s1 ∧ 1 ≤ s4 ∧ 1 ≤ s7))
    (hc2 : π2 = 0 ∨ (1 ≤ s2 ∧ 1 ≤ s5 ∧ 1 ≤ s8))
    (hsome : (1 ≤ s0 ∧ 1 ≤ s3 ∧ 1 ≤ s6) ∨
      (1 ≤ s1 ∧ 1 ≤ s4 ∧ 1 ≤ s7) ∨ (1 ≤ s2 ∧ 1 ≤ s5 ∧ 1 ≤ s8)) :
    s0 = s3 ∧ s3 = s6 ∧ s1 = s4 ∧ s4 = s7 ∧ s2 = s5 ∧ s5 = s8 := by
  have hpar0 : s0 % 2 = s3 % 2 ∧ s3 % 2 = s6 % 2 := by
    clear hm1 hm2 hm4 hm5 hm7 hm8 htot hc0 hc1 hc2 hsome; omega
  have hpar1 : s1 % 2 = s4 % 2 ∧ s4 % 2 = s7 % 2 := by
    clear hm0 hm2 hm3 hm5 hm6 hm8 htot hc0 hc1 hc2 hsome hpar0; omega
  have hpar2 : s2 % 2 = s5 % 2 ∧ s5 % 2 = s8 % 2 := by
    clear hm0 hm1 hm3 hm4 hm6 hm7 htot hc0 hc1 hc2 hsome hpar0 hpar1; omega
  have hclass0 : (s0 % 2 = 0 ∧ s3 % 2 = 0 ∧ s6 % 2 = 0) ∨
      (1 ≤ s0 ∧ 1 ≤ s3 ∧ 1 ≤ s6) := by
    clear hm1 hm2 hm4 hm5 hm7 hm8 htot hc1 hc2 hsome hpar0 hpar1 hpar2
    rcases hc0 with h | h
    · left; omega
    · right; exact h
  have hclass1 : (s1 % 2 = 0 ∧ s4 % 2 = 0 ∧ s7 % 2 = 0) ∨
      (1 ≤ s1 ∧ 1 ≤ s4 ∧ 1 ≤ s7) := by
    clear hm0 hm2 hm3 hm5 hm6 hm8 htot hc0 hc2 hsome hpar0 hpar1 hpar2 hclass0
    rcases hc1 with h | h
    · left; omega
    · right; exact h
  have hclass2 : (s2 % 2 = 0 ∧ s5 % 2 = 0 ∧ s8 % 2 = 0) ∨
      (1 ≤ s2 ∧ 1 ≤ s5 ∧ 1 ≤ s8) := by
    clear hm0 hm1 hm3 hm4 hm6 hm7 htot hc0 hc1 hsome hpar0 hpar1 hpar2 hclass0 hclass1
    rcases hc2 with h | h
    · left; omega
    · right; exact h
  set C0 := s0 + s3 + s6 with hC0def
  set C1 := s1 + s4 + s7 with hC1def
  set C2 := s2 + s5 + s8 with hC2def
  have htotC : C0 + C1 + C2 = 3 ∨ C0 + C1 + C2 = 6 := by
    clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hc0 hc1 hc2 hsome hpar0 hpar1 hpar2 hclass0 hclass1 hclass2
    have hsum : C0 + C1 + C2 =
        s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by
      rw [hC0def, hC1def, hC2def]; ring
    rcases htot with h | h
    · left; omega
    · right; omega
  have hC0fact : C0 % 2 = 0 ∨ (3 ≤ C0 ∧ C0 ≠ 4) := by
    clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hsome hpar1 hpar2 hclass1 hclass2 hC1def hC2def htotC
    rcases hclass0 with h | h
    · left; omega
    · right; constructor <;> omega
  have hC1fact : C1 % 2 = 0 ∨ (3 ≤ C1 ∧ C1 ≠ 4) := by
    clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hsome hpar0 hpar2 hclass0 hclass2 hC0def hC2def htotC hC0fact
    rcases hclass1 with h | h
    · left; omega
    · right; constructor <;> omega
  have hC2fact : C2 % 2 = 0 ∨ (3 ≤ C2 ∧ C2 ≠ 4) := by
    clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hsome hpar0 hpar1 hclass0 hclass1 hC0def hC1def htotC hC0fact hC1fact
    rcases hclass2 with h | h
    · left; omega
    · right; constructor <;> omega
  have hsomeC : (3 ≤ C0 ∧ C0 ≠ 4) ∨ (3 ≤ C1 ∧ C1 ≠ 4) ∨
      (3 ≤ C2 ∧ C2 ≠ 4) := by
    rcases hsome with h | h | h
    · exact Or.inl ⟨by clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hpar1 hpar2 hclass0 hclass1 hclass2 hC1def hC2def htotC hC0fact hC1fact hC2fact; omega,
        by clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hpar1 hpar2 hclass0 hclass1 hclass2 hC1def hC2def htotC hC0fact hC1fact hC2fact; omega⟩
    · exact Or.inr (Or.inl ⟨by clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hpar0 hpar2 hclass0 hclass1 hclass2 hC0def hC2def htotC hC0fact hC1fact hC2fact; omega,
        by clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hpar0 hpar2 hclass0 hclass1 hclass2 hC0def hC2def htotC hC0fact hC1fact hC2fact; omega⟩)
    · exact Or.inr (Or.inr ⟨by clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hpar0 hpar1 hclass0 hclass1 hclass2 hC0def hC1def htotC hC0fact hC1fact hC2fact; omega,
        by clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 htot hc0 hc1 hc2 hpar0 hpar1 hclass0 hclass1 hclass2 hC0def hC1def htotC hC0fact hC1fact hC2fact; omega⟩)
  obtain ⟨hCv0, hCv1, hCv2⟩ :=
    c_values63 hC0fact hC1fact hC2fact htotC hsomeC
  clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hc0 hc1 hc2 htot
  have hsum0 : (s0 % 2 = 0 ∧ s3 % 2 = 0 ∧ s6 % 2 = 0 ∧
        s0 + s3 + s6 = 0) ∨
      (1 ≤ s0 ∧ 1 ≤ s3 ∧ 1 ≤ s6 ∧
        (s0 + s3 + s6 = 3 ∨ s0 + s3 + s6 = 6)) := by
    clear hpar1 hpar2 hclass1 hclass2 hC0fact hC1fact hC2fact hsomeC hCv1 hCv2
    by_cases hC0 : C0 = 0
    · rcases hclass0 with h | h
      · exact Or.inl ⟨h.1, h.2.1, h.2.2, hC0⟩
      · exfalso; omega
    · right
      have hsum36 : s0 + s3 + s6 = 3 ∨ s0 + s3 + s6 = 6 := by
        rcases hCv0 with hC | hC | hC
        · exact absurd hC hC0
        · exact Or.inl hC
        · exact Or.inr hC
      have hp0 : 1 ≤ s0 := by
        rcases hCv0 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · exact hs.1
          · have hC1z : C1 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · have hC2z : C2 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
      have hp3 : 1 ≤ s3 := by
        rcases hCv0 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · exact hs.2.1
          · have hC1z : C1 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · have hC2z : C2 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
      have hp6 : 1 ≤ s6 := by
        rcases hCv0 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · exact hs.2.2
          · have hC1z : C1 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · have hC2z : C2 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
      exact ⟨hp0, hp3, hp6, hsum36⟩
  have hsum1 : (s1 % 2 = 0 ∧ s4 % 2 = 0 ∧ s7 % 2 = 0 ∧
        s1 + s4 + s7 = 0) ∨
      (1 ≤ s1 ∧ 1 ≤ s4 ∧ 1 ≤ s7 ∧
        (s1 + s4 + s7 = 3 ∨ s1 + s4 + s7 = 6)) := by
    clear hpar0 hpar2 hclass0 hclass2 hC0fact hC1fact hC2fact hsomeC hCv0 hCv2 hsum0
    by_cases hC0 : C1 = 0
    · rcases hclass1 with h | h
      · exact Or.inl ⟨h.1, h.2.1, h.2.2, hC0⟩
      · exfalso; omega
    · right
      have hsum36 : s1 + s4 + s7 = 3 ∨ s1 + s4 + s7 = 6 := by
        rcases hCv1 with hC | hC | hC
        · exact absurd hC hC0
        · exact Or.inl hC
        · exact Or.inr hC
      have hp1 : 1 ≤ s1 := by
        rcases hCv1 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · have hC0z : C0 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · exact hs.1
          · have hC2z : C2 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
      have hp4 : 1 ≤ s4 := by
        rcases hCv1 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · have hC0z : C0 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · exact hs.2.1
          · have hC2z : C2 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
      have hp7 : 1 ≤ s7 := by
        rcases hCv1 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · have hC0z : C0 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · exact hs.2.2
          · have hC2z : C2 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
      exact ⟨hp1, hp4, hp7, hsum36⟩
  have hsum2 : (s2 % 2 = 0 ∧ s5 % 2 = 0 ∧ s8 % 2 = 0 ∧
        s2 + s5 + s8 = 0) ∨
      (1 ≤ s2 ∧ 1 ≤ s5 ∧ 1 ≤ s8 ∧
        (s2 + s5 + s8 = 3 ∨ s2 + s5 + s8 = 6)) := by
    clear hpar0 hpar1 hclass0 hclass1 hC0fact hC1fact hC2fact hsomeC hCv0 hCv1 hsum0 hsum1
    by_cases hC0 : C2 = 0
    · rcases hclass2 with h | h
      · exact Or.inl ⟨h.1, h.2.1, h.2.2, hC0⟩
      · exfalso; omega
    · right
      have hsum36 : s2 + s5 + s8 = 3 ∨ s2 + s5 + s8 = 6 := by
        rcases hCv2 with hC | hC | hC
        · exact absurd hC hC0
        · exact Or.inl hC
        · exact Or.inr hC
      have hp2 : 1 ≤ s2 := by
        rcases hCv2 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · have hC0z : C0 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · have hC1z : C1 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · exact hs.1
      have hp5 : 1 ≤ s5 := by
        rcases hCv2 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · have hC0z : C0 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · have hC1z : C1 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · exact hs.2.1
      have hp8 : 1 ≤ s8 := by
        rcases hCv2 with hC | hC | hC
        · omega
        · omega
        · rcases hsome with hs | hs | hs
          · have hC0z : C0 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · have hC1z : C1 = 0 := by
              rcases htotC with ht | ht <;> omega
            omega
          · exact hs.2.2
      exact ⟨hp2, hp5, hp8, hsum36⟩
  have e0 := class_eq63 hpar0.1 hpar0.2 hsum0
  have e1 := class_eq63 hpar1.1 hpar1.2 hsum1
  have e2 := class_eq63 hpar2.1 hpar2.2 hsum2
  exact ⟨e0.1, e0.2, e1.1, e1.2, e2.1, e2.2⟩

/-- **分裂引理（no-both-unmarked，`C₄×C₉`、`|X₀|∈{3,6}`）**：
混合频率差 `(d₁,d₂)`（阶 `2^k,3^l`）处 Fourier 和为零，则
至少一轴纯零。Galois 共轭平均抽系数相等，奇偶+计数收尾。 -/
theorem pureZero_or_of_mixed_zero_card_three_six
    {X₀ : Finset (ZMod 4 × ZMod 9)} {d : ZMod 4 × ZMod 9}
    {k l : ℕ} (hN : X₀.card = 3 ∨ X₀.card = 6)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hl1 : 1 ≤ l) (hl2 : l ≤ 2)
    (hord1 : addOrderOf d.1 = 2 ^ k)
    (hord2 : addOrderOf d.2 = 3 ^ l)
    (hzero : ∑ x ∈ X₀, CRTBridge.productChar₂ x d = 0) :
    PureZeroQ22 (q := 2) (r := 3) X₀ k ∨
      PureZeroR22 (q := 2) (r := 3) X₀ l := by
  classical
  have hβeq : betaRoot63 d.2 = ZMod.stdAddChar d.2 := by
    unfold betaRoot63
    rw [stdChar_eq_zeta_pow]
  have hβprim : IsPrimitiveRoot (betaRoot63 d.2) (3 ^ l) := by
    rw [hβeq]
    have h := PaqBRC.SupportTiling.stdAddChar_isPrimitiveRoot_addOrder d.2
    rwa [hord2] at h
  have hβpow : (betaRoot63 d.2) ^ 3 ^ l = 1 := hβprim.pow_eq_one
  have hβne0 : betaRoot63 d.2 ≠ 0 :=
    hβprim.ne_zero (pow_ne_zero _ (by norm_num))
  -- Galois 共轭分组方程（指数约化 mod 3^l）
  have hSeq : ∀ u : ℕ, Nat.Coprime u 36 → u % 4 = 1 →
      ∑ j ∈ Finset.range (3 ^ l),
        coeff63 X₀ d.1 l j * (betaRoot63 d.2) ^ ((u * j) % 3 ^ l) = 0 := by
    intro u hu hu4
    have hgroup := sum_eq_sum_coeff63 (X₀ := X₀) (d := d) (l := l) (u := u) hβpow
    have hzero_u := sum_alpha_beta_pow_eq_zero_of_galois hzero hu hu4
    rw [hzero_u] at hgroup
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans hgroup.symm
    congr 1
    symm
    rw [← pow_mul, ← pow_mod_orderOf, ← hβprim.eq_orderOf]
  interval_cases l
  · -- l = 1
    norm_num at hβprim
    have hβ3 : (betaRoot63 d.2) ^ 3 = 1 := hβprim.pow_eq_one
    have hβ1 : betaRoot63 d.2 ≠ 1 := hβprim.ne_one (by norm_num)
    have hS1 := hSeq 1 (by decide) (by decide)
    have hS5 := hSeq 5 (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at hS1 hS5
    obtain ⟨hA01, hA12⟩ := coeff_eq_of_cube_eqns63 hβ3 hβ1 hβne0
      (A₀ := coeff63 X₀ d.1 1 0) (A₁ := coeff63 X₀ d.1 1 1)
      (A₂ := coeff63 X₀ d.1 1 2) (ω := betaRoot63 d.2)
      (by linear_combination hS1) (by linear_combination hS5)
    choose π m hπ hm using fun j => coeff63_parity X₀ d.1 1 j
    have hπeq01 : π 0 = π 1 := by
      have h : (π 0 : ℝ) = π 1 := by
        rw [← hπ 0, ← hπ 1, hA01]
      exact_mod_cast h
    have hπeq12 : π 1 = π 2 := by
      have h : (π 1 : ℝ) = π 2 := by
        rw [← hπ 1, ← hπ 2, hA12]
      exact_mod_cast h
    have htot := sum_fiberCard63 X₀ 1
    norm_num [Finset.sum_range_succ] at htot
    by_cases hA0 : coeff63 X₀ d.1 1 0 = 0
    · left
      rw [pureZeroQ22_iff_sum_alphaTerm_eq_zero hk1 hk2 hord1]
      have hsum := sum_coeff63 X₀ d.1 1
      norm_num [Finset.sum_range_succ] at hsum
      linear_combination -hsum + 3 * hA0 - hA01 - hA01 - hA12
    · right
      apply pureZeroR22_one_of_fiberCard_eq
      have hp0 : 1 ≤ fiberCard63 X₀ 1 0 :=
        fiberCard63_pos_of_coeff_ne_zero hA0
      have hp1 : 1 ≤ fiberCard63 X₀ 1 1 :=
        fiberCard63_pos_of_coeff_ne_zero (by rw [← hA01]; exact hA0)
      have hp2 : 1 ≤ fiberCard63 X₀ 1 2 :=
        fiberCard63_pos_of_coeff_ne_zero (by
          rw [← hA12, ← hA01]; exact hA0)
      have hm0 := hm 0
      have hm1 := hm 1
      have hm2 := hm 2
      omega
  · -- l = 2
    norm_num at hβprim
    have hβ9 : (betaRoot63 d.2) ^ 9 = 1 := hβprim.pow_eq_one
    have hω3 : ((betaRoot63 d.2) ^ 3) ^ 3 = 1 := by
      rw [← pow_mul]; exact hβ9
    have hω1 : (betaRoot63 d.2) ^ 3 ≠ 1 :=
      hβprim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hω0 : (betaRoot63 d.2) ^ 3 ≠ 0 := pow_ne_zero _ hβne0
    have hPhi : 1 + (betaRoot63 d.2) ^ 3 + (betaRoot63 d.2) ^ 6 = 0 := by
      have h := cube_sum_eq_zero63 hω3 hω1
      linear_combination h
    have hS1 := hSeq 1 (by decide) (by decide)
    have hS13 := hSeq 13 (by decide) (by decide)
    have hS25 := hSeq 25 (by decide) (by decide)
    have hS29 := hSeq 29 (by decide) (by decide)
    have hS5 := hSeq 5 (by decide) (by decide)
    have hS17 := hSeq 17 (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at hS1 hS13 hS25 hS29 hS5 hS17
    have hE0 : coeff63 X₀ d.1 2 0 + coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 6 * ((betaRoot63 d.2) ^ 3) ^ 2 = 0 := by
      have hscaled : 3 * (coeff63 X₀ d.1 2 0 + coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 6 * ((betaRoot63 d.2) ^ 3) ^ 2) = 0 := by
        linear_combination hS1 + hS13 + hS25 + (-coeff63 X₀ d.1 2 1 * (betaRoot63 d.2) ^ 1 - coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 1 - coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 1 - coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 2 - coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 2 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 2) * hPhi
      exact (mul_eq_zero.mp hscaled).resolve_left (by norm_num)
    have hE1 : coeff63 X₀ d.1 2 1 + coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 7 * ((betaRoot63 d.2) ^ 3) ^ 2 = 0 := by
      have hscaled : 3 * (betaRoot63 d.2) ^ 7 * (coeff63 X₀ d.1 2 1 + coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 7 * ((betaRoot63 d.2) ^ 3) ^ 2) = 0 := by
        linear_combination (betaRoot63 d.2) ^ 6 * hS1 + (betaRoot63 d.2) ^ 3 * hS13 + hS25 + (-coeff63 X₀ d.1 2 0 - coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 1 - coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 6 + 2 * coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 7 - 2 * coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 8 + coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 2) * hPhi
      exact (mul_eq_zero.mp hscaled).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hβne0))
    have hE2 : coeff63 X₀ d.1 2 2 + coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 8 * ((betaRoot63 d.2) ^ 3) ^ 2 = 0 := by
      have hscaled : 3 * (betaRoot63 d.2) ^ 14 * (coeff63 X₀ d.1 2 2 + coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 8 * ((betaRoot63 d.2) ^ 3) ^ 2) = 0 := by
        linear_combination (betaRoot63 d.2) ^ 12 * hS1 + (betaRoot63 d.2) ^ 6 * hS13 + hS25 + (-coeff63 X₀ d.1 2 0 * (betaRoot63 d.2) ^ 6 + coeff63 X₀ d.1 2 0 * (betaRoot63 d.2) ^ 3 - coeff63 X₀ d.1 2 0 - coeff63 X₀ d.1 2 1 * (betaRoot63 d.2) ^ 7 + coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 8 - coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 9 + coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 6 - coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 3 - coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 10 + coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 1 + 2 * coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 11 - 2 * coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 8 - coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 12 + coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 9 - coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 6 - coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 13 + coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 10 - coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 4 + 2 * coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 14 - 2 * coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 11 + coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 2) * hPhi
      exact (mul_eq_zero.mp hscaled).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hβne0))
    have hE0' : coeff63 X₀ d.1 2 0 + coeff63 X₀ d.1 2 3 * ((betaRoot63 d.2) ^ 3) ^ 2 + coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 3 = 0 := by
      have hscaled : 3 * (coeff63 X₀ d.1 2 0 + coeff63 X₀ d.1 2 3 * ((betaRoot63 d.2) ^ 3) ^ 2 + coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 3) = 0 := by
        linear_combination hS29 + hS5 + hS17 + (-coeff63 X₀ d.1 2 1 * (betaRoot63 d.2) ^ 2 - coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 1 - coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 2 - coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 1 - coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 2 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 1) * hPhi
      exact (mul_eq_zero.mp hscaled).resolve_left (by norm_num)
    have hE1' : coeff63 X₀ d.1 2 1 + coeff63 X₀ d.1 2 4 * ((betaRoot63 d.2) ^ 3) ^ 2 + coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 3 = 0 := by
      have hscaled : 3 * (betaRoot63 d.2) ^ 8 * (coeff63 X₀ d.1 2 1 + coeff63 X₀ d.1 2 4 * ((betaRoot63 d.2) ^ 3) ^ 2 + coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 3) = 0 := by
        linear_combination (betaRoot63 d.2) ^ 6 * hS29 + (betaRoot63 d.2) ^ 3 * hS5 + hS17 + (-coeff63 X₀ d.1 2 0 - coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 6 + 2 * coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 8 - 2 * coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 3 + coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 2 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 7 + coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 1) * hPhi
      exact (mul_eq_zero.mp hscaled).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hβne0))
    have hE2' : coeff63 X₀ d.1 2 2 + coeff63 X₀ d.1 2 5 * ((betaRoot63 d.2) ^ 3) ^ 2 + coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 3 = 0 := by
      have hscaled : 3 * (betaRoot63 d.2) ^ 16 * (coeff63 X₀ d.1 2 2 + coeff63 X₀ d.1 2 5 * ((betaRoot63 d.2) ^ 3) ^ 2 + coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 3) = 0 := by
        linear_combination (betaRoot63 d.2) ^ 12 * hS29 + (betaRoot63 d.2) ^ 6 * hS5 + hS17 + (-coeff63 X₀ d.1 2 0 * (betaRoot63 d.2) ^ 6 + coeff63 X₀ d.1 2 0 * (betaRoot63 d.2) ^ 3 - coeff63 X₀ d.1 2 0 - coeff63 X₀ d.1 2 1 * (betaRoot63 d.2) ^ 8 + 2 * coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 10 - 2 * coeff63 X₀ d.1 2 2 * (betaRoot63 d.2) ^ 7 - coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 12 + coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 9 - coeff63 X₀ d.1 2 3 * (betaRoot63 d.2) ^ 6 - coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 14 + coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 11 - coeff63 X₀ d.1 2 4 * (betaRoot63 d.2) ^ 5 + 3 * coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 16 - 3 * coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 13 + coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 7 - coeff63 X₀ d.1 2 5 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 9 + coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 6 - coeff63 X₀ d.1 2 6 * (betaRoot63 d.2) ^ 3 - coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 11 + coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 5 - coeff63 X₀ d.1 2 7 * (betaRoot63 d.2) ^ 2 + 2 * coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 13 - 2 * coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 10 + coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 4 - coeff63 X₀ d.1 2 8 * (betaRoot63 d.2) ^ 1) * hPhi
      exact (mul_eq_zero.mp hscaled).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hβne0))
    obtain ⟨hA03, hA36⟩ := coeff_eq_of_cube_eqns63 hω3 hω1 hω0
      (A₀ := coeff63 X₀ d.1 2 0) (A₁ := coeff63 X₀ d.1 2 3)
      (A₂ := coeff63 X₀ d.1 2 6) (ω := (betaRoot63 d.2) ^ 3) hE0 hE0'
    obtain ⟨hA14, hA47⟩ := coeff_eq_of_cube_eqns63 hω3 hω1 hω0
      (A₀ := coeff63 X₀ d.1 2 1) (A₁ := coeff63 X₀ d.1 2 4)
      (A₂ := coeff63 X₀ d.1 2 7) (ω := (betaRoot63 d.2) ^ 3) hE1 hE1'
    obtain ⟨hA25, hA58⟩ := coeff_eq_of_cube_eqns63 hω3 hω1 hω0
      (A₀ := coeff63 X₀ d.1 2 2) (A₁ := coeff63 X₀ d.1 2 5)
      (A₂ := coeff63 X₀ d.1 2 8) (ω := (betaRoot63 d.2) ^ 3) hE2 hE2'
    have hA06 : coeff63 X₀ d.1 2 0 = coeff63 X₀ d.1 2 6 := hA03.trans hA36
    have hA17 : coeff63 X₀ d.1 2 1 = coeff63 X₀ d.1 2 7 := hA14.trans hA47
    have hA28 : coeff63 X₀ d.1 2 2 = coeff63 X₀ d.1 2 8 := hA25.trans hA58
    choose π m hπ hm using fun j => coeff63_parity X₀ d.1 2 j
    have hπeq : ∀ a b : ℕ, coeff63 X₀ d.1 2 a = coeff63 X₀ d.1 2 b →
        π a = π b := by
      intro a b hab
      have h : (π a : ℝ) = π b := by rw [← hπ a, ← hπ b, hab]
      exact_mod_cast h
    have hπ03 := hπeq 0 3 hA03
    have hπ36 := hπeq 3 6 hA36
    have hπ14 := hπeq 1 4 hA14
    have hπ47 := hπeq 4 7 hA47
    have hπ25 := hπeq 2 5 hA25
    have hπ58 := hπeq 5 8 hA58
    have htot := sum_fiberCard63 X₀ 2
    norm_num [Finset.sum_range_succ] at htot
    by_cases hsumclass :
        coeff63 X₀ d.1 2 0 + coeff63 X₀ d.1 2 1 +
          coeff63 X₀ d.1 2 2 = 0
    · left
      rw [pureZeroQ22_iff_sum_alphaTerm_eq_zero hk1 hk2 hord1]
      have hsum := sum_coeff63 X₀ d.1 2
      norm_num [Finset.sum_range_succ] at hsum
      linear_combination -hsum + 3 * hsumclass - hA03 - hA06 -
        hA14 - hA17 - hA25 - hA28
    · right
      apply pureZeroR22_two_of_fiberCard_eq
      have hpos : ∀ j : ℕ, coeff63 X₀ d.1 2 j ≠ 0 →
          1 ≤ fiberCard63 X₀ 2 j :=
        fun j hj => fiberCard63_pos_of_coeff_ne_zero hj
      have hπz : ∀ j : ℕ, coeff63 X₀ d.1 2 j = 0 → π j = 0 := by
        intro j hj
        have h : (π j : ℝ) = 0 := by rw [← hπ j, hj]; simp
        exact_mod_cast h
      have hdisj : ∀ j : ℕ, π j = 0 ∨ 1 ≤ fiberCard63 X₀ 2 j := by
        intro j
        rcases eq_or_ne (coeff63 X₀ d.1 2 j) 0 with hj | hj
        · exact Or.inl (hπz j hj)
        · exact Or.inr (hpos j hj)
      have hm0 := hm 0
      have hm1 := hm 1
      have hm2 := hm 2
      have hm3 := hm 3
      have hm4 := hm 4
      have hm5 := hm 5
      have hm6 := hm 6
      have hm7 := hm 7
      have hm8 := hm 8
      rw [← hπ03] at hm3
      rw [← hπ36, ← hπ03] at hm6
      rw [← hπ14] at hm4
      rw [← hπ47, ← hπ14] at hm7
      rw [← hπ25] at hm5
      rw [← hπ58, ← hπ25] at hm8
      have htotN : fiberCard63 X₀ 2 0 + fiberCard63 X₀ 2 1 +
            fiberCard63 X₀ 2 2 + fiberCard63 X₀ 2 3 +
            fiberCard63 X₀ 2 4 + fiberCard63 X₀ 2 5 +
            fiberCard63 X₀ 2 6 + fiberCard63 X₀ 2 7 +
            fiberCard63 X₀ 2 8 = 3 ∨
          fiberCard63 X₀ 2 0 + fiberCard63 X₀ 2 1 +
            fiberCard63 X₀ 2 2 + fiberCard63 X₀ 2 3 +
            fiberCard63 X₀ 2 4 + fiberCard63 X₀ 2 5 +
            fiberCard63 X₀ 2 6 + fiberCard63 X₀ 2 7 +
            fiberCard63 X₀ 2 8 = 6 := by
        rcases hN with h | h
        · exact Or.inl (htot.trans h)
        · exact Or.inr (htot.trans h)
      -- 全零类由 hsumclass 排除：至少一类系数非零，
      -- 该类三纤维皆 ≥1；其余类或 π=0（偶纤维）或皆 ≥1。
      rcases eq_or_ne (coeff63 X₀ d.1 2 0) 0 with hz0 | hz0 <;>
        rcases eq_or_ne (coeff63 X₀ d.1 2 1) 0 with hz1 | hz1 <;>
        rcases eq_or_ne (coeff63 X₀ d.1 2 2) 0 with hz2 | hz2
      · exfalso
        apply hsumclass
        rw [hz0, hz1, hz2]; ring
      all_goals
        have hcond0 : π 0 = 0 ∨ (1 ≤ fiberCard63 X₀ 2 0 ∧
            1 ≤ fiberCard63 X₀ 2 3 ∧ 1 ≤ fiberCard63 X₀ 2 6) := by
          first
            | exact Or.inl (hπz 0 hz0)
            | exact Or.inr ⟨hpos 0 hz0,
                hpos 3 (by rw [← hA03]; exact hz0),
                hpos 6 (by rw [← hA06]; exact hz0)⟩
        have hcond1 : π 1 = 0 ∨ (1 ≤ fiberCard63 X₀ 2 1 ∧
            1 ≤ fiberCard63 X₀ 2 4 ∧ 1 ≤ fiberCard63 X₀ 2 7) := by
          first
            | exact Or.inl (hπz 1 hz1)
            | exact Or.inr ⟨hpos 1 hz1,
                hpos 4 (by rw [← hA14]; exact hz1),
                hpos 7 (by rw [← hA17]; exact hz1)⟩
        have hcond2 : π 2 = 0 ∨ (1 ≤ fiberCard63 X₀ 2 2 ∧
            1 ≤ fiberCard63 X₀ 2 5 ∧ 1 ≤ fiberCard63 X₀ 2 8) := by
          first
            | exact Or.inl (hπz 2 hz2)
            | exact Or.inr ⟨hpos 2 hz2,
                hpos 5 (by rw [← hA25]; exact hz2),
                hpos 8 (by rw [← hA28]; exact hz2)⟩
        have hsome : (1 ≤ fiberCard63 X₀ 2 0 ∧
              1 ≤ fiberCard63 X₀ 2 3 ∧ 1 ≤ fiberCard63 X₀ 2 6) ∨
            (1 ≤ fiberCard63 X₀ 2 1 ∧ 1 ≤ fiberCard63 X₀ 2 4 ∧
              1 ≤ fiberCard63 X₀ 2 7) ∨
            (1 ≤ fiberCard63 X₀ 2 2 ∧ 1 ≤ fiberCard63 X₀ 2 5 ∧
              1 ≤ fiberCard63 X₀ 2 8) := by
          first
            | exact Or.inl ⟨hpos 0 hz0,
                hpos 3 (by rw [← hA03]; exact hz0),
                hpos 6 (by rw [← hA06]; exact hz0)⟩
            | exact Or.inr (Or.inl ⟨hpos 1 hz1,
                hpos 4 (by rw [← hA14]; exact hz1),
                hpos 7 (by rw [← hA17]; exact hz1)⟩)
            | exact Or.inr (Or.inr ⟨hpos 2 hz2,
                hpos 5 (by rw [← hA25]; exact hz2),
                hpos 8 (by rw [← hA28]; exact hz2)⟩)
        exact fiber_class_eq_of_parity63 hm0 hm1 hm2 hm3 hm4 hm5
          hm6 hm7 hm8 htotN hcond0 hcond1 hcond2 hsome

/-! ## 4. `N ∈ {3,6}`：分裂 ⇒ support ⇒ 数字补集 -/

/-- 固定岸基数 3/6 时数字补集（只依赖固定岸）铺砌一切 mate。 -/
theorem exists_common_complement_card_three_six
    {X₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))} (hX₀ : X₀.Nonempty)
    (hN : X₀.card = 3 ∨ X₀.card = 6) :
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        IsSpectralPair₂₂ X₀ Y₀ → TilesWith Y₀ C₀ := by
  classical
  refine ⟨digitComplement22 5 X₀, fun Y₀ hpair => ?_⟩
  apply tilesWith_digitComplement22_of_support₂ (q := 2) (r := 3)
    (s := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hX₀ hpair
  rw [support₂_iff_noMixedBadPair22 (q := 2) (r := 3) (s := 5)
    (by norm_num) (by norm_num) (by norm_num) hpair]
  refine fun y hy z hz hy1 _hz2 k l hk1 hk2 hl1 hl2 hkord hlord => ?_
  have hyz : y ≠ z := fun h => hy1 (by rw [h])
  have hzero := fourier_zero_of_pair (q := 2) (r := 3) hpair hy hz hyz
  have hord1 : addOrderOf (z - y).1 = 2 ^ k := by
    show addOrderOf (z.1 - y.1) = 2 ^ k
    rw [← neg_sub, addOrderOf_neg]
    exact hkord
  have hord2 : addOrderOf (z - y).2 = 3 ^ l := by
    show addOrderOf (z.2 - y.2) = 3 ^ l
    rw [← neg_sub, addOrderOf_neg]
    exact hlord
  exact pureZero_or_of_mixed_zero_card_three_six hN hk1 hk2 hl1 hl2
    hord1 hord2 hzero

/-! ## 5. `N ∈ {9,12}`：Uyar theoremB 两轴桥 -/

/-- 点侧映射 `ZMod (ℓ^n·s·w) ≃+ C₄×C₉`（模数识别 + CRT Φ）。 -/
noncomputable def phiUyar36 {ℓ n s w : ℕ} (hmod : ℓ ^ n * s * w = 36) :
    ZMod (ℓ ^ n * s * w) ≃+ ZMod 4 × ZMod 9 :=
  ((ZMod.ringEquivCongr hmod).toAddEquiv).trans
    (CRTBridge.crtPhi (by norm_num : Nat.Coprime 4 9)).toAddEquiv

/-- 频率侧映射（单位缩放 CRT Ψ）。 -/
noncomputable def psiUyar36 {ℓ n s w : ℕ} (hmod : ℓ ^ n * s * w = 36) :
    ZMod (ℓ ^ n * s * w) ≃+ ZMod 4 × ZMod 9 :=
  ((ZMod.ringEquivCongr hmod).toAddEquiv).trans
    (CRTBridge.crtPsi (by norm_num : Nat.Coprime 4 9))

/-- 双对偶字符恒等式。 -/
theorem productChar₂_phiUyar36_psiUyar36 {ℓ n s w : ℕ}
    [NeZero (ℓ ^ n * s * w)] (hmod : ℓ ^ n * s * w = 36) (x y : ZMod (ℓ ^ n * s * w)) :
    CRTBridge.productChar₂ (phiUyar36 hmod x) (psiUyar36 hmod y) =
      ZMod.stdAddChar (x * y) := by
  haveI : NeZero (ℓ ^ n * s * w) := ⟨by rw [hmod]; norm_num⟩
  haveI : NeZero (4 * 9) := ⟨by norm_num⟩
  show CRTBridge.productChar₂
      (CRTBridge.crtPhi (by norm_num : Nat.Coprime 4 9)
        ((ZMod.ringEquivCongr hmod) x))
      (CRTBridge.crtPsi (by norm_num : Nat.Coprime 4 9)
        ((ZMod.ringEquivCongr hmod) y)) = _
  rw [CRTBridge.productChar₂_crtPhi_crtPsi, ← map_mul,
    stdChar_eq_zeta_pow, stdChar_eq_zeta_pow,
    ZMod.ringEquivCongr_val]
  congr 2
  exact hmod.symm

/-- **Uyar theoremB 两轴共同补集桥**：因子分解
`ℓ^n·s·w = 36`、固定岸基数 `ℓ^v·s`、theoremB 互素与
2-part 界成立时，`commonComplementB`（只依赖固定岸频率像）
铺砌一切 mate。 -/
theorem exists_common_complement_uyar36
    {S : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))} (hS : S.Nonempty)
    {ℓ n s w v : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ ^ n * s * w = 36)
    (hcard : S.card = ℓ ^ v * s) (hcop : ℓ.Coprime (s * w))
    (hst : s.Coprime w) (hlt : 2 ^ padicValNat 2 w < ℓ) :
    ∃ C₀ : Set (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      ∀ Y : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        IsSpectralPair₂₂ S Y → TilesWith Y C₀ := by
  classical
  haveI : NeZero (ℓ ^ n * s * w) := ⟨by rw [hmod]; norm_num⟩
  refine ⟨↑((FugledeCyclic.commonComplementB ℓ n s w
      (S.image (psiUyar36 hmod).symm)).image (phiUyar36 hmod)),
    fun Y hpair => ?_⟩
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hpair.card_eq]
    exact Finset.card_pos.mpr hS
  set A := Y.image (phiUyar36 hmod).symm with hA
  set B := S.image (psiUyar36 hmod).symm with hB
  have hAimg : A.image (phiUyar36 hmod) = Y := by
    simp [hA, Finset.image_image]
  have hBimg : B.image (psiUyar36 hmod) = S := by
    simp [hB, Finset.image_image]
  have hpairC : CRTBridge.IsCyclicSpectralPair A B := by
    rw [CRTBridge.IsCyclicSpectralPair,
      CRTBridge.isSpectralTable_image_equiv_iff
        (phiUyar36 hmod).toEquiv (psiUyar36 hmod).toEquiv
        (fun x y => productChar₂_phiUyar36_psiUyar36 hmod x y)]
    show IsSpectralTable CRTBridge.productChar₂
      (A.image (phiUyar36 hmod)) (B.image (psiUyar36 hmod))
    rw [hAimg, hBimg]
    exact spectralPair₂₂_symm hpair
  have hAcard : A.card = ℓ ^ v * s := by
    rw [hA, Finset.card_image_of_injective _
      (phiUyar36 hmod).symm.injective, ← hpair.card_eq, hcard]
  have hU := FugledeCyclic.theoremB_common_complement hℓ hcop hst hlt
    hAcard (SquareBatch13B.uyarPair_of_cyclicPair (hY.image _) hpairC)
  have htiles := SquareBatch13B.tilesWith_image_addEquiv_of_uyar
    (phiUyar36 hmod) hU
  rw [hAimg] at htiles
  exact htiles

/-! ## 6. C₄×C₉ scoped supply 与镜像 -/

/-- **`TwoPrimeCanonicalSupply22 2 3` 无条件**：核心情形
`3 ∣ N ≤ 12`，`N ∈ {3,6}` 分裂+数字补集，`N ∈ {9,12}`
Uyar theoremB（`36 = 2²·9·1` / `36 = 3²·4·1`）。 -/
theorem twoPrimeCanonicalSupply22_23 :
    TwoPrimeCanonicalSupply22 2 3 := by
  apply twoPrimeCanonicalSupply22_of_core
  intro _hq _hr _hqr X₀ hX₀ hdiv hle1 _hle2 _hfullQ _hfullR
  have h3dvd : 3 ∣ X₀.card := by
    rcases hdiv with ⟨h1, -, -, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd rfl h1
    · exact h
    · norm_num at h
  have hNle : X₀.card ≤ 12 := by
    have h := hle1
    norm_num at h
    exact h
  have hNpos : 0 < X₀.card := Finset.card_pos.mpr hX₀
  have hN : X₀.card = 3 ∨ X₀.card = 6 ∨ X₀.card = 9 ∨
      X₀.card = 12 := by omega
  rcases hN with hN | hN | hN | hN
  · exact exists_common_complement_card_three_six hX₀ (Or.inl hN)
  · exact exists_common_complement_card_three_six hX₀ (Or.inr hN)
  · exact exists_common_complement_uyar36 hX₀ (ℓ := 2) (n := 2)
      (s := 9) (w := 1) (v := 0) (by norm_num) (by norm_num)
      (by rw [hN]; norm_num) (by decide) (by decide)
      (by rw [padicValNat.eq_zero_of_not_dvd (by norm_num)]; norm_num)
  · exact exists_common_complement_uyar36 hX₀ (ℓ := 3) (n := 2)
      (s := 4) (w := 1) (v := 1) (by norm_num) (by norm_num)
      (by rw [hN]; norm_num) (by decide) (by decide)
      (by rw [padicValNat.eq_zero_of_not_dvd (by norm_num)]; norm_num)

/-- **镜像 `TwoPrimeCanonicalSupply22 3 2` 无条件**（坐标交换）。 -/
theorem twoPrimeCanonicalSupply22_32 :
    TwoPrimeCanonicalSupply22 3 2 := by
  classical
  intro _hq _hr _hqr X₀ hX₀
  obtain ⟨C₀, hC₀⟩ := twoPrimeCanonicalSupply22_23 (by norm_num)
    (by norm_num) (by norm_num) (X₀.image Prod.swap) (hX₀.image _)
  refine ⟨Prod.swap '' C₀, fun Y₀ hpair => ?_⟩
  have hpair' := spectralPair₂₂_swap (a := 3) (b := 2) hpair
  have htiles := hC₀ (Y₀.image Prod.swap) hpair'
  have himg : Prod.swap '' (Prod.swap '' C₀) = C₀ := by
    rw [Set.image_image]
    simp only [Function.comp_apply, Prod.swap_swap, Set.image_id']
  have htiles' : TilesWith (Y₀.image Prod.swap)
      (Prod.swap '' (Prod.swap '' C₀)) := by
    rw [himg]
    exact htiles
  exact (SquareBatch4C.tilesWith_image_bij Prod.swap Prod.swap
    (fun a b => rfl) Prod.swap_swap Prod.swap_swap).mp htiles'

/-! ## 7. odd-absence 接收器与六点商 -/

/-- `Red 2 3 p`：`p ∤ |S|` 时共同补集无条件（4D 奇删除 +
C₄×C₉ supply）。 -/
theorem exists_common_odd23_of_not_dvd {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hN : ¬ p ∣ S.card) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C' :=
  exists_common_complement_of_not_dvd (q := 2) (r := 3) (t := p)
    twoPrimeCanonicalSupply22_23 (by norm_num) (by norm_num) hp hp2
    (by norm_num) hp2 hp3 hS hN

/-- `Red 3 2 p` 镜像。 -/
theorem exists_common_odd32_of_not_dvd {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 3 2 p)} (hS : S.Nonempty)
    (hN : ¬ p ∣ S.card) :
    ∃ C' : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
        TilesWith Y C' :=
  exists_common_complement_of_not_dvd (q := 3) (r := 2) (t := p)
    twoPrimeCanonicalSupply22_32 (by norm_num) (by norm_num) hp hp2
    (by norm_num) hp3 hp2 hS hN

/-- 六点商 `Red 2 3 p` 共同补集无条件（`p ∤ 6`）。 -/
theorem exists_common_odd23_card_six {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty) (hcard : S.card = 6) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C' := by
  apply exists_common_odd23_of_not_dvd hp hp2 hp3 hS
  rw [hcard]
  intro hdvd
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hge := hp.two_le
  interval_cases p <;> revert hp hp2 hp3 hdvd <;> decide

/-- 六点商 `Red 3 2 p` 共同补集无条件。 -/
theorem exists_common_odd32_card_six {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 3 2 p)} (hS : S.Nonempty) (hcard : S.card = 6) :
    ∃ C' : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
        TilesWith Y C' := by
  apply exists_common_odd32_of_not_dvd hp hp2 hp3 hS
  rw [hcard]
  intro hdvd
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hge := hp.two_le
  interval_cases p <;> revert hp hp2 hp3 hdvd <;> decide

/-! ## 8. odd23 精确残余：商基数 `3p / 6p` -/

/-- **odd23 精确残余**：`Red 2 3 p / Red 3 2 p`（`p` 异于
2,3 素数）固定岸基数恰 `3p` 或 `6p` 时的共同补集。
其余基数本文件 + 54C 全部无条件核销（下条）。 -/
def Odd23Residual63 : Prop :=
  ∀ p : ℕ, [NeZero p] → p.Prime → p ≠ 2 → p ≠ 3 →
    (∀ S : Finset (Red 2 3 p), S.Nonempty →
      (S.card = 3 * p ∨ S.card = 6 * p) →
      ∃ C' : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C') ∧
    (∀ S : Finset (Red 3 2 p), S.Nonempty →
      (S.card = 3 * p ∨ S.card = 6 * p) →
      ∃ C' : Set (Red 3 2 p),
        ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
          TilesWith Y C')

/-- `Red 2 3 p`：基数 ∉ `{3p,6p}` 时共同补集无条件
（`3,6` 经 odd-absence，其余经 54C）。 -/
theorem exists_common_odd23_of_card_ne_residual {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 3 * p ∧ S.card ≠ 6 * p) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C' := by
  by_cases h36 : S.card = 3 ∨ S.card = 6
  · apply exists_common_odd23_of_not_dvd hp hp2 hp3 hS
    rcases h36 with h | h <;> rw [h] <;> intro hdvd
    · have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p <;> revert hp hp2 hp3 hdvd <;> decide
    · have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p <;> revert hp hp2 hp3 hdvd <;> decide
  · exact SquareBatch54C.exists_common_odd23_of_card_not_residual'
      hp hp2 hp3 hS
      ⟨fun h => h36 (Or.inl h), fun h => h36 (Or.inr h),
        hres.1, hres.2⟩

/-- `Red 3 2 p` 镜像。 -/
theorem exists_common_odd32_of_card_ne_residual {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 3 2 p)} (hS : S.Nonempty)
    (hres : S.card ≠ 3 * p ∧ S.card ≠ 6 * p) :
    ∃ C' : Set (Red 3 2 p),
      ∀ Y : Finset (Red 3 2 p), IsSpectralPair S Y →
        TilesWith Y C' := by
  by_cases h36 : S.card = 3 ∨ S.card = 6
  · apply exists_common_odd32_of_not_dvd hp hp2 hp3 hS
    rcases h36 with h | h <;> rw [h] <;> intro hdvd
    · have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p <;> revert hp hp2 hp3 hdvd <;> decide
    · have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p <;> revert hp hp2 hp3 hdvd <;> decide
  · exact SquareBatch54C.exists_common_odd32_of_card_not_residual'
      hp hp2 hp3 hS
      ⟨fun h => h36 (Or.inl h), fun h => h36 (Or.inr h),
        hres.1, hres.2⟩

/-- 残余 ⇒ odd23 族供给（52A 签名）。 -/
theorem familyOdd23Supply_of_residual63 (hres : Odd23Residual63) :
    SquareBatch52A.FamilyOdd23Supply := by
  intro p _ hp hp2 hp3
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  constructor
  · intro _ _ _ _ _ _ _ S hS
    by_cases hcard : S.card = 3 * p ∨ S.card = 6 * p
    · exact (hres p hp hp2 hp3).1 S hS hcard
    · push Not at hcard
      exact exists_common_odd23_of_card_ne_residual hp hp2 hp3 hS
        ⟨hcard.1, hcard.2⟩
  · intro _ _ _ _ _ _ _ S hS
    by_cases hcard : S.card = 3 * p ∨ S.card = 6 * p
    · exact (hres p hp hp2 hp3).2 S hS hcard
    · push Not at hcard
      exact exists_common_odd32_of_card_ne_residual hp hp2 hp3 hS
        ⟨hcard.1, hcard.2⟩

/-- **残余 ⇒ `FKMSOdd23`**（52A 等价 + 13A 小包真消费）。
不声称残余本身已证。 -/
theorem fkmsOdd23_of_residual63 (hres : Odd23Residual63) :
    SquareBatch52A.FKMSOdd23 :=
  (SquareBatch52A.familyOdd23Supply_iff_fkmsOdd23
    SquareBatch13A.smallPackV2Ordinary_proved).mp
    (familyOdd23Supply_of_residual63 hres)

/-! ## 9. 真调用例与验收 -/

example : TwoPrimeCanonicalSupply22 2 3 :=
  twoPrimeCanonicalSupply22_23

example : TwoPrimeCanonicalSupply22 3 2 :=
  twoPrimeCanonicalSupply22_32

example {S : Finset (Red 2 3 5)} (hS : S.Nonempty)
    (hcard : S.card = 6) :
    ∃ C' : Set (Red 2 3 5),
      ∀ Y : Finset (Red 2 3 5), IsSpectralPair S Y →
        TilesWith Y C' :=
  exists_common_odd23_card_six (by norm_num) (by norm_num)
    (by norm_num) hS hcard

example (h : Odd23Residual63) : SquareBatch52A.FKMSOdd23 :=
  fkmsOdd23_of_residual63 h

#check @pureZero_or_of_mixed_zero_card_three_six
#check @twoPrimeCanonicalSupply22_23
#check @twoPrimeCanonicalSupply22_32
#check @exists_common_odd23_card_six
#check @Odd23Residual63
#check @fkmsOdd23_of_residual63

#print axioms pureZero_or_of_mixed_zero_card_three_six
#print axioms twoPrimeCanonicalSupply22_23
#print axioms twoPrimeCanonicalSupply22_32
#print axioms exists_common_odd23_card_six
#print axioms fkmsOdd23_of_residual63


end PaqBRC.SquareBatch63B1
