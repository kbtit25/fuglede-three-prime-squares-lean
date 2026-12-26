module

public import PaqBRC.SquareBatch76A1
public import PaqBRC.SquareBatch76A2
public import PaqBRC.SquareBatch76A4
public import PaqBRC.SquareBatch76A5

@[expose] public section

/-!
# 三平方 batch77 线 A1：`BinaryComparator22011` 本体
（note-220 §5 二元例外来源 + §1 二分 + 网格支）

路线（原稿 note-220 §1+§5，`q = 2`，奇轴 `F < D`）：
1. §1 二分（76A1 最大轴形）：`D² ∣ N ∨ RegularGrid220`。
   网格支归单射层核心（76A2 已无条件）+ 非单射层核心
   （原核心 `GridTiles220NonInjectiveSmallCore11`，77A2 线；
   本文件以其为显式假设给出原核心条件闭合，不打包新
   supply）。
2. `D² ∣ N` 支：整除 + 立方界 ⇒ `N = D²F`；真实 Y 比较对
   五组（F¹D² / F¹D¹ / 纯 F¹ / 纯 D² / 纯 D¹）由残余循环
   模型（R 投影非孔洞）+ 纯顶 P/R + D 臂内投影/例外孔洞
   分析导出。三组 F¹ 比较对的二元因子 `2tᵢ` 与 F 步 `aᵢ`
   **不**在 ℂ 中统一（Galois 亦不能改 `t`）：按原稿模 2 上
   素理想约化的初等形，每组零各自相对系数分离，带符号
   计数 `s ≡ c (mod 2)` 簿记合并 ⇒ 纤维计数奇偶与 F-low
   无关 ⇒ 每 `(f, exact D)` 恰一点（76A5 图/shear 铺砌
   消费）。不假设统一比较包。
3. P/R 互换（`r < p` 形）经 `swap13` 特征保持置换运输
   谱对/残余/纤维计数/TilesG，消费同一 §5 本体。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch77A1

open Finset
open PaqBRC.SquareBranches

open SquareBatch76A5

variable {F D : ℕ} [NeZero F] [NeZero D]

/-! ## 1. 广义二元入射：三组 F¹ 零各用自己的 `aᵢ, tᵢ`

原稿 §5 模 2 上素理想约化的初等形：带符号计数
`s_t(f,d) ≡ c(f,d) (mod 2)` 与 `t` 无关，故三组零不必
统一二元因子/F 步；每组零各自相对系数分离，最后奇偶
簿记合并。 -/

/-- 带符号计数模 2 = 纤维计数模 2（与 `t` 无关）。 -/
theorem signedCount_mod_two77 {X : Finset (Sq F 2 D)}
    (t f : ℕ) (d : ZMod (D ^ 2)) :
    signedCount X t f d % 2 = (fibreCount X f d : ℤ) % 2 := by
  unfold signedCount fibreCount
  rw [Finset.sum_int_mod]
  have hterm : ∀ x ∈ X.filter (fun x => lowP x = f ∧ x.2.2 = d),
      (-1 : ℤ) ^ (t * lowQ x) % 2 = 1 := by
    intro x _
    rcases Nat.even_or_odd (t * lowQ x) with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]; norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- **F¹D² 零 ⇒ `T_{a,t}(δ+Db)` 与顶位 `b` 无关**
（76A5 入射步 1，任意 `a, t`）。 -/
theorem Tsum_const_top_of_zero77 (hF : F.Prime) (hD : D.Prime)
    (hDodd : Odd D) (hFD : F ≠ D) {X : Finset (Sq F 2 D)} {a t v : ℕ}
    (hv : ¬ D ∣ v)
    (hz1 : ∑ x ∈ X, phaseFS a t x *
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0)
    {δ b : ℕ} (hδ : δ < D) (hb : b < D) :
    Tsum X a t (δ + D * b) = Tsum X a t δ := by
  classical
  have hDpos : 0 < D := hD.pos
  have hcopD2F : Nat.Coprime D (2 * F) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes hD (by norm_num)).mpr
        (fun h => by
          rw [h] at hDodd
          exact absurd hDodd (by decide))
    · exact (Nat.coprime_primes hD hF).mpr (Ne.symm hFD)
  have hω : IsPrimitiveRoot
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) (D ^ 2) :=
    (CoarseChar.prim (D ^ 2)).pow_of_coprime v
      ((hD.coprime_iff_not_dvd.mpr hv).symm.pow_right 2)
  have hz1' : ∑ x : Sq F 2 D,
      (if x ∈ X then phaseFS a t x else 0) *
        ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val =
      0 := by
    have hterm : ∀ x : Sq F 2 D,
        (if x ∈ X then phaseFS a t x else 0) *
          ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val =
          if x ∈ X then phaseFS a t x *
            ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val
          else 0 := by
      intro x
      by_cases hx : x ∈ X <;> simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => hterm x),
      Finset.sum_ite_mem, Finset.univ_inter]
    exact hz1
  have heq := eq_top_sum_of_fourier_zero (ι := Sq F 2 D)
    hD hcopD2F hω (fun x => ZMod.val_lt x.2.2)
    (c := fun x => if x ∈ X then phaseFS a t x else 0)
    (fun x => by
      by_cases hx : x ∈ X
      · rw [if_pos hx]; exact phaseFS_mem_adjoin a t x
      · rw [if_neg hx]; exact zero_mem _)
    hz1' hδ hb hDpos
  have e : ∀ n : ℕ, Tsum X a t n =
      ∑ x : Sq F 2 D, if x.2.2.val = n then
        (if x ∈ X then phaseFS a t x else 0) else 0 := by
    intro n
    unfold Tsum
    have hswap : (∑ x : Sq F 2 D, if x.2.2.val = n then
          (if x ∈ X then phaseFS a t x else 0) else 0) =
        ∑ x : Sq F 2 D, if x ∈ X then
          (if x.2.2.val = n then phaseFS a t x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ X <;> by_cases hv2 : x.2.2.val = n <;>
        simp [hx, hv2]
    rw [hswap, Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, e]
  simpa using heq

/-- 系数分离包装：`∑_{f<F} ζ_F^{af} (C f : ℂ) = 0`
（`C` 整数值、`F ∤ a`）⇒ `C` 在 `f < F` 恒定。 -/
theorem intCoeff_const_of_sum_eq_zero77 (hF : F.Prime)
    {a : ℕ} (ha : ¬ F ∣ a) {C : ℕ → ℤ}
    (hz : ∑ f ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f * (C f : ℂ) = 0)
    {f f' : ℕ} (hf : f < F) (hf' : f' < F) :
    C f = C f' := by
  have heq := coeff_eq_of_prime_sum hF (Nat.coprime_one_right F)
    (fun f₀ => (C f₀ : ℂ)) (fun f₀ _ => intCast_mem_adjoin _)
    a ha hz hf hf'
  exact_mod_cast heq

/-- **步 1 系数形**：F¹D² 零 ⇒ 带符号计数差
`s_t(f,δ+Db) - s_t(f',δ+Db)` 与顶位 `b` 无关。 -/
theorem signedCount_diff_const_top77 (hF : F.Prime) (hD : D.Prime)
    (hDodd : Odd D) (hFD : F ≠ D) {X : Finset (Sq F 2 D)} {a t v : ℕ}
    (ha : ¬ F ∣ a) (hv : ¬ D ∣ v)
    (hz1 : ∑ x ∈ X, phaseFS a t x *
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v) ^ x.2.2.val = 0)
    {δ b f f' : ℕ} (hδ : δ < D) (hb : b < D)
    (hf : f < F) (hf' : f' < F) :
    signedCount X t f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
        signedCount X t f' (((δ + D * b : ℕ)) : ZMod (D ^ 2)) =
      signedCount X t f ((δ : ℕ) : ZMod (D ^ 2)) -
        signedCount X t f' ((δ : ℕ) : ZMod (D ^ 2)) := by
  have hn : δ + D * b < D ^ 2 := by
    have hDpos := hD.pos
    nlinarith [hδ, hb, hDpos]
  have hT := Tsum_const_top_of_zero77 hF hD hDodd hFD hv hz1 hδ hb
  rw [Tsum_eq_sum_signed hF.pos hn,
    Tsum_eq_sum_signed hF.pos (lt_trans hδ (by
      have hD2 := hD.two_le; nlinarith))] at hT
  have hz : ∑ f₀ ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f₀ *
        ((signedCount X t f₀ (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
          signedCount X t f₀ ((δ : ℕ) : ZMod (D ^ 2)) : ℤ) : ℂ) =
      0 := by
    rw [← sub_eq_zero] at hT
    rw [← hT, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f₀ _
    push_cast
    ring
  have hC := intCoeff_const_of_sum_eq_zero77 hF ha hz hf hf'
  omega

/-- 低位片相位和按顶位分解：`C(δ) = ∑_{b<D} T(δ+Db)`。 -/
theorem lowSlice_eq_sum_Tsum77 (hD : D.Prime)
    {X : Finset (Sq F 2 D)} {a t δ : ℕ} (hδ : δ < D) :
    (∑ x ∈ X.filter (fun x => lowR x = δ), phaseFS a t x) =
      ∑ b ∈ range D, Tsum X a t (δ + D * b) := by
  classical
  have hDpos : 0 < D := hD.pos
  rw [← sum_fiberwise_of_maps_to
    (s := X.filter (fun x => lowR x = δ)) (t := range D)
    (g := topR) (f := fun x => phaseFS a t x)
    (fun x _ => mem_range.mpr (topR_lt hDpos x))]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : b < D := mem_range.mp hb
  unfold Tsum
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hlow : lowR x = δ
  · rw [if_pos hlow]
    by_cases htop : topR x = b
    · have hval : x.2.2.val = δ + D * b := by
        have hdecomp : x.2.2.val = lowR x + D * topR x := by
          unfold lowR topR
          rw [Nat.mod_add_div]
        rw [hdecomp, hlow, htop]
      rw [if_pos htop, if_pos hval]
    · have hval : x.2.2.val ≠ δ + D * b := by
        intro hval
        apply htop
        have hdecomp : x.2.2.val = lowR x + D * topR x := by
          unfold lowR topR
          rw [Nat.mod_add_div]
        rw [hlow] at hdecomp
        have hmul : D * topR x = D * b := by omega
        exact Nat.eq_of_mul_eq_mul_left hDpos hmul
      rw [if_neg htop, if_neg hval]
  · rw [if_neg hlow]
    have hval : x.2.2.val ≠ δ + D * b := by
      intro hval
      apply hlow
      have hdecomp : x.2.2.val = lowR x + D * topR x := by
        unfold lowR topR
        rw [Nat.mod_add_div]
      have hlow_lt : lowR x < D := lowR_lt hDpos x
      have hmod := congrArg (· % D) hval
      rw [hdecomp, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlow_lt, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hδ] at hmod
      exact hmod
    rw [if_neg hval]

/-- **步 2 系数形**：F¹D¹ 零 ⇒ 低位带符号和差
`∑_b s_t(f,δ+Db) - ∑_b s_t(f',δ+Db)` 与低位 `δ` 无关。 -/
theorem signedCount_lowSum_diff_const77 (hF : F.Prime)
    (hD : D.Prime) (hDodd : Odd D) (hFD : F ≠ D)
    {X : Finset (Sq F 2 D)} {a t b : ℕ}
    (ha : ¬ F ∣ a) (hb : ¬ D ∣ b)
    (hz2 : ∑ x ∈ X, phaseFS a t x *
      (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x) = 0)
    {δ δ' f f' : ℕ} (hδ : δ < D) (hδ' : δ' < D)
    (hf : f < F) (hf' : f' < F) :
    (∑ b₁ ∈ range D,
        signedCount X t f (((δ + D * b₁ : ℕ)) : ZMod (D ^ 2))) -
      (∑ b₁ ∈ range D,
        signedCount X t f' (((δ + D * b₁ : ℕ)) : ZMod (D ^ 2))) =
    (∑ b₁ ∈ range D,
        signedCount X t f (((δ' + D * b₁ : ℕ)) : ZMod (D ^ 2))) -
      (∑ b₁ ∈ range D,
        signedCount X t f' (((δ' + D * b₁ : ℕ)) : ZMod (D ^ 2))) := by
  classical
  have hDpos : 0 < D := hD.pos
  have hcopD2F : Nat.Coprime D (2 * F) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes hD (by norm_num)).mpr
        (fun h => by
          rw [h] at hDodd
          exact absurd hDodd (by decide))
    · exact (Nat.coprime_primes hD hF).mpr (Ne.symm hFD)
  -- C(δ) 与 δ 无关（76A5 步 2）
  have hCeq : ∀ δ₀ < D, ∀ δ₁ < D,
      (∑ x ∈ X.filter (fun x => lowR x = δ₀), phaseFS a t x) =
        ∑ x ∈ X.filter (fun x => lowR x = δ₁), phaseFS a t x := by
    intro δ₀ hδ₀ δ₁ hδ₁
    have hgroup : ∑ δ₂ ∈ range D,
        (ZMod.stdAddChar (1 : ZMod D) ^ b) ^ δ₂ *
          (∑ x ∈ X.filter (fun x => lowR x = δ₂), phaseFS a t x) =
        0 := by
      rw [← hz2,
        ← sum_fiberwise_of_maps_to (s := X) (t := range D)
          (g := lowR)
          (f := fun x => phaseFS a t x *
            (ZMod.stdAddChar (1 : ZMod D)) ^ (b * lowR x))
          (fun x _ => mem_range.mpr (lowR_lt hDpos x))]
      apply Finset.sum_congr rfl
      intro δ₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2, ← pow_mul, mul_comm b δ₂]
      ring
    exact coeff_eq_of_prime_sum hD hcopD2F
      (fun δ₂ => ∑ x ∈ X.filter (fun x => lowR x = δ₂),
        phaseFS a t x)
      (fun δ₂ _ => sum_mem fun x _ => phaseFS_mem_adjoin a t x)
      b hb hgroup hδ₀ hδ₁
  -- C(δ) 按 F-low 展开
  have hexpand : ∀ δ₀ < D,
      (∑ x ∈ X.filter (fun x => lowR x = δ₀), phaseFS a t x) =
        ∑ f₀ ∈ range F,
          (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f₀ *
            ((∑ b₁ ∈ range D, signedCount X t f₀
              (((δ₀ + D * b₁ : ℕ)) : ZMod (D ^ 2)) : ℤ) : ℂ) := by
    intro δ₀ hδ₀
    rw [lowSlice_eq_sum_Tsum77 hD hδ₀]
    rw [Finset.sum_congr rfl (g := fun b₁ => ∑ f₀ ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f₀ *
        (signedCount X t f₀
          (((δ₀ + D * b₁ : ℕ)) : ZMod (D ^ 2)) : ℂ))
      (fun b₁ hb₁ => Tsum_eq_sum_signed hF.pos (by
        have hb₁' : b₁ < D := mem_range.mp hb₁
        nlinarith [hδ₀, hb₁', hDpos]))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f₀ _
    rw [← Finset.mul_sum]
    congr 1
    push_cast
    rfl
  have hC := hCeq δ hδ δ' hδ'
  rw [hexpand δ hδ, hexpand δ' hδ'] at hC
  have hz : ∑ f₀ ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f₀ *
        (((∑ b₁ ∈ range D, signedCount X t f₀
            (((δ + D * b₁ : ℕ)) : ZMod (D ^ 2))) -
          (∑ b₁ ∈ range D, signedCount X t f₀
            (((δ' + D * b₁ : ℕ)) : ZMod (D ^ 2))) : ℤ) : ℂ) = 0 := by
    rw [← sub_eq_zero] at hC
    rw [← hC, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f₀ _
    push_cast
    ring
  have hCdiff := intCoeff_const_of_sum_eq_zero77 hF ha hz hf hf'
  omega

/-- **步 3 系数形**：纯 F¹ 零（任意 `t`）⇒ 全带符号和
`∑_{n<D²} s_t(f,n)` 与 `f < F` 无关。 -/
theorem signedCount_total_const77 (hF : F.Prime) (hD : D.Prime)
    {X : Finset (Sq F 2 D)} {a t : ℕ} (ha : ¬ F ∣ a)
    (hz3 : ∑ x ∈ X, phaseFS a t x = 0)
    {f f' : ℕ} (hf : f < F) (hf' : f' < F) :
    (∑ n ∈ range (D ^ 2),
        signedCount X t f ((n : ℕ) : ZMod (D ^ 2))) =
      ∑ n ∈ range (D ^ 2),
        signedCount X t f' ((n : ℕ) : ZMod (D ^ 2)) := by
  classical
  have hsumT : ∑ n ∈ range (D ^ 2), Tsum X a t n = 0 := by
    rw [← hz3,
      ← sum_fiberwise_of_maps_to (s := X) (t := range (D ^ 2))
        (g := fun x => x.2.2.val) (f := fun x => phaseFS a t x)
        (fun x _ => mem_range.mpr (ZMod.val_lt x.2.2))]
    apply Finset.sum_congr rfl
    intro n _
    unfold Tsum
    rw [Finset.sum_filter]
  have hexpand : (∑ n ∈ range (D ^ 2), Tsum X a t n) =
      ∑ f₀ ∈ range F,
        (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f₀ *
          ((∑ n ∈ range (D ^ 2), signedCount X t f₀
            ((n : ℕ) : ZMod (D ^ 2)) : ℤ) : ℂ) := by
    rw [Finset.sum_congr rfl (g := fun n => ∑ f₀ ∈ range F,
      (ZMod.stdAddChar (1 : ZMod F) ^ a) ^ f₀ *
        (signedCount X t f₀ ((n : ℕ) : ZMod (D ^ 2)) : ℂ))
      (fun n hn => Tsum_eq_sum_signed hF.pos (mem_range.mp hn))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f₀ _
    rw [← Finset.mul_sum]
    congr 1
    push_cast
    rfl
  rw [hexpand] at hsumT
  exact intCoeff_const_of_sum_eq_zero77 hF ha hsumT hf hf'


/-- `range (D²)` 按低位/顶位重排。 -/
theorem sum_range_sq_eq_sum_low_top77 {g : ℕ → ℤ} :
    (∑ n ∈ range (D ^ 2), g n) =
      ∑ δ ∈ range D, ∑ b ∈ range D, g (δ + D * b) := by
  have h1 : (∑ n ∈ range (D ^ 2), g n) =
      ∑ i : Fin (D * D), g i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun n => g n) (D * D)]
    congr 1
    ring_nf
  have h2 : (∑ δ ∈ range D, ∑ b ∈ range D, g (δ + D * b)) =
      ∑ δ : Fin D, ∑ b : Fin D, g (δ.val + D * b.val) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun δ => ∑ b : Fin D, g (δ + D * b.val)) D]
    apply Finset.sum_congr rfl
    intro δ _
    rw [Fin.sum_univ_eq_sum_range (fun b => g (δ + D * b)) D]
  rw [h1, ← Equiv.sum_comp finProdFinEquiv (fun i => g i.val),
    Fintype.sum_prod_type, Finset.sum_comm, h2]
  apply Finset.sum_congr rfl
  intro δ _
  apply Finset.sum_congr rfl
  intro b _
  congr 1

/-- **奇偶合并**（模 2 约化初等形）：三组 F¹ 零
（各自 `aᵢ, tᵢ`）⇒ 纤维计数奇偶与 F-low 无关。 -/
theorem fibreCount_congr_two_of_zeros77 (hF : F.Prime)
    (hD : D.Prime) (hDodd : Odd D) (hFD : F ≠ D)
    {X : Finset (Sq F 2 D)}
    {a₁ t₁ v₁ a₂ t₂ b₂ a₃ t₃ : ℕ}
    (ha₁ : ¬ F ∣ a₁) (hv₁ : ¬ D ∣ v₁)
    (ha₂ : ¬ F ∣ a₂) (hb₂ : ¬ D ∣ b₂) (ha₃ : ¬ F ∣ a₃)
    (hz1 : ∑ x ∈ X, phaseFS a₁ t₁ x *
      ((ZMod.stdAddChar (1 : ZMod (D ^ 2))) ^ v₁) ^ x.2.2.val = 0)
    (hz2 : ∑ x ∈ X, phaseFS a₂ t₂ x *
      (ZMod.stdAddChar (1 : ZMod D)) ^ (b₂ * lowR x) = 0)
    (hz3 : ∑ x ∈ X, phaseFS a₃ t₃ x = 0)
    {f f' : ℕ} (hf : f < F) (hf' : f' < F) (d : ZMod (D ^ 2)) :
    fibreCount X f d ≡ fibreCount X f' d [MOD 2] := by
  classical
  have hDpos : 0 < D := hD.pos
  have hDodd' := hDodd
  obtain ⟨kD, hkD⟩ := hDodd'
  -- Δ(δ) := s_{t₁}(f,δ) - s_{t₁}(f',δ)
  set Δ : ℕ → ℤ := fun δ =>
    signedCount X t₁ f ((δ : ℕ) : ZMod (D ^ 2)) -
      signedCount X t₁ f' ((δ : ℕ) : ZMod (D ^ 2)) with hΔdef
  have hΔtop : ∀ δ < D, ∀ b < D,
      signedCount X t₁ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
          signedCount X t₁ f' (((δ + D * b : ℕ)) : ZMod (D ^ 2)) =
        Δ δ :=
    fun δ hδ b hb =>
      signedCount_diff_const_top77 hF hD hDodd hFD ha₁ hv₁ hz1
        hδ hb hf hf'
  -- Δ(δ) % 2 与 δ 无关（步 2 + s ≡ c mod 2）
  have hΔmod : ∀ δ < D, Δ δ % 2 = Δ 0 % 2 := by
    intro δ hδ
    have hsum1 : (D : ℤ) * Δ δ =
        ∑ b ∈ range D,
          (signedCount X t₁ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
            signedCount X t₁ f'
              (((δ + D * b : ℕ)) : ZMod (D ^ 2))) := by
      rw [Finset.sum_congr rfl (g := fun _ => Δ δ)
        (fun b hb => hΔtop δ hδ b (mem_range.mp hb)),
        Finset.sum_const, card_range, nsmul_eq_mul]
    have hmod1 : Δ δ % 2 =
        ((∑ b ∈ range D, signedCount X t₂ f
            (((δ + D * b : ℕ)) : ZMod (D ^ 2))) -
          (∑ b ∈ range D, signedCount X t₂ f'
            (((δ + D * b : ℕ)) : ZMod (D ^ 2)))) % 2 := by
      have hDΔ : ((D : ℤ) * Δ δ) % 2 = Δ δ % 2 := by
        have he : (D : ℤ) * Δ δ = Δ δ + 2 * ((kD : ℤ) * Δ δ) := by
          rw [hkD]; push_cast; ring
        rw [he]; omega
      rw [← hDΔ, hsum1, Finset.sum_int_mod]
      have hterm : ∀ b ∈ range D,
          (signedCount X t₁ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
            signedCount X t₁ f'
              (((δ + D * b : ℕ)) : ZMod (D ^ 2))) % 2 =
          (signedCount X t₂ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
            signedCount X t₂ f'
              (((δ + D * b : ℕ)) : ZMod (D ^ 2))) % 2 := by
        intro b _
        have e1 := signedCount_mod_two77 (X := X) t₁ f
          (((δ + D * b : ℕ)) : ZMod (D ^ 2))
        have e2 := signedCount_mod_two77 (X := X) t₁ f'
          (((δ + D * b : ℕ)) : ZMod (D ^ 2))
        have e3 := signedCount_mod_two77 (X := X) t₂ f
          (((δ + D * b : ℕ)) : ZMod (D ^ 2))
        have e4 := signedCount_mod_two77 (X := X) t₂ f'
          (((δ + D * b : ℕ)) : ZMod (D ^ 2))
        omega
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_int_mod,
        ← Finset.sum_sub_distrib]
    have hmod0 : Δ 0 % 2 =
        ((∑ b ∈ range D, signedCount X t₂ f
            (((0 + D * b : ℕ)) : ZMod (D ^ 2))) -
          (∑ b ∈ range D, signedCount X t₂ f'
            (((0 + D * b : ℕ)) : ZMod (D ^ 2)))) % 2 := by
      have hsum0 : (D : ℤ) * Δ 0 =
          ∑ b ∈ range D,
            (signedCount X t₁ f (((0 + D * b : ℕ)) : ZMod (D ^ 2)) -
              signedCount X t₁ f'
                (((0 + D * b : ℕ)) : ZMod (D ^ 2))) := by
        rw [Finset.sum_congr rfl (g := fun _ => Δ 0)
          (fun b hb => hΔtop 0 hDpos b (mem_range.mp hb)),
          Finset.sum_const, card_range, nsmul_eq_mul]
      have hDΔ : ((D : ℤ) * Δ 0) % 2 = Δ 0 % 2 := by
        have he : (D : ℤ) * Δ 0 = Δ 0 + 2 * ((kD : ℤ) * Δ 0) := by
          rw [hkD]; push_cast; ring
        rw [he]; omega
      rw [← hDΔ, hsum0, Finset.sum_int_mod]
      have hterm : ∀ b ∈ range D,
          (signedCount X t₁ f (((0 + D * b : ℕ)) : ZMod (D ^ 2)) -
            signedCount X t₁ f'
              (((0 + D * b : ℕ)) : ZMod (D ^ 2))) % 2 =
          (signedCount X t₂ f (((0 + D * b : ℕ)) : ZMod (D ^ 2)) -
            signedCount X t₂ f'
              (((0 + D * b : ℕ)) : ZMod (D ^ 2))) % 2 := by
        intro b _
        have e1 := signedCount_mod_two77 (X := X) t₁ f
          (((0 + D * b : ℕ)) : ZMod (D ^ 2))
        have e2 := signedCount_mod_two77 (X := X) t₁ f'
          (((0 + D * b : ℕ)) : ZMod (D ^ 2))
        have e3 := signedCount_mod_two77 (X := X) t₂ f
          (((0 + D * b : ℕ)) : ZMod (D ^ 2))
        have e4 := signedCount_mod_two77 (X := X) t₂ f'
          (((0 + D * b : ℕ)) : ZMod (D ^ 2))
        omega
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_int_mod,
        ← Finset.sum_sub_distrib]
    rw [hmod1, hmod0,
      signedCount_lowSum_diff_const77 hF hD hDodd hFD ha₂ hb₂ hz2
        hδ hDpos hf hf']
  -- Δ(0) % 2 = 0（步 3）
  have hΔ0 : Δ 0 % 2 = 0 := by
    have htotal := signedCount_total_const77 hF hD ha₃ hz3 hf hf'
    rw [sum_range_sq_eq_sum_low_top77 (D := D),
      sum_range_sq_eq_sum_low_top77 (D := D)] at htotal
    have hsumzero :
        (∑ δ ∈ range D, ∑ b ∈ range D,
          (signedCount X t₃ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
            signedCount X t₃ f'
              (((δ + D * b : ℕ)) : ZMod (D ^ 2)))) = 0 := by
      rw [← sub_eq_zero] at htotal
      rw [← htotal]
      rw [Finset.sum_congr rfl (g := fun δ =>
        (∑ b ∈ range D, signedCount X t₃ f
            (((δ + D * b : ℕ)) : ZMod (D ^ 2))) -
          ∑ b ∈ range D, signedCount X t₃ f'
            (((δ + D * b : ℕ)) : ZMod (D ^ 2)))
        (fun δ _ => Finset.sum_sub_distrib _ _)]
      exact Finset.sum_sub_distrib _ _
    have hmodsum :
        (∑ δ ∈ range D, ∑ b ∈ range D,
          (signedCount X t₃ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
            signedCount X t₃ f'
              (((δ + D * b : ℕ)) : ZMod (D ^ 2)))) % 2 =
        Δ 0 % 2 := by
      have hterm : ∀ δ ∈ range D,
          (∑ b ∈ range D,
            (signedCount X t₃ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
              signedCount X t₃ f'
                (((δ + D * b : ℕ)) : ZMod (D ^ 2)))) % 2 =
          Δ 0 % 2 := by
        intro δ hδ
        have hδ' : δ < D := mem_range.mp hδ
        rw [Finset.sum_int_mod]
        have hterm2 : ∀ b ∈ range D,
            (signedCount X t₃ f (((δ + D * b : ℕ)) : ZMod (D ^ 2)) -
              signedCount X t₃ f'
                (((δ + D * b : ℕ)) : ZMod (D ^ 2))) % 2 =
            Δ 0 % 2 := by
          intro b hb
          have hb' : b < D := mem_range.mp hb
          have e1 := signedCount_mod_two77 (X := X) t₃ f
            (((δ + D * b : ℕ)) : ZMod (D ^ 2))
          have e2 := signedCount_mod_two77 (X := X) t₃ f'
            (((δ + D * b : ℕ)) : ZMod (D ^ 2))
          have e3 := signedCount_mod_two77 (X := X) t₁ f
            (((δ + D * b : ℕ)) : ZMod (D ^ 2))
          have e4 := signedCount_mod_two77 (X := X) t₁ f'
            (((δ + D * b : ℕ)) : ZMod (D ^ 2))
          have e5 := hΔtop δ hδ' b hb'
          have e6 := hΔmod δ hδ'
          omega
        rw [Finset.sum_congr rfl hterm2, Finset.sum_const,
          card_range, nsmul_eq_mul]
        have h01 : Δ 0 % 2 = 0 ∨ Δ 0 % 2 = 1 := by
          have h1 : 0 ≤ Δ 0 % 2 := Int.emod_nonneg _ (by norm_num)
          have h2 : Δ 0 % 2 < 2 := Int.emod_lt _ (by norm_num)
          omega
        have hDcast : (D : ℤ) = 2 * kD + 1 := by
          rw [hkD]; push_cast; ring
        rcases h01 with h | h <;> rw [h, hDcast] <;> omega
      rw [Finset.sum_int_mod, Finset.sum_congr rfl hterm,
        Finset.sum_const, card_range, nsmul_eq_mul]
      have h01 : Δ 0 % 2 = 0 ∨ Δ 0 % 2 = 1 := by
        have h1 : 0 ≤ Δ 0 % 2 := Int.emod_nonneg _ (by norm_num)
        have h2 : Δ 0 % 2 < 2 := Int.emod_lt _ (by norm_num)
        omega
      have hDcast : (D : ℤ) = 2 * kD + 1 := by
        rw [hkD]; push_cast; ring
      rcases h01 with h | h <;> rw [h, hDcast] <;> omega
    rw [hsumzero] at hmodsum
    simpa using hmodsum.symm
  -- 结论：任意 exact D 位
  set δ := d.val % D with hδdef
  set b := d.val / D with hbdef
  have hδ : δ < D := Nat.mod_lt _ hDpos
  have hb : b < D := by
    rw [hbdef, Nat.div_lt_iff_lt_mul hDpos]
    calc d.val < D ^ 2 := ZMod.val_lt d
      _ = D * D := by ring
  have hd : d = (((δ + D * b : ℕ)) : ZMod (D ^ 2)) := by
    have hval : δ + D * b = d.val := by
      rw [hδdef, hbdef, Nat.mod_add_div]
    rw [hval, ZMod.natCast_zmod_val]
  have e1 := signedCount_mod_two77 (X := X) t₁ f d
  have e2 := signedCount_mod_two77 (X := X) t₁ f' d
  have e3 : signedCount X t₁ f d - signedCount X t₁ f' d = Δ δ := by
    rw [hd]; exact hΔtop δ hδ b hb
  have e4 := hΔmod δ hδ
  unfold Nat.ModEq
  omega

/-- **广义 §5 本体**（note-220 §5，`Sq F 2 D`，`F < D`
奇素数）：谱对 + `|X| = D²F` + 五组真实 Y 比较对
（三组 F¹ 各自 `aᵢ, tᵢ`，**不要求统一**；纯 D²、纯 D¹）
⇒ 纤维恰一、X/Y 双铺砌。76A5 `binary_exceptional_tiles`
是 `aᵢ, tᵢ` 全同的特例。 -/
theorem binary_exceptional_tiles_general77 (hF : F.Prime)
    (hD : D.Prime) (hFodd : Odd F) (hDodd : Odd D) (hFDlt : F < D)
    {X Y : Finset (Sq F 2 D)} (hs : IsSpectralPair X Y)
    (hcard : X.card = D ^ 2 * F)
    {a₁ t₁ v₁ a₂ t₂ b₂ a₃ t₃ v₄ b₅ : ℕ}
    (ha₁ : ¬ F ∣ a₁) (hv₁ : ¬ D ∣ v₁)
    (ha₂ : ¬ F ∣ a₂) (hb₂ : ¬ D ∣ b₂) (ha₃ : ¬ F ∣ a₃)
    (hv₄ : ¬ D ∣ v₄) (hb₅ : ¬ D ∣ b₅)
    (hpair1 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((F * a₁ : ℕ) : ZMod (F ^ 2)),
        ((2 * t₁ : ℕ) : ZMod (2 ^ 2)), ((v₁ : ℕ) : ZMod (D ^ 2))))
    (hpair2 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((F * a₂ : ℕ) : ZMod (F ^ 2)),
        ((2 * t₂ : ℕ) : ZMod (2 ^ 2)), ((D * b₂ : ℕ) : ZMod (D ^ 2))))
    (hpair3 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((F * a₃ : ℕ) : ZMod (F ^ 2)),
        ((2 * t₃ : ℕ) : ZMod (2 ^ 2)), (0 : ZMod (D ^ 2))))
    (hpair4 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (F ^ 2)),
        (0 : ZMod (2 ^ 2)), ((v₄ : ℕ) : ZMod (D ^ 2))))
    (hpair5 : ∃ y y' : Sq F 2 D, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (F ^ 2)),
        (0 : ZMod (2 ^ 2)), ((D * b₅ : ℕ) : ZMod (D ^ 2)))) :
    (∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1) ∧
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨y₁, y₁', hy₁, hy₁', hne₁, hd₁⟩ := hpair1
  obtain ⟨y₂, y₂', hy₂, hy₂', hne₂, hd₂⟩ := hpair2
  obtain ⟨y₃, y₃', hy₃, hy₃', hne₃, hd₃⟩ := hpair3
  obtain ⟨y₄, y₄', hy₄, hy₄', hne₄, hd₄⟩ := hpair4
  obtain ⟨y₅, y₅', hy₅, hy₅', hne₅, hd₅⟩ := hpair5
  have hz1 := sum_phaseFS_exactR_eq_zero hs hy₁ hy₁' hne₁ hd₁
  have hz2 := sum_phaseFS_topR_eq_zero hs hy₂ hy₂' hne₂ hd₂
  have hz3 := sum_phaseFS_eq_zero hs hy₃ hy₃' hne₃ hd₃
  have hz4 := sum_exactR_eq_zero_of_pure_pair hs hy₄ hy₄' hne₄ hd₄
  have hz5 := sum_topR_eq_zero_of_pure_pair hs hy₅ hy₅' hne₅ hd₅
  have htotal := fibre_total_eq_F_of_pure_zeros hD hv₄ hb₅ hcard
    hz4 hz5
  have hone : ∀ f < F, ∀ d : ZMod (D ^ 2), fibreCount X f d = 1 := by
    intro f hf d
    have hcong : ∀ i j : Fin F,
        fibreCount X i.val d ≡ fibreCount X j.val d [MOD 2] :=
      fun i j => fibreCount_congr_two_of_zeros77 hF hD hDodd
        (ne_of_lt hFDlt) ha₁ hv₁ ha₂ hb₂ ha₃ hz1 hz2 hz3
        i.isLt j.isLt d
    have hsum : ∑ i : Fin F, fibreCount X i.val d = F := by
      rw [Fin.sum_univ_eq_sum_range (fun f => fibreCount X f d) F]
      exact htotal d
    exact SquareBatch62B3.eq_one_of_congr_two hFodd hcong hsum
      ⟨f, hf⟩
  exact ⟨hone, tilesG_X_of_fibreCount_one hone hcard,
    tilesG_Y_of_fibreCount_one hF hD hFodd hDodd hFDlt hs hone
      hcard⟩


/-! ## 2. 比较对来源（`Sq p 2 r`，`p < r` 奇素数） -/

variable {p r : ℕ} [NeZero p] [NeZero r]

/-- 坐标分解：`u = low + ℓ·top`（cast 形，任意轴）。 -/
theorem coord_eq_cast77 {ℓ : ℕ} [NeZero ℓ] (u : ZMod (ℓ ^ 2)) :
    u = (((u.val % ℓ + ℓ * (u.val / ℓ) : ℕ)) : ZMod (ℓ ^ 2)) := by
  rw [Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- 低位相同 ⇒ 坐标差为顶步形 `((ℓ·a : ℕ) : ZMod ℓ²)`，
`a = top v + ℓ - top u`。 -/
theorem coord_sub_eq_top_mul77 {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)} (hlow : u.val % ℓ = v.val % ℓ) :
    v - u = (((ℓ * (v.val / ℓ + ℓ - u.val / ℓ) : ℕ)) :
      ZMod (ℓ ^ 2)) := by
  have hu : u.val / ℓ < ℓ := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos ℓ)]
    calc u.val < ℓ ^ 2 := ZMod.val_lt u
      _ = ℓ * ℓ := by ring
  have hv : v.val / ℓ < ℓ := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos ℓ)]
    calc v.val < ℓ ^ 2 := ZMod.val_lt v
      _ = ℓ * ℓ := by ring
  have hsq : ((ℓ : ℕ) : ZMod (ℓ ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcast : (((ℓ * (v.val / ℓ + ℓ - u.val / ℓ) : ℕ)) :
        ZMod (ℓ ^ 2)) =
      (ℓ : ZMod (ℓ ^ 2)) * ((v.val / ℓ : ℕ) : ZMod (ℓ ^ 2)) -
        (ℓ : ZMod (ℓ ^ 2)) * ((u.val / ℓ : ℕ) : ZMod (ℓ ^ 2)) +
        ((ℓ : ℕ) : ZMod (ℓ ^ 2)) ^ 2 := by
    rw [Nat.cast_mul,
      Nat.cast_sub ((fun A B ℓ (hA : A < ℓ) => show A ≤ B + ℓ by omega) _ _ _ hu),
      Nat.cast_add]
    push_cast
    ring
  conv_lhs => rw [coord_eq_cast77 u, coord_eq_cast77 v, ← hlow]
  rw [hcast, hsq]
  push_cast
  ring

/-- 顶步非零：低位同、顶位不同 ⇒ `¬ ℓ ∣ a`。 -/
theorem not_dvd_top_step77 {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)} (htop : u.val / ℓ ≠ v.val / ℓ) :
    ¬ ℓ ∣ (v.val / ℓ + ℓ - u.val / ℓ) := by
  have hu : u.val / ℓ < ℓ := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos ℓ)]
    calc u.val < ℓ ^ 2 := ZMod.val_lt u
      _ = ℓ * ℓ := by ring
  have hv : v.val / ℓ < ℓ := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos ℓ)]
    calc v.val < ℓ ^ 2 := ZMod.val_lt v
      _ = ℓ * ℓ := by ring
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  have ha_pos : 0 < v.val / ℓ + ℓ - u.val / ℓ :=
    (fun A B ℓ (hA : A < ℓ) => show 0 < B + ℓ - A by omega)
      _ _ _ hu
  have ha_lt : v.val / ℓ + ℓ - u.val / ℓ < 2 * ℓ :=
    (fun A B ℓ (hB : B < ℓ) (hℓ : 0 < ℓ) =>
      show B + ℓ - A < 2 * ℓ by omega) _ _ _ hv hℓ
  have ha_ne : v.val / ℓ + ℓ - u.val / ℓ ≠ ℓ := by
    intro h
    apply htop
    exact (fun A B ℓ (hA : A < ℓ) (h : B + ℓ - A = ℓ) =>
      show A = B by omega) _ _ _ hu h
  rintro ⟨m, hm⟩
  rcases m with _ | _ | m
  · omega
  · omega
  · have hle : ℓ * 2 ≤ ℓ * (m + 1 + 1) :=
      Nat.mul_le_mul_left ℓ (by omega)
    omega

/-- 全阶差的 val 不被素数整除（低位不同）。 -/
theorem not_dvd_val_sub77 {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)} (hlow : u.val % ℓ ≠ v.val % ℓ) :
    ¬ ℓ ∣ (v - u).val := by
  rintro ⟨m, hm⟩
  apply hlow
  have hdiff : v - u = (ℓ : ZMod (ℓ ^ 2)) * ((m : ℕ) : ZMod (ℓ ^ 2)) := by
    have h1 : (((v - u).val : ℕ) : ZMod (ℓ ^ 2)) = v - u :=
      ZMod.natCast_zmod_val _
    rw [hm] at h1
    rw [← h1]
    push_cast
    ring
  exact (SquareBatch75B4.low_eq_of_sub_eq_mul hdiff).symm

/-- **中心比较点**（残余循环模型，`q = 2` 故 `k = 2`）：
任意顶 P 标签外有 R 点；R 中有顶 P、顶 R 皆不同的两点。 -/
theorem exists_centre_pairs77 (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hpr : p ≠ r)
    {X Y : Finset (Sq p 2 r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X)
    {L R : Finset (Sq p 2 r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p 2 r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty) :
    (∀ y : Sq p 2 r, ∃ z ∈ R, topP z ≠ topP y) ∧
      (∃ z ∈ R, ∃ z' ∈ R, topP z ≠ topP z' ∧ topR z ≠ topR z') := by
  obtain ⟨k, hk2, hkp, hkq, hkr, α, β, γ, hα, hβ, hγ, hmem,
    hRY, hRlow⟩ :=
    SquareBatch65C1.cyclicModel_of_original_residual hp
      (by norm_num) hr hp2 hpr (fun e => hr2 e.symm) hs hX hR
      hdisj hunion hline hfree hRne
  have hk : k = 2 := by omega
  subst hk
  have hnot_hole : ∀ i : Fin p, ∀ t : Fin r, γ t = α i →
      ¬ SquareBatch5C.CyclicHole α γ i t := by
    intro i t hgt hhole
    have h1 : (γ t).val = (α i).val := by rw [hgt]
    have h2 : (α i).val < 2 := (α i).isLt
    unfold SquareBatch5C.CyclicHole at hhole
    rcases hhole with h | ⟨h, h'⟩ <;> omega
  have hexists : ∀ i : Fin p, ∀ t : Fin r, γ t = α i →
      ∃ z ∈ R, topP z = i.val ∧ topR z = t.val :=
    fun i t hgt =>
      (SquareBatch5C.exists_mem_R_iff_not_hole hp (by norm_num) hr
        hk2 hβ hmem hRlow i t).mpr (hnot_hole i t hgt)
  constructor
  · intro y
    have hp3 : 3 ≤ p := by
      have := hp.two_le; omega
    obtain ⟨i, hi⟩ : ∃ i : Fin p, i ≠ ⟨topP y, topP_lt hp.pos y⟩ :=
      ⟨⟨if topP y = 0 then 1 else 0, by
        split <;> omega⟩, by
        intro h
        have hv := congrArg Fin.val h
        simp only at hv
        split at hv <;> omega⟩
    obtain ⟨t, ht⟩ := hγ (α i)
    obtain ⟨z, hzR, hzP, -⟩ := hexists i t ht
    exact ⟨z, hzR, by
      rw [hzP]
      exact fun h => hi (Fin.ext h)⟩
  · obtain ⟨i₀, hi₀⟩ := hα 0
    obtain ⟨i₁, hi₁⟩ := hα 1
    obtain ⟨t₀, ht₀⟩ := hγ 0
    obtain ⟨t₁, ht₁⟩ := hγ 1
    obtain ⟨z, hzR, hzP, hzRtop⟩ := hexists i₀ t₀ (by rw [ht₀, hi₀])
    obtain ⟨z', hz'R, hz'P, hz'Rtop⟩ :=
      hexists i₁ t₁ (by rw [ht₁, hi₁])
    refine ⟨z, hzR, z', hz'R, ?_, ?_⟩
    · rw [hzP, hz'P]
      intro h
      have hii : i₀ = i₁ := Fin.ext h
      rw [hii, hi₁] at hi₀
      exact absurd hi₀ (by decide)
    · rw [hzRtop, hz'Rtop]
      intro h
      have htt : t₀ = t₁ := Fin.ext h
      rw [htt, ht₁] at ht₀
      exact absurd ht₀ (by decide)


/-- **纯满 D 比较对或正则网格**（220 §1 内投影/例外孔洞）：
`swap23` 把 D 搬到中轴后做 D 臂 hole 分析——内投影给
臂点与残余中心点同横向顶标签，例外孔洞给两臂点同标签，
generic hole 给正则网格。 -/
theorem pureFullR_pair_or_grid77 (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hpr : p < r)
    {X Y : Finset (Sq p 2 r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    {L R : Finset (Sq p 2 r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p 2 r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hcube : ∀ a b c, (cube X a b c).card < r) :
    (∃ y ∈ Y, ∃ y' ∈ Y, y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧
        lowR y ≠ lowR y') ∨
      SquareBatch4C.RegularGrid220 p 2 r X := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hr4 : 4 ≤ r := by omega
  have hr2 : r ≠ 2 := by omega
  -- 运输：swap23 像中的纯满中轴对 ⇒ 原纯满 R 对
  have htransport : ∀ y' ∈ Y.image swap23, ∀ z' ∈ Y.image swap23,
      y'.1 = z'.1 → y'.2.2 = z'.2.2 → lowQ y' ≠ lowQ z' →
      ∃ y ∈ Y, ∃ y'' ∈ Y, y.1 = y''.1 ∧ y.2.1 = y''.2.1 ∧
        lowR y ≠ lowR y'' := by
    intro y' hy' z' hz' h1 h2 h3
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hz'
    exact ⟨y, hy, z, hz, h1, h2, h3⟩
  have hgrid_transport :
      SquareBatch4C.RegularGrid220 p r 2 (X.image swap23) →
      SquareBatch4C.RegularGrid220 p 2 r X := by
    rintro ⟨k, hk, hgrid⟩
    refine ⟨k, hk, fun a ha b hb c hc => ?_⟩
    have h := hgrid a ha c hc b hb
    rwa [SquareBatch76A1.cube_image_swap23,
      card_image_of_injective _ swap23_injective] at h
  -- swap23 像的谱对/残余
  have hs' := spectralPair_swap23 hs
  have hX' := SquareBatch76A1.fullPrimPair_image_swap23 hX
  have hY' := SquareBatch76A1.fullLowStar_image_swap23 hY
  have hR' : R.image swap23 ⊆ centerCube (Y.image swap23) := by
    rw [SquareBatch76A1.centerCube_image_swap23]
    exact image_subset_image hR
  have hdisj' : Disjoint (L.image swap23) (R.image swap23) := by
    rw [Finset.disjoint_left] at hdisj ⊢
    rintro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
    have hxx : x' = x := swap23_injective hxx'
    subst hxx
    exact hdisj hx hx'
  have hunion' : L.image swap23 ∪ R.image swap23 =
      centerCube (Y.image swap23) := by
    rw [← image_union, hunion,
      SquareBatch76A1.centerCube_image_swap23]
  have hline' := SquareBatch76A1.lineUnion_image_swap23 hline
  have hfree' := SquareBatch76A1.noTopLine_image_swap23 hfree
  have hRne' := hRne.image swap23
  obtain ⟨x0, hx0, -⟩ := hX
  have hXne' : (X.image swap23).Nonempty :=
    ⟨swap23 x0, mem_image.mpr ⟨x0, hx0, rfl⟩⟩
  obtain ⟨k, hk2, hkp, hkr, hkq, α, β, γ, hα, hβ, hγ, hmem,
    hR'Y, hR'low⟩ :=
    SquareBatch65C1.cyclicModel_of_original_residual hp hr
      (by norm_num) (ne_of_lt hpr) hp2 hr2 hs' hX' hR' hdisj'
      hunion' hline' hfree' hRne'
  have hPure' : PureTopQ (Y.image swap23) :=
    SquareBatch2A.pureTopQ_mono hR'Y
      (SquareBatch2A.pureTopQ_of_cyclicModel hp.pos hr.pos
        (by norm_num) hk2 (by omega) hα hγ hmem)
  have hcube' : ∀ a c b, (cube (X.image swap23) a c b).card < r :=
    fun a c b => by
      rw [SquareBatch76A1.cube_image_swap23,
        card_image_of_injective _ swap23_injective]
      exact hcube a b c
  -- D 臂点分析
  have hanalyze : ∀ y' ∈ Y.image swap23, lowP y' = 0 →
      lowQ y' ≠ 0 → lowR y' = 0 →
      (∃ y ∈ Y, ∃ y'' ∈ Y, y.1 = y''.1 ∧ y.2.1 = y''.2.1 ∧
          lowR y ≠ lowR y'') ∨
        SquareBatch4C.RegularGrid220 p 2 r X ∨
        (k = 2 ∧
          (∀ i', α i' = α ⟨topP y', topP_lt hp.pos y'⟩ →
            i' = ⟨topP y', topP_lt hp.pos y'⟩) ∧
          (∀ t', γ t' = γ ⟨topR y', topR_lt (by norm_num) y'⟩ →
            t' = ⟨topR y', topR_lt (by norm_num) y'⟩) ∧
          SquareBatch5C.CyclicHole α γ
            ⟨topP y', topP_lt hp.pos y'⟩
            ⟨topR y', topR_lt (by norm_num) y'⟩) := by
    intro y' hy' hyP hyQ hyR
    by_cases hhole : SquareBatch5C.CyclicHole α γ
        ⟨topP y', topP_lt hp.pos y'⟩
        ⟨topR y', topR_lt (by norm_num) y'⟩
    · by_cases hmixed : ∃ i' t',
          i' ≠ ⟨topP y', topP_lt hp.pos y'⟩ ∧
          t' ≠ ⟨topR y', topR_lt (by norm_num) y'⟩ ∧
          ¬ SquareBatch5C.CyclicHole α γ i' t'
      · exact Or.inr (Or.inl (hgrid_transport
          (SquareBatch64C1.regularGrid220_of_generic_hole hp hr
            (by norm_num) (ne_of_lt hpr) hp2 hr2 hs' hPure' hXne'
            hR'Y hk2 hα hβ hγ hmem hR'low hy' hyP hyQ hyR rfl rfl
            hhole hmixed hcube')))
      · obtain ⟨hk2eq, hs1, hs2⟩ :=
          SquareBatch65C1.exceptional_of_hole_no_mixed hk2 hα hγ
            hhole hmixed
        exact Or.inr (Or.inr ⟨hk2eq, hs1, hs2, hhole⟩)
    · left
      obtain ⟨z', hz'R, hzP, hzRtop⟩ :=
        (SquareBatch5C.exists_mem_R_iff_not_hole hp hr
          (by norm_num) hk2 hβ hmem hR'low _ _).mpr hhole
      obtain ⟨hz'P, hz'Q, hz'Rlow⟩ := hR'low z' hz'R
      exact htransport y' hy' z' (hR'Y hz'R)
        (SquareBatch65C1.fst_eq_of_lowP_topP
          (by rw [hyP, hz'P]) hzP.symm)
        (SquareBatch65C1.snd_snd_eq_of_lowR_topR
          (by rw [hyR, hz'Rlow]) hzRtop.symm)
        (by rw [hz'Q]; exact hyQ)
  obtain ⟨y₁, hy₁, hy₁P, hy₁Q, hy₁R⟩ :=
    hY'.2.2.1 1 (by omega) one_ne_zero
  obtain ⟨y₂, hy₂, hy₂P, hy₂Q, hy₂R⟩ :=
    hY'.2.2.1 2 (by omega) (by norm_num)
  rcases hanalyze y₁ hy₁ hy₁P (by rw [hy₁Q]; norm_num) hy₁R with
    h | h | ⟨hk2eq, hs1, hs2, hhole1⟩
  · exact Or.inl h
  · exact Or.inr h
  rcases hanalyze y₂ hy₂ hy₂P (by rw [hy₂Q]; norm_num) hy₂R with
    h | h | ⟨-, hs1', hs2', hhole2⟩
  · exact Or.inl h
  · exact Or.inr h
  left
  obtain ⟨hii, htt⟩ := SquareBatch66C1.exceptional_labels_eq
    hk2eq hs1 hs1' hs2 hs2' hhole1 hhole2 (Or.inl hp3)
  have htopP : topP y₁ = topP y₂ := congrArg Fin.val hii
  have htopR : topR y₁ = topR y₂ := congrArg Fin.val htt
  exact htransport y₁ hy₁ y₂ hy₂
    (SquareBatch65C1.fst_eq_of_lowP_topP (by rw [hy₁P, hy₂P])
      htopP)
    (SquareBatch65C1.snd_snd_eq_of_lowR_topR (by rw [hy₁R, hy₂R])
      htopR)
    (by rw [hy₁Q, hy₂Q]; norm_num)


/-- **D² 支本体**（`p < r` 形）：`r² ∣ N` + 残余/纯顶数据
⇒ `N = r²p`、五组真实比较对、纤维恰一、双岸铺砌。 -/
theorem binary_tiles_of_sq_dvd77 (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hpr : p < r)
    {X Y : Finset (Sq p 2 r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    {L R : Finset (Sq p 2 r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p 2 r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hPureP : PureTopP Y) (hPureR : PureTopR Y)
    (hD2 : r ^ 2 ∣ X.card) (hFdvd : p ∣ X.card) :
    X.card = r ^ 2 * p ∧
      (∀ f < p, ∀ d : ZMod (r ^ 2), fibreCount X f d = 1) ∧
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hr5 : 5 ≤ r := by
    have h4 : r ≠ 4 := by
      intro h; rw [h] at hr; norm_num at hr
    omega
  have hr2 : r ≠ 2 := by omega
  have hBr : SquareBatch7C.cubeBound p 2 r < r := by
    unfold SquareBatch7C.cubeBound
    omega
  have hcube_lt : ∀ a b c, (cube X a b c).card < r :=
    fun a b c => lt_of_le_of_lt
      (SquareBatch7C.cube_card_le_cubeBound hp (by norm_num) hr
        hp2 (ne_of_lt hpr) (by omega) hs hY hnoP hnoQ hnoR a b c)
      hBr
  have hbound : X.card ≤
      SquareBatch7C.cubeBound p 2 r * (p * 2 * r) :=
    SquareBatch7C.card_le_cubeBound_mul hp (by norm_num) hr
      hp2 (ne_of_lt hpr) (by omega) hs hY hnoP hnoQ hnoR
  have hXcopy := hX
  obtain ⟨x0, hx0, -⟩ := hXcopy
  have hNpos : 0 < X.card := card_pos.mpr ⟨x0, hx0⟩
  -- N = r²p
  have hdvd : r ^ 2 * p ∣ X.card :=
    (Nat.Coprime.pow_left 2
      ((Nat.coprime_primes hr hp).mpr (by omega))).mul_dvd_of_dvd_of_dvd
      hD2 hFdvd
  obtain ⟨m, hm⟩ := hdvd
  have hmpos : 0 < m := by
    rcases m with _ | m
    · rw [mul_zero] at hm; omega
    · omega
  have hm1 : m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    have e1 : SquareBatch7C.cubeBound p 2 r * (p * 2 * r) <
        2 * (r ^ 2 * p) := by
      calc SquareBatch7C.cubeBound p 2 r * (p * 2 * r)
          < r * (p * 2 * r) :=
            (Nat.mul_lt_mul_right (show 0 < p * 2 * r by positivity)).mpr hBr
        _ = 2 * (r ^ 2 * p) := by ring
    have e2 : 2 * (r ^ 2 * p) ≤ X.card := by
      calc 2 * (r ^ 2 * p) = r ^ 2 * p * 2 := by ring
        _ ≤ r ^ 2 * p * m := Nat.mul_le_mul_left _ hm2
        _ = X.card := hm.symm
    omega
  have hcard : X.card = r ^ 2 * p := by rw [hm, hm1, mul_one]
  -- 非正则网格（与 r² ∣ N 不相容）
  have hnogrid : ¬ SquareBatch4C.RegularGrid220 p 2 r X := by
    rintro ⟨k, hk, hgrid⟩
    have hklt : k < r := by
      have h := hcube_lt 0 0 0
      rwa [hgrid 0 hp.pos 0 (by norm_num) 0 hr.pos] at h
    have hN : X.card = k * (p * 2 * r) :=
      SquareBatch75B4.card_of_cube_card_const hgrid
    obtain ⟨m', hm'⟩ := hD2
    have heq : k * (p * 2) = r * m' := by
      apply Nat.eq_of_mul_eq_mul_right hr.pos
      calc k * (p * 2) * r = k * (p * 2 * r) := by ring
        _ = X.card := hN.symm
        _ = r ^ 2 * m' := hm'
        _ = r * m' * r := by ring
    have hrdvd : r ∣ k * (p * 2) := ⟨m', heq⟩
    rcases (hr.dvd_mul).mp hrdvd with h | h
    · have := Nat.le_of_dvd hk h
      omega
    · rcases (hr.dvd_mul).mp h with h | h
      · have hpr' : r = p :=
          (Nat.prime_dvd_prime_iff_eq hr hp).mp h
        omega
      · have : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
        omega
  -- 五组比较对
  obtain ⟨hcentre1, hcentre2⟩ := exists_centre_pairs77 hp hr
    hp2 hr2 (ne_of_lt hpr) hs hX hR hdisj hunion hline hfree hRne
  obtain ⟨yA, hyA, hyAP, hyAQ, hyAR⟩ :=
    hY.2.2.2 1 (by omega) one_ne_zero
  obtain ⟨z₁, hz₁R, hz₁top⟩ := hcentre1 yA
  have hz₁Y : z₁ ∈ Y := (mem_filter.mp (hR hz₁R)).1
  obtain ⟨hz₁P, hz₁Q, hz₁Rlow⟩ := (mem_filter.mp (hR hz₁R)).2
  have hpair1 : ∃ a₁ t₁ v₁ : ℕ, ¬ p ∣ a₁ ∧ ¬ r ∣ v₁ ∧
      ∃ y y' : Sq p 2 r, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
        y' - y = (((p * a₁ : ℕ) : ZMod (p ^ 2)),
          ((2 * t₁ : ℕ) : ZMod (2 ^ 2)),
          ((v₁ : ℕ) : ZMod (r ^ 2))) :=
    ⟨topP z₁ + p - topP yA, topQ z₁ + 2 - topQ yA,
      (z₁.2.2 - yA.2.2).val,
      not_dvd_top_step77 (u := yA.1) (v := z₁.1)
        (Ne.symm hz₁top),
      not_dvd_val_sub77 (u := yA.2.2) (v := z₁.2.2) (by
        show lowR yA ≠ lowR z₁
        rw [hyAR, hz₁Rlow]; norm_num),
      yA, z₁, hyA, hz₁Y,
      fun h => by
        have : lowR yA = lowR z₁ := by rw [h]
        rw [hyAR, hz₁Rlow] at this
        norm_num at this,
      Prod.ext
        (coord_sub_eq_top_mul77 (u := yA.1) (v := z₁.1) (by
          show lowP yA = lowP z₁
          rw [hyAP, hz₁P]))
        (Prod.ext
          (coord_sub_eq_top_mul77 (u := yA.2.1) (v := z₁.2.1) (by
            show lowQ yA = lowQ z₁
            rw [hyAQ, hz₁Q]))
          (ZMod.natCast_zmod_val _).symm)⟩
  obtain ⟨z₂, hz₂R, z₂', hz₂'R, hz₂topP, hz₂topR⟩ := hcentre2
  have hz₂Y : z₂ ∈ Y := (mem_filter.mp (hR hz₂R)).1
  have hz₂'Y : z₂' ∈ Y := (mem_filter.mp (hR hz₂'R)).1
  obtain ⟨hz₂P, hz₂Q, hz₂Rlow⟩ := (mem_filter.mp (hR hz₂R)).2
  obtain ⟨hz₂'P, hz₂'Q, hz₂'Rlow⟩ := (mem_filter.mp (hR hz₂'R)).2
  have hpair2 : ∃ a₂ t₂ b₂ : ℕ, ¬ p ∣ a₂ ∧ ¬ r ∣ b₂ ∧
      ∃ y y' : Sq p 2 r, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
        y' - y = (((p * a₂ : ℕ) : ZMod (p ^ 2)),
          ((2 * t₂ : ℕ) : ZMod (2 ^ 2)),
          ((r * b₂ : ℕ) : ZMod (r ^ 2))) :=
    ⟨topP z₂' + p - topP z₂, topQ z₂' + 2 - topQ z₂,
      topR z₂' + r - topR z₂,
      not_dvd_top_step77 (u := z₂.1) (v := z₂'.1) hz₂topP,
      not_dvd_top_step77 (u := z₂.2.2) (v := z₂'.2.2) hz₂topR,
      z₂, z₂', hz₂Y, hz₂'Y,
      fun h => hz₂topP (by rw [h]),
      Prod.ext
        (coord_sub_eq_top_mul77 (u := z₂.1) (v := z₂'.1) (by
          show lowP z₂ = lowP z₂'
          rw [hz₂P, hz₂'P]))
        (Prod.ext
          (coord_sub_eq_top_mul77 (u := z₂.2.1) (v := z₂'.2.1) (by
            show lowQ z₂ = lowQ z₂'
            rw [hz₂Q, hz₂'Q]))
          (coord_sub_eq_top_mul77 (u := z₂.2.2) (v := z₂'.2.2) (by
            show lowR z₂ = lowR z₂'
            rw [hz₂Rlow, hz₂'Rlow])))⟩
  obtain ⟨y₃, hy₃, y₃', hy₃', h₃snd, h₃low, h₃top⟩ := hPureP
  have hpair3 : ∃ a₃ : ℕ, ¬ p ∣ a₃ ∧
      ∃ y y' : Sq p 2 r, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
        y' - y = (((p * a₃ : ℕ) : ZMod (p ^ 2)),
          ((2 * 0 : ℕ) : ZMod (2 ^ 2)), (0 : ZMod (r ^ 2))) :=
    ⟨topP y₃' + p - topP y₃,
      not_dvd_top_step77 (u := y₃.1) (v := y₃'.1) h₃top,
      y₃, y₃', hy₃, hy₃',
      fun h => h₃top (by rw [h]),
      Prod.ext
        (coord_sub_eq_top_mul77 (u := y₃.1) (v := y₃'.1) h₃low)
        (Prod.ext
          (by
            have h : y₃'.2.1 = y₃.2.1 := by
              rw [← h₃snd]
            show y₃'.2.1 - y₃.2.1 = ((2 * 0 : ℕ) : ZMod (2 ^ 2))
            rw [h, sub_self]
            norm_num)
          (by
            have h : y₃'.2.2 = y₃.2.2 := by
              rw [← h₃snd]
            show y₃'.2.2 - y₃.2.2 = (0 : ZMod (r ^ 2))
            rw [h, sub_self]))⟩
  obtain ⟨y₅, hy₅, y₅', hy₅', h₅fst, h₅snd, h₅low, h₅top⟩ :=
    hPureR
  have hpair5 : ∃ b₅ : ℕ, ¬ r ∣ b₅ ∧
      ∃ y y' : Sq p 2 r, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
        y' - y = ((0 : ZMod (p ^ 2)),
          (0 : ZMod (2 ^ 2)),
          ((r * b₅ : ℕ) : ZMod (r ^ 2))) :=
    ⟨topR y₅' + r - topR y₅,
      not_dvd_top_step77 (u := y₅.2.2) (v := y₅'.2.2) h₅top,
      y₅, y₅', hy₅, hy₅',
      fun h => h₅top (by rw [h]),
      Prod.ext
        (by
          show y₅'.1 - y₅.1 = (0 : ZMod (p ^ 2))
          rw [← h₅fst, sub_self])
        (Prod.ext
          (by
            show y₅'.2.1 - y₅.2.1 = (0 : ZMod (2 ^ 2))
            rw [← h₅snd, sub_self])
          (coord_sub_eq_top_mul77 (u := y₅.2.2) (v := y₅'.2.2)
            h₅low))⟩
  have hpair4ex : ∃ y ∈ Y, ∃ y' ∈ Y, y.1 = y'.1 ∧
      y.2.1 = y'.2.1 ∧ lowR y ≠ lowR y' := by
    rcases pureFullR_pair_or_grid77 hp hr hp2 hpr hs hX hY hR
        hdisj hunion hline hfree hRne hcube_lt with h | h
    · exact h
    · exact absurd h hnogrid
  obtain ⟨y₄, hy₄, y₄', hy₄', h₄fst, h₄snd, h₄low⟩ := hpair4ex
  have hpair4 : ∃ v₄ : ℕ, ¬ r ∣ v₄ ∧
      ∃ y y' : Sq p 2 r, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
        y' - y = ((0 : ZMod (p ^ 2)),
          (0 : ZMod (2 ^ 2)), ((v₄ : ℕ) : ZMod (r ^ 2))) :=
    ⟨(y₄'.2.2 - y₄.2.2).val,
      not_dvd_val_sub77 (u := y₄.2.2) (v := y₄'.2.2) h₄low,
      y₄, y₄', hy₄, hy₄',
      fun h => h₄low (by rw [h]),
      Prod.ext
        (by
          show y₄'.1 - y₄.1 = (0 : ZMod (p ^ 2))
          rw [← h₄fst, sub_self])
        (Prod.ext
          (by
            show y₄'.2.1 - y₄.2.1 = (0 : ZMod (2 ^ 2))
            rw [← h₄snd, sub_self])
          (ZMod.natCast_zmod_val _).symm)⟩
  obtain ⟨a₁, t₁, v₁, ha₁, hv₁, hpair1'⟩ := hpair1
  obtain ⟨a₂, t₂, b₂, ha₂, hb₂, hpair2'⟩ := hpair2
  obtain ⟨a₃, ha₃, hpair3'⟩ := hpair3
  obtain ⟨v₄, hv₄, hpair4'⟩ := hpair4
  obtain ⟨b₅, hb₅, hpair5'⟩ := hpair5
  have hres := binary_exceptional_tiles_general77 hp hr
    (hp.odd_of_ne_two hp2) (hr.odd_of_ne_two hr2) hpr hs hcard
    ha₁ hv₁ ha₂ hb₂ ha₃ hv₄ hb₅
    hpair1' hpair2' hpair3' hpair4' hpair5'
  exact ⟨hcard, hres⟩


open SquareBatch75B10

variable {q : ℕ} [NeZero q]

/-- FullPrimPair 沿 swap13（P/R 互换的特征保持置换）搬运。 -/
theorem fullPrimPair_image_swap13_77 {X : Finset (Sq p q r)}
    (hX : FullPrimPair X) : FullPrimPair (X.image swap13) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3⟩ := hX
  exact ⟨swap13 x, mem_image.mpr ⟨x, hx, rfl⟩,
    swap13 x', mem_image.mpr ⟨x', hx', rfl⟩, h3, h2, h1⟩

/-- FullLowStar 沿 swap13 搬运（三臂 P/R 重排）。 -/
theorem fullLowStar_image_swap13_77 {Y : Finset (Sq p q r)}
    (hY : FullLowStar Y) : FullLowStar (Y.image swap13) := by
  obtain ⟨hstar, harmP, harmQ, harmR⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
    rcases hstar y0 hy0 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inr ⟨b, a⟩)
    · exact Or.inr (Or.inl ⟨b, a⟩)
    · exact Or.inl ⟨b, a⟩
  · intro c hc hc0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmR c hc hc0
    exact ⟨swap13 y, mem_image.mpr ⟨y, hy, rfl⟩, h3, h2, h1⟩
  · intro b hb hb0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmQ b hb hb0
    exact ⟨swap13 y, mem_image.mpr ⟨y, hy, rfl⟩, h3, h2, h1⟩
  · intro a ha ha0
    obtain ⟨y, hy, h1, h2, h3⟩ := harmP a ha ha0
    exact ⟨swap13 y, mem_image.mpr ⟨y, hy, rfl⟩, h3, h2, h1⟩

/-- PureTopR ⇒ swap13 像的 PureTopP。 -/
theorem pureTopP_image_swap13_77 {Y : Finset (Sq p q r)}
    (h : PureTopR Y) : PureTopP (Y.image swap13) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := h
  exact ⟨swap13 x, mem_image.mpr ⟨x, hx, rfl⟩,
    swap13 x', mem_image.mpr ⟨x', hx', rfl⟩,
    Prod.ext h2 h1, h3, h4⟩

/-- PureTopP ⇒ swap13 像的 PureTopR。 -/
theorem pureTopR_image_swap13_77 {Y : Finset (Sq p q r)}
    (h : PureTopP Y) : PureTopR (Y.image swap13) := by
  obtain ⟨x, hx, x', hx', h2, h3, h4⟩ := h
  exact ⟨swap13 x, mem_image.mpr ⟨x, hx, rfl⟩,
    swap13 x', mem_image.mpr ⟨x', hx', rfl⟩,
    (congrArg Prod.snd h2 : x.2.2 = x'.2.2),
    (congrArg Prod.fst h2 : x.2.1 = x'.2.1), h3, h4⟩

/-- PureTopQ 沿 swap13 不变。 -/
theorem pureTopQ_image_swap13_77 {Y : Finset (Sq p q r)}
    (h : PureTopQ Y) : PureTopQ (Y.image swap13) := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := h
  exact ⟨swap13 x, mem_image.mpr ⟨x, hx, rfl⟩,
    swap13 x', mem_image.mpr ⟨x', hx', rfl⟩, h2, h1, h3, h4⟩

/-- swap13 像的 PureTopP ⇒ 原 PureTopR（逆像）。 -/
theorem pureTopR_of_image_swap13_77 {S : Finset (Sq p q r)}
    (h : PureTopP (S.image swap13)) : PureTopR S := by
  obtain ⟨x, hx, x', hx', h2, h3, h4⟩ := h
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hx'
  have h2a := congrArg Prod.snd h2
  have h2b := congrArg Prod.fst h2
  exact ⟨y, hy, y', hy', h2a, h2b, h3, h4⟩

/-- swap13 像的 PureTopR ⇒ 原 PureTopP（逆像）。 -/
theorem pureTopP_of_image_swap13_77 {S : Finset (Sq p q r)}
    (h : PureTopR (S.image swap13)) : PureTopP S := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := h
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hx'
  exact ⟨y, hy, y', hy', Prod.ext h2 h1, h3, h4⟩

/-- swap13 像的 PureTopQ ⇒ 原 PureTopQ（逆像）。 -/
theorem pureTopQ_of_image_swap13_77 {S : Finset (Sq p q r)}
    (h : PureTopQ (S.image swap13)) : PureTopQ S := by
  obtain ⟨x, hx, x', hx', h1, h2, h3, h4⟩ := h
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hx'
  exact ⟨y, hy, y', hy', h2, h1, h3, h4⟩

/-- 中心立方沿 swap13 搬运。 -/
theorem centerCube_image_swap13_77 (Y : Finset (Sq p q r)) :
    centerCube (Y.image swap13) = (centerCube Y).image swap13 :=
  cube_swap13 Y 0 0 0

/-- 顶线沿 swap13：p 线→r 线，q 线→q 线，r 线→p 线。 -/
theorem line_image_swap13_77 (x : Sq p q r) :
    (lineP x).image swap13 = lineR (swap13 x) ∧
    (lineQ x).image swap13 = lineQ (swap13 x) ∧
    (lineR x).image swap13 = lineP (swap13 x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext y
      simp only [lineP, lineQ, lineR, mem_image, mem_range,
        shiftTopP, shiftTopQ, shiftTopR, swap13, lowP, lowQ, lowR]
      constructor
      · rintro ⟨z, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

/-- IsTopLine 沿 swap13 像保持。 -/
theorem isTopLine_image_swap13_77 {ℓ : Finset (Sq p q r)}
    (hℓ : IsTopLine ℓ) : IsTopLine (ℓ.image swap13) := by
  rcases hℓ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inr (Or.inr ⟨swap13 x, (line_image_swap13_77 x).1⟩)
  · exact Or.inr (Or.inl ⟨swap13 x, (line_image_swap13_77 x).2.1⟩)
  · exact Or.inl ⟨swap13 x, (line_image_swap13_77 x).2.2⟩

/-- LineUnion 沿 swap13 像保持。 -/
theorem lineUnion_image_swap13_77 {S : Finset (Sq p q r)}
    (hS : LineUnion S) : LineUnion (S.image swap13) := by
  obtain ⟨lines, hline, hdisj, rfl⟩ := hS
  refine ⟨lines.image (fun ℓ => ℓ.image swap13), ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ0, hℓ0, rfl⟩ := mem_image.mp hℓ
    exact isTopLine_image_swap13_77 (hline ℓ0 hℓ0)
  · intro ℓ hℓ ℓ' hℓ' hne
    simp only [coe_image, Set.mem_image, mem_coe] at hℓ hℓ'
    obtain ⟨ℓ0, hℓ0, rfl⟩ := hℓ
    obtain ⟨ℓ0', hℓ0', rfl⟩ := hℓ'
    have hne0 : ℓ0 ≠ ℓ0' := fun h => hne (by rw [h])
    have hd := hdisj hℓ0 hℓ0' hne0
    simp only [Function.onFun, id] at hd ⊢
    rw [Finset.disjoint_left] at hd ⊢
    rintro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
    have hxx : x' = x := swap13_injective hxx'
    subst hxx
    exact hd hx hx'
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨ℓ.image swap13,
        mem_image.mpr ⟨ℓ, hℓ, rfl⟩, mem_image.mpr ⟨x, hxℓ, rfl⟩⟩
    · intro hy
      obtain ⟨ℓ', hℓ', hyℓ'⟩ := mem_biUnion.mp hy
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
      obtain ⟨x, hxℓ, rfl⟩ := mem_image.mp hyℓ'
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨ℓ, hℓ, hxℓ⟩, rfl⟩

/-- 无顶线含于 R 沿 swap13 搬运。 -/
theorem noTopLine_image_swap13_77 {R : Finset (Sq p q r)}
    (hfree : ∀ ℓ : Finset (Sq p q r), IsTopLine ℓ → ¬ ℓ ⊆ R) :
    ∀ ℓ : Finset (Sq r q p), IsTopLine ℓ → ¬ ℓ ⊆ R.image swap13 := by
  intro ℓ hℓ hsub
  have hℓ' : IsTopLine (ℓ.image (swap13 (p := r) (q := q) (r := p))) :=
    isTopLine_image_swap13_77 hℓ
  apply hfree _ hℓ'
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  have hzR := hsub hz
  obtain ⟨w, hw, hwz⟩ := mem_image.mp hzR
  have hzw : (swap13 (p := r) (q := q) (r := p)) z = w := by
    rw [← hwz]
    rfl
  rwa [hzw]

/-- fibreCount 沿 swap13 搬运：像的 (f, d) 纤维 =
原集 {lowR = f, 第一坐标 = d}。 -/
theorem fibreCount_image_swap13_77 (X : Finset (Sq p 2 r))
    (f : ℕ) (d : ZMod (p ^ 2)) :
    fibreCount (X.image swap13) f d =
      (X.filter fun x => lowR x = f ∧ x.1 = d).card := by
  unfold fibreCount
  rw [filter_image]
  have hfilter :
      (X.filter fun x => lowP (swap13 x) = f ∧ (swap13 x).2.2 = d) =
        X.filter fun x => lowR x = f ∧ x.1 = d :=
    filter_congr (fun x _ => Iff.rfl)
  rw [hfilter, card_image_of_injective _ swap13_injective]


/-- **D² 支本体（`r < p` 形）**：经 swap13 特征保持置换
化为 `p < r` 形，`fibreCount`/`TilesG` 搬回原坐标。 -/
theorem binary_tiles_of_sq_dvd_swap77 (hp : p.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : r < p)
    {X Y : Finset (Sq p 2 r)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    {L R : Finset (Sq p 2 r)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq p 2 r), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hPureP : PureTopP Y) (hPureR : PureTopR Y)
    (hD2 : p ^ 2 ∣ X.card) (hFdvd : r ∣ X.card) :
    X.card = p ^ 2 * r ∧
      (∀ f < r, ∀ d : ZMod (p ^ 2),
        (X.filter fun x => lowR x = f ∧ x.1 = d).card = 1) ∧
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  have hR' : R.image swap13 ⊆ centerCube (Y.image swap13) := by
    rw [centerCube_image_swap13_77]
    exact image_subset_image hR
  have hdisj' : Disjoint (L.image swap13) (R.image swap13) := by
    rw [Finset.disjoint_left] at hdisj ⊢
    rintro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy'
    have hxx : x' = x := swap13_injective hxx'
    subst hxx
    exact hdisj hx hx'
  have hunion' : L.image swap13 ∪ R.image swap13 =
      centerCube (Y.image swap13) := by
    rw [← image_union, hunion, centerCube_image_swap13_77]
  have hcard_image : (X.image swap13).card = X.card :=
    card_image_of_injective _ swap13_injective
  obtain ⟨hcard', hfibre', htX', htY'⟩ :=
    binary_tiles_of_sq_dvd77 hr hp hr2 hrp
      (spectralPair_swap13 hs)
      (fullPrimPair_image_swap13_77 hX)
      (fullLowStar_image_swap13_77 hY)
      (fun h => hnoR (pureTopR_of_image_swap13_77 h))
      (fun h => hnoQ (pureTopQ_of_image_swap13_77 h))
      (fun h => hnoP (pureTopP_of_image_swap13_77 h))
      hR' hdisj' hunion'
      (lineUnion_image_swap13_77 hline)
      (noTopLine_image_swap13_77 hfree)
      (hRne.image swap13)
      (pureTopP_image_swap13_77 hPureR)
      (pureTopR_image_swap13_77 hPureP)
      (by rw [hcard_image]; exact hD2)
      (by rw [hcard_image]; exact hFdvd)
  refine ⟨by rw [← hcard_image]; exact hcard', ?_,
    SquareBatch76A2.tilesG_of_tilesG_image_swap13 htX',
    SquareBatch76A2.tilesG_of_tilesG_image_swap13 htY'⟩
  intro f hf d
  rw [← fibreCount_image_swap13_77]
  exact hfibre' f hf d


/-- **原核心组装（条件于原非单射网格核心）**：
`BinaryComparator22011` 的全部假设下，76A1 最大轴二分
分两支——D² 支由本线五比较对无条件铺砌（两方向），
正则网格支由 76A2 单射核心 + 显式假设的原
`GridTiles220NonInjectiveSmallCore11`（77A2 线）经
76A4 铺砌。结论恒取左支（双岸铺砌），例外支冗余。
非单射核心未到手前不声称原核心无条件闭合。 -/
theorem binaryComparator22011_of_noninj77
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11) :
    SquareBatch11C.BinaryComparator22011 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR L R hL hR hdisj hunion hline hfree htop hRne hq2
    _hbranch hdata _hextra
  subst hq2
  obtain ⟨hPureP, hPureR, hpdvd, hrdvd, hp2, hr2⟩ := hdata
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  left
  have hres : ∃ L R : Finset (Sq p 2 r), L ⊆ centerCube Y ∧
      R ⊆ centerCube Y ∧ Disjoint L R ∧ L ∪ R = centerCube Y ∧
      LineUnion L ∧ (∀ ℓ : Finset (Sq p 2 r), IsTopLine ℓ →
        ¬ ℓ ⊆ R) ∧ topMoment R = 0 ∧ R.Nonempty :=
    ⟨L, R, hL, hR, hdisj, hunion, hline, hfree, htop, hRne⟩
  -- 正则网格支：76A2 单射核心 + 原非单射核心（显式假设）
  have hgrid_tiles : SquareBatch4C.RegularGrid220 p 2 r X →
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
    rintro ⟨k, hk, hgridk⟩
    have hkB : k ≤ SquareBatch7C.cubeBound p 2 r := by
      have h1 := SquareBatch7C.cube_card_le_cubeBound hp
        (by norm_num) hr hp2 hpr (by omega) hs hY hnoP hnoQ hnoR
        0 0 0
      have h2 := hgridk 0 hp.pos 0 (by norm_num) 0 hr.pos
      omega
    have hkB' : k ≤ max 4 (min p r) := by
      unfold SquareBatch7C.cubeBound at hkB
      omega
    have hd1 : ¬ (p ∣ k ∧ 2 ∣ k) := by
      rintro ⟨h1, h2⟩
      have hle : 2 * p ≤ k := Nat.le_of_dvd hk
        (((Nat.coprime_primes (by norm_num) hp).mpr
          (fun h => hp2 h.symm)).mul_dvd_of_dvd_of_dvd h2 h1)
      omega
    have hd2 : ¬ (p ∣ k ∧ r ∣ k) := by
      rintro ⟨h1, h2⟩
      have hle : p * r ≤ k := Nat.le_of_dvd hk
        (((Nat.coprime_primes hp hr).mpr
          hpr).mul_dvd_of_dvd_of_dvd h1 h2)
      have hlt : r < p * r := by
        have h := (Nat.mul_lt_mul_right hr.pos).mpr
          (show 1 < p by omega)
        simpa using h
      omega
    have hd3 : ¬ (2 ∣ k ∧ r ∣ k) := by
      rintro ⟨h1, h2⟩
      have hle : 2 * r ≤ k := Nat.le_of_dvd hk
        (((Nat.coprime_primes (by norm_num) hr).mpr
          (fun h => hr2 h.symm)).mul_dvd_of_dvd_of_dvd h1 h2)
      omega
    exact SquareBatch76A4.tiles_of_regularGrid_of_cores
      SquareBatch76A2.gridTiles220InjectiveSmallCore11_76A2
      hnoninj hp (by norm_num) hr hp2 hpr (by omega) hs hX hY
      hnoP hnoQ hnoR hres hk hgridk hd1 hd2 hd3 hkB
  rcases lt_trichotomy p r with hprlt | heq | hrplt
  · have hr5 : 5 ≤ r := by
      have h4 : r ≠ 4 := by
        intro h; rw [h] at hr; norm_num at hr
      omega
    have hBr : SquareBatch7C.cubeBound p 2 r < r := by
      unfold SquareBatch7C.cubeBound
      omega
    have hcube : ∀ a b c, (cube X a b c).card < r :=
      fun a b c => lt_of_le_of_lt
        (SquareBatch7C.cube_card_le_cubeBound hp (by norm_num) hr
          hp2 hpr (by omega) hs hY hnoP hnoQ hnoR a b c) hBr
    rcases SquareBatch76A1.sqDvd_or_regularGrid_of_largestR hp
        (by norm_num) hr hp2 hpr (by omega) hprlt hr3 hs hX hY
        hR hdisj hunion hline hfree hRne hcube with hD2 | hgrid
    · exact (binary_tiles_of_sq_dvd77 hp hr hp2 hprlt hs hX hY
        hnoP hnoQ hnoR hR hdisj hunion hline hfree hRne hPureP
        hPureR hD2 hpdvd).2.2
    · exact hgrid_tiles hgrid
  · exact absurd heq hpr
  · have hp5 : 5 ≤ p := by
      have h4 : p ≠ 4 := by
        intro h; rw [h] at hp; norm_num at hp
      omega
    have hBp : SquareBatch7C.cubeBound p 2 r < p := by
      unfold SquareBatch7C.cubeBound
      omega
    have hcube : ∀ a b c, (cube X a b c).card < p :=
      fun a b c => lt_of_le_of_lt
        (SquareBatch7C.cube_card_le_cubeBound hp (by norm_num) hr
          hp2 hpr (by omega) hs hY hnoP hnoQ hnoR a b c) hBp
    rcases SquareBatch76A1.sqDvd_or_regularGrid_of_largestP hp
        (by norm_num) hr hp2 hpr (by omega) hrplt hp3 hs hX hY
        hR hdisj hunion hline hfree hRne hcube with hD2 | hgrid
    · exact (binary_tiles_of_sq_dvd_swap77 hp hr hr2 hrplt hs
        hX hY hnoP hnoQ hnoR hR hdisj hunion hline hfree hRne
        hPureP hPureR hD2 hrdvd).2.2
    · exact hgrid_tiles hgrid


/-- 回归例：广义 §5 在 (F, D) = (3, 5) 真调用
（三组 F¹ 比较各带自己的 aᵢ、tᵢ）。 -/
theorem example77a1_general_35
    {X Y : Finset (Sq 3 2 5)} (hs : IsSpectralPair X Y)
    (hcard : X.card = 5 ^ 2 * 3)
    {a₁ t₁ v₁ a₂ t₂ b₂ a₃ t₃ v₄ b₅ : ℕ}
    (ha₁ : ¬ 3 ∣ a₁) (hv₁ : ¬ 5 ∣ v₁)
    (ha₂ : ¬ 3 ∣ a₂) (hb₂ : ¬ 5 ∣ b₂) (ha₃ : ¬ 3 ∣ a₃)
    (hv₄ : ¬ 5 ∣ v₄) (hb₅ : ¬ 5 ∣ b₅)
    (hpair1 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((3 * a₁ : ℕ) : ZMod (3 ^ 2)),
        ((2 * t₁ : ℕ) : ZMod (2 ^ 2)), ((v₁ : ℕ) : ZMod (5 ^ 2))))
    (hpair2 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((3 * a₂ : ℕ) : ZMod (3 ^ 2)),
        ((2 * t₂ : ℕ) : ZMod (2 ^ 2)), ((5 * b₂ : ℕ) : ZMod (5 ^ 2))))
    (hpair3 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = (((3 * a₃ : ℕ) : ZMod (3 ^ 2)),
        ((2 * t₃ : ℕ) : ZMod (2 ^ 2)), (0 : ZMod (5 ^ 2))))
    (hpair4 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (3 ^ 2)),
        (0 : ZMod (2 ^ 2)), ((v₄ : ℕ) : ZMod (5 ^ 2))))
    (hpair5 : ∃ y y' : Sq 3 2 5, y ∈ Y ∧ y' ∈ Y ∧ y ≠ y' ∧
      y' - y = ((0 : ZMod (3 ^ 2)),
        (0 : ZMod (2 ^ 2)), ((5 * b₅ : ℕ) : ZMod (5 ^ 2)))) :
    (∀ f < 3, ∀ d : ZMod (5 ^ 2), fibreCount X f d = 1) ∧
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  binary_exceptional_tiles_general77 (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) hs hcard
    ha₁ hv₁ ha₂ hb₂ ha₃ hv₄ hb₅
    hpair1 hpair2 hpair3 hpair4 hpair5

/-- 回归例：D² 支两方向在 (3, 5) / (5, 3) 真调用。 -/
theorem example77a1_sq_dvd_35
    {X Y : Finset (Sq 3 2 5)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    {L R : Finset (Sq 3 2 5)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 3 2 5), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hPureP : PureTopP Y) (hPureR : PureTopR Y)
    (hD2 : 5 ^ 2 ∣ X.card) (hFdvd : 3 ∣ X.card) :
    X.card = 5 ^ 2 * 3 ∧
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  let h := binary_tiles_of_sq_dvd77 (p := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hY hnoP hnoQ hnoR hR hdisj hunion hline hfree hRne
    hPureP hPureR hD2 hFdvd
  ⟨h.1, h.2.2⟩

theorem example77a1_sq_dvd_53
    {X Y : Finset (Sq 5 2 3)} (hs : IsSpectralPair X Y)
    (hX : FullPrimPair X) (hY : FullLowStar Y)
    (hnoP : ¬ PureTopP X) (hnoQ : ¬ PureTopQ X)
    (hnoR : ¬ PureTopR X)
    {L R : Finset (Sq 5 2 3)} (hR : R ⊆ centerCube Y)
    (hdisj : Disjoint L R) (hunion : L ∪ R = centerCube Y)
    (hline : LineUnion L)
    (hfree : ∀ ℓ : Finset (Sq 5 2 3), IsTopLine ℓ → ¬ ℓ ⊆ R)
    (hRne : R.Nonempty)
    (hPureP : PureTopP Y) (hPureR : PureTopR Y)
    (hD2 : 5 ^ 2 ∣ X.card) (hFdvd : 3 ∣ X.card) :
    X.card = 5 ^ 2 * 3 ∧
      SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  let h := binary_tiles_of_sq_dvd_swap77 (p := 5) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hs hX hY hnoP hnoQ hnoR hR hdisj hunion hline hfree hRne
    hPureP hPureR hD2 hFdvd
  ⟨h.1, h.2.2⟩

/-- 回归例：原非单射核心 ⇒ 原 BinaryComparator22011
⇒ 10C 二元比较核心，真调用组装定理。 -/
theorem example77a1_core_reduction
    (hnoninj :
      SquareBatch11C.GridTiles220NonInjectiveSmallCore11) :
    SquareBatch11C.BinaryComparator22011 ∧
      SquareBatch10C.BinaryComparator22010 :=
  ⟨binaryComparator22011_of_noninj77 hnoninj,
    SquareBatch11C.binaryComparator22010_of_core11
      (binaryComparator22011_of_noninj77 hnoninj)⟩

#check @binary_exceptional_tiles_general77
#check @pureFullR_pair_or_grid77
#check @binary_tiles_of_sq_dvd77
#check @binary_tiles_of_sq_dvd_swap77
#check @fibreCount_image_swap13_77
#check @binaryComparator22011_of_noninj77
#check @example77a1_general_35
#check @example77a1_sq_dvd_35
#check @example77a1_sq_dvd_53
#check @example77a1_core_reduction
#print axioms binary_exceptional_tiles_general77
#print axioms binary_tiles_of_sq_dvd77
#print axioms binary_tiles_of_sq_dvd_swap77
#print axioms binaryComparator22011_of_noninj77
#print axioms example77a1_general_35
#print axioms example77a1_core_reduction


end PaqBRC.SquareBatch77A1
