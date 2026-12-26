module

public import PaqBRC.ReverseT2
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-!
# 反向 v7：CM B2 两素数 (T2) 必要性已证 + LL splitting 缩到硬核

文献：
- E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of
  one finite set*, arXiv:math/9802122v1（文本存 `refs/`）。**Theorem
  B2**：`#A` 至多两个素因子时铺砌 ⇒ (T2)。其证明（§2）用
  Tijdeman 膨胀（Lemma 2.2，§3 Lemma 3.1 的 Frobenius 论证）、
  Sands 子群引理（Lemma 2.4，§3 Lemma 3.2–3.3）与子群/纤维分解
  （Lemma 1.4、2.5）对周期归纳。本文件把这条路线搬到有限循环群
  `ZMod (p^a q^b)` 的精确子结论 `ReverseT2.TwoPrimeT2Necessary`
  上真证明，不搬整篇、不以定理名为公理。
- I. Łaba, I. Londner, *Splitting for integer tilings*,
  arXiv:2407.11374v1（文本存 `refs/`）。**Theorem 1.2 / Corollary
  1.5** 是 `ReverseT2.SplittingCore` 的来源；其证明（§6）先用子群
  约化（[3, Lemma 2.5]）消去「某素数不整除一边基数」的情形，
  剩余情形靠 uniform splitting（Prop. 6.1）+ slab reduction
  （Thm. 5.1，源自其参考文献 [24]）+ plane bound。本文件形式化
  子群约化那一半（膨胀 + 纤维分解 + 对指数归纳），把
  `SplittingCore` 缩到单一硬核 `SplittingHardCore`：门槛下三素数
  都整除铺砌两边基数时 (T2) 成立。硬核的纸面证明即 LL §4–§6 的
  splitting 机制（fiber splitting、uniform parity、slab
  reduction），未在本文件冒充完成。

原始输入：`ReverseT2.MaskT2Two/MaskT2Three`、`TwoPrimeT2Necessary`
与 `SplittingCore` 的缺口签名、mask 桥
（`maskT2Three_cyclicRep_iff_finiteT2'`、
`prime_pow_dvd_mask_cyclicRep_of_tiles`、
`cyclotomic_dvd_mask_iff_eval_sum_eq_zero`）、
`ReverseT1.eval_one_cyclotomic_prime_pow'`、
`SupportTiling.cyclotomic_isRelPrime_int`、修正版 `FiniteT2'`
（只用修正版，不引旧 `FiniteT2` 的空真结论，不改原定义）。

证明产物：
1. Tijdeman 素数膨胀 `bijective_dilate_left_of_prime_not_dvd_card`
   （群环 `AddMonoidAlgebra (ZMod ℓ) G` 中 Frobenius
   `α^ℓ = Σ e_{ℓa}` + 系数计数升级，CM Lemma 3.1 的有限群版）
   与一般膨胀 `tilesPair_image_dilate_of_coprime_card`。
2. Sands 子群引理 `sands_two_prime`（CM Lemma 2.4 有限版）。
3. 子群/纤维约化 `tilesPair_fiberSet` 与 mask (T2) 的除法
   转移、纤维转移、膨胀转移、平移不变。
4. 纯层级划分 `pureLevelsMask_partition`（mask 版 (T1) 计数）。
5. 统一归纳 `maskT2Three_of_tiles_induction`：指数至多一个非零
   时平凡、恰一个为零时 Sands、三角素数情形子群约化、其余落入
   硬核假设。由此 `twoPrimeT2Necessary_proved :
   TwoPrimeT2Necessary`（**CM B2 缺口关闭**）与
   `splittingCore_of_hardCore`、
   `thresholdTilingSpectral_of_hardCore`（反向只剩单一精确
   `Prop` `SplittingHardCore`）。

下一站：形式化 LL splitting 硬核（fiber splitting Lemma 4.3、
uniform parity Prop. 6.1、slab reduction Thm. 5.1 的本情形
特化），或先证硬核的 plane bound 子结论。
-/

namespace PaqBRC.ReverseV7

open Finset Polynomial ReverseDirection ReverseT1 ReverseT2

/-! ## 铺砌对（显式补集的双射形式） -/

/-- 铺砌对：`A ⊕ B = G`，即和映射 `A × B → G` 双射。 -/
def TilesPair {G : Type*} [AddCommGroup G] (A B : Finset G) : Prop :=
  Function.Bijective (fun p : A × B => p.1.val + p.2.val)

theorem tilesPair_symm {G : Type*} [AddCommGroup G] {A B : Finset G}
    (h : TilesPair A B) : TilesPair B A := by
  refine ⟨fun p p' hp => ?_, fun z => ?_⟩
  · obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
    have := h.injective (a₁ := (b, a)) (a₂ := (b', a')) (by
      show b.val + a.val = b'.val + a'.val
      rw [add_comm b.val, add_comm b'.val]; exact hp)
    exact Prod.ext (Prod.ext_iff.mp this).2 (Prod.ext_iff.mp this).1
  · obtain ⟨⟨a, b⟩, hab⟩ := h.surjective z
    exact ⟨(b, a), by show b.val + a.val = z; rw [add_comm]; exact hab⟩

theorem tiles_of_tilesPair {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (h : TilesPair A B) : ReflectDigit.Tiles A :=
  ReflectDigit.tiles_of_bijective_sum h

/-- 铺砌 ⇒ 存在 Finset 补集构成铺砌对。 -/
theorem exists_tilesPair_of_tiles {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (h : ReflectDigit.Tiles A) :
    ∃ B : Finset G, TilesPair A B := by
  obtain ⟨T, hT⟩ := h
  haveI : Fintype T := Set.Finite.fintype (Set.toFinite T)
  refine ⟨T.toFinset, ?_⟩
  have hbij := ReflectDigit.bijective_sum_of_tiles hT
  let e : ↥A × ↥T.toFinset ≃ ↥A × ↥T :=
    Equiv.prodCongr (Equiv.refl A)
      (Equiv.subtypeEquivRight (fun z => Set.mem_toFinset))
  have hfun : (fun p : A × T.toFinset => p.1.val + p.2.val)
      = (fun p : A × T => p.1.val + p.2.val) ∘ e := rfl
  show Function.Bijective (fun p : ↥A × ↥T.toFinset => p.1.val + p.2.val)
  rw [hfun]
  exact hbij.comp e.bijective

theorem card_mul_of_tilesPair {G : Type*} [AddCommGroup G] [Fintype G]
    {A B : Finset G} (h : TilesPair A B) :
    A.card * B.card = Fintype.card G := by
  calc A.card * B.card = Fintype.card (A × B) := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    _ = Fintype.card G := Fintype.card_congr (Equiv.ofBijective _ h)

theorem nonempty_of_tilesPair {G : Type*} [AddCommGroup G] [Fintype G]
    [Nonempty G] {A B : Finset G} (h : TilesPair A B) : A.Nonempty := by
  by_contra hA
  rw [Finset.not_nonempty_iff_eq_empty] at hA
  have := card_mul_of_tilesPair h
  rw [hA] at this
  simp only [Finset.card_empty, zero_mul] at this
  have hpos := Fintype.card_pos (α := G)
  omega

/-! ## Tijdeman 膨胀（CM Lemma 2.2 / 3.1 有限群版）

群环论证：`α = Σ_{a∈A} e_a`、`β = Σ_{b∈B} e_b`、`J = Σ_g e_g`
在 `AddMonoidAlgebra (ZMod ℓ) G` 中。铺砌给 `αβ = J`；Frobenius
给 `α^ℓ = Σ_a e_{ℓa}`；`αJ = |A|J`。于是
`(Σ_a e_{ℓa})β = α^{ℓ-1}J = |A|^{ℓ-1}J = J`（`ℓ ∤ |A|` 时
Fermat）。系数即计数 `c(g) = #{(a,b) : ℓa+b=g}`，故
`c(g) ≡ 1 (mod ℓ)`；又 `Σ_g c(g) = |A||B| = |G|` 且 `c(g) ≥ 0`，
迫使 `c(g) = 1` 对一切 `g`，即膨胀后仍铺砌。 -/

section Dilation

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- 群环基元 `e_a`（系数环 `ZMod ℓ`）。 -/
noncomputable def e (ℓ : ℕ) (a : G) : AddMonoidAlgebra (ZMod ℓ) G :=
  AddMonoidAlgebra.single a 1

theorem e_add (ℓ : ℕ) (a b : G) : e ℓ (a + b) = e ℓ a * e ℓ b := by
  rw [e, e, e, AddMonoidAlgebra.single_mul_single, mul_one]

theorem e_pow (ℓ : ℕ) (a : G) : (e ℓ a) ^ ℓ = e ℓ (ℓ • a) := by
  have key : ∀ n : ℕ, (e ℓ a) ^ n = e ℓ (n • a) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, zero_nsmul]
      exact AddMonoidAlgebra.one_def
    | succ n ih =>
      rw [pow_succ, ih, succ_nsmul, e_add]
  exact key ℓ

theorem coeff_sum_e {ι : Type*} (ℓ : ℕ) (s : Finset ι) (f : ι → G)
    (g : G) :
    (∑ i ∈ s, e ℓ (f i)).coeff g
      = ((s.filter (fun i => f i = g)).card : ZMod ℓ) := by
  classical
  show (∑ i ∈ s, AddMonoidAlgebra.single (f i) (1 : ZMod ℓ)).coeff g = _
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_boole]

/-- **Tijdeman 素数膨胀**：`A ⊕ B = G`、`ℓ` 素数、`ℓ ∤ |A|`，则
`(a, b) ↦ ℓ•a + b` 仍双射。 -/
theorem bijective_dilate_left_of_prime_not_dvd_card
    {A B : Finset G} (h : TilesPair A B) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : ¬ ℓ ∣ A.card) :
    Function.Bijective (fun p : A × B => ℓ • p.1.val + p.2.val) := by
  classical
  set α : AddMonoidAlgebra (ZMod ℓ) G := ∑ a ∈ A, e ℓ a with hα
  set β : AddMonoidAlgebra (ZMod ℓ) G := ∑ b ∈ B, e ℓ b with hβ
  set J : AddMonoidAlgebra (ZMod ℓ) G := ∑ g : G, e ℓ g with hJ
  have hαβ : α * β = J := by
    rw [hα, hβ, Finset.sum_mul_sum]
    have hsum : (∑ a ∈ A, ∑ b ∈ B, e ℓ a * e ℓ b)
        = ∑ p ∈ A ×ˢ B, e ℓ (p.1 + p.2) := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => (e_add ℓ a b).symm
    rw [hsum, hJ]
    symm
    calc (∑ g : G, e ℓ g)
        = ∑ p : A × B, e ℓ (p.1.val + p.2.val) :=
          (Equiv.sum_comp (Equiv.ofBijective _ h)
            (fun g => e ℓ g)).symm
      _ = ∑ a : A, ∑ b : B, e ℓ (a.val + b.val) :=
          Fintype.sum_prod_type _
      _ = ∑ a ∈ A, ∑ b ∈ B, e ℓ (a + b) := by
          rw [← Finset.sum_coe_sort A (fun a => ∑ b ∈ B, e ℓ (a + b))]
          exact Finset.sum_congr rfl fun a _ =>
            Finset.sum_coe_sort B (fun b => e ℓ (a.val + b))
      _ = ∑ p ∈ A ×ˢ B, e ℓ (p.1 + p.2) := by
          rw [Finset.sum_product]
  have hαJ : α * J = (A.card : ZMod ℓ) • J := by
    rw [hα, Finset.sum_mul]
    have hterm : ∀ a ∈ A, e ℓ a * J = J := by
      intro a _
      rw [hJ, Finset.mul_sum]
      calc (∑ g : G, e ℓ a * e ℓ g)
          = ∑ g : G, e ℓ (a + g) :=
            Finset.sum_congr rfl fun g _ => (e_add ℓ a g).symm
        _ = ∑ g : G, e ℓ g :=
            Equiv.sum_comp (Equiv.addLeft a) (fun g => e ℓ g)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    simp [Algebra.smul_def]
  have hpow : α ^ ℓ = ∑ a ∈ A, e ℓ (ℓ • a) := by
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    haveI : CharP (AddMonoidAlgebra (ZMod ℓ) G) ℓ :=
      ⟨fun x => by
        rw [AddMonoidAlgebra.natCast_def]
        constructor
        · intro hx
          have hcoeff := congrArg
            (fun y : AddMonoidAlgebra (ZMod ℓ) G => y.coeff 0) hx
          simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            if_true] at hcoeff
          rw [AddMonoidAlgebra.coeff_zero] at hcoeff
          exact (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ x).mp hcoeff
        · intro hx
          have : (x : ZMod ℓ) = 0 :=
            (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ x).mpr hx
          rw [this, AddMonoidAlgebra.single_zero]⟩
    rw [hα, sum_pow_char]
    exact Finset.sum_congr rfl fun a _ => e_pow ℓ a
  have hkey : (∑ a ∈ A, e ℓ (ℓ • a)) * β = J := by
    have hαpow : α ^ ℓ = α ^ (ℓ - 1) * α := by
      rw [← pow_succ, Nat.sub_add_cancel hℓ.pos]
    calc (∑ a ∈ A, e ℓ (ℓ • a)) * β
        = α ^ (ℓ - 1) * (α * β) := by
          rw [← hpow, hαpow, mul_assoc]
      _ = α ^ (ℓ - 1) * J := by rw [hαβ]
      _ = (A.card : ZMod ℓ) ^ (ℓ - 1) • J := by
          have key : ∀ n : ℕ, α ^ n * J = (A.card : ZMod ℓ) ^ n • J := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              calc α ^ (n + 1) * J = α ^ n * (α * J) := by
                    rw [pow_succ, mul_assoc]
                _ = α ^ n * ((A.card : ZMod ℓ) • J) := by rw [hαJ]
                _ = (A.card : ZMod ℓ) • (α ^ n * J) := by
                    rw [mul_smul_comm]
                _ = (A.card : ZMod ℓ) • ((A.card : ZMod ℓ) ^ n • J) := by
                    rw [ih]
                _ = (A.card : ZMod ℓ) ^ (n + 1) • J := by
                    rw [smul_smul, ← pow_succ']
          exact key (ℓ - 1)
      _ = J := by
          have hfermat : (A.card : ZMod ℓ) ^ (ℓ - 1) = 1 := by
            haveI : Fact ℓ.Prime := ⟨hℓ⟩
            apply ZMod.pow_card_sub_one_eq_one
            rw [Ne, CharP.cast_eq_zero_iff (ZMod ℓ) ℓ]
            exact hℓA
          rw [hfermat, one_smul]
  -- 系数计数：`c(g) ≡ 1 [MOD ℓ]`。
  have hcount : ∀ g : G,
      ((A ×ˢ B).filter (fun p => ℓ • p.1 + p.2 = g)).card ≡ 1 [MOD ℓ] := by
    intro g
    have hcoeff := congrArg (fun x : AddMonoidAlgebra (ZMod ℓ) G =>
      x.coeff g) hkey
    have hlhs : ((∑ a ∈ A, e ℓ (ℓ • a)) * β).coeff g
        = (((A ×ˢ B).filter (fun p => ℓ • p.1 + p.2 = g)).card :
          ZMod ℓ) := by
      rw [hβ, Finset.sum_mul_sum]
      have hsum : (∑ a ∈ A, ∑ b ∈ B, e ℓ (ℓ • a) * e ℓ b)
          = ∑ p ∈ A ×ˢ B, e ℓ (ℓ • p.1 + p.2) := by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => (e_add ℓ (ℓ • a) b).symm
      rw [hsum]
      exact coeff_sum_e ℓ (A ×ˢ B) (fun p => ℓ • p.1 + p.2) g
    have hrhs : J.coeff g = 1 := by
      rw [hJ, coeff_sum_e]
      simp [Finset.filter_eq']
    rw [hlhs, hrhs] at hcoeff
    exact (ZMod.natCast_eq_natCast_iff _ _ ℓ).mp (by
      rw [hcoeff]; simp)
  -- 计数总和迫使每处计数恰为 1。
  have hcard : A.card * B.card = Fintype.card G :=
    card_mul_of_tilesPair h
  have hsumcount : ∑ g : G,
      ((A ×ˢ B).filter (fun p => ℓ • p.1 + p.2 = g)).card
      = Fintype.card G := by
    rw [← hcard, ← Finset.card_product]
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (fun p _ => Finset.mem_univ (ℓ • p.1 + p.2))
  have hone : ∀ g : G,
      ((A ×ˢ B).filter (fun p => ℓ • p.1 + p.2 = g)).card = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g₀, hg₀⟩ := hcon
    have hge : ∀ g : G, 1 ≤
        ((A ×ˢ B).filter (fun p => ℓ • p.1 + p.2 = g)).card := by
      intro g
      have hmod := hcount g
      rcases Nat.eq_zero_or_pos
          ((A ×ˢ B).filter (fun p => ℓ • p.1 + p.2 = g)).card with h0 | hpos
      · rw [h0] at hmod
        have h1mod : (1 : ℕ) % ℓ = 1 :=
          Nat.mod_eq_of_lt (by have := hℓ.two_le; omega)
        simp [Nat.ModEq, h1mod] at hmod
      · exact hpos
    have hgt : 1 < ((A ×ˢ B).filter
        (fun p => ℓ • p.1 + p.2 = g₀)).card := by
      have := hge g₀
      omega
    have hsumgt : Fintype.card G < ∑ g : G,
        ((A ×ˢ B).filter (fun p => ℓ • p.1 + p.2 = g)).card := by
      calc Fintype.card G = ∑ _g : G, 1 := by simp
        _ < ∑ g : G, ((A ×ˢ B).filter
              (fun p => ℓ • p.1 + p.2 = g)).card :=
            Finset.sum_lt_sum (fun g _ => hge g)
              ⟨g₀, Finset.mem_univ g₀, hgt⟩
    omega
  constructor
  · intro p p' hp
    obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
    by_contra hne
    have hmem : (a.val, b.val) ∈ (A ×ˢ B).filter
        (fun p => ℓ • p.1 + p.2 = ℓ • a.val + b.val) := by
      simp [a.property, b.property]
    have hmem' : (a'.val, b'.val) ∈ (A ×ˢ B).filter
        (fun p => ℓ • p.1 + p.2 = ℓ • a.val + b.val) := by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨a'.property, b'.property⟩, hp.symm⟩
    have hcard1 := hone (ℓ • a.val + b.val)
    rw [Finset.card_eq_one] at hcard1
    obtain ⟨x, hx⟩ := hcard1
    rw [hx] at hmem hmem'
    have h1 : (a.val, b.val) = x := Finset.mem_singleton.mp hmem
    have h2 : (a'.val, b'.val) = x := Finset.mem_singleton.mp hmem'
    apply hne
    have hab : (a.val, b.val) = (a'.val, b'.val) := h1.trans h2.symm
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp hab).1)
      (Subtype.ext (Prod.ext_iff.mp hab).2)
  · intro g
    have hcard1 := hone g
    rw [Finset.card_eq_one] at hcard1
    obtain ⟨⟨a, b⟩, hx⟩ := hcard1
    have hmem : (a, b) ∈ (A ×ˢ B).filter
        (fun p => ℓ • p.1 + p.2 = g) := by
      rw [hx]; exact Finset.mem_singleton_self _
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    exact ⟨(⟨a, hmem.1.1⟩, ⟨b, hmem.1.2⟩), hmem.2⟩

/-- 膨胀后像集仍铺砌（补集不变），且膨胀在 `A` 上单射。 -/
theorem tilesPair_image_dilate_of_prime_not_dvd_card
    {A B : Finset G} (h : TilesPair A B) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : ¬ ℓ ∣ A.card) :
    TilesPair (A.image (fun a => ℓ • a)) B
      ∧ Set.InjOn (fun a => ℓ • a) (A : Set G) := by
  classical
  have hbij := bijective_dilate_left_of_prime_not_dvd_card h hℓ hℓA
  have hinj : Set.InjOn (fun a => ℓ • a) (A : Set G) := by
    intro a ha a' ha' heq
    obtain ⟨b, hb⟩ : B.Nonempty := nonempty_of_tilesPair (tilesPair_symm h)
    have heq' : ℓ • a = ℓ • a' := heq
    have := hbij.injective (a₁ := (⟨a, Finset.mem_coe.mp ha⟩, ⟨b, hb⟩))
      (a₂ := (⟨a', Finset.mem_coe.mp ha'⟩, ⟨b, hb⟩)) (by
        show ℓ • a + b = ℓ • a' + b
        rw [heq'])
    exact congrArg (fun p : ↥A × ↥B => p.1.val) this
  refine ⟨?_, hinj⟩
  constructor
  · intro p p' hp
    obtain ⟨x, b⟩ := p; obtain ⟨x', b'⟩ := p'
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp x.property
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_image.mp x'.property
    have hp' : ℓ • a + b.val = ℓ • a' + b'.val := by
      have h1 : ℓ • a = x.val := hxa
      have h2 : ℓ • a' = x'.val := hxa'
      rw [h1, h2]; exact hp
    have := hbij.injective (a₁ := (⟨a, ha⟩, b)) (a₂ := (⟨a', ha'⟩, b'))
      hp'
    have hℓeq : ℓ • a = ℓ • a' :=
      congrArg (fun p : ↥A × ↥B => ℓ • p.1.val) this
    exact Prod.ext (Subtype.ext (hxa.symm.trans (hℓeq.trans hxa')))
      (Prod.ext_iff.mp this).2
  · intro g
    obtain ⟨⟨a, b⟩, hab⟩ := hbij.surjective g
    exact ⟨(⟨ℓ • a.val, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩, b),
      hab⟩

/-- **Tijdeman 一般膨胀**：`gcd(r, |A|) = 1` 时膨胀 `r` 仍铺砌
（对 `r` 的素因子逐个膨胀）。 -/
theorem tilesPair_image_dilate_of_coprime_card
    {A B : Finset G} (h : TilesPair A B) {r : ℕ}
    (hr : Nat.Coprime r A.card) :
    TilesPair (A.image (fun a => r • a)) B
      ∧ Set.InjOn (fun a => r • a) (A : Set G) := by
  classical
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · -- `r = 0` 且互素 ⇒ `|A| = 1`，像为 `{0}`，补集为全群。
      have hcardA : A.card = 1 := by
        simpa using hr.symm
      have hcardB : B.card = Fintype.card G := by
        have := card_mul_of_tilesPair h
        rw [hcardA, one_mul] at this
        exact this
      have hB : B = Finset.univ := Finset.eq_univ_of_card B hcardB
      obtain ⟨a, ha⟩ := nonempty_of_tilesPair h
      have himg : A.image (fun a => (0 : ℕ) • a) = {0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        constructor
        · exact Finset.mem_image.mpr ⟨a, ha, by simp⟩
        · intro x hx
          obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx
          simpa using hy.symm
      rw [himg, hB]
      refine ⟨⟨fun p p' hp => ?_, fun z => ?_⟩, ?_⟩
      · obtain ⟨x, b⟩ := p; obtain ⟨x', b'⟩ := p'
        have hx : x.val = 0 := Finset.mem_singleton.mp x.property
        have hx' : x'.val = 0 := Finset.mem_singleton.mp x'.property
        have hb : b.val = b'.val := by
          have := hp
          simp only [hx, hx', zero_add] at this
          exact this
        exact Prod.ext (Subtype.ext (hx.trans hx'.symm)) (Subtype.ext hb)
      · exact ⟨(⟨0, Finset.mem_singleton_self 0⟩,
          ⟨z, Finset.mem_univ z⟩), by simp⟩
      · intro x hx x' hx' _
        have hA1 : A = {a} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun y hy => by
            by_contra hyne
            have : ({a, y} : Finset G) ⊆ A := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact ha
              · exact hy
            have hcard2 := Finset.card_le_card this
            rw [Finset.card_pair (Ne.symm hyne), hcardA] at hcard2
            omega⟩
        rw [hA1] at hx hx'
        exact (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hx')).symm
    rcases eq_or_ne r 1 with rfl | hr1
    · refine ⟨?_, ?_⟩
      · simpa using h
      · intro x _ x' _ heq
        simpa using heq
    obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hr1
    obtain ⟨r', rfl⟩ := hℓr
    have hℓA : ¬ ℓ ∣ A.card := by
      intro hdvd
      have : ℓ ∣ Nat.gcd (ℓ * r') A.card :=
        Nat.dvd_gcd (dvd_mul_right ℓ r') hdvd
      rw [hr] at this
      exact hℓ.not_dvd_one this
    have hr' : Nat.Coprime r' A.card :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_left r' ℓ) hr
    have hr'pos : 0 < r' := by
      by_contra h0
      push Not at h0
      interval_cases r'
      simp at hrpos
    have hr'lt : r' < ℓ * r' :=
      by nlinarith [hr'pos, hℓ.one_lt]
    obtain ⟨h1, hinj1⟩ := ih r' hr'lt hr'
    have hcard1 : (A.image (fun a => r' • a)).card = A.card :=
      Finset.card_image_of_injOn hinj1
    obtain ⟨h2, hinj2⟩ :=
      tilesPair_image_dilate_of_prime_not_dvd_card h1 hℓ (by
        rw [hcard1]; exact hℓA)
    have himg : (A.image (fun a => r' • a)).image (fun a => ℓ • a)
        = A.image (fun a => (ℓ * r') • a) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro a _
      show ℓ • (r' • a) = (ℓ * r') • a
      rw [← mul_nsmul, mul_comm r' ℓ]
    rw [himg] at h2
    refine ⟨h2, ?_⟩
    intro a ha a' ha' heq
    apply hinj1 ha ha'
    apply hinj2 (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a', ha', rfl⟩))
    show ℓ • (r' • a) = ℓ • (r' • a')
    have heq' : (ℓ * r') • a = (ℓ * r') • a' := heq
    rw [← mul_nsmul, ← mul_nsmul, mul_comm r' ℓ]
    exact heq'

end Dilation

/-! ## mask 求值与分圆整除 -/

/-- mask 多项式在 `ζ` 处的求值和 `Σ_{a∈A} ζ^{a.val}`。 -/
noncomputable def maskEval {M : ℕ} (A : Finset (ZMod M)) (ζ : ℂ) : ℂ :=
  ∑ a ∈ A, ζ ^ (a.val)

theorem pow_eq_of_modEq {M : ℕ} {ζ : ℂ} (hζ : ζ ^ M = 1)
    {n m : ℕ} (h : n ≡ m [MOD M]) : ζ ^ n = ζ ^ m := by
  have key : ∀ k : ℕ, ζ ^ k = ζ ^ (k % M) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k M]
    rw [pow_add, pow_mul, hζ, one_pow, mul_one]
  rw [key n, key m, h]

theorem pow_val_add {M : ℕ} [NeZero M] {ζ : ℂ} (hζ : ζ ^ M = 1)
    (x y : ZMod M) : ζ ^ ((x + y).val) = ζ ^ (x.val) * ζ ^ (y.val) := by
  have hmod : (x + y).val ≡ x.val + y.val [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [pow_eq_of_modEq hζ hmod, pow_add]

theorem maskEval_mul_of_tilesPair {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : TilesPair A B) {ζ : ℂ} (hζ : ζ ^ M = 1) :
    maskEval A ζ * maskEval B ζ = ∑ z : ZMod M, ζ ^ (z.val) := by
  classical
  rw [maskEval, maskEval, Finset.sum_mul_sum]
  have hsum : (∑ a ∈ A, ∑ b ∈ B, ζ ^ (a.val) * ζ ^ (b.val))
      = ∑ p ∈ A ×ˢ B, ζ ^ ((p.1 + p.2).val) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => (pow_val_add hζ a b).symm
  rw [hsum]
  symm
  calc (∑ z : ZMod M, ζ ^ (z.val))
      = ∑ p : ↥A × ↥B, ζ ^ ((p.1.val + p.2.val).val) :=
        (Equiv.sum_comp (Equiv.ofBijective _ h)
          (fun z => ζ ^ (z.val))).symm
    _ = ∑ a : ↥A, ∑ b : ↥B, ζ ^ ((a.val + b.val).val) :=
        Fintype.sum_prod_type _
    _ = ∑ a ∈ A, ∑ b ∈ B, ζ ^ ((a + b).val) := by
        rw [← Finset.sum_coe_sort A (fun a => ∑ b ∈ B, ζ ^ ((a + b).val))]
        exact Finset.sum_congr rfl fun a _ =>
          Finset.sum_coe_sort B (fun b => ζ ^ ((a.val + b).val))
    _ = ∑ p ∈ A ×ˢ B, ζ ^ ((p.1 + p.2).val) := by
        rw [Finset.sum_product]

theorem sum_pow_val_eq_zero {M : ℕ} [NeZero M] (hM : 1 < M) {ζ : ℂ}
    (hζ : ζ ^ M = 1) (hζ1 : ζ ≠ 1) :
    ∑ z : ZMod M, ζ ^ (z.val) = 0 := by
  have hshift : (∑ z : ZMod M, ζ ^ (z.val))
      = ζ * ∑ z : ZMod M, ζ ^ (z.val) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod M))
      (fun z => ζ ^ (z.val))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    show ζ ^ ((z + 1).val) = ζ * ζ ^ (z.val)
    rw [pow_val_add hζ]
    have hval : (1 : ZMod M).val = 1 := ZMod.val_one'' (by omega)
    rw [hval, pow_one, mul_comm]
  have hzero : (1 - ζ) * (∑ z : ZMod M, ζ ^ (z.val)) = 0 := by
    rw [sub_mul, one_mul]
    nth_rewrite 1 [hshift]
    exact sub_self _
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hζ1))

/-- 本原根存在性（经 `stdAddChar 1`）。 -/
theorem exists_primitiveRoot (d : ℕ) (hd : 0 < d) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ d := by
  haveI : NeZero d := ⟨hd.ne'⟩
  refine ⟨ZMod.stdAddChar (1 : ZMod d), ?_⟩
  have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder (1 : ZMod d)
  rwa [ZMod.addOrderOf_one] at h

theorem cyclotomic_dvd_mask_iff_maskEval {M d : ℕ} (hd : 0 < d)
    {A : Finset (ZMod M)} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    cyclotomic d ℤ ∣ mask A ↔ maskEval A ζ = 0 :=
  cyclotomic_dvd_mask_iff_eval_sum_eq_zero hd hζ

/-- 铺砌分裂：`d ∣ M`、`d > 1` 时 `Φ_d` 至少整除一边 mask。 -/
theorem cyclotomic_dvd_mask_or_of_tilesPair {M d : ℕ}
    {A B : Finset (ZMod M)} (h : TilesPair A B)
    (hM : 0 < M) (hdM : d ∣ M) (hd : 1 < d) :
    cyclotomic d ℤ ∣ mask A ∨ cyclotomic d ℤ ∣ mask B := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d (by omega)
  have hζM : ζ ^ M = 1 := by
    obtain ⟨k, rfl⟩ := hdM
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hprod := maskEval_mul_of_tilesPair h hζM
  rw [sum_pow_val_eq_zero (by
    have := Nat.le_of_dvd hM hdM
    omega) hζM hζ1] at hprod
  rcases mul_eq_zero.mp hprod with hA | hB
  · exact Or.inl ((cyclotomic_dvd_mask_iff_maskEval (by omega) hζ).mpr hA)
  · exact Or.inr ((cyclotomic_dvd_mask_iff_maskEval (by omega) hζ).mpr hB)

/-- `Φ_{s^k} ∣ mask A`（`k ≥ 1`）⇒ `s ∣ |A|`（在 `1` 处求值）。 -/
theorem prime_dvd_card_of_cyclotomic_dvd_mask {M s k : ℕ}
    (hs : s.Prime) (hk : 1 ≤ k) {A : Finset (ZMod M)}
    (hdvd : cyclotomic (s ^ k) ℤ ∣ mask A) : s ∣ A.card := by
  obtain ⟨F, hF⟩ := hdvd
  have heval := congrArg (fun f : ℤ[X] => f.eval 1) hF
  rw [eval_mul, eval_one_cyclotomic_prime_pow' hs hk, mask_eval_one]
    at heval
  have hdvdZ : (s : ℤ) ∣ (A.card : ℤ) := ⟨F.eval 1, heval⟩
  exact Int.natCast_dvd_natCast.mp hdvdZ

/-! ## 纯层级划分（mask 版 (T1) 计数） -/

/-- `A` 在素数 `s`、指数上限 `e` 内的纯层级集。 -/
noncomputable def pureLevelsMask {M : ℕ} (A : Finset (ZMod M))
    (s e : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun k => cyclotomic (s ^ k) ℤ ∣ mask A)
  (Finset.Icc 1 e).filter (fun k => cyclotomic (s ^ k) ℤ ∣ mask A)

theorem mem_pureLevelsMask {M : ℕ} {A : Finset (ZMod M)} {s e k : ℕ} :
    k ∈ pureLevelsMask A s e ↔
      1 ≤ k ∧ k ≤ e ∧ cyclotomic (s ^ k) ℤ ∣ mask A := by
  simp only [pureLevelsMask, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- 纯层级因子乘积整除基数：`p^{#L_p} q^{#L_q} r^{#L_r} ∣ |A|`。 -/
theorem prod_pow_pureLevelsMask_dvd_card
    {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
    p ^ (pureLevelsMask A p a).card * q ^ (pureLevelsMask A q b).card
        * r ^ (pureLevelsMask A r c).card ∣ A.card := by
  classical
  set A0 := (pureLevelsMask A p a).image (fun α => p ^ α) with hA0
  set A1 := (pureLevelsMask A q b).image (fun β => q ^ β) with hA1
  set A2 := (pureLevelsMask A r c).image (fun γ => r ^ γ) with hA2
  have hdisj01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro t ht0 ht1
    obtain ⟨α, hα, hαeq⟩ := Finset.mem_image.mp ht0
    obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp ht1
    exact prime_pow_ne_prime_pow hp hq hpq
      (mem_pureLevelsMask.mp hα).1 (hαeq.trans hβeq.symm)
  have hdisj02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro t ht0 ht2
    obtain ⟨α, hα, hαeq⟩ := Finset.mem_image.mp ht0
    obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp ht2
    exact prime_pow_ne_prime_pow hp hr hpr
      (mem_pureLevelsMask.mp hα).1 (hαeq.trans hγeq.symm)
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp ht1
    obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp ht2
    exact prime_pow_ne_prime_pow hq hr hqr
      (mem_pureLevelsMask.mp hβ).1 (hβeq.trans hγeq.symm)
  have hdvd_all : ∀ t ∈ A0 ∪ A1 ∪ A2,
      cyclotomic t ℤ ∣ mask A := by
    intro t ht
    simp only [Finset.mem_union] at ht
    rcases ht with (ht | ht) | ht
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_pureLevelsMask.mp hα).2.2
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_pureLevelsMask.mp hβ).2.2
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_pureLevelsMask.mp hγ).2.2
  have htpos : ∀ t ∈ A0 ∪ A1 ∪ A2, 0 < t := by
    intro t ht
    simp only [Finset.mem_union] at ht
    rcases ht with (ht | ht) | ht
    · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp ht
      exact pow_pos hp.pos α
    · obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp ht
      exact pow_pos hq.pos β
    · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp ht
      exact pow_pos hr.pos γ
  have hprod_dvd : (∏ t ∈ A0 ∪ A1 ∪ A2, cyclotomic t ℤ) ∣ mask A :=
    Finset.prod_dvd_of_isRelPrime
      (fun t ht t' ht' hne => SupportTiling.cyclotomic_isRelPrime_int
        (htpos t ht) (htpos t' ht') hne)
      hdvd_all
  have he0 : ∏ t ∈ A0, (cyclotomic t ℤ).eval 1
      = (p : ℤ) ^ (pureLevelsMask A p a).card := by
    rw [hA0, Finset.prod_image
      (fun α _ β _ h => Nat.pow_right_injective hp.two_le h)]
    calc ∏ α ∈ pureLevelsMask A p a, (cyclotomic (p ^ α) ℤ).eval 1
        = ∏ _α ∈ pureLevelsMask A p a, (p : ℤ) :=
          Finset.prod_congr rfl fun α hα =>
            eval_one_cyclotomic_prime_pow' hp
              (mem_pureLevelsMask.mp hα).1
      _ = (p : ℤ) ^ (pureLevelsMask A p a).card :=
          Finset.prod_const (p : ℤ)
  have he1 : ∏ t ∈ A1, (cyclotomic t ℤ).eval 1
      = (q : ℤ) ^ (pureLevelsMask A q b).card := by
    rw [hA1, Finset.prod_image
      (fun α _ β _ h => Nat.pow_right_injective hq.two_le h)]
    calc ∏ β ∈ pureLevelsMask A q b, (cyclotomic (q ^ β) ℤ).eval 1
        = ∏ _β ∈ pureLevelsMask A q b, (q : ℤ) :=
          Finset.prod_congr rfl fun β hβ =>
            eval_one_cyclotomic_prime_pow' hq
              (mem_pureLevelsMask.mp hβ).1
      _ = (q : ℤ) ^ (pureLevelsMask A q b).card :=
          Finset.prod_const (q : ℤ)
  have he2 : ∏ t ∈ A2, (cyclotomic t ℤ).eval 1
      = (r : ℤ) ^ (pureLevelsMask A r c).card := by
    rw [hA2, Finset.prod_image
      (fun α _ β _ h => Nat.pow_right_injective hr.two_le h)]
    calc ∏ γ ∈ pureLevelsMask A r c, (cyclotomic (r ^ γ) ℤ).eval 1
        = ∏ _γ ∈ pureLevelsMask A r c, (r : ℤ) :=
          Finset.prod_congr rfl fun γ hγ =>
            eval_one_cyclotomic_prime_pow' hr
              (mem_pureLevelsMask.mp hγ).1
      _ = (r : ℤ) ^ (pureLevelsMask A r c).card :=
          Finset.prod_const (r : ℤ)
  have hdisj012 : Disjoint (A0 ∪ A1) A2 :=
    Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
  obtain ⟨F, hF⟩ := hprod_dvd
  have heval := congrArg (fun f : ℤ[X] => f.eval 1) hF
  rw [eval_mul, eval_prod, Finset.prod_union hdisj012,
    Finset.prod_union hdisj01, he0, he1, he2, mask_eval_one] at heval
  apply Int.natCast_dvd_natCast.mp
  refine ⟨F.eval 1, ?_⟩
  push_cast
  exact heval

/-- 指数比较引理：乘积相等且指数逐项不小于 ⇒ 指数相等。 -/
theorem exponents_eq_of_prod_eq {p q r a b c x y z : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hx : a ≤ x) (hy : b ≤ y) (hz : c ≤ z)
    (h : p ^ x * q ^ y * r ^ z = p ^ a * q ^ b * r ^ c) :
    x = a ∧ y = b ∧ z = c := by
  have hpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by omega) b))
      (pow_pos (by omega) c)
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hne
  · have hx1 : a + 1 ≤ x := by omega
    have hle : p ^ (a + 1) * q ^ b * r ^ c ≤ p ^ x * q ^ y * r ^ z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hx1)
        (Nat.pow_le_pow_right (by omega) hy)) (Nat.pow_le_pow_right (by omega) hz)
    rw [h] at hle
    have heq : p ^ (a + 1) * q ^ b * r ^ c
        = p * (p ^ a * q ^ b * r ^ c) := by
      rw [pow_succ]; ring
    nlinarith [hle, heq, hpos, hp]
  · have hy1 : b + 1 ≤ y := by omega
    have hle : p ^ a * q ^ (b + 1) * r ^ c ≤ p ^ x * q ^ y * r ^ z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hx)
        (Nat.pow_le_pow_right (by omega) hy1)) (Nat.pow_le_pow_right (by omega) hz)
    rw [h] at hle
    have heq : p ^ a * q ^ (b + 1) * r ^ c
        = q * (p ^ a * q ^ b * r ^ c) := by
      rw [pow_succ]; ring
    nlinarith [hle, heq, hpos, hq]
  · have hz1 : c + 1 ≤ z := by omega
    have hle : p ^ a * q ^ b * r ^ (c + 1) ≤ p ^ x * q ^ y * r ^ z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hx)
        (Nat.pow_le_pow_right (by omega) hy)) (Nat.pow_le_pow_right (by omega) hz1)
    rw [h] at hle
    have heq : p ^ a * q ^ b * r ^ (c + 1)
        = r * (p ^ a * q ^ b * r ^ c) := by
      rw [pow_succ]; ring
    nlinarith [hle, heq, hpos, hr]

/-- **纯层级划分**：铺砌两边每轴每层纯零点恰落在一边，且基数由
纯层级数决定（mask 版 (T1)，CM Lemma 2.1 有限版）。 -/
theorem pureLevelsMask_partition
    {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) :
    A.card = p ^ (pureLevelsMask A p a).card
        * q ^ (pureLevelsMask A q b).card
        * r ^ (pureLevelsMask A r c).card
      ∧ (∀ k, 1 ≤ k → k ≤ a →
          (cyclotomic (p ^ k) ℤ ∣ mask A
            ↔ ¬ cyclotomic (p ^ k) ℤ ∣ mask B))
      ∧ (∀ k, 1 ≤ k → k ≤ b →
          (cyclotomic (q ^ k) ℤ ∣ mask A
            ↔ ¬ cyclotomic (q ^ k) ℤ ∣ mask B))
      ∧ (∀ k, 1 ≤ k → k ≤ c →
          (cyclotomic (r ^ k) ℤ ∣ mask A
            ↔ ¬ cyclotomic (r ^ k) ℤ ∣ mask B)) := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  have hcard : A.card * B.card = p ^ a * q ^ b * r ^ c := by
    have := card_mul_of_tilesPair h
    rwa [ZMod.card (p ^ a * q ^ b * r ^ c)] at this
  have hApos : 0 < A.card := Finset.card_pos.mpr (nonempty_of_tilesPair h)
  have hBpos : 0 < B.card :=
    Finset.card_pos.mpr (nonempty_of_tilesPair (tilesPair_symm h))
  set XA := p ^ (pureLevelsMask A p a).card
    * q ^ (pureLevelsMask A q b).card
    * r ^ (pureLevelsMask A r c).card with hXA
  set XB := p ^ (pureLevelsMask B p a).card
    * q ^ (pureLevelsMask B q b).card
    * r ^ (pureLevelsMask B r c).card with hXB
  have hdvdA : XA ∣ A.card :=
    prod_pow_pureLevelsMask_dvd_card hp hq hr hpq hpr hqr
  have hdvdB : XB ∣ B.card :=
    prod_pow_pureLevelsMask_dvd_card hp hq hr hpq hpr hqr
  have hXApos : 0 < XA := by
    rw [hXA]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
      (pow_pos hr.pos _)
  have hXBpos : 0 < XB := by
    rw [hXB]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
      (pow_pos hr.pos _)
  have hXA_le : XA ≤ A.card := Nat.le_of_dvd hApos hdvdA
  have hXB_le : XB ≤ B.card := Nat.le_of_dvd hBpos hdvdB
  -- 每层至少一边：层级数之和不小于指数。
  have hunion : ∀ (s e : ℕ), s.Prime → s ^ e ∣ p ^ a * q ^ b * r ^ c →
      pureLevelsMask A s e ∪ pureLevelsMask B s e = Finset.Icc 1 e := by
    intro s e hs hsM
    apply Finset.Subset.antisymm
    · intro k hk
      simp only [Finset.mem_union] at hk
      rcases hk with hk | hk
      · exact Finset.mem_Icc.mpr ⟨(mem_pureLevelsMask.mp hk).1,
          (mem_pureLevelsMask.mp hk).2.1⟩
      · exact Finset.mem_Icc.mpr ⟨(mem_pureLevelsMask.mp hk).1,
          (mem_pureLevelsMask.mp hk).2.1⟩
    · intro k hk
      obtain ⟨hk1, hke⟩ := Finset.mem_Icc.mp hk
      have hdvd : s ^ k ∣ p ^ a * q ^ b * r ^ c :=
        dvd_trans (pow_dvd_pow s hke) hsM
      have hd1 : 1 < s ^ k := by
        calc 1 < s := hs.one_lt
          _ = s ^ 1 := (pow_one s).symm
          _ ≤ s ^ k := Nat.pow_le_pow_right hs.pos hk1
      rcases cyclotomic_dvd_mask_or_of_tilesPair h hMpos hdvd hd1 with hA | hB
      · exact Finset.mem_union_left _
          (mem_pureLevelsMask.mpr ⟨hk1, hke, hA⟩)
      · exact Finset.mem_union_right _
          (mem_pureLevelsMask.mpr ⟨hk1, hke, hB⟩)
  have hsum_p : a ≤ (pureLevelsMask A p a).card
      + (pureLevelsMask B p a).card := by
    have hu := hunion p a hp ⟨q ^ b * r ^ c, by ring⟩
    have hcardu := congrArg Finset.card hu
    rw [Nat.card_Icc] at hcardu
    have hle := Finset.card_union_le (pureLevelsMask A p a)
      (pureLevelsMask B p a)
    omega
  have hsum_q : b ≤ (pureLevelsMask A q b).card
      + (pureLevelsMask B q b).card := by
    have hu := hunion q b hq ⟨p ^ a * r ^ c, by ring⟩
    have hcardu := congrArg Finset.card hu
    rw [Nat.card_Icc] at hcardu
    have hle := Finset.card_union_le (pureLevelsMask A q b)
      (pureLevelsMask B q b)
    omega
  have hsum_r : c ≤ (pureLevelsMask A r c).card
      + (pureLevelsMask B r c).card := by
    have hu := hunion r c hr ⟨p ^ a * q ^ b, by ring⟩
    have hcardu := congrArg Finset.card hu
    rw [Nat.card_Icc] at hcardu
    have hle := Finset.card_union_le (pureLevelsMask A r c)
      (pureLevelsMask B r c)
    omega
  have hprod_eq : XA * XB = p ^ a * q ^ b * r ^ c := by
    have hge : p ^ a * q ^ b * r ^ c ≤ XA * XB := by
      have hexp : XA * XB
          = p ^ ((pureLevelsMask A p a).card
              + (pureLevelsMask B p a).card)
            * q ^ ((pureLevelsMask A q b).card
              + (pureLevelsMask B q b).card)
            * r ^ ((pureLevelsMask A r c).card
              + (pureLevelsMask B r c).card) := by
        rw [hXA, hXB, pow_add, pow_add, pow_add]; ring
      rw [hexp]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right hp.pos hsum_p)
        (Nat.pow_le_pow_right hq.pos hsum_q))
        (Nat.pow_le_pow_right hr.pos hsum_r)
    have hle : XA * XB ≤ A.card * B.card :=
      Nat.mul_le_mul hXA_le hXB_le
    omega
  have hcardA : A.card = XA := by
    by_contra hne
    have hlt : XA < A.card := lt_of_le_of_ne hXA_le (Ne.symm hne)
    have : XA * XB < A.card * B.card :=
      Nat.mul_lt_mul_of_lt_of_le hlt hXB_le hBpos
    omega
  have hexp_eq : (pureLevelsMask A p a).card
        + (pureLevelsMask B p a).card = a
      ∧ (pureLevelsMask A q b).card
        + (pureLevelsMask B q b).card = b
      ∧ (pureLevelsMask A r c).card
        + (pureLevelsMask B r c).card = c := by
    have hexp : XA * XB
        = p ^ ((pureLevelsMask A p a).card
            + (pureLevelsMask B p a).card)
          * q ^ ((pureLevelsMask A q b).card
            + (pureLevelsMask B q b).card)
          * r ^ ((pureLevelsMask A r c).card
            + (pureLevelsMask B r c).card) := by
      rw [hXA, hXB, pow_add, pow_add, pow_add]; ring
    rw [hexp] at hprod_eq
    exact exponents_eq_of_prod_eq hp.two_le hq.two_le hr.two_le
      hsum_p hsum_q hsum_r hprod_eq
  have hxor : ∀ (s e : ℕ), s.Prime → s ^ e ∣ p ^ a * q ^ b * r ^ c →
      (pureLevelsMask A s e).card + (pureLevelsMask B s e).card = e →
      ∀ k, 1 ≤ k → k ≤ e →
        (cyclotomic (s ^ k) ℤ ∣ mask A
          ↔ ¬ cyclotomic (s ^ k) ℤ ∣ mask B) := by
    intro s e hs hsM hsum k hk1 hke
    have hu := hunion s e hs hsM
    have hdisj : Disjoint (pureLevelsMask A s e)
        (pureLevelsMask B s e) := by
      have hcardu := congrArg Finset.card hu
      rw [Nat.card_Icc] at hcardu
      have hinter := Finset.card_union_add_card_inter
        (pureLevelsMask A s e) (pureLevelsMask B s e)
      have hInter0 : (pureLevelsMask A s e
          ∩ pureLevelsMask B s e).card = 0 := by omega
      rw [Finset.card_eq_zero] at hInter0
      exact Finset.disjoint_iff_inter_eq_empty.mpr hInter0
    constructor
    · intro hA hB
      have hkA : k ∈ pureLevelsMask A s e :=
        mem_pureLevelsMask.mpr ⟨hk1, hke, hA⟩
      have hkB : k ∈ pureLevelsMask B s e :=
        mem_pureLevelsMask.mpr ⟨hk1, hke, hB⟩
      exact Finset.disjoint_left.mp hdisj hkA hkB
    · intro hB
      have hkIcc : k ∈ Finset.Icc 1 e := Finset.mem_Icc.mpr ⟨hk1, hke⟩
      rw [← hu] at hkIcc
      rcases Finset.mem_union.mp hkIcc with hkA | hkB
      · exact (mem_pureLevelsMask.mp hkA).2.2
      · exact absurd (mem_pureLevelsMask.mp hkB).2.2 hB
  exact ⟨hcardA,
    hxor p a hp ⟨q ^ b * r ^ c, by ring⟩ hexp_eq.1,
    hxor q b hq ⟨p ^ a * r ^ c, by ring⟩ hexp_eq.2.1,
    hxor r c hr ⟨p ^ a * q ^ b, by ring⟩ hexp_eq.2.2⟩

/-! ## 层级范围（mask 桥第 4 条的循环群版） -/

/-- 铺砌时 mask 的素数幂分圆因子只能来自三轴且层级不超轴指数。
经代表元集桥复用 `prime_pow_dvd_mask_cyclicRep_of_tiles`。 -/
theorem prime_pow_dvd_mask_of_tiles
    {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hTiles : ReflectDigit.Tiles A)
    {s k : ℕ} (hs : s.Prime) (hk : 1 ≤ k)
    (hdvd : cyclotomic (s ^ k) ℤ ∣ mask A) :
    (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c) := by
  classical
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  haveI : NeZero r := ⟨hr.pos.ne'⟩
  set Φ : ZMod (p ^ a * q ^ b * r ^ c) ≃+ CRTBox.Crt p q r a b c :=
    CRTBridge.crtPhi₃ (coprimePow hp hq hpq)
      (coprimePow hp hr hpr) (coprimePow hq hr hqr) with hΦ
  set X : Finset (CRTBox.Crt p q r a b c) :=
    A.image Φ.toEquiv.toEmbedding with hX
  have hrep : cyclicRep hp hq hr hpq hpr hqr X = A := by
    show (A.image Φ.toEquiv.toEmbedding).image
        Φ.symm.toEquiv.toEmbedding = A
    rw [Finset.image_image]
    have hcomp : Φ.symm.toEquiv.toEmbedding ∘ Φ.toEquiv.toEmbedding
        = id := by
      funext x
      simp
    rw [hcomp, Finset.image_id]
  have hTilesX : CRTBox.Tiles X := by
    have := (tiles_cyclicRep_iff hp hq hr hpq hpr hqr X).mpr (by
      rw [hrep]; exact hTiles)
    exact this
  have := prime_pow_dvd_mask_cyclicRep_of_tiles hp hq hr hpq hpr hqr
    hTilesX hs hk (by rw [hrep]; exact hdvd)
  exact this

/-! ## 模数 cast 搬运 -/

/-- 沿模数相等搬运集合（代表元 `val` 不变）。 -/
noncomputable def castSet {M M' : ℕ} (h : M = M') (A : Finset (ZMod M)) :
    Finset (ZMod M') :=
  A.image (ZMod.ringEquivCongr h)

theorem card_castSet {M M' : ℕ} (h : M = M') (A : Finset (ZMod M)) :
    (castSet h A).card = A.card :=
  Finset.card_image_of_injective A (ZMod.ringEquivCongr h).injective

theorem tilesPair_castSet {M M' : ℕ} (h : M = M')
    {A B : Finset (ZMod M)} (hAB : TilesPair A B) :
    TilesPair (castSet h A) (castSet h B) := by
  classical
  constructor
  · intro p p' hp
    obtain ⟨x, b⟩ := p; obtain ⟨x', b'⟩ := p'
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp x.property
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_image.mp x'.property
    obtain ⟨c, hc, hbc⟩ := Finset.mem_image.mp b.property
    obtain ⟨c', hc', hbc'⟩ := Finset.mem_image.mp b'.property
    have hp' : a + c = a' + c' := by
      apply (ZMod.ringEquivCongr h).injective
      rw [map_add, map_add, hxa, hbc, hxa', hbc']
      exact hp
    have := hAB.injective (a₁ := (⟨a, ha⟩, ⟨c, hc⟩))
      (a₂ := (⟨a', ha'⟩, ⟨c', hc'⟩)) hp'
    have hac : a = a' := congrArg (fun p : ↥A × ↥B => p.1.val) this
    have hcc : c = c' := congrArg (fun p : ↥A × ↥B => p.2.val) this
    exact Prod.ext (Subtype.ext (hxa.symm.trans (by rw [hac]; exact hxa')))
      (Subtype.ext (hbc.symm.trans (by rw [hcc]; exact hbc')))
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := hAB.surjective ((ZMod.ringEquivCongr h).symm z)
    refine ⟨(⟨ZMod.ringEquivCongr h a.val,
      Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩,
      ⟨ZMod.ringEquivCongr h b.val,
      Finset.mem_image.mpr ⟨b.val, b.property, rfl⟩⟩), ?_⟩
    show ZMod.ringEquivCongr h a.val + ZMod.ringEquivCongr h b.val = z
    have hab' : a.val + b.val = (ZMod.ringEquivCongr h).symm z := hab
    rw [← map_add, hab']
    exact RingEquiv.apply_symm_apply _ z

theorem maskEval_castSet {M M' : ℕ} (h : M = M') (A : Finset (ZMod M))
    (ζ : ℂ) : maskEval (castSet h A) ζ = maskEval A ζ := by
  classical
  rw [castSet, maskEval, maskEval,
    Finset.sum_image (fun x _ y _ hxy =>
      (ZMod.ringEquivCongr h).injective hxy)]
  exact Finset.sum_congr rfl fun x _ => by
    rw [ZMod.ringEquivCongr_val]

theorem cyclotomic_dvd_mask_castSet {M M' d : ℕ} (h : M = M') (hd : 0 < d)
    (A : Finset (ZMod M)) :
    cyclotomic d ℤ ∣ mask (castSet h A)
      ↔ cyclotomic d ℤ ∣ mask A := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d hd
  rw [cyclotomic_dvd_mask_iff_maskEval hd hζ,
    cyclotomic_dvd_mask_iff_maskEval hd hζ, maskEval_castSet]

theorem maskT2Three_castSet {M M' p q r : ℕ} (h : M = M')
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (A : Finset (ZMod M)) :
    MaskT2Three p q r (castSet h A) ↔ MaskT2Three p q r A := by
  constructor
  · intro hT α β γ hα hβ hγ hpos
    have hα' : α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ mask (castSet h A) := by
      rcases hα with rfl | hdvd
      · exact Or.inl rfl
      · exact Or.inr ((cyclotomic_dvd_mask_castSet h
          (pow_pos hp α) A).mpr hdvd)
    have hβ' : β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask (castSet h A) := by
      rcases hβ with rfl | hdvd
      · exact Or.inl rfl
      · exact Or.inr ((cyclotomic_dvd_mask_castSet h
          (pow_pos hq β) A).mpr hdvd)
    have hγ' : γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣ mask (castSet h A) := by
      rcases hγ with rfl | hdvd
      · exact Or.inl rfl
      · exact Or.inr ((cyclotomic_dvd_mask_castSet h
          (pow_pos hr γ) A).mpr hdvd)
    exact (cyclotomic_dvd_mask_castSet h
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp α)
        (pow_pos hq β)) (pow_pos hr γ))
      A).mp (hT α β γ hα' hβ' hγ' hpos)
  · intro hT α β γ hα hβ hγ hpos
    have hα' : α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ mask A := by
      rcases hα with rfl | hdvd
      · exact Or.inl rfl
      · exact Or.inr ((cyclotomic_dvd_mask_castSet h
          (pow_pos hp α) A).mp hdvd)
    have hβ' : β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask A := by
      rcases hβ with rfl | hdvd
      · exact Or.inl rfl
      · exact Or.inr ((cyclotomic_dvd_mask_castSet h
          (pow_pos hq β) A).mp hdvd)
    have hγ' : γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣ mask A := by
      rcases hγ with rfl | hdvd
      · exact Or.inl rfl
      · exact Or.inr ((cyclotomic_dvd_mask_castSet h
          (pow_pos hr γ) A).mp hdvd)
    exact (cyclotomic_dvd_mask_castSet h
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp α)
        (pow_pos hq β)) (pow_pos hr γ))
      A).mpr (hT α β γ hα' hβ' hγ' hpos)

/-! ## 子群嵌入 `φ : ZMod (M/ℓ) → ZMod M` 与纤维 -/

/-- 子群 `ℓZ_M ≅ ZMod (M/ℓ)` 的嵌入 `x ↦ ℓ·x.val`。 -/
def embedDiv {M ℓ : ℕ} (x : ZMod (M / ℓ)) : ZMod M :=
  ((ℓ * x.val : ℕ) : ZMod M)

theorem embedDiv_add {M ℓ : ℕ} (hℓ : 0 < ℓ) (hM : 0 < M)
    (hℓM : ℓ ∣ M) (x y : ZMod (M / ℓ)) :
    embedDiv (x + y) = embedDiv x + embedDiv y := by
  have hdivpos : 0 < M / ℓ := Nat.div_pos (Nat.le_of_dvd hM hℓM) hℓ
  haveI : NeZero (M / ℓ) := ⟨hdivpos.ne'⟩
  have hmod : (x + y).val ≡ x.val + y.val [MOD M / ℓ] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ (M / ℓ)).mp
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hmod2 : ℓ * (x + y).val ≡ ℓ * (x.val + y.val) [MOD M] := by
    have h := Nat.ModEq.mul_left' ℓ hmod
    rwa [Nat.mul_div_cancel' hℓM] at h
  show ((ℓ * (x + y).val : ℕ) : ZMod M)
    = ((ℓ * x.val : ℕ) : ZMod M) + ((ℓ * y.val : ℕ) : ZMod M)
  rw [← Nat.cast_add, ← mul_add]
  exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod2

theorem embedDiv_injective {M ℓ : ℕ} (hℓ : 0 < ℓ) (hM : 0 < M)
    (hℓM : ℓ ∣ M) : Function.Injective (embedDiv (M := M) (ℓ := ℓ)) := by
  intro x y hxy
  have hdivpos : 0 < M / ℓ := Nat.div_pos (Nat.le_of_dvd hM hℓM) hℓ
  have hmod : ℓ * x.val ≡ ℓ * y.val [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    exact hxy
  have hmod' : ℓ * x.val ≡ ℓ * y.val [MOD ℓ * (M / ℓ)] := by
    rw [Nat.mul_div_cancel' hℓM]
    exact hmod
  have hmod2 : x.val ≡ y.val [MOD M / ℓ] :=
    Nat.ModEq.mul_left_cancel' hℓ.ne' hmod'
  haveI : NeZero (M / ℓ) := ⟨hdivpos.ne'⟩
  apply ZMod.val_injective
  exact hmod2.eq_of_lt_of_lt (ZMod.val_lt x) (ZMod.val_lt y)

/-- 除以 `ℓ` 的集合：`{y ∈ ZMod (M/ℓ) : φy ∈ B}`。 -/
noncomputable def dividedSet {M ℓ : ℕ} [NeZero (M / ℓ)]
    (B : Finset (ZMod M)) : Finset (ZMod (M / ℓ)) :=
  Finset.univ.filter (fun y => embedDiv y ∈ B)

theorem mem_dividedSet {M ℓ : ℕ} [NeZero (M / ℓ)] {B : Finset (ZMod M)}
    {y : ZMod (M / ℓ)} :
    y ∈ dividedSet B ↔ embedDiv y ∈ B := by
  simp [dividedSet]

/-- `B ⊂ ℓZ_M` 时 `B = φ(dividedSet B)`。 -/
theorem image_embedDiv_dividedSet {M ℓ : ℕ} [NeZero (M / ℓ)]
    (hℓ : 0 < ℓ) (hM : 0 < M)
    (hℓM : ℓ ∣ M) {B : Finset (ZMod M)}
    (hB : ∀ x ∈ B, ∃ y : ZMod M, x = (ℓ : ZMod M) * y) :
    ((dividedSet (ℓ := ℓ) B).image (embedDiv (M := M) (ℓ := ℓ))) = B := by
  classical
  have hdivpos : 0 < M / ℓ := Nat.div_pos (Nat.le_of_dvd hM hℓM) hℓ
  haveI : NeZero (M / ℓ) := ⟨hdivpos.ne'⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact mem_dividedSet.mp hy
  · intro x hxB
    obtain ⟨y, rfl⟩ := hB x hxB
    refine Finset.mem_image.mpr
      ⟨(y.val : ZMod (M / ℓ)), ?_, ?_⟩
    · rw [mem_dividedSet]
      have heq : embedDiv (y.val : ZMod (M / ℓ)) = (ℓ : ZMod M) * y := by
        show ((ℓ * (y.val : ZMod (M / ℓ)).val : ℕ) : ZMod M) = _
        have hmod : ℓ * (y.val : ZMod (M / ℓ)).val ≡ ℓ * y.val [MOD M] := by
          have h1 : (y.val : ZMod (M / ℓ)).val ≡ y.val [MOD M / ℓ] := by
            rw [ZMod.val_natCast]
            exact Nat.mod_modEq y.val (M / ℓ)
          have h2 := Nat.ModEq.mul_left' ℓ h1
          rwa [Nat.mul_div_cancel' hℓM] at h2
        have hcast : ((ℓ * (y.val : ZMod (M / ℓ)).val : ℕ) : ZMod M)
            = ((ℓ * y.val : ℕ) : ZMod M) :=
          (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
        rw [hcast]
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [heq]
      exact hxB
    · show embedDiv (y.val : ZMod (M / ℓ)) = (ℓ : ZMod M) * y
      have hmod : ℓ * (y.val : ZMod (M / ℓ)).val ≡ ℓ * y.val [MOD M] := by
        have h1 : (y.val : ZMod (M / ℓ)).val ≡ y.val [MOD M / ℓ] := by
          rw [ZMod.val_natCast]
          exact Nat.mod_modEq y.val (M / ℓ)
        have h2 := Nat.ModEq.mul_left' ℓ h1
        rwa [Nat.mul_div_cancel' hℓM] at h2
      have hcast : ((ℓ * (y.val : ZMod (M / ℓ)).val : ℕ) : ZMod M)
          = ((ℓ * y.val : ℕ) : ZMod M) :=
        (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
      show ((ℓ * (y.val : ZMod (M / ℓ)).val : ℕ) : ZMod M) = _
      rw [hcast]
      push_cast
      rw [ZMod.natCast_zmod_val]


/-- `A` 在模 `ℓ` 剩余类 `i` 上的纤维（除以 `ℓ` 后落入
`ZMod (M/ℓ)`）：`{y : i + φy ∈ A}`。 -/
noncomputable def fiberSet {M ℓ : ℕ} [NeZero (M / ℓ)]
    (A : Finset (ZMod M)) (i : ℕ) : Finset (ZMod (M / ℓ)) :=
  Finset.univ.filter (fun y => (i : ZMod M) + embedDiv y ∈ A)

theorem mem_fiberSet {M ℓ : ℕ} [NeZero (M / ℓ)] {A : Finset (ZMod M)}
    {i : ℕ} {y : ZMod (M / ℓ)} :
    y ∈ fiberSet A i ↔ (i : ZMod M) + embedDiv y ∈ A := by
  simp [fiberSet]

/-- **子群/纤维约化**（CM Lemma 2.5 有限版）：`B = φ(B̄)` 时，
`A` 的每个模 `ℓ` 纤维与 `B̄` 在 `ZMod (M/ℓ)` 中铺砌。 -/
theorem tilesPair_fiberSet {M ℓ : ℕ} [NeZero (M / ℓ)]
    (hℓ : 0 < ℓ) (hM : 0 < M) (hℓM : ℓ ∣ M)
    {A B : Finset (ZMod M)} {Bbar : Finset (ZMod (M / ℓ))}
    (h : TilesPair A B)
    (hB : Bbar.image embedDiv = B)
    (i : ℕ) :
    TilesPair (fiberSet A i) Bbar := by
  classical
  have hinjφ := embedDiv_injective hℓ hM hℓM
  have hmemB : ∀ bbar ∈ Bbar, embedDiv bbar ∈ B := by
    intro bbar hbbar
    rw [← hB]
    exact Finset.mem_image.mpr ⟨bbar, hbbar, rfl⟩
  constructor
  · intro p p' hp
    obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
    have haA : (i : ZMod M) + embedDiv a.val ∈ A :=
      mem_fiberSet.mp a.property
    have ha'A : (i : ZMod M) + embedDiv a'.val ∈ A :=
      mem_fiberSet.mp a'.property
    have hsum : ((i : ZMod M) + embedDiv a.val) + embedDiv b.val
        = ((i : ZMod M) + embedDiv a'.val) + embedDiv b'.val := by
      have hp' : a.val + b.val = a'.val + b'.val := hp
      have hφ := congrArg embedDiv hp'
      rw [embedDiv_add hℓ hM hℓM, embedDiv_add hℓ hM hℓM] at hφ
      calc ((i : ZMod M) + embedDiv a.val) + embedDiv b.val
          = (i : ZMod M) + (embedDiv a.val + embedDiv b.val) := by
            rw [add_assoc]
        _ = (i : ZMod M) + (embedDiv a'.val + embedDiv b'.val) := by
            rw [hφ]
        _ = ((i : ZMod M) + embedDiv a'.val) + embedDiv b'.val := by
            rw [add_assoc]
    have hpair := h.injective
      (a₁ := (⟨(i : ZMod M) + embedDiv a.val, haA⟩,
        ⟨embedDiv b.val, hmemB b.val b.property⟩))
      (a₂ := (⟨(i : ZMod M) + embedDiv a'.val, ha'A⟩,
        ⟨embedDiv b'.val, hmemB b'.val b'.property⟩)) hsum
    have h1 : (i : ZMod M) + embedDiv a.val
        = (i : ZMod M) + embedDiv a'.val :=
      congrArg (fun p : ↥A × ↥B => p.1.val) hpair
    have h2 : embedDiv b.val = embedDiv b'.val :=
      congrArg (fun p : ↥A × ↥B => p.2.val) hpair
    exact Prod.ext (Subtype.ext (hinjφ (add_left_cancel h1)))
      (Subtype.ext (hinjφ h2))
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := h.surjective ((i : ZMod M) + embedDiv z)
    have hab' : a.val + b.val = (i : ZMod M) + embedDiv z := hab
    have hbimg : b.val ∈ Bbar.image embedDiv := by
      rw [hB]; exact b.property
    obtain ⟨bbar, hbbar, hbbar_eq⟩ := Finset.mem_image.mp hbimg
    refine ⟨(⟨z - bbar, ?_⟩, ⟨bbar, hbbar⟩), sub_add_cancel z bbar⟩
    rw [mem_fiberSet]
    have hφsub : embedDiv (z - bbar) = embedDiv z - embedDiv bbar := by
      have h1 : embedDiv ((z - bbar) + bbar)
          = embedDiv (z - bbar) + embedDiv bbar :=
        embedDiv_add hℓ hM hℓM _ _
      rw [sub_add_cancel] at h1
      exact eq_sub_of_add_eq h1.symm
    have heq : (i : ZMod M) + embedDiv (z - bbar) = a.val := by
      rw [hφsub]
      have : a.val + embedDiv bbar = (i : ZMod M) + embedDiv z := by
        rw [hbbar_eq]; exact hab'
      calc (i : ZMod M) + (embedDiv z - embedDiv bbar)
          = ((i : ZMod M) + embedDiv z) - embedDiv bbar := by
            rw [add_sub_assoc]
        _ = (a.val + embedDiv bbar) - embedDiv bbar := by rw [← this]
        _ = a.val := add_sub_cancel_right _ _
    rw [heq]
    exact a.property

/-- `maskEval` 在子群嵌入下的转移：`Â(ζ) = Ā(ζ^ℓ)`。 -/
theorem maskEval_image_embedDiv {M ℓ : ℕ} [NeZero M]
    (hℓ : 0 < ℓ) (hM : 0 < M) (hℓM : ℓ ∣ M)
    (S : Finset (ZMod (M / ℓ))) {ζ : ℂ} (hζ : ζ ^ M = 1) :
    maskEval (S.image (embedDiv (M := M) (ℓ := ℓ))) ζ = maskEval S (ζ ^ ℓ) := by
  classical
  rw [maskEval, maskEval,
    Finset.sum_image (fun x _ y _ hxy =>
      embedDiv_injective hℓ hM hℓM hxy)]
  apply Finset.sum_congr rfl
  intro y _
  have hmod : (embedDiv y).val ≡ ℓ * y.val [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    show ((embedDiv y).val : ZMod M) = ((ℓ * y.val : ℕ) : ZMod M)
    rw [ZMod.natCast_zmod_val]
    rfl
  rw [pow_eq_of_modEq hζ hmod, pow_mul]

/-- `maskEval` 的纤维分解：
`Â(ζ) = Σ_{i<ℓ} ζ^i · Â_i(ζ^ℓ)`。 -/
theorem maskEval_fiber_decomp {M ℓ : ℕ} [NeZero M] [NeZero (M / ℓ)]
    (hℓ : 0 < ℓ) (hM : 0 < M) (hℓM : ℓ ∣ M)
    (A : Finset (ZMod M)) {ζ : ℂ} (hζ : ζ ^ M = 1) :
    maskEval A ζ
      = ∑ i ∈ Finset.range ℓ, ζ ^ i * maskEval (fiberSet (ℓ := ℓ) A i) (ζ ^ ℓ) := by
  classical
  have hdivpos : 0 < M / ℓ := Nat.div_pos (Nat.le_of_dvd hM hℓM) hℓ
  have hgroup : maskEval A ζ
      = ∑ i ∈ Finset.range ℓ,
          ∑ a ∈ A.filter (fun a => a.val % ℓ = i), ζ ^ (a.val) := by
    rw [maskEval, Finset.sum_fiberwise_of_maps_to
      (g := fun a : ZMod M => a.val % ℓ)
      (t := Finset.range ℓ)
      (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hℓ))]
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [maskEval, Finset.mul_sum]
  apply Finset.sum_bij (fun a _ => ((a.val / ℓ : ℕ) : ZMod (M / ℓ)))
  · intro a ha
    simp only [Finset.mem_filter] at ha
    rw [mem_fiberSet]
    have hquot_lt : a.val / ℓ < M / ℓ := by
      apply Nat.div_lt_of_lt_mul
      calc a.val < M := ZMod.val_lt a
        _ = ℓ * (M / ℓ) := (Nat.mul_div_cancel' hℓM).symm
    have heq : (i : ZMod M)
        + embedDiv ((a.val / ℓ : ℕ) : ZMod (M / ℓ)) = a := by
      show (i : ZMod M)
          + ((ℓ * ((a.val / ℓ : ℕ) : ZMod (M / ℓ)).val : ℕ) : ZMod M) = a
      rw [ZMod.val_natCast_of_lt hquot_lt]
      have hval : i + ℓ * (a.val / ℓ) = a.val := by
        rw [← ha.2]
        exact Nat.mod_add_div a.val ℓ
      calc (i : ZMod M) + ((ℓ * (a.val / ℓ) : ℕ) : ZMod M)
          = ((i + ℓ * (a.val / ℓ) : ℕ) : ZMod M) := by push_cast; ring
        _ = (a.val : ZMod M) := by rw [hval]
        _ = a := ZMod.natCast_zmod_val a
    rw [heq]
    exact ha.1
  · intro a ha a' ha' heq
    simp only [Finset.mem_filter] at ha ha'
    have hquot_lt : a.val / ℓ < M / ℓ := by
      apply Nat.div_lt_of_lt_mul
      calc a.val < M := ZMod.val_lt a
        _ = ℓ * (M / ℓ) := (Nat.mul_div_cancel' hℓM).symm
    have hquot_lt' : a'.val / ℓ < M / ℓ := by
      apply Nat.div_lt_of_lt_mul
      calc a'.val < M := ZMod.val_lt a'
        _ = ℓ * (M / ℓ) := (Nat.mul_div_cancel' hℓM).symm
    have hquot : a.val / ℓ = a'.val / ℓ := by
      have h := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hquot_lt,
        ZMod.val_natCast_of_lt hquot_lt'] at h
    apply ZMod.val_injective
    calc a.val = a.val % ℓ + ℓ * (a.val / ℓ) :=
          (Nat.mod_add_div a.val ℓ).symm
      _ = a'.val % ℓ + ℓ * (a'.val / ℓ) := by rw [ha.2, ha'.2, hquot]
      _ = a'.val := Nat.mod_add_div a'.val ℓ
  · intro y hy
    rw [mem_fiberSet] at hy
    refine ⟨(i : ZMod M) + embedDiv y, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨hy, ?_⟩
      have hval : ((i : ZMod M) + embedDiv y).val = i + ℓ * y.val := by
        have hlt : i + ℓ * y.val < M := by
          calc i + ℓ * y.val < ℓ + ℓ * y.val :=
                Nat.add_lt_add_right hi _
            _ = ℓ * (y.val + 1) := by ring
            _ ≤ ℓ * (M / ℓ) :=
                Nat.mul_le_mul_left ℓ (ZMod.val_lt y)
            _ = M := Nat.mul_div_cancel' hℓM
        have heq : (i : ZMod M) + embedDiv y
            = ((i + ℓ * y.val : ℕ) : ZMod M) := by
          show (i : ZMod M) + ((ℓ * y.val : ℕ) : ZMod M) = _
          push_cast
          ring
        rw [heq, ZMod.val_natCast_of_lt hlt]
      rw [hval]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    · have hval : ((i : ZMod M) + embedDiv y).val = i + ℓ * y.val := by
        have hlt : i + ℓ * y.val < M := by
          calc i + ℓ * y.val < ℓ + ℓ * y.val :=
                Nat.add_lt_add_right hi _
            _ = ℓ * (y.val + 1) := by ring
            _ ≤ ℓ * (M / ℓ) :=
                Nat.mul_le_mul_left ℓ (ZMod.val_lt y)
            _ = M := Nat.mul_div_cancel' hℓM
        have heq : (i : ZMod M) + embedDiv y
            = ((i + ℓ * y.val : ℕ) : ZMod M) := by
          show (i : ZMod M) + ((ℓ * y.val : ℕ) : ZMod M) = _
          push_cast
          ring
        rw [heq, ZMod.val_natCast_of_lt hlt]
      rw [hval]
      have hdiv : (i + ℓ * y.val) / ℓ = y.val := by
        rw [Nat.add_mul_div_left i y.val hℓ, Nat.div_eq_of_lt hi,
          zero_add]
      rw [hdiv, ZMod.natCast_zmod_val]
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have hquot_lt : a.val / ℓ < M / ℓ := by
      apply Nat.div_lt_of_lt_mul
      calc a.val < M := ZMod.val_lt a
        _ = ℓ * (M / ℓ) := (Nat.mul_div_cancel' hℓM).symm
    rw [ZMod.val_natCast_of_lt hquot_lt]
    calc ζ ^ (a.val) = ζ ^ (i + ℓ * (a.val / ℓ)) := by
          congr 1
          rw [← ha.2]
          exact (Nat.mod_add_div a.val ℓ).symm
      _ = ζ ^ i * (ζ ^ ℓ) ^ (a.val / ℓ) := by
          rw [pow_add, pow_mul]

/-! ## 分圆整除的膨胀/平移/子群关系 -/

/-- 平移不变：`d ∣ M` 时 `Φ_d ∣ mask (A+t) ↔ Φ_d ∣ mask A`。 -/
theorem cyclotomic_dvd_mask_image_add_iff {M d : ℕ} [NeZero M]
    (hdM : d ∣ M) (hd : 0 < d) (A : Finset (ZMod M)) (t : ZMod M) :
    cyclotomic d ℤ ∣ mask (A.image (fun a => a + t))
      ↔ cyclotomic d ℤ ∣ mask A := by
  classical
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d hd
  have hζM : ζ ^ M = 1 := by
    obtain ⟨k, rfl⟩ := hdM
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have heval : maskEval (A.image (fun a => a + t)) ζ
      = ζ ^ (t.val) * maskEval A ζ := by
    rw [maskEval, maskEval,
      Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [pow_val_add hζM, mul_comm]
  rw [cyclotomic_dvd_mask_iff_maskEval hd hζ,
    cyclotomic_dvd_mask_iff_maskEval hd hζ, heval, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exfalso
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0] at hζ
        have := hζ.pow_eq_one
        rw [zero_pow hd.ne'] at this
        exact zero_ne_one this
      exact pow_ne_zero _ hζ0 h
    · exact h
  · intro h
    exact Or.inr h

/-- 膨胀关系：`gcd(d, r) = 1`、`d ∣ M`、膨胀在 `A` 上单射时
`Φ_d ∣ mask (rA) ↔ Φ_d ∣ mask A`。 -/
theorem cyclotomic_dvd_mask_image_dilate_iff {M d r : ℕ} [NeZero M]
    (hdM : d ∣ M) (hd : 0 < d) (hcop : Nat.Coprime r d)
    {A : Finset (ZMod M)}
    (hinj : Set.InjOn (fun a => r • a) (A : Set (ZMod M))) :
    cyclotomic d ℤ ∣ mask (A.image (fun a => r • a))
      ↔ cyclotomic d ℤ ∣ mask A := by
  classical
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d hd
  have hζM : ζ ^ M = 1 := by
    obtain ⟨k, rfl⟩ := hdM
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have heval : maskEval (A.image (fun a => r • a)) ζ
      = maskEval A (ζ ^ r) := by
    rw [maskEval, maskEval,
      Finset.sum_image (fun x hx y hy hxy =>
        hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy)]
    apply Finset.sum_congr rfl
    intro a _
    have hmod : (r • a).val ≡ r * a.val [MOD M] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
      show ((r • a).val : ZMod M) = ((r * a.val : ℕ) : ZMod M)
      rw [ZMod.natCast_zmod_val]
      push_cast
      rw [ZMod.natCast_zmod_val, nsmul_eq_mul]
    rw [pow_eq_of_modEq hζM hmod, pow_mul]
  have hζr : IsPrimitiveRoot (ζ ^ r) d := hζ.pow_of_coprime r hcop
  rw [cyclotomic_dvd_mask_iff_maskEval hd hζ,
    cyclotomic_dvd_mask_iff_maskEval hd hζr, heval]

/-- 子群关系（异素数）：`s ≠ ℓ`、`s^k ∣ M` 时
`Φ_{s^k} ∣ mask (φS) ↔ Φ_{s^k} ∣ mask S`。 -/
theorem cyclotomic_prime_pow_dvd_mask_image_embedDiv_of_ne
    {M ℓ s k : ℕ} [NeZero M]
    (hℓ : ℓ.Prime) (hs : s.Prime) (hsl : s ≠ ℓ)
    (hM : 0 < M) (hℓM : ℓ ∣ M) (hskM : s ^ k ∣ M) (hk : 1 ≤ k)
    (S : Finset (ZMod (M / ℓ))) :
    cyclotomic (s ^ k) ℤ ∣ mask (S.image (embedDiv (M := M) (ℓ := ℓ)))
      ↔ cyclotomic (s ^ k) ℤ ∣ mask S := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot (s ^ k) (pow_pos hs.pos k)
  have hζM : ζ ^ M = 1 := by
    obtain ⟨t, rfl⟩ := hskM
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have hcop : Nat.Coprime ℓ (s ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes hℓ hs).mpr (Ne.symm hsl))
  have hζℓ : IsPrimitiveRoot (ζ ^ ℓ) (s ^ k) := hζ.pow_of_coprime ℓ hcop
  rw [cyclotomic_dvd_mask_iff_maskEval (pow_pos hs.pos k) hζ,
    cyclotomic_dvd_mask_iff_maskEval (pow_pos hs.pos k) hζℓ,
    maskEval_image_embedDiv hℓ.pos hM hℓM S hζM]

/-- 子群关系（同素数）：`ℓ^k ∣ M`、`k ≥ 1`、`S` 非空时
`Φ_{ℓ^k} ∣ mask (φS) ↔ 2 ≤ k ∧ Φ_{ℓ^{k-1}} ∣ mask S`。 -/
theorem cyclotomic_prime_pow_dvd_mask_image_embedDiv_self
    {M ℓ k : ℕ} [NeZero M]
    (hℓ : ℓ.Prime) (hM : 0 < M) (hℓM : ℓ ∣ M) (hℓkM : ℓ ^ k ∣ M)
    (hk : 1 ≤ k) {S : Finset (ZMod (M / ℓ))} (hS : S.Nonempty) :
    cyclotomic (ℓ ^ k) ℤ ∣ mask (S.image (embedDiv (M := M) (ℓ := ℓ)))
      ↔ 2 ≤ k ∧ cyclotomic (ℓ ^ (k - 1)) ℤ ∣ mask S := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot (ℓ ^ k) (pow_pos hℓ.pos k)
  have hζM : ζ ^ M = 1 := by
    obtain ⟨t, rfl⟩ := hℓkM
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  rw [cyclotomic_dvd_mask_iff_maskEval (pow_pos hℓ.pos k) hζ,
    maskEval_image_embedDiv hℓ.pos hM hℓM S hζM]
  rcases eq_or_ne k 1 with rfl | hk1
  · simp only [pow_one] at hζ ⊢
    have hζℓ : ζ ^ ℓ = 1 := hζ.pow_eq_one
    rw [hζℓ]
    have heval1 : maskEval S 1 = S.card := by
      simp [maskEval]
    rw [heval1]
    constructor
    · intro h
      exfalso
      have hcard : 0 < S.card := Finset.card_pos.mpr hS
      have : (S.card : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
      exact this h
    · rintro ⟨h2, -⟩
      omega
  · have hk2 : 2 ≤ k := by omega
    have hζℓ : IsPrimitiveRoot (ζ ^ ℓ) (ℓ ^ (k - 1)) := by
      apply IsPrimitiveRoot.pow (pow_pos hℓ.pos k) hζ
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [cyclotomic_dvd_mask_iff_maskEval
      (pow_pos hℓ.pos (k - 1)) hζℓ]
    exact ⟨fun h => ⟨hk2, h⟩, fun h => h.2⟩

/-! ## Sands 子群引理（CM Lemma 2.4 有限版） -/

theorem divBy_of_dvd_val {M s : ℕ} [NeZero M] {x : ZMod M}
    (h : s ∣ x.val) : ∃ y : ZMod M, x = (s : ZMod M) * y := by
  refine ⟨((x.val / s : ℕ) : ZMod M), ?_⟩
  have : (s : ZMod M) * ((x.val / s : ℕ) : ZMod M)
      = ((s * (x.val / s) : ℕ) : ZMod M) := by push_cast; ring
  rw [this, Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]

theorem dvd_val_of_divBy {M s : ℕ} [NeZero M] (hsM : s ∣ M)
    {x : ZMod M}
    (h : ∃ y : ZMod M, x = (s : ZMod M) * y) : s ∣ x.val := by
  obtain ⟨y, rfl⟩ := h
  have hmod : ((s : ZMod M) * y).val ≡ s * y.val [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    show (((s : ZMod M) * y).val : ZMod M) = ((s * y.val : ℕ) : ZMod M)
    rw [ZMod.natCast_zmod_val]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hmodeq : ((s : ZMod M) * y).val % s = (s * y.val) % s :=
    Nat.ModEq.of_dvd hsM hmod
  rw [Nat.mul_mod_right] at hmodeq
  exact Nat.dvd_of_mod_eq_zero hmodeq

/-- 差不被 `p`、`q` 整除 ⇒ 与基数互素（基数素因子只有 `p,q`）。 -/
theorem coprime_val_of_not_divBy {p q a b M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hMpos : 0 < M)
    {x : ZMod M} {n : ℕ} (hn : n ∣ p ^ a * q ^ b)
    (hpx : ¬ ∃ y : ZMod M, x = (p : ZMod _) * y)
    (hqx : ¬ ∃ y : ZMod M, x = (q : ZMod _) * y) :
    Nat.Coprime x.val n := by
  haveI : NeZero M := ⟨hMpos.ne'⟩
  have hnp : ¬ p ∣ x.val := fun h => hpx (divBy_of_dvd_val h)
  have hnq : ¬ q ∣ x.val := fun h => hqx (divBy_of_dvd_val h)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hgcd
  rcases Nat.eq_zero_or_pos (Nat.gcd x.val n) with h0 | hpos
  · rw [Nat.gcd_eq_zero_iff] at h0
    exact hnp (h0.1 ▸ dvd_zero p)
  · obtain ⟨ℓ, hℓ, hℓgcd⟩ :=
      Nat.exists_prime_and_dvd (by omega : Nat.gcd x.val n ≠ 1)
    have hℓx : ℓ ∣ x.val := dvd_trans hℓgcd (Nat.gcd_dvd_left _ _)
    have hℓn : ℓ ∣ n := dvd_trans hℓgcd (Nat.gcd_dvd_right _ _)
    have hℓM : ℓ ∣ p ^ a * q ^ b := dvd_trans hℓn hn
    rcases (Nat.Prime.dvd_mul hℓ).mp hℓM with h | h
    · have hℓp : ℓ ∣ p := hℓ.dvd_of_dvd_pow h
      have : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp
      exact hnp (this ▸ hℓx)
    · have hℓq : ℓ ∣ q := hℓ.dvd_of_dvd_pow h
      have : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq).mp hℓq
      exact hnq (this ▸ hℓx)

/-- **Sands 子群引理**：两素数周期铺砌 `A ⊕ B = ZMod (p^a q^b)`
（`0 ∈ A ∩ B`）时，一边含于 `pZ` 或 `qZ`。 -/
theorem sands_two_prime {p q a b M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hMpos : 0 < M) (hM : M ∣ p ^ a * q ^ b)
    {A B : Finset (ZMod M)}
    (h : TilesPair A B) (h0A : 0 ∈ A) (h0B : 0 ∈ B) :
    (∀ x ∈ A, ∃ y : ZMod M, x = (p : ZMod _) * y)
      ∨ (∀ x ∈ A, ∃ y : ZMod M, x = (q : ZMod _) * y)
      ∨ (∀ x ∈ B, ∃ y : ZMod M, x = (p : ZMod _) * y)
      ∨ (∀ x ∈ B, ∃ y : ZMod M, x = (q : ZMod _) * y) := by
  classical
  haveI : NeZero M := ⟨hMpos.ne'⟩
  have hcard : A.card * B.card = M := by
    have := card_mul_of_tilesPair h
    rwa [ZMod.card M] at this
  have hAcard_dvd : A.card ∣ p ^ a * q ^ b :=
    dvd_trans ⟨B.card, hcard.symm⟩ hM
  have hBcard_dvd : B.card ∣ p ^ a * q ^ b :=
    dvd_trans ⟨A.card, by
      calc M = A.card * B.card := hcard.symm
        _ = B.card * A.card := mul_comm _ _⟩ hM
  -- 基数为 1 的一边是 `{0}`。
  rcases eq_or_ne A.card 1 with hA1 | hA1
  · left
    intro x hx
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hA1
    rw [ha₀] at hx h0A
    have hx0 : x = 0 := by
      have h1 : x = a₀ := Finset.mem_singleton.mp hx
      have h2 : (0 : ZMod M) = a₀ :=
        Finset.mem_singleton.mp h0A
      rw [h1, ← h2]
    exact ⟨0, by rw [hx0, mul_zero]⟩
  rcases eq_or_ne B.card 1 with hB1 | hB1
  · right; right; left
    intro x hx
    obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hB1
    rw [hb₀] at hx h0B
    have hx0 : x = 0 := by
      have h1 : x = b₀ := Finset.mem_singleton.mp hx
      have h2 : (0 : ZMod M) = b₀ :=
        Finset.mem_singleton.mp h0B
      rw [h1, ← h2]
    exact ⟨0, by rw [hx0, mul_zero]⟩
  have hAcard_pos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0A⟩
  have hBcard_pos : 0 < B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  -- CM Lemma 3.2：两边差集至少一边无与对边基数互素元。
  have halt : (∀ a₁ ∈ A, ∀ a₂ ∈ A,
        ¬ Nat.Coprime (a₁ - a₂).val B.card)
      ∨ (∀ b₁ ∈ B, ∀ b₂ ∈ B,
        ¬ Nat.Coprime (b₁ - b₂).val A.card) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a₁, ha₁, a₂, ha₂, hcop'⟩, ⟨b₁, hb₁, b₂, hb₂, hcop''⟩⟩ := hcon
    set δ' := (a₁ - a₂).val with hδ'def
    set δ'' := (b₁ - b₂).val with hδ''def
    obtain ⟨hdilA, hinjA⟩ := tilesPair_image_dilate_of_coprime_card h hcop''
    obtain ⟨hdilB, hinjB⟩ := tilesPair_image_dilate_of_coprime_card
      (tilesPair_symm hdilA) hcop'
    -- 碰撞等式
    have hδ' : δ' • (1 : ZMod M) = a₁ - a₂ := by
      rw [nsmul_eq_mul, mul_one]
      show ((δ' : ℕ) : ZMod M) = a₁ - a₂
      rw [hδ'def, ZMod.natCast_zmod_val]
    have hδ'' : δ'' • (1 : ZMod M) = b₁ - b₂ := by
      rw [nsmul_eq_mul, mul_one]
      show ((δ'' : ℕ) : ZMod M) = b₁ - b₂
      rw [hδ''def, ZMod.natCast_zmod_val]
    have hkey : δ'' • (a₁ - a₂) = δ' • (b₁ - b₂) := by
      rw [← hδ', ← hδ'', smul_smul, smul_smul, mul_comm δ'' δ']
    have hcollision : δ'' • a₁ + δ' • b₂ = δ'' • a₂ + δ' • b₁ := by
      have hsub : δ'' • a₁ - δ'' • a₂ = δ' • b₁ - δ' • b₂ := by
        have := hkey
        rwa [smul_sub, smul_sub] at this
      calc δ'' • a₁ + δ' • b₂
          = δ'' • a₂ + (δ'' • a₁ - δ'' • a₂) + δ' • b₂ := by abel
        _ = δ'' • a₂ + (δ' • b₁ - δ' • b₂) + δ' • b₂ := by rw [hsub]
        _ = δ'' • a₂ + δ' • b₁ := by abel
    have hsum : δ' • b₂ + δ'' • a₁ = δ' • b₁ + δ'' • a₂ := by
      rw [add_comm (δ' • b₂), add_comm (δ' • b₁)]
      exact hcollision
    have hpair := hdilB.injective
      (a₁ := (⟨δ' • b₂, Finset.mem_image.mpr ⟨b₂, hb₂, rfl⟩⟩,
        ⟨δ'' • a₁, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩))
      (a₂ := (⟨δ' • b₁, Finset.mem_image.mpr ⟨b₁, hb₁, rfl⟩⟩,
        ⟨δ'' • a₂, Finset.mem_image.mpr ⟨a₂, ha₂, rfl⟩⟩)) hsum
    have h2 : δ'' • a₁ = δ'' • a₂ :=
      congrArg (fun p : ↥(B.image (fun b => δ' • b))
        × ↥(A.image (fun a => δ'' • a)) => p.2.val) hpair
    have haa : a₁ = a₂ :=
      hinjA (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂) h2
    have hδ'0 : δ' = 0 := by
      rw [hδ'def, haa, sub_self]
      simp
    rw [hδ'0] at hcop'
    simp at hcop'
    omega
  -- 一边差集条件 ⇒ 该边含于 `pZ` 或 `qZ`。
  have hside : ∀ (X : Finset (ZMod M)) (n : ℕ),
      0 ∈ X → n ∣ p ^ a * q ^ b →
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ Nat.Coprime (x₁ - x₂).val n) →
      (∀ x ∈ X, ∃ y : ZMod M, x = (p : ZMod _) * y)
        ∨ (∀ x ∈ X, ∃ y : ZMod M, x = (q : ZMod _) * y) := by
    intro X n h0X hn haltX
    have hunion : ∀ x ∈ X,
        (∃ y : ZMod M, x = (p : ZMod _) * y)
          ∨ (∃ y : ZMod M, x = (q : ZMod _) * y) := by
      intro x hx
      by_contra hcon
      push Not at hcon
      have hcop := coprime_val_of_not_divBy hp hq hpq hMpos hn
        (fun ⟨y, hy⟩ => hcon.1 y hy) (fun ⟨y, hy⟩ => hcon.2 y hy)
      have := haltX x hx 0 h0X
      rw [sub_zero] at this
      exact this hcop
    by_cases hpX : ∀ x ∈ X,
        ∃ y : ZMod M, x = (p : ZMod _) * y
    · exact Or.inl hpX
    · right
      push Not at hpX
      obtain ⟨a₁, ha₁, ha₁p⟩ := hpX
      have ha₁q : ∃ y : ZMod M, a₁ = (q : ZMod _) * y := by
        rcases hunion a₁ ha₁ with h | h
        · exact absurd h (fun ⟨y, hy⟩ => ha₁p y hy)
        · exact h
      intro x hx
      rcases hunion x hx with hxp | hxq
      · -- `x ∈ pZ`、`a₁ ∈ qZ \ pZ` ⇒ `a₁ - x` 与 `n` 互素，矛盾；
        -- 故此情形不可能，除非 `x ∈ qZ` 本来成立。
        by_contra hxq
        have hδp : ¬ ∃ y : ZMod M,
            a₁ - x = (p : ZMod _) * y := by
          rintro ⟨y₁, hy₁⟩
          obtain ⟨y₂, hy₂⟩ := hxp
          exact ha₁p (y₁ + y₂) (by
            calc a₁ = (a₁ - x) + x := by abel
              _ = (p : ZMod _) * y₁ + (p : ZMod _) * y₂ := by
                  rw [hy₁, hy₂]
              _ = (p : ZMod _) * (y₁ + y₂) := by rw [mul_add])
        have hδq : ¬ ∃ y : ZMod M,
            a₁ - x = (q : ZMod _) * y := by
          rintro ⟨y₁, hy₁⟩
          obtain ⟨y₂, hy₂⟩ := ha₁q
          apply hxq
          exact ⟨y₂ - y₁, by
            calc x = a₁ - (q : ZMod _) * y₁ := by rw [← hy₁]; abel
              _ = (q : ZMod _) * y₂ - (q : ZMod _) * y₁ := by rw [hy₂]
              _ = (q : ZMod _) * (y₂ - y₁) := by rw [mul_sub]⟩
        have hcop := coprime_val_of_not_divBy hp hq hpq hMpos hn hδp hδq
        exact haltX a₁ ha₁ x hx hcop
      · exact hxq
  rcases halt with haltA | haltB
  · rcases hside A B.card h0A hBcard_dvd haltA with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hside B A.card h0B hAcard_dvd haltB with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-! ## mask (T2) 转移：除法 / 纤维 / 膨胀 -/

theorem div_modulus_fst {p q r a b c : ℕ} (hp : 0 < p) (ha : 1 ≤ a) :
    (p ^ a * q ^ b * r ^ c) / p = p ^ (a - 1) * q ^ b * r ^ c := by
  have hM : p ^ a * q ^ b * r ^ c
      = p * (p ^ (a - 1) * q ^ b * r ^ c) := by
    conv_lhs => rw [show a = (a - 1) + 1 from (Nat.sub_add_cancel ha).symm]
    rw [pow_succ]
    ring
  rw [hM, Nat.mul_div_cancel_left _ hp]

theorem div_modulus_snd {p q r a b c : ℕ} (hq : 0 < q) (hb : 1 ≤ b) :
    (p ^ a * q ^ b * r ^ c) / q = p ^ a * q ^ (b - 1) * r ^ c := by
  have hM : p ^ a * q ^ b * r ^ c
      = q * (p ^ a * q ^ (b - 1) * r ^ c) := by
    conv_lhs => rw [show b = (b - 1) + 1 from (Nat.sub_add_cancel hb).symm]
    rw [pow_succ]
    ring
  rw [hM, Nat.mul_div_cancel_left _ hq]

theorem div_modulus_thd {p q r a b c : ℕ} (hr : 0 < r) (hc : 1 ≤ c) :
    (p ^ a * q ^ b * r ^ c) / r = p ^ a * q ^ b * r ^ (c - 1) := by
  have hM : p ^ a * q ^ b * r ^ c
      = r * (p ^ a * q ^ b * r ^ (c - 1)) := by
    conv_lhs => rw [show c = (c - 1) + 1 from (Nat.sub_add_cancel hc).symm]
    rw [pow_succ]
    ring
  rw [hM, Nat.mul_div_cancel_left _ hr]

theorem dvd_modulus_of_le {p q r a b c α β γ : ℕ}
    (hα : α ≤ a) (hβ : β ≤ b) (hγ : γ ≤ c) :
    p ^ α * q ^ β * r ^ γ ∣ p ^ a * q ^ b * r ^ c :=
  mul_dvd_mul (mul_dvd_mul (pow_dvd_pow p hα) (pow_dvd_pow q hβ))
    (pow_dvd_pow r hγ)

/-- 纯层级上界：铺砌集的 `Φ_{p^α}` 因子必有 `α ≤ a`（等）。 -/
theorem level_le_fst {p q r a b c α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) (hα : 1 ≤ α)
    (hdvd : cyclotomic (p ^ α) ℤ ∣ mask A) : α ≤ a := by
  rcases prime_pow_dvd_mask_of_tiles hp hq hr hpq hpr hqr
      (tiles_of_tilesPair h) hp hα hdvd with ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
  · exact hle
  · exact absurd heq hpq
  · exact absurd heq hpr

theorem level_le_snd {p q r a b c β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) (hβ : 1 ≤ β)
    (hdvd : cyclotomic (q ^ β) ℤ ∣ mask A) : β ≤ b := by
  rcases prime_pow_dvd_mask_of_tiles hp hq hr hpq hpr hqr
      (tiles_of_tilesPair h) hq hβ hdvd with ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
  · exact absurd heq (Ne.symm hpq)
  · exact hle
  · exact absurd heq hqr

theorem level_le_thd {p q r a b c γ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) (hγ : 1 ≤ γ)
    (hdvd : cyclotomic (r ^ γ) ℤ ∣ mask A) : γ ≤ c := by
  rcases prime_pow_dvd_mask_of_tiles hp hq hr hpq hpr hqr
      (tiles_of_tilesPair h) hr hγ hdvd with ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
  · exact absurd heq (Ne.symm hpr)
  · exact absurd heq (Ne.symm hqr)
  · exact hle

/-- **除法转移（p 轴）**：`S ⊂ ZMod (M/p)` 非空、满足 mask (T2)，
且 `φS` 的纯层级在范围内，则 `φS ⊂ ZMod M` 满足 mask (T2)。
（CM Lemma 1.4 的三素数版。） -/
theorem maskT2Three_image_embedDiv_fst {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : 1 ≤ a)
    {S : Finset (ZMod ((p ^ a * q ^ b * r ^ c) / p))}
    (hS : S.Nonempty) (hT2 : MaskT2Three p q r S)
    (hrange : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣
        mask (S.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := p))) →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c)) :
    MaskT2Three p q r
      (S.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := p))) := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  have hpM : p ∣ p ^ a * q ^ b * r ^ c :=
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) _) _
  intro α β γ hα hβ hγ hpos
  have hαle : α ≤ a := by
    rcases Nat.eq_zero_or_pos α with rfl | hαpos
    · omega
    · rcases hα with h0 | hdvd
      · omega
      · rcases hrange p α hp hαpos hdvd with
          ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
        · exact hle
        · exact absurd heq hpq
        · exact absurd heq hpr
  have hβle : β ≤ b := by
    rcases Nat.eq_zero_or_pos β with rfl | hβpos
    · omega
    · rcases hβ with h0 | hdvd
      · omega
      · rcases hrange q β hq hβpos hdvd with
          ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
        · exact absurd heq (Ne.symm hpq)
        · exact hle
        · exact absurd heq hqr
  have hγle : γ ≤ c := by
    rcases Nat.eq_zero_or_pos γ with rfl | hγpos
    · omega
    · rcases hγ with h0 | hdvd
      · omega
      · rcases hrange r γ hr hγpos hdvd with
          ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
        · exact absurd heq (Ne.symm hpr)
        · exact absurd heq (Ne.symm hqr)
        · exact hle
  have hpαM : p ^ α ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow p hαle)
      (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hqβM : q ^ β ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow q hβle)
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hrγM : r ^ γ ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow r hγle) (dvd_mul_left _ _)
  have hαne1 : α ≠ 1 := by
    rintro rfl
    rcases hα with h0 | hdvd
    · omega
    · have h := (cyclotomic_prime_pow_dvd_mask_image_embedDiv_self
        hp hMpos hpM (k := 1) (by simpa using hpM) le_rfl hS).mp hdvd
      omega
  have hαS : α - 1 = 0 ∨ cyclotomic (p ^ (α - 1)) ℤ ∣ mask S := by
    rcases Nat.eq_zero_or_pos α with rfl | hαpos
    · exact Or.inl rfl
    · right
      rcases hα with h0 | hdvd
      · omega
      · exact ((cyclotomic_prime_pow_dvd_mask_image_embedDiv_self
          hp hMpos hpM hpαM hαpos hS).mp hdvd).2
  have hβS : β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask S := by
    rcases Nat.eq_zero_or_pos β with rfl | hβpos
    · exact Or.inl rfl
    · right
      rcases hβ with h0 | hdvd
      · omega
      · exact (cyclotomic_prime_pow_dvd_mask_image_embedDiv_of_ne
          hp hq (Ne.symm hpq) hMpos hpM hqβM hβpos S).mp hdvd
  have hγS : γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣ mask S := by
    rcases Nat.eq_zero_or_pos γ with rfl | hγpos
    · exact Or.inl rfl
    · right
      rcases hγ with h0 | hdvd
      · omega
      · exact (cyclotomic_prime_pow_dvd_mask_image_embedDiv_of_ne
          hp hr (Ne.symm hpr) hMpos hpM hrγM hγpos S).mp hdvd
  have hsum' : 0 < (α - 1) + β + γ := by omega
  have hdvdS := hT2 (α - 1) β γ hαS hβS hγS hsum'
  set d := p ^ α * q ^ β * r ^ γ with hddef
  set d' := p ^ (α - 1) * q ^ β * r ^ γ with hd'def
  have hdpos : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β))
      (pow_pos hr.pos γ)
  have hd'pos : 0 < d' :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos β))
      (pow_pos hr.pos γ)
  have hdM : d ∣ p ^ a * q ^ b * r ^ c := dvd_modulus_of_le hαle hβle hγle
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d hdpos
  have hζM : ζ ^ (p ^ a * q ^ b * r ^ c) = 1 := by
    obtain ⟨k, hk⟩ := hdM
    rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
  have hζp : IsPrimitiveRoot (ζ ^ p) d' := by
    rcases Nat.eq_zero_or_pos α with rfl | hαpos
    · have hdd' : d' = d := by simp [hddef, hd'def]
      rw [hdd']
      have hcop : Nat.Coprime p d := by
        rw [hddef]
        simp only [pow_zero, one_mul]
        exact Nat.Coprime.mul_right
          (Nat.Coprime.pow_right β
            ((Nat.coprime_primes hp hq).mpr hpq))
          (Nat.Coprime.pow_right γ
            ((Nat.coprime_primes hp hr).mpr hpr))
      exact hζ.pow_of_coprime p hcop
    · apply IsPrimitiveRoot.pow hdpos hζ
      have hpow : p ^ (α - 1) * p = p ^ α := by
        rw [← pow_succ, Nat.sub_add_cancel hαpos]
      calc d = (p ^ (α - 1) * p) * q ^ β * r ^ γ := by
            rw [hddef, ← hpow]
        _ = p * d' := by rw [hd'def]; ring
  rw [cyclotomic_dvd_mask_iff_maskEval hdpos hζ,
    maskEval_image_embedDiv hp.pos hMpos hpM S hζM]
  exact (cyclotomic_dvd_mask_iff_maskEval hd'pos hζp).mp hdvdS

theorem maskT2Three_swap12 {p q r M : ℕ} (A : Finset (ZMod M)) :
    MaskT2Three p q r A ↔ MaskT2Three q p r A := by
  constructor
  · intro h α β γ hα hβ hγ hpos
    have heq : q ^ α * p ^ β * r ^ γ = p ^ β * q ^ α * r ^ γ := by ring
    rw [heq]
    exact h β α γ hβ hα hγ (by omega)
  · intro h α β γ hα hβ hγ hpos
    have heq : p ^ α * q ^ β * r ^ γ = q ^ β * p ^ α * r ^ γ := by ring
    rw [heq]
    exact h β α γ hβ hα hγ (by omega)

theorem maskT2Three_cycle {p q r M : ℕ} (A : Finset (ZMod M)) :
    MaskT2Three p q r A ↔ MaskT2Three r p q A := by
  constructor
  · intro h α β γ hα hβ hγ hpos
    have heq : r ^ α * p ^ β * q ^ γ = p ^ β * q ^ γ * r ^ α := by ring
    rw [heq]
    exact h β γ α hβ hγ hα (by omega)
  · intro h α β γ hα hβ hγ hpos
    have heq : p ^ α * q ^ β * r ^ γ = r ^ γ * p ^ α * q ^ β := by ring
    rw [heq]
    exact h γ α β hγ hα hβ (by omega)

theorem embedDiv_cast {M M' ℓ : ℕ} [NeZero M'] (h : M = M')
    (hdiv : M / ℓ = M' / ℓ) (z : ZMod (M / ℓ)) :
    ZMod.ringEquivCongr h (embedDiv z)
      = embedDiv (ZMod.ringEquivCongr hdiv z) := by
  subst h
  apply ZMod.val_injective
  rw [ZMod.ringEquivCongr_val]
  show ((ℓ * z.val : ℕ) : ZMod M).val
      = ((ℓ * (ZMod.ringEquivCongr hdiv z).val : ℕ) : ZMod M).val
  rw [ZMod.ringEquivCongr_val]

theorem castSet_image_embedDiv {M M' ℓ : ℕ} [NeZero M']
    (h : M = M') (hdiv : M / ℓ = M' / ℓ) (S : Finset (ZMod (M / ℓ))) :
    castSet h (S.image (embedDiv (M := M) (ℓ := ℓ)))
      = (castSet hdiv S).image (embedDiv (M := M') (ℓ := ℓ)) := by
  classical
  ext x
  simp only [castSet, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ZMod.ringEquivCongr hdiv z, ⟨z, hz, rfl⟩,
      (embedDiv_cast h hdiv z).symm⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨embedDiv z, ⟨z, hz, rfl⟩, embedDiv_cast h hdiv z⟩

theorem castSet_fiberSet {M M' ℓ : ℕ} [NeZero M'] [NeZero (M / ℓ)]
    [NeZero (M' / ℓ)]
    (h : M = M') (hdiv : M / ℓ = M' / ℓ) (A : Finset (ZMod M)) (i : ℕ) :
    castSet hdiv (fiberSet (ℓ := ℓ) A i)
      = fiberSet (ℓ := ℓ) (castSet h A) i := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_fiberSet] at hz ⊢
    refine Finset.mem_image.mpr
      ⟨(i : ZMod M) + embedDiv z, hz, ?_⟩
    show ZMod.ringEquivCongr h ((i : ZMod M) + embedDiv z)
        = (i : ZMod M') + embedDiv (ZMod.ringEquivCongr hdiv z)
    rw [map_add, embedDiv_cast h hdiv z]
    congr 1
    exact map_natCast (ZMod.ringEquivCongr h) i
  · intro hy
    rw [mem_fiberSet] at hy
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr
      ⟨(ZMod.ringEquivCongr hdiv).symm y, ?_,
        RingEquiv.apply_symm_apply _ y⟩
    rw [mem_fiberSet]
    have hcast : ZMod.ringEquivCongr h
          ((i : ZMod M) + embedDiv ((ZMod.ringEquivCongr hdiv).symm y))
        = ZMod.ringEquivCongr h w := by
      rw [map_add, embedDiv_cast h hdiv,
        RingEquiv.apply_symm_apply]
      have hi : ZMod.ringEquivCongr h (i : ZMod M) = (i : ZMod M') :=
        map_natCast (ZMod.ringEquivCongr h) i
      rw [hi, ← hw_eq]
    have := (ZMod.ringEquivCongr h).injective hcast
    rw [this]
    exact hw

/-- **除法转移（q 轴）**。 -/
theorem maskT2Three_image_embedDiv_snd {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hb : 1 ≤ b)
    {S : Finset (ZMod ((p ^ a * q ^ b * r ^ c) / q))}
    (hS : S.Nonempty) (hT2 : MaskT2Three p q r S)
    (hrange : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣
        mask (S.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := q))) →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c)) :
    MaskT2Three p q r
      (S.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := q))) := by
  classical
  have hM : p ^ a * q ^ b * r ^ c = q ^ b * p ^ a * r ^ c := by ring
  have hdiv : (p ^ a * q ^ b * r ^ c) / q
      = (q ^ b * p ^ a * r ^ c) / q := by rw [hM]
  haveI : NeZero (q ^ b * p ^ a * r ^ c) :=
    ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hp.pos a))
      (pow_pos hr.pos c)).ne'⟩
  set S' := castSet hdiv S with hS'def
  have hS' : S'.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    exact ⟨ZMod.ringEquivCongr hdiv s,
      Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  have hT2' : MaskT2Three q p r S' :=
    (maskT2Three_swap12 S').mp
      ((maskT2Three_castSet hdiv hp.pos hq.pos hr.pos S).mpr hT2)
  have hrange' : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣
        mask (S'.image (embedDiv (M := q ^ b * p ^ a * r ^ c) (ℓ := q))) →
      (s = q ∧ k ≤ b) ∨ (s = p ∧ k ≤ a) ∨ (s = r ∧ k ≤ c) := by
    intro s k hs hk hdvd
    rw [hS'def, ← castSet_image_embedDiv hM hdiv S] at hdvd
    have hdvd' := (cyclotomic_dvd_mask_castSet hM (pow_pos hs.pos k) _).mp
      hdvd
    rcases hrange s k hs hk hdvd' with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hres := maskT2Three_image_embedDiv_fst
    (p := q) (q := p) (r := r) (a := b) (b := a) (c := c)
    hq hp hr (Ne.symm hpq) hqr hpr hb hS' hT2' hrange'
  have hres2 : MaskT2Three p q r
      (S'.image (embedDiv (M := q ^ b * p ^ a * r ^ c) (ℓ := q))) :=
    (maskT2Three_swap12 _).mpr hres
  rw [hS'def, ← castSet_image_embedDiv hM hdiv S] at hres2
  exact (maskT2Three_castSet hM hp.pos hq.pos hr.pos _).mp hres2

/-- **除法转移（r 轴）**。 -/
theorem maskT2Three_image_embedDiv_thd {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hc : 1 ≤ c)
    {S : Finset (ZMod ((p ^ a * q ^ b * r ^ c) / r))}
    (hS : S.Nonempty) (hT2 : MaskT2Three p q r S)
    (hrange : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣
        mask (S.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := r))) →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c)) :
    MaskT2Three p q r
      (S.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := r))) := by
  classical
  have hM : p ^ a * q ^ b * r ^ c = r ^ c * p ^ a * q ^ b := by ring
  have hdiv : (p ^ a * q ^ b * r ^ c) / r
      = (r ^ c * p ^ a * q ^ b) / r := by rw [hM]
  haveI : NeZero (r ^ c * p ^ a * q ^ b) :=
    ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos hr.pos c) (pow_pos hp.pos a))
      (pow_pos hq.pos b)).ne'⟩
  set S' := castSet hdiv S with hS'def
  have hS' : S'.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    exact ⟨ZMod.ringEquivCongr hdiv s,
      Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  have hT2' : MaskT2Three r p q S' :=
    (maskT2Three_cycle S').mp
      ((maskT2Three_castSet hdiv hp.pos hq.pos hr.pos S).mpr hT2)
  have hrange' : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣
        mask (S'.image (embedDiv (M := r ^ c * p ^ a * q ^ b) (ℓ := r))) →
      (s = r ∧ k ≤ c) ∨ (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) := by
    intro s k hs hk hdvd
    rw [hS'def, ← castSet_image_embedDiv hM hdiv S] at hdvd
    have hdvd' := (cyclotomic_dvd_mask_castSet hM (pow_pos hs.pos k) _).mp
      hdvd
    rcases hrange s k hs hk hdvd' with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hres := maskT2Three_image_embedDiv_fst
    (p := r) (q := p) (r := q) (a := c) (b := a) (c := b)
    hr hp hq (Ne.symm hpr) (Ne.symm hqr) hpq hc hS' hT2' hrange'
  have hres2 : MaskT2Three p q r
      (S'.image (embedDiv (M := r ^ c * p ^ a * q ^ b) (ℓ := r))) :=
    (maskT2Three_cycle _).mpr hres
  rw [hS'def, ← castSet_image_embedDiv hM hdiv S] at hres2
  exact (maskT2Three_castSet hM hp.pos hq.pos hr.pos _).mp hres2

/-- **纤维转移（p 轴）**：补集 `C = φ(C̄)`、每个模 `p` 纤维满足
mask (T2)，则 `A` 满足 mask (T2)。（CM Lemma 2.5 的 (T2) 转移。） -/
theorem maskT2Three_fiber_fst {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : 1 ≤ a)
    {A C : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    {Cbar : Finset (ZMod ((p ^ a * q ^ b * r ^ c) / p))}
    [NeZero ((p ^ a * q ^ b * r ^ c) / p)]
    (hAC : TilesPair A C)
    (hC : Cbar.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := p)) = C)
    (hT2 : ∀ i : ℕ, i < p →
      MaskT2Three p q r (fiberSet (ℓ := p) A i)) :
    MaskT2Three p q r A := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  have hpM : p ∣ p ^ a * q ^ b * r ^ c :=
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) _) _
  have hCbar_ne : Cbar.Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_of_tilesPair (tilesPair_symm hAC)
    rw [← hC] at hx
    obtain ⟨y, hy, -⟩ := Finset.mem_image.mp hx
    exact ⟨y, hy⟩
  intro α β γ hα hβ hγ hpos
  by_cases hspec : α = 1 ∧ β = 0 ∧ γ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hspec
    simpa using hα
  have hαle : α ≤ a := by
    rcases Nat.eq_zero_or_pos α with rfl | hαpos
    · omega
    · rcases hα with h0 | hdvd
      · omega
      · exact level_le_fst hp hq hr hpq hpr hqr hAC hαpos hdvd
  have hβle : β ≤ b := by
    rcases Nat.eq_zero_or_pos β with rfl | hβpos
    · omega
    · rcases hβ with h0 | hdvd
      · omega
      · exact level_le_snd hp hq hr hpq hpr hqr hAC hβpos hdvd
  have hγle : γ ≤ c := by
    rcases Nat.eq_zero_or_pos γ with rfl | hγpos
    · omega
    · rcases hγ with h0 | hdvd
      · omega
      · exact level_le_thd hp hq hr hpq hpr hqr hAC hγpos hdvd
  have hpαM : p ^ α ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow p hαle)
      (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hqβM : q ^ β ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow q hβle)
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hrγM : r ^ γ ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow r hγle) (dvd_mul_left _ _)
  have hpart := pureLevelsMask_partition hp hq hr hpq hpr hqr hAC
  have hdivEq : (p ^ a * q ^ b * r ^ c) / p
      = p ^ (a - 1) * q ^ b * r ^ c := div_modulus_fst hp.pos ha
  have hsum' : 0 < (α - 1) + β + γ := by omega
  -- 每个纤维的纯层级与 (T2) 结论
  have hdvdFiber : ∀ i : ℕ, i < p →
      cyclotomic (p ^ (α - 1) * q ^ β * r ^ γ) ℤ
        ∣ mask (fiberSet (ℓ := p) A i) := by
    intro i hi
    have htiles_i : TilesPair (castSet hdivEq (fiberSet (ℓ := p) A i))
        (castSet hdivEq Cbar) :=
      tilesPair_castSet hdivEq
        (tilesPair_fiberSet hp.pos hMpos hpM hAC hC i)
    have hpart_i := pureLevelsMask_partition hp hq hr hpq hpr hqr
      htiles_i
    have hαfiber : α - 1 = 0
        ∨ cyclotomic (p ^ (α - 1)) ℤ ∣ mask (fiberSet (ℓ := p) A i) := by
      by_cases hα1 : α ≤ 1
      · exact Or.inl (by omega)
      · have hα2 : 1 < α := by omega
        right
        have hαdvd : cyclotomic (p ^ α) ℤ ∣ mask A := by
          rcases hα with h0 | hdvd
          · omega
          · exact hdvd
        have hnotCbar : ¬ cyclotomic (p ^ (α - 1)) ℤ ∣ mask Cbar := by
          intro hdvdCbar
          have hdvdC : cyclotomic (p ^ α) ℤ ∣ mask C := by
            have h := (cyclotomic_prime_pow_dvd_mask_image_embedDiv_self
              hp hMpos hpM hpαM (by omega) hCbar_ne).mpr
              ⟨hα2, hdvdCbar⟩
            rwa [hC] at h
          exact (hpart.2.1 α (by omega) hαle).mp hαdvd hdvdC
        have hxor := hpart_i.2.1 (α - 1) (by omega) (by omega)
        have hcast : cyclotomic (p ^ (α - 1)) ℤ
            ∣ mask (castSet hdivEq (fiberSet (ℓ := p) A i)) :=
          hxor.mpr (fun h => hnotCbar
            ((cyclotomic_dvd_mask_castSet hdivEq
              (pow_pos hp.pos _) Cbar).mp h))
        exact (cyclotomic_dvd_mask_castSet hdivEq
          (pow_pos hp.pos _) _).mp hcast
    have hβfiber : β = 0
        ∨ cyclotomic (q ^ β) ℤ ∣ mask (fiberSet (ℓ := p) A i) := by
      rcases Nat.eq_zero_or_pos β with rfl | hβpos
      · exact Or.inl rfl
      · right
        have hβdvd : cyclotomic (q ^ β) ℤ ∣ mask A := by
          rcases hβ with h0 | hdvd
          · omega
          · exact hdvd
        have hnotCbar : ¬ cyclotomic (q ^ β) ℤ ∣ mask Cbar := by
          intro hdvdCbar
          have hdvdC : cyclotomic (q ^ β) ℤ ∣ mask C := by
            have h := (cyclotomic_prime_pow_dvd_mask_image_embedDiv_of_ne
              hp hq (Ne.symm hpq) hMpos hpM hqβM hβpos Cbar).mpr
              hdvdCbar
            rwa [hC] at h
          exact (hpart.2.2.1 β hβpos hβle).mp hβdvd hdvdC
        have hxor := hpart_i.2.2.1 β hβpos hβle
        have hcast : cyclotomic (q ^ β) ℤ
            ∣ mask (castSet hdivEq (fiberSet (ℓ := p) A i)) :=
          hxor.mpr (fun h => hnotCbar
            ((cyclotomic_dvd_mask_castSet hdivEq
              (pow_pos hq.pos _) Cbar).mp h))
        exact (cyclotomic_dvd_mask_castSet hdivEq
          (pow_pos hq.pos _) _).mp hcast
    have hγfiber : γ = 0
        ∨ cyclotomic (r ^ γ) ℤ ∣ mask (fiberSet (ℓ := p) A i) := by
      rcases Nat.eq_zero_or_pos γ with rfl | hγpos
      · exact Or.inl rfl
      · right
        have hγdvd : cyclotomic (r ^ γ) ℤ ∣ mask A := by
          rcases hγ with h0 | hdvd
          · omega
          · exact hdvd
        have hnotCbar : ¬ cyclotomic (r ^ γ) ℤ ∣ mask Cbar := by
          intro hdvdCbar
          have hdvdC : cyclotomic (r ^ γ) ℤ ∣ mask C := by
            have h := (cyclotomic_prime_pow_dvd_mask_image_embedDiv_of_ne
              hp hr (Ne.symm hpr) hMpos hpM hrγM hγpos Cbar).mpr
              hdvdCbar
            rwa [hC] at h
          exact (hpart.2.2.2 γ hγpos hγle).mp hγdvd hdvdC
        have hxor := hpart_i.2.2.2 γ hγpos hγle
        have hcast : cyclotomic (r ^ γ) ℤ
            ∣ mask (castSet hdivEq (fiberSet (ℓ := p) A i)) :=
          hxor.mpr (fun h => hnotCbar
            ((cyclotomic_dvd_mask_castSet hdivEq
              (pow_pos hr.pos _) Cbar).mp h))
        exact (cyclotomic_dvd_mask_castSet hdivEq
          (pow_pos hr.pos _) _).mp hcast
    exact hT2 i hi (α - 1) β γ hαfiber hβfiber hγfiber hsum'
  set d := p ^ α * q ^ β * r ^ γ with hddef
  set d' := p ^ (α - 1) * q ^ β * r ^ γ with hd'def
  have hdpos : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β))
      (pow_pos hr.pos γ)
  have hd'pos : 0 < d' :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos β))
      (pow_pos hr.pos γ)
  have hdM : d ∣ p ^ a * q ^ b * r ^ c := dvd_modulus_of_le hαle hβle hγle
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d hdpos
  have hζM : ζ ^ (p ^ a * q ^ b * r ^ c) = 1 := by
    obtain ⟨k, hk⟩ := hdM
    rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
  have hζp : IsPrimitiveRoot (ζ ^ p) d' := by
    rcases Nat.eq_zero_or_pos α with rfl | hαpos
    · have hdd' : d' = d := by simp [hddef, hd'def]
      rw [hdd']
      have hcop : Nat.Coprime p d := by
        rw [hddef]
        simp only [pow_zero, one_mul]
        exact Nat.Coprime.mul_right
          (Nat.Coprime.pow_right β
            ((Nat.coprime_primes hp hq).mpr hpq))
          (Nat.Coprime.pow_right γ
            ((Nat.coprime_primes hp hr).mpr hpr))
      exact hζ.pow_of_coprime p hcop
    · apply IsPrimitiveRoot.pow hdpos hζ
      have hpow : p ^ (α - 1) * p = p ^ α := by
        rw [← pow_succ, Nat.sub_add_cancel hαpos]
      calc d = (p ^ (α - 1) * p) * q ^ β * r ^ γ := by
            rw [hddef, ← hpow]
        _ = p * d' := by rw [hd'def]; ring
  rw [cyclotomic_dvd_mask_iff_maskEval hdpos hζ,
    maskEval_fiber_decomp hp.pos hMpos hpM A hζM]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [(cyclotomic_dvd_mask_iff_maskEval hd'pos hζp).mp
    (hdvdFiber i hi), mul_zero]

/-- **纤维转移（q 轴）**。 -/
theorem maskT2Three_fiber_snd {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hb : 1 ≤ b)
    {A C : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    {Cbar : Finset (ZMod ((p ^ a * q ^ b * r ^ c) / q))}
    [NeZero ((p ^ a * q ^ b * r ^ c) / q)]
    (hAC : TilesPair A C)
    (hC : Cbar.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := q)) = C)
    (hT2 : ∀ i : ℕ, i < q →
      MaskT2Three p q r (fiberSet (ℓ := q) A i)) :
    MaskT2Three p q r A := by
  classical
  have hM : p ^ a * q ^ b * r ^ c = q ^ b * p ^ a * r ^ c := by ring
  have hdiv : (p ^ a * q ^ b * r ^ c) / q
      = (q ^ b * p ^ a * r ^ c) / q := by rw [hM]
  have hM'pos : 0 < q ^ b * p ^ a * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos b) (pow_pos hp.pos a))
      (pow_pos hr.pos c)
  haveI : NeZero (q ^ b * p ^ a * r ^ c) := ⟨hM'pos.ne'⟩
  haveI : NeZero ((q ^ b * p ^ a * r ^ c) / q) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd hM'pos
      (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self q (by omega : b ≠ 0)) _) _))
      hq.pos).ne'⟩
  have hAC' : TilesPair (castSet hM A) (castSet hM C) :=
    tilesPair_castSet hM hAC
  have hC' : (castSet hdiv Cbar).image
        (embedDiv (M := q ^ b * p ^ a * r ^ c) (ℓ := q))
      = castSet hM C := by
    rw [← castSet_image_embedDiv hM hdiv Cbar, hC]
  have hT2' : ∀ i : ℕ, i < q →
      MaskT2Three q p r (fiberSet (ℓ := q) (castSet hM A) i) := by
    intro i hi
    rw [← castSet_fiberSet hM hdiv A i]
    exact (maskT2Three_swap12 _).mp
      ((maskT2Three_castSet hdiv hp.pos hq.pos hr.pos _).mpr
        (hT2 i hi))
  have hres := maskT2Three_fiber_fst
    (p := q) (q := p) (r := r) (a := b) (b := a) (c := c)
    hq hp hr (Ne.symm hpq) hqr hpr hb hAC' hC' hT2'
  exact (maskT2Three_castSet hM hp.pos hq.pos hr.pos A).mp
    ((maskT2Three_swap12 _).mpr hres)

/-- **纤维转移（r 轴）**。 -/
theorem maskT2Three_fiber_thd {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hc : 1 ≤ c)
    {A C : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    {Cbar : Finset (ZMod ((p ^ a * q ^ b * r ^ c) / r))}
    [NeZero ((p ^ a * q ^ b * r ^ c) / r)]
    (hAC : TilesPair A C)
    (hC : Cbar.image (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := r)) = C)
    (hT2 : ∀ i : ℕ, i < r →
      MaskT2Three p q r (fiberSet (ℓ := r) A i)) :
    MaskT2Three p q r A := by
  classical
  have hM : p ^ a * q ^ b * r ^ c = r ^ c * p ^ a * q ^ b := by ring
  have hdiv : (p ^ a * q ^ b * r ^ c) / r
      = (r ^ c * p ^ a * q ^ b) / r := by rw [hM]
  have hM'pos : 0 < r ^ c * p ^ a * q ^ b :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hr.pos c) (pow_pos hp.pos a))
      (pow_pos hq.pos b)
  haveI : NeZero (r ^ c * p ^ a * q ^ b) := ⟨hM'pos.ne'⟩
  haveI : NeZero ((r ^ c * p ^ a * q ^ b) / r) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd hM'pos
      (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self r (by omega : c ≠ 0)) _) _))
      hr.pos).ne'⟩
  have hAC' : TilesPair (castSet hM A) (castSet hM C) :=
    tilesPair_castSet hM hAC
  have hC' : (castSet hdiv Cbar).image
        (embedDiv (M := r ^ c * p ^ a * q ^ b) (ℓ := r))
      = castSet hM C := by
    rw [← castSet_image_embedDiv hM hdiv Cbar, hC]
  have hT2' : ∀ i : ℕ, i < r →
      MaskT2Three r p q (fiberSet (ℓ := r) (castSet hM A) i) := by
    intro i hi
    rw [← castSet_fiberSet hM hdiv A i]
    exact (maskT2Three_cycle _).mp
      ((maskT2Three_castSet hdiv hp.pos hq.pos hr.pos _).mpr
        (hT2 i hi))
  have hres := maskT2Three_fiber_fst
    (p := r) (q := p) (r := q) (a := c) (b := a) (c := b)
    hr hp hq (Ne.symm hpr) (Ne.symm hqr) hpq hc hAC' hC' hT2'
  exact (maskT2Three_castSet hM hp.pos hq.pos hr.pos A).mp
    ((maskT2Three_cycle _).mpr hres)

/-- **平移不变**（mask (T2) 版，纯层级在范围内）。 -/
theorem maskT2Three_image_add {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (t : ZMod (p ^ a * q ^ b * r ^ c))
    (hT2 : MaskT2Three p q r A)
    (hrange : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣ mask (A.image (fun x => x + t)) →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c)) :
    MaskT2Three p q r (A.image (fun x => x + t)) := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  intro α β γ hα hβ hγ hpos
  have hαle : α ≤ a := by
    rcases Nat.eq_zero_or_pos α with rfl | hαpos
    · omega
    · rcases hα with h0 | hdvd
      · omega
      · rcases hrange p α hp hαpos hdvd with
          ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
        · exact hle
        · exact absurd heq hpq
        · exact absurd heq hpr
  have hβle : β ≤ b := by
    rcases Nat.eq_zero_or_pos β with rfl | hβpos
    · omega
    · rcases hβ with h0 | hdvd
      · omega
      · rcases hrange q β hq hβpos hdvd with
          ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
        · exact absurd heq (Ne.symm hpq)
        · exact hle
        · exact absurd heq hqr
  have hγle : γ ≤ c := by
    rcases Nat.eq_zero_or_pos γ with rfl | hγpos
    · omega
    · rcases hγ with h0 | hdvd
      · omega
      · rcases hrange r γ hr hγpos hdvd with
          ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
        · exact absurd heq (Ne.symm hpr)
        · exact absurd heq (Ne.symm hqr)
        · exact hle
  have hpαM : p ^ α ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow p hαle)
      (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hqβM : q ^ β ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow q hβle)
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hrγM : r ^ γ ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow r hγle) (dvd_mul_left _ _)
  have hαA : α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ mask A := by
    rcases hα with h0 | hdvd
    · exact Or.inl h0
    · exact Or.inr ((cyclotomic_dvd_mask_image_add_iff
        hpαM (pow_pos hp.pos α) A t).mp hdvd)
  have hβA : β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask A := by
    rcases hβ with h0 | hdvd
    · exact Or.inl h0
    · exact Or.inr ((cyclotomic_dvd_mask_image_add_iff
        hqβM (pow_pos hq.pos β) A t).mp hdvd)
  have hγA : γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣ mask A := by
    rcases hγ with h0 | hdvd
    · exact Or.inl h0
    · exact Or.inr ((cyclotomic_dvd_mask_image_add_iff
        hrγM (pow_pos hr.pos γ) A t).mp hdvd)
  have hdvdA := hT2 α β γ hαA hβA hγA hpos
  exact (cyclotomic_dvd_mask_image_add_iff
    (dvd_modulus_of_le hαle hβle hγle)
    (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β))
      (pow_pos hr.pos γ)) A t).mpr hdvdA

/-- **膨胀转移（p 轴）**：`p ∤ |A|` 时 `pA` 的 mask (T2) ⇒ `A` 的。 -/
theorem maskT2Three_of_image_dilate_fst {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hT2 : MaskT2Three p q r (A.image (fun x => p • x)))
    (hinj : Set.InjOn (fun x => p • x) (A : Set (ZMod (p ^ a * q ^ b * r ^ c))))
    (hpA : ¬ p ∣ A.card)
    (hrange : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣ mask A →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c)) :
    MaskT2Three p q r A := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  intro α β γ hα hβ hγ hpos
  have hα0 : α = 0 := by
    by_contra hαne
    have hαpos : 1 ≤ α := by omega
    rcases hα with h0 | hdvd
    · omega
    · exact hpA (prime_dvd_card_of_cyclotomic_dvd_mask hp hαpos hdvd)
  subst hα0
  have hβle : β ≤ b := by
    rcases Nat.eq_zero_or_pos β with rfl | hβpos
    · omega
    · rcases hβ with h0 | hdvd
      · omega
      · rcases hrange q β hq hβpos hdvd with
          ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
        · exact absurd heq (Ne.symm hpq)
        · exact hle
        · exact absurd heq hqr
  have hγle : γ ≤ c := by
    rcases Nat.eq_zero_or_pos γ with rfl | hγpos
    · omega
    · rcases hγ with h0 | hdvd
      · omega
      · rcases hrange r γ hr hγpos hdvd with
          ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
        · exact absurd heq (Ne.symm hpr)
        · exact absurd heq (Ne.symm hqr)
        · exact hle
  have hqβM : q ^ β ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow q hβle)
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hrγM : r ^ γ ∣ p ^ a * q ^ b * r ^ c :=
    dvd_trans (pow_dvd_pow r hγle) (dvd_mul_left _ _)
  have hβimg : β = 0
      ∨ cyclotomic (q ^ β) ℤ ∣ mask (A.image (fun x => p • x)) := by
    rcases hβ with h0 | hdvd
    · exact Or.inl h0
    · exact Or.inr ((cyclotomic_dvd_mask_image_dilate_iff
        hqβM (pow_pos hq.pos β)
        (Nat.Coprime.pow_right β ((Nat.coprime_primes hp hq).mpr hpq))
        hinj).mpr hdvd)
  have hγimg : γ = 0
      ∨ cyclotomic (r ^ γ) ℤ ∣ mask (A.image (fun x => p • x)) := by
    rcases hγ with h0 | hdvd
    · exact Or.inl h0
    · exact Or.inr ((cyclotomic_dvd_mask_image_dilate_iff
        hrγM (pow_pos hr.pos γ)
        (Nat.Coprime.pow_right γ ((Nat.coprime_primes hp hr).mpr hpr))
        hinj).mpr hdvd)
  have hdvdimg := hT2 0 β γ (Or.inl rfl) hβimg hγimg hpos
  have hdM : p ^ 0 * q ^ β * r ^ γ ∣ p ^ a * q ^ b * r ^ c :=
    dvd_modulus_of_le (Nat.zero_le a) hβle hγle
  have hcop : Nat.Coprime p (p ^ 0 * q ^ β * r ^ γ) := by
    simp only [pow_zero, one_mul]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.pow_right β ((Nat.coprime_primes hp hq).mpr hpq))
      (Nat.Coprime.pow_right γ ((Nat.coprime_primes hp hr).mpr hpr))
  exact (cyclotomic_dvd_mask_image_dilate_iff hdM
    (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos 0) (pow_pos hq.pos β))
      (pow_pos hr.pos γ)) hcop hinj).mp hdvdimg

theorem castSet_image_dilate {M M' ℓ : ℕ} (h : M = M')
    (A : Finset (ZMod M)) :
    castSet h (A.image (fun x => ℓ • x))
      = (castSet h A).image (fun x => ℓ • x) := by
  classical
  ext x
  simp only [castSet, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ZMod.ringEquivCongr h z, ⟨z, hz, rfl⟩,
      (map_nsmul (ZMod.ringEquivCongr h) ℓ z).symm⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ℓ • z, ⟨z, hz, rfl⟩, map_nsmul (ZMod.ringEquivCongr h) ℓ z⟩

/-- **膨胀转移（q 轴）**。 -/
theorem maskT2Three_of_image_dilate_snd {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hT2 : MaskT2Three p q r (A.image (fun x => q • x)))
    (hinj : Set.InjOn (fun x => q • x) (A : Set (ZMod (p ^ a * q ^ b * r ^ c))))
    (hqA : ¬ q ∣ A.card)
    (hrange : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣ mask A →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c)) :
    MaskT2Three p q r A := by
  classical
  have hM : p ^ a * q ^ b * r ^ c = q ^ b * p ^ a * r ^ c := by ring
  have hT2' : MaskT2Three q p r ((castSet hM A).image (fun x => q • x)) := by
    rw [← castSet_image_dilate hM A]
    exact (maskT2Three_swap12 _).mp
      ((maskT2Three_castSet hM hp.pos hq.pos hr.pos _).mpr hT2)
  have hinj' : Set.InjOn (fun x => q • x)
      ((castSet hM A : Finset (ZMod (q ^ b * p ^ a * r ^ c))) :
        Set (ZMod (q ^ b * p ^ a * r ^ c))) := by
    intro x hx y hy hxy
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    have hxy' : q • x₀ = q • y₀ := by
      apply (ZMod.ringEquivCongr hM).injective
      rw [map_nsmul, map_nsmul]
      exact hxy
    have := hinj (Finset.mem_coe.mpr hx₀) (Finset.mem_coe.mpr hy₀) hxy'
    rw [this]
  have hqA' : ¬ q ∣ (castSet hM A).card := by
    rw [card_castSet]; exact hqA
  have hrange' : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣ mask (castSet hM A) →
      (s = q ∧ k ≤ b) ∨ (s = p ∧ k ≤ a) ∨ (s = r ∧ k ≤ c) := by
    intro s k hs hk hdvd
    have hdvd' := (cyclotomic_dvd_mask_castSet hM
      (pow_pos hs.pos k) A).mp hdvd
    rcases hrange s k hs hk hdvd' with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hres := maskT2Three_of_image_dilate_fst
    (p := q) (q := p) (r := r) (a := b) (b := a) (c := c)
    hq hp hr (Ne.symm hpq) hqr hpr hT2' hinj' hqA' hrange'
  exact (maskT2Three_castSet hM hp.pos hq.pos hr.pos A).mp
    ((maskT2Three_swap12 _).mpr hres)

/-- **膨胀转移（r 轴）**。 -/
theorem maskT2Three_of_image_dilate_thd {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hT2 : MaskT2Three p q r (A.image (fun x => r • x)))
    (hinj : Set.InjOn (fun x => r • x) (A : Set (ZMod (p ^ a * q ^ b * r ^ c))))
    (hrA : ¬ r ∣ A.card)
    (hrange : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣ mask A →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c)) :
    MaskT2Three p q r A := by
  classical
  have hM : p ^ a * q ^ b * r ^ c = r ^ c * p ^ a * q ^ b := by ring
  have hT2' : MaskT2Three r p q ((castSet hM A).image (fun x => r • x)) := by
    rw [← castSet_image_dilate hM A]
    exact (maskT2Three_cycle _).mp
      ((maskT2Three_castSet hM hp.pos hq.pos hr.pos _).mpr hT2)
  have hinj' : Set.InjOn (fun x => r • x)
      ((castSet hM A : Finset (ZMod (r ^ c * p ^ a * q ^ b))) :
        Set (ZMod (r ^ c * p ^ a * q ^ b))) := by
    intro x hx y hy hxy
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    have hxy' : r • x₀ = r • y₀ := by
      apply (ZMod.ringEquivCongr hM).injective
      rw [map_nsmul, map_nsmul]
      exact hxy
    have := hinj (Finset.mem_coe.mpr hx₀) (Finset.mem_coe.mpr hy₀) hxy'
    rw [this]
  have hrA' : ¬ r ∣ (castSet hM A).card := by
    rw [card_castSet]; exact hrA
  have hrange' : ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣ mask (castSet hM A) →
      (s = r ∧ k ≤ c) ∨ (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) := by
    intro s k hs hk hdvd
    have hdvd' := (cyclotomic_dvd_mask_castSet hM
      (pow_pos hs.pos k) A).mp hdvd
    rcases hrange s k hs hk hdvd' with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hres := maskT2Three_of_image_dilate_fst
    (p := r) (q := p) (r := q) (a := c) (b := a) (c := b)
    hr hp hq (Ne.symm hpr) (Ne.symm hqr) hpq hT2' hinj' hrA' hrange'
  exact (maskT2Three_castSet hM hp.pos hq.pos hr.pos A).mp
    ((maskT2Three_cycle _).mpr hres)

theorem tilesPair_image_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (h : TilesPair A B) (t s : G) :
    TilesPair (A.image (fun x => x + t)) (B.image (fun x => x + s)) := by
  classical
  constructor
  · intro p p' hp
    obtain ⟨x, y⟩ := p; obtain ⟨x', y'⟩ := p'
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp x.property
    obtain ⟨b, hb, hyb⟩ := Finset.mem_image.mp y.property
    obtain ⟨a', ha', hxa'⟩ := Finset.mem_image.mp x'.property
    obtain ⟨b', hb', hyb'⟩ := Finset.mem_image.mp y'.property
    have hsum : a + b = a' + b' := by
      have hp' : (a + t) + (b + s) = (a' + t) + (b' + s) := by
        have h2 : x.val + y.val = x'.val + y'.val := hp
        rw [← hxa, ← hyb, ← hxa', ← hyb'] at h2
        exact h2
      calc a + b = (a + t) + (b + s) - (t + s) := by abel
        _ = (a' + t) + (b' + s) - (t + s) := by rw [hp']
        _ = a' + b' := by abel
    have hpair := h.injective (a₁ := (⟨a, ha⟩, ⟨b, hb⟩))
      (a₂ := (⟨a', ha'⟩, ⟨b', hb'⟩)) hsum
    have haa : a = a' := congrArg (fun p : ↥A × ↥B => p.1.val) hpair
    have hbb : b = b' := congrArg (fun p : ↥A × ↥B => p.2.val) hpair
    exact Prod.ext (Subtype.ext (by rw [← hxa, ← hxa', haa]))
      (Subtype.ext (by rw [← hyb, ← hyb', hbb]))
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := h.surjective (z - (t + s))
    refine ⟨(⟨a.val + t, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩,
      ⟨b.val + s, Finset.mem_image.mpr ⟨b.val, b.property, rfl⟩⟩), ?_⟩
    show a.val + t + (b.val + s) = z
    have hab' : a.val + b.val = z - (t + s) := hab
    calc a.val + t + (b.val + s) = (a.val + b.val) + (t + s) := by abel
      _ = (z - (t + s)) + (t + s) := by rw [hab']
      _ = z := sub_add_cancel z (t + s)

theorem range_of_tilesPair {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) :
    ∀ s k : ℕ, s.Prime → 1 ≤ k →
      cyclotomic (s ^ k) ℤ ∣ mask A →
      (s = p ∧ k ≤ a) ∨ (s = q ∧ k ≤ b) ∨ (s = r ∧ k ≤ c) :=
  fun s k hs hk hdvd =>
    prime_pow_dvd_mask_of_tiles hp hq hr hpq hpr hqr
      (tiles_of_tilesPair h) hs hk hdvd

/-- **硬核**：LL splitting 机制真正需要补的单一精确 `Prop`：
门槛 `p^(a-1) q^(b-1) < r` 下、三素数都整除铺砌两边基数时
mask (T2) 成立。纸面证明即 LL §4–§6（fiber splitting +
uniform parity Prop. 6.1 + slab reduction Thm. 5.1 + plane
bound），本文件不冒充完成；其余情形（子群约化）全部在此归纳
中真证明。 -/
def SplittingHardCore : Prop :=
  ∀ (p q r a b c : ℕ) [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < a → 0 < b → 0 < c →
    p ^ (a - 1) * q ^ (b - 1) < r →
    ∀ A B : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
      TilesPair A B →
      p ∣ A.card → q ∣ A.card → r ∣ A.card →
      p ∣ B.card → q ∣ B.card → r ∣ B.card →
      MaskT2Three p q r A

/-- **统一归纳**：门槛下铺砌 ⇒ mask (T2)，除硬核情形外全部
真证明。指数至多一个非零时平凡；恰一个为零时 Sands 子群
引理；三指数皆正时膨胀+子群约化消去「某素数不整除一边
基数」；剩余即硬核假设。 -/
theorem maskT2Three_of_tiles_induction {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ n a b c : ℕ, a + b + c = n →
      p ^ (a - 1) * q ^ (b - 1) < r →
      (∀ a' b' c' : ℕ, a' ≤ a → b' ≤ b → c' ≤ c →
        0 < a' → 0 < b' → 0 < c' →
        ∀ A B : Finset (ZMod (p ^ a' * q ^ b' * r ^ c')),
          TilesPair A B →
          p ∣ A.card → q ∣ A.card → r ∣ A.card →
          p ∣ B.card → q ∣ B.card → r ∣ B.card →
          MaskT2Three p q r A) →
      ∀ A : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
        ReflectDigit.Tiles A → MaskT2Three p q r A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro a b c hn hthr hhard A hTiles
    classical
    have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
        (pow_pos hr.pos c)
    haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
    obtain ⟨B, hAB⟩ := exists_tilesPair_of_tiles hTiles
    have hrangeA := range_of_tilesPair hp hq hr hpq hpr hqr hAB
    -- 归纳假设的便捷形式
    have apply_IH : ∀ {a' b' c' : ℕ}, a' ≤ a → b' ≤ b → c' ≤ c →
        a' + b' + c' < a + b + c →
        ∀ A' : Finset (ZMod (p ^ a' * q ^ b' * r ^ c')),
          ReflectDigit.Tiles A' → MaskT2Three p q r A' := by
      intro a' b' c' ha' hb' hc' hsum A' hTiles'
      apply IH (a' + b' + c') (by omega) a' b' c' rfl
      · exact lt_of_le_of_lt
          (Nat.mul_le_mul
            (Nat.pow_le_pow_right hp.pos (Nat.sub_le_sub_right ha' 1))
            (Nat.pow_le_pow_right hq.pos (Nat.sub_le_sub_right hb' 1)))
          hthr
      · intro a'' b'' c'' ha'' hb'' hc'' ha0 hb0 hc0
        exact hhard a'' b'' c'' (le_trans ha'' ha') (le_trans hb'' hb')
          (le_trans hc'' hc') ha0 hb0 hc0
      · exact hTiles'
    -- 除法约化（三轴）：`A₀ ⊂ ℓZ` 时由归纳+除法转移得 (T2)
    have div_fst {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ a → TilesPair A₀ B₀ →
        (∀ x ∈ A₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (p : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro ha hA₀B₀ hsub
      have hpM : p ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / p) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hpM) hp.pos).ne'⟩
      have hA₀eq : (dividedSet (ℓ := p) A₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := p)) = A₀ :=
        image_embedDiv_dividedSet hp.pos hMpos hpM hsub
      have hS_tilesPair : TilesPair (dividedSet (ℓ := p) A₀)
          (fiberSet (ℓ := p) B₀ 0) :=
        tilesPair_symm (tilesPair_fiberSet hp.pos hMpos hpM
          (tilesPair_symm hA₀B₀) hA₀eq 0)
      have hdivEq : (p ^ a * q ^ b * r ^ c) / p
          = p ^ (a - 1) * q ^ b * r ^ c := div_modulus_fst hp.pos ha
      have hT2S : MaskT2Three p q r (dividedSet (ℓ := p) A₀) :=
        (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH (by omega) le_rfl le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq hS_tilesPair)))
      have hS_ne : (dividedSet (ℓ := p) A₀).Nonempty :=
        nonempty_of_tilesPair hS_tilesPair
      have hres := maskT2Three_image_embedDiv_fst hp hq hr hpq hpr hqr ha
        hS_ne hT2S (hA₀eq.symm ▸ range_of_tilesPair hp hq hr hpq hpr hqr hA₀B₀)
      rwa [hA₀eq] at hres
    have div_snd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ b → TilesPair A₀ B₀ →
        (∀ x ∈ A₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (q : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hb hA₀B₀ hsub
      have hqM : q ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : b ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / q) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hqM) hq.pos).ne'⟩
      have hA₀eq : (dividedSet (ℓ := q) A₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := q)) = A₀ :=
        image_embedDiv_dividedSet hq.pos hMpos hqM hsub
      have hS_tilesPair : TilesPair (dividedSet (ℓ := q) A₀)
          (fiberSet (ℓ := q) B₀ 0) :=
        tilesPair_symm (tilesPair_fiberSet hq.pos hMpos hqM
          (tilesPair_symm hA₀B₀) hA₀eq 0)
      have hdivEq : (p ^ a * q ^ b * r ^ c) / q
          = p ^ a * q ^ (b - 1) * r ^ c := div_modulus_snd hq.pos hb
      have hT2S : MaskT2Three p q r (dividedSet (ℓ := q) A₀) :=
        (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl (by omega) le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq hS_tilesPair)))
      have hS_ne : (dividedSet (ℓ := q) A₀).Nonempty :=
        nonempty_of_tilesPair hS_tilesPair
      have hres := maskT2Three_image_embedDiv_snd hp hq hr hpq hpr hqr hb
        hS_ne hT2S (hA₀eq.symm ▸ range_of_tilesPair hp hq hr hpq hpr hqr hA₀B₀)
      rwa [hA₀eq] at hres
    have div_thd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ c → TilesPair A₀ B₀ →
        (∀ x ∈ A₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (r : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hc hA₀B₀ hsub
      have hrM : r ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_right (dvd_pow_self r (by omega : c ≠ 0)) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / r) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hrM) hr.pos).ne'⟩
      have hA₀eq : (dividedSet (ℓ := r) A₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := r)) = A₀ :=
        image_embedDiv_dividedSet hr.pos hMpos hrM hsub
      have hS_tilesPair : TilesPair (dividedSet (ℓ := r) A₀)
          (fiberSet (ℓ := r) B₀ 0) :=
        tilesPair_symm (tilesPair_fiberSet hr.pos hMpos hrM
          (tilesPair_symm hA₀B₀) hA₀eq 0)
      have hdivEq : (p ^ a * q ^ b * r ^ c) / r
          = p ^ a * q ^ b * r ^ (c - 1) := div_modulus_thd hr.pos hc
      have hT2S : MaskT2Three p q r (dividedSet (ℓ := r) A₀) :=
        (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl le_rfl (by omega) (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq hS_tilesPair)))
      have hS_ne : (dividedSet (ℓ := r) A₀).Nonempty :=
        nonempty_of_tilesPair hS_tilesPair
      have hres := maskT2Three_image_embedDiv_thd hp hq hr hpq hpr hqr hc
        hS_ne hT2S (hA₀eq.symm ▸ range_of_tilesPair hp hq hr hpq hpr hqr hA₀B₀)
      rwa [hA₀eq] at hres
    -- 纤维约化（三轴）：`B₀ ⊂ ℓZ` 时由归纳+纤维转移得 (T2)
    have fiber_fst {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ a → TilesPair A₀ B₀ →
        (∀ x ∈ B₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (p : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro ha hA₀B₀ hsub
      have hpM : p ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / p) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hpM) hp.pos).ne'⟩
      have hB₀eq : (dividedSet (ℓ := p) B₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := p)) = B₀ :=
        image_embedDiv_dividedSet hp.pos hMpos hpM hsub
      have hdivEq : (p ^ a * q ^ b * r ^ c) / p
          = p ^ (a - 1) * q ^ b * r ^ c := div_modulus_fst hp.pos ha
      have hT2fiber : ∀ i : ℕ, i < p →
          MaskT2Three p q r (fiberSet (ℓ := p) A₀ i) := by
        intro i _
        have htiles_i : TilesPair (fiberSet (ℓ := p) A₀ i)
            (dividedSet (ℓ := p) B₀) :=
          tilesPair_fiberSet hp.pos hMpos hpM hA₀B₀ hB₀eq i
        exact (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH (by omega) le_rfl le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq htiles_i)))
      exact maskT2Three_fiber_fst hp hq hr hpq hpr hqr ha hA₀B₀ hB₀eq
        hT2fiber
    have fiber_snd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ b → TilesPair A₀ B₀ →
        (∀ x ∈ B₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (q : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hb hA₀B₀ hsub
      have hqM : q ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : b ≠ 0)) _) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / q) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hqM) hq.pos).ne'⟩
      have hB₀eq : (dividedSet (ℓ := q) B₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := q)) = B₀ :=
        image_embedDiv_dividedSet hq.pos hMpos hqM hsub
      have hdivEq : (p ^ a * q ^ b * r ^ c) / q
          = p ^ a * q ^ (b - 1) * r ^ c := div_modulus_snd hq.pos hb
      have hT2fiber : ∀ i : ℕ, i < q →
          MaskT2Three p q r (fiberSet (ℓ := q) A₀ i) := by
        intro i _
        have htiles_i : TilesPair (fiberSet (ℓ := q) A₀ i)
            (dividedSet (ℓ := q) B₀) :=
          tilesPair_fiberSet hq.pos hMpos hqM hA₀B₀ hB₀eq i
        exact (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl (by omega) le_rfl (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq htiles_i)))
      exact maskT2Three_fiber_snd hp hq hr hpq hpr hqr hb hA₀B₀ hB₀eq
        hT2fiber
    have fiber_thd {A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
        1 ≤ c → TilesPair A₀ B₀ →
        (∀ x ∈ B₀, ∃ y : ZMod (p ^ a * q ^ b * r ^ c),
          x = (r : ZMod _) * y) →
        MaskT2Three p q r A₀ := by
      intro hc hA₀B₀ hsub
      have hrM : r ∣ p ^ a * q ^ b * r ^ c :=
        dvd_mul_of_dvd_right (dvd_pow_self r (by omega : c ≠ 0)) _
      haveI : NeZero ((p ^ a * q ^ b * r ^ c) / r) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hMpos hrM) hr.pos).ne'⟩
      have hB₀eq : (dividedSet (ℓ := r) B₀).image
            (embedDiv (M := p ^ a * q ^ b * r ^ c) (ℓ := r)) = B₀ :=
        image_embedDiv_dividedSet hr.pos hMpos hrM hsub
      have hdivEq : (p ^ a * q ^ b * r ^ c) / r
          = p ^ a * q ^ b * r ^ (c - 1) := div_modulus_thd hr.pos hc
      have hT2fiber : ∀ i : ℕ, i < r →
          MaskT2Three p q r (fiberSet (ℓ := r) A₀ i) := by
        intro i _
        have htiles_i : TilesPair (fiberSet (ℓ := r) A₀ i)
            (dividedSet (ℓ := r) B₀) :=
          tilesPair_fiberSet hr.pos hMpos hrM hA₀B₀ hB₀eq i
        exact (maskT2Three_castSet hdivEq hp.pos hq.pos hr.pos _).mp
          (apply_IH le_rfl le_rfl (by omega) (by omega) _
            (tiles_of_tilesPair (tilesPair_castSet hdivEq htiles_i)))
      exact maskT2Three_fiber_thd hp hq hr hpq hpr hqr hc hA₀B₀ hB₀eq
        hT2fiber
    -- 平移归一化：可设 `0 ∈ A₀ ∩ B₀`，(T2) 平移不变
    have translate : ∃ A₀ B₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
        TilesPair A₀ B₀ ∧ 0 ∈ A₀ ∧ 0 ∈ B₀ ∧
        (MaskT2Three p q r A₀ → MaskT2Three p q r A) := by
      obtain ⟨a₀, ha₀⟩ := nonempty_of_tilesPair hAB
      obtain ⟨b₀, hb₀⟩ := nonempty_of_tilesPair (tilesPair_symm hAB)
      refine ⟨A.image (fun x => x + -a₀), B.image (fun x => x + -b₀),
        tilesPair_image_add hAB (-a₀) (-b₀),
        Finset.mem_image.mpr ⟨a₀, ha₀, by simp⟩,
        Finset.mem_image.mpr ⟨b₀, hb₀, by simp⟩, ?_⟩
      intro hT2
      have heq : (A.image (fun x => x + -a₀)).image (fun x => x + a₀)
          = A := by
        rw [Finset.image_image]
        have hfun : (fun x => x + a₀) ∘ (fun x => x + -a₀) = id := by
          funext x
          simp [add_assoc]
        rw [hfun, Finset.image_id]
      have hres := maskT2Three_image_add hp hq hr hpq hpr hqr a₀ hT2
        (by rw [heq]; exact hrangeA)
      rwa [heq] at hres
    -- 情形分析
    rcases Nat.eq_zero_or_pos a with ha0 | ha
    · rcases Nat.eq_zero_or_pos b with hb0 | hb
      · -- a = b = 0：只有 r 轴
        intro α β γ hα hβ hγ hpos
        have hα0 : α = 0 := by
          by_contra hne
          rcases hα with h0 | hdvd
          · exact hne h0
          · rcases hrangeA p α hp (by omega) hdvd with
              ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
            · omega
            · exact absurd heq hpq
            · exact absurd heq hpr
        have hβ0 : β = 0 := by
          by_contra hne
          rcases hβ with h0 | hdvd
          · exact hne h0
          · rcases hrangeA q β hq (by omega) hdvd with
              ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
            · exact absurd heq (Ne.symm hpq)
            · omega
            · exact absurd heq hqr
        have hγdvd : cyclotomic (r ^ γ) ℤ ∣ mask A := by
          rcases hγ with h0 | hdvd
          · omega
          · exact hdvd
        simpa [hα0, hβ0] using hγdvd
      · rcases Nat.eq_zero_or_pos c with hc0 | hc
        · -- a = c = 0：只有 q 轴
          intro α β γ hα hβ hγ hpos
          have hα0 : α = 0 := by
            by_contra hne
            rcases hα with h0 | hdvd
            · exact hne h0
            · rcases hrangeA p α hp (by omega) hdvd with
                ⟨-, hle⟩ | ⟨heq, -⟩ | ⟨heq, -⟩
              · omega
              · exact absurd heq hpq
              · exact absurd heq hpr
          have hγ0 : γ = 0 := by
            by_contra hne
            rcases hγ with h0 | hdvd
            · exact hne h0
            · rcases hrangeA r γ hr (by omega) hdvd with
                ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
              · exact absurd heq (Ne.symm hpr)
              · exact absurd heq (Ne.symm hqr)
              · omega
          have hβdvd : cyclotomic (q ^ β) ℤ ∣ mask A := by
            rcases hβ with h0 | hdvd
            · omega
            · exact hdvd
          simpa [hα0, hγ0] using hβdvd
        · -- a = 0, b c > 0：Sands (q, r)
          obtain ⟨A₀, B₀, hA₀B₀, h0A₀, h0B₀, hback⟩ := translate
          have hMdvd : p ^ a * q ^ b * r ^ c ∣ q ^ b * r ^ c := by
            rw [ha0]
            simp
          rcases sands_two_prime hq hr hqr hMpos hMdvd hA₀B₀ h0A₀ h0B₀ with
            h | h | h | h
          · exact hback (div_snd hb hA₀B₀ h)
          · exact hback (div_thd hc hA₀B₀ h)
          · exact hback (fiber_snd hb hA₀B₀ h)
          · exact hback (fiber_thd hc hA₀B₀ h)
    · rcases Nat.eq_zero_or_pos b with hb0 | hb
      · rcases Nat.eq_zero_or_pos c with hc0 | hc
        · -- b = c = 0：只有 p 轴
          intro α β γ hα hβ hγ hpos
          have hβ0 : β = 0 := by
            by_contra hne
            rcases hβ with h0 | hdvd
            · exact hne h0
            · rcases hrangeA q β hq (by omega) hdvd with
                ⟨heq, -⟩ | ⟨-, hle⟩ | ⟨heq, -⟩
              · exact absurd heq (Ne.symm hpq)
              · omega
              · exact absurd heq hqr
          have hγ0 : γ = 0 := by
            by_contra hne
            rcases hγ with h0 | hdvd
            · exact hne h0
            · rcases hrangeA r γ hr (by omega) hdvd with
                ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hle⟩
              · exact absurd heq (Ne.symm hpr)
              · exact absurd heq (Ne.symm hqr)
              · omega
          have hαdvd : cyclotomic (p ^ α) ℤ ∣ mask A := by
            rcases hα with h0 | hdvd
            · omega
            · exact hdvd
          simpa [hβ0, hγ0] using hαdvd
        · -- b = 0, a c > 0：Sands (p, r)
          obtain ⟨A₀, B₀, hA₀B₀, h0A₀, h0B₀, hback⟩ := translate
          have hMdvd : p ^ a * q ^ b * r ^ c ∣ p ^ a * r ^ c := by
            rw [hb0]
            simp [mul_assoc]
          rcases sands_two_prime hp hr hpr hMpos hMdvd hA₀B₀ h0A₀ h0B₀ with
            h | h | h | h
          · exact hback (div_fst ha hA₀B₀ h)
          · exact hback (div_thd hc hA₀B₀ h)
          · exact hback (fiber_fst ha hA₀B₀ h)
          · exact hback (fiber_thd hc hA₀B₀ h)
      · rcases Nat.eq_zero_or_pos c with hc0 | hc
        · -- c = 0, a b > 0：Sands (p, q)（CM B2 本体）
          obtain ⟨A₀, B₀, hA₀B₀, h0A₀, h0B₀, hback⟩ := translate
          have hMdvd : p ^ a * q ^ b * r ^ c ∣ p ^ a * q ^ b := by
            rw [hc0]
            simp
          rcases sands_two_prime hp hq hpq hMpos hMdvd hA₀B₀ h0A₀ h0B₀ with
            h | h | h | h
          · exact hback (div_fst ha hA₀B₀ h)
          · exact hback (div_snd hb hA₀B₀ h)
          · exact hback (fiber_fst ha hA₀B₀ h)
          · exact hback (fiber_snd hb hA₀B₀ h)
        · -- a b c > 0：子群约化或硬核
          by_cases hpA : p ∣ A.card
          · by_cases hqA : q ∣ A.card
            · by_cases hrA : r ∣ A.card
              · by_cases hpB : p ∣ B.card
                · by_cases hqB : q ∣ B.card
                  · by_cases hrB : r ∣ B.card
                    · exact hhard a b c le_rfl le_rfl le_rfl ha hb hc
                        A B hAB hpA hqA hrA hpB hqB hrB
                    · obtain ⟨hdil, -⟩ :=
                        tilesPair_image_dilate_of_prime_not_dvd_card
                          (tilesPair_symm hAB) hr hrB
                      apply fiber_thd hc (tilesPair_symm hdil)
                      intro x hx
                      obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hx
                      exact ⟨b₀, nsmul_eq_mul _ b₀⟩
                  · obtain ⟨hdil, -⟩ :=
                      tilesPair_image_dilate_of_prime_not_dvd_card
                        (tilesPair_symm hAB) hq hqB
                    apply fiber_snd hb (tilesPair_symm hdil)
                    intro x hx
                    obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hx
                    exact ⟨b₀, nsmul_eq_mul _ b₀⟩
                · obtain ⟨hdil, -⟩ :=
                    tilesPair_image_dilate_of_prime_not_dvd_card
                      (tilesPair_symm hAB) hp hpB
                  apply fiber_fst ha (tilesPair_symm hdil)
                  intro x hx
                  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hx
                  exact ⟨b₀, nsmul_eq_mul _ b₀⟩
              · obtain ⟨hdil, hinj⟩ :=
                  tilesPair_image_dilate_of_prime_not_dvd_card hAB hr hrA
                apply maskT2Three_of_image_dilate_thd hp hq hr hpq hpr hqr
                  _ hinj hrA hrangeA
                apply div_thd hc hdil
                intro x hx
                obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hx
                exact ⟨a₀, nsmul_eq_mul _ a₀⟩
            · obtain ⟨hdil, hinj⟩ :=
                tilesPair_image_dilate_of_prime_not_dvd_card hAB hq hqA
              apply maskT2Three_of_image_dilate_snd hp hq hr hpq hpr hqr
                _ hinj hqA hrangeA
              apply div_snd hb hdil
              intro x hx
              obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hx
              exact ⟨a₀, nsmul_eq_mul _ a₀⟩
          · obtain ⟨hdil, hinj⟩ :=
              tilesPair_image_dilate_of_prime_not_dvd_card hAB hp hpA
            apply maskT2Three_of_image_dilate_fst hp hq hr hpq hpr hqr
              _ hinj hpA hrangeA
            apply div_fst ha hdil
            intro x hx
            obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨a₀, nsmul_eq_mul _ a₀⟩

/-! ## 组装：CM B2 关闭、splitting 缩到硬核 -/

/-- **CM B2 两素数 (T2) 必要性已证**：`TwoPrimeT2Necessary`
缺口关闭。取大素数 `r` 使门槛成立、`c = 0` 嵌入三素数
统一归纳（硬核假设因 `c' ≤ 0 < c'` 空真）。 -/
theorem twoPrimeT2Necessary_proved : TwoPrimeT2Necessary := by
  intro p q a b _ _ hp hq hpq A hTiles
  classical
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes
    (max (p ^ (a - 1) * q ^ (b - 1)) (max p q) + 1)
  have hthr : p ^ (a - 1) * q ^ (b - 1) < r := by
    have h1 : p ^ (a - 1) * q ^ (b - 1)
        ≤ max (p ^ (a - 1) * q ^ (b - 1)) (max p q) := le_max_left _ _
    omega
  have hpr : p ≠ r := by
    have h1 : p ≤ max p q := le_max_left _ _
    have h2 : max p q ≤ max (p ^ (a - 1) * q ^ (b - 1)) (max p q) :=
      le_max_right _ _
    omega
  have hqr : q ≠ r := by
    have h1 : q ≤ max p q := le_max_right _ _
    have h2 : max p q ≤ max (p ^ (a - 1) * q ^ (b - 1)) (max p q) :=
      le_max_right _ _
    omega
  have hcast : p ^ a * q ^ b = p ^ a * q ^ b * r ^ 0 := by simp
  have hMpos : 0 < p ^ a * q ^ b :=
    Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  haveI : NeZero (p ^ a * q ^ b) := ⟨hMpos.ne'⟩
  obtain ⟨B, hAB⟩ := exists_tilesPair_of_tiles hTiles
  have hTiles' : ReflectDigit.Tiles (castSet hcast A) :=
    tiles_of_tilesPair (tilesPair_castSet hcast hAB)
  have hT2 : MaskT2Three p q r (castSet hcast A) :=
    maskT2Three_of_tiles_induction hp hq hr hpq hpr hqr
      (a + b + 0) a b 0 rfl hthr
      (fun a' b' c' _ _ hc' _ _ hc0 => by omega)
      (castSet hcast A) hTiles'
  intro α β hα hβ hpos
  have hα' : α = 0 ∨ cyclotomic (p ^ α) ℤ ∣ mask (castSet hcast A) :=
    hα.imp id (fun hdvd =>
      (cyclotomic_dvd_mask_castSet hcast (pow_pos hp.pos α) A).mpr hdvd)
  have hβ' : β = 0 ∨ cyclotomic (q ^ β) ℤ ∣ mask (castSet hcast A) :=
    hβ.imp id (fun hdvd =>
      (cyclotomic_dvd_mask_castSet hcast (pow_pos hq.pos β) A).mpr hdvd)
  have hdvd' := hT2 α β 0 hα' hβ' (Or.inl rfl) (by omega)
  have hdvd := (cyclotomic_dvd_mask_castSet hcast
    (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β))
      (pow_pos hr.pos 0)) A).mp hdvd'
  simpa using hdvd

/-- **splitting 缩到硬核**：`SplittingHardCore` ⇒
`SplittingCore`（约数 (T2) 输入甚至不需要：子群约化路线
更强）。 -/
theorem splittingCore_of_hardCore (hhard : SplittingHardCore) :
    SplittingCore := by
  intro p q r a b c _ _ _ hp hq hr hpq hqr ha hb hc hthr _hdiv
    X _hX hTiles
  classical
  have hpq' : p ≠ q := ne_of_lt hpq
  have hpr' : p ≠ r := ne_of_lt (hpq.trans hqr)
  have hqr' : q ≠ r := ne_of_lt hqr
  have hTilesA : ReflectDigit.Tiles
      (cyclicRep hp hq hr hpq' hpr' hqr' X) :=
    (tiles_cyclicRep_iff hp hq hr hpq' hpr' hqr' X).mp hTiles
  have hT2 : MaskT2Three p q r (cyclicRep hp hq hr hpq' hpr' hqr' X) :=
    maskT2Three_of_tiles_induction hp hq hr hpq' hpr' hqr'
      (a + b + c) a b c rfl hthr
      (by
        intro a' b' c' ha' hb' hc' ha0 hb0 hc0 A' B' hA'B'
          hpA hqA hrA hpB hqB hrB
        exact hhard p q r a' b' c' hp hq hr hpq hqr ha0 hb0 hc0
          (lt_of_le_of_lt
            (Nat.mul_le_mul
              (Nat.pow_le_pow_right hp.pos (Nat.sub_le_sub_right ha' 1))
              (Nat.pow_le_pow_right hq.pos (Nat.sub_le_sub_right hb' 1)))
            hthr)
          A' B' hA'B' hpA hqA hrA hpB hqB hrB)
      _ hTilesA
  exact (maskT2Three_cyclicRep_iff_finiteT2' hp hq hr hpq' hpr' hqr'
    hTiles).mp hT2

/-- **反向只剩单一精确 `Prop`**：硬核 ⇒
`ThresholdTilingSpectral`（CM B2 已无条件供给）。 -/
theorem thresholdTilingSpectral_of_hardCore
    (hhard : SplittingHardCore) : ThresholdTilingSpectral :=
  thresholdTilingSpectral_of_splittingCore_and_B2
    (splittingCore_of_hardCore hhard) twoPrimeT2Necessary_proved

/-- 硬核情形的指数自动 `≥ 2`（三素数都整除两边基数 ⇒
`p² ∣ p^a q^b r^c` 且 `p ∤ q^b r^c`）：硬核确实比
`SplittingCore` 原签名窄。 -/
theorem hardCore_exponents_ge_two {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hAB : TilesPair A B)
    (hpA : p ∣ A.card) (hqA : q ∣ A.card) (hrA : r ∣ A.card)
    (hpB : p ∣ B.card) (hqB : q ∣ B.card) (hrB : r ∣ B.card) :
    2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  have hcard : A.card * B.card = p ^ a * q ^ b * r ^ c := by
    have := card_mul_of_tilesPair hAB
    rwa [ZMod.card (p ^ a * q ^ b * r ^ c)] at this
  have key : ∀ (s : ℕ) (e : ℕ), s.Prime → 0 < e →
      s ∣ A.card → s ∣ B.card → s ^ 2 ∣ p ^ a * q ^ b * r ^ c := by
    intro s e hs he hsA hsB
    have h : s ^ 2 ∣ A.card * B.card := by
      obtain ⟨x, hx⟩ := hsA
      obtain ⟨y, hy⟩ := hsB
      exact ⟨x * y, by rw [hx, hy]; ring⟩
    rwa [hcard] at h
  have ge_two : ∀ (s e t : ℕ), s.Prime → 0 < e →
      s ^ 2 ∣ s ^ e * t → Nat.Coprime (s ^ 2) t → 2 ≤ e := by
    intro s e t hs he hdvd hcop
    have hdvd' : s ^ 2 ∣ s ^ e :=
      hcop.dvd_of_dvd_mul_right hdvd
    by_contra hlt
    have he1 : e = 1 := by omega
    subst he1
    have hle : s ^ 2 ≤ s ^ 1 :=
      Nat.le_of_dvd (pow_pos hs.pos 1) hdvd'
    have hs2 := hs.two_le
    nlinarith [hle, hs2]
  refine ⟨?_, ?_, ?_⟩
  · apply ge_two p a (q ^ b * r ^ c) hp ha
    · have h := key p a hp ha hpA hpB
      rwa [mul_assoc] at h
    · exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right b
          (Nat.Coprime.pow_left 2
            ((Nat.coprime_primes hp hq).mpr hpq)))
        (Nat.Coprime.pow_right c
          (Nat.Coprime.pow_left 2
            ((Nat.coprime_primes hp hr).mpr hpr)))
  · apply ge_two q b (p ^ a * r ^ c) hq hb
    · have h := key q b hq hb hqA hqB
      have heq : p ^ a * q ^ b * r ^ c = q ^ b * (p ^ a * r ^ c) := by
        ring
      rwa [heq] at h
    · exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right a
          (Nat.Coprime.pow_left 2
            ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))))
        (Nat.Coprime.pow_right c
          (Nat.Coprime.pow_left 2
            ((Nat.coprime_primes hq hr).mpr hqr)))
  · apply ge_two r c (p ^ a * q ^ b) hr hc
    · have h := key r c hr hc hrA hrB
      have heq : p ^ a * q ^ b * r ^ c = r ^ c * (p ^ a * q ^ b) := by
        ring
      rwa [heq] at h
    · exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right a
          (Nat.Coprime.pow_left 2
            ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))))
        (Nat.Coprime.pow_right b
          (Nat.Coprime.pow_left 2
            ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr))))

end PaqBRC.ReverseV7

#check @PaqBRC.ReverseV7.twoPrimeT2Necessary_proved
#check @PaqBRC.ReverseV7.splittingCore_of_hardCore
#check @PaqBRC.ReverseV7.thresholdTilingSpectral_of_hardCore
#check @PaqBRC.ReverseV7.SplittingHardCore
#check @PaqBRC.ReverseV7.maskT2Three_of_tiles_induction
#check @PaqBRC.ReverseV7.sands_two_prime
#check @PaqBRC.ReverseV7.tilesPair_image_dilate_of_coprime_card
#check @PaqBRC.ReverseV7.pureLevelsMask_partition

#print axioms PaqBRC.ReverseV7.twoPrimeT2Necessary_proved
#print axioms PaqBRC.ReverseV7.splittingCore_of_hardCore
#print axioms PaqBRC.ReverseV7.thresholdTilingSpectral_of_hardCore
#print axioms PaqBRC.ReverseV7.maskT2Three_of_tiles_induction
#print axioms PaqBRC.ReverseV7.sands_two_prime
#print axioms PaqBRC.ReverseV7.hardCore_exponents_ge_two
