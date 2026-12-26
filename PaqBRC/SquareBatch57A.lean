module

public import PaqBRC.SquareBatch56A
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# 三平方 batch57 项 57A：六根分类（Poonen–Rubinstein 长度 ≤ 6）

派单：batch57（对方 commit `1313739`，基线 batch56 `afc98d2`）57A。
本文件按派单给出的初等分圆论证独立形式化六元消失多重集分类，
不复制外部代码。Bell arXiv:2611.00307v1 §10 的 case 记号在本次
抓取中未能核到原文（HTML 抓取无可读文本），故不用其 kind 名，
改用描述性命名（对径对 / 三角形 / 五边形 / exotic 替换），
不臆测原文记号。

## 论证骨架（与派单路线一致，形式化时等价改写）

最小消失多重集归一化（含 1）后，取最小公共阶 `M` 与本原根 `ζ`，
计数 `c_e`。对素数 `s ∣ M`、`M = s·m`，按 `e mod s` 分组，
类系数 `A_r = ∑_{e≡r (s)} c_e (ζ^s)^{e/s}`，多项式
`A(X) = ∑_{r<s} A_r X^r`。对 `η_t = ζ^{1+mt}` 有 `η_t^s = ζ^s`
且 `A(η_t) = ∑_e c_e η_t^e`；`η_t` 本原时右端为 0
（有理系数多项式在一切本原 `M` 次根处消失，经分圆多项式整除）。
`s ∣ m` 时 `s` 个 `η_t` 全本原，`deg A < s` 迫使 `A = 0`；
`s ∤ m` 时恰一个 `η_t` 非本原（记 `α`），其余 `s−1` 个是
`(X^s−ζ^s)/(X−α)` 的根，迫使 `A_r = A_{s−1} α^{s−1−r}`。
这正是派单相对次数论证的根计数等价形（相对次数 `s` / `s−1`
在此以本原根个数出现），未假设分类本身。

由此：`M` 无平方因子（否则每类单独消失，与最小性/最小阶矛盾）；
`s ∣ M` 且 `s >` 长度时有空类，迫使每类消失，同样矛盾；
故 `M` 的素因子 ⊆ {2,3,5}，`M ∣ 30`。`5 ∣ M` 时五类皆非空，
长度 5 得五边形、长度 6 得 exotic（一五边形根换成两本原六次根）；
`5 ∤ M` 时根皆为六次根，符号类计数得对径对或三角形。
任意长度 6 由最小子多重集分解得 2+2+2 / 3+3 / exotic。

下游（Bell Thm 10.7 排除、10.11 二分、10.13 一致标记、
10.14 补集证书、Odd23 基数 6 无条件替换）不在本文件冒充闭合：
分类只控制消失模式，伙伴周期性分类仍需 Bell 已发表论证；
与 56A 接收器的接口在文件末尾以条件形登记。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch57A

open Finset Polynomial

/-! ## §0 模式定义 -/

/-- 本原三次根 `ω = (-1 + √3 i)/2`。 -/
noncomputable def ω3 : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

theorem ω3_sq_add : ω3 ^ 2 + ω3 + 1 = 0 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold ω3
  field_simp
  linear_combination (-1 : ℂ) * h3 + ((Real.sqrt 3 : ℂ) ^ 2) * Complex.I_sq

theorem one_add_ω3_add_sq : 1 + ω3 + ω3 ^ 2 = 0 := by
  linear_combination ω3_sq_add

theorem ω3_ne_zero : ω3 ≠ 0 := by
  intro h
  have h2 := ω3_sq_add
  rw [h] at h2
  norm_num at h2

theorem ω3_ne_one : ω3 ≠ 1 := by
  intro h
  have h2 := ω3_sq_add
  rw [h] at h2
  norm_num at h2

theorem ω3_pow_three : ω3 ^ 3 = 1 := by
  have h : (ω3 - 1) * (ω3 ^ 2 + ω3 + 1) = ω3 ^ 3 - 1 := by ring
  rw [ω3_sq_add, mul_zero] at h
  exact sub_eq_zero.mp h.symm

theorem ω3_im : ω3.im = Real.sqrt 3 / 2 := by
  simp [ω3]

theorem ω3_sq_im : (ω3 ^ 2).im = -Real.sqrt 3 / 2 := by
  have h : ω3 ^ 2 = -1 - ω3 := by linear_combination ω3_sq_add
  rw [h]
  simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, ω3_im]
  ring

/-- 对径对模式 `{a, -a}`。 -/
def IsPairPattern (S : Multiset ℂ) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ S = {a, -a}

/-- 三角形模式 `{a, aθ, aθ²}`，`θ² + θ + 1 = 0`（本原三次根）。 -/
def IsTrianglePattern (S : Multiset ℂ) : Prop :=
  ∃ a θ : ℂ, a ≠ 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ S = {a, a * θ, a * θ ^ 2}

/-- 五边形模式：`θ` 本原五次根（`θ⁵=1, θ≠1`）。 -/
def IsPentagonPattern (S : Multiset ℂ) : Prop :=
  ∃ a θ : ℂ, a ≠ 0 ∧ θ ^ 5 = 1 ∧ θ ≠ 1 ∧
    S = {a, a * θ, a * θ ^ 2, a * θ ^ 3, a * θ ^ 4}

/-- Exotic 模式：一五边形根 `a` 被两本原六次根
`a·(-ω²) = a e^{iπ/3}`、`a·(-ω) = a e^{-iπ/3}` 替换。 -/
def IsExoticPattern (S : Multiset ℂ) : Prop :=
  ∃ a θ : ℂ, a ≠ 0 ∧ θ ^ 5 = 1 ∧ θ ≠ 1 ∧
    S = {a * θ, a * θ ^ 2, a * θ ^ 3, a * θ ^ 4,
      a * (-ω3 ^ 2), a * (-ω3)}

/-- 最小消失：非空、和为零、无真非空消失子多重集。 -/
def MinimalVanishing (S : Multiset ℂ) : Prop :=
  S ≠ 0 ∧ S.sum = 0 ∧
    ∀ T : Multiset ℂ, T ≤ S → T ≠ 0 → T.sum = 0 → T = S

/-- 每个元素都是单位根。 -/
def AllRootsOfUnity (S : Multiset ℂ) : Prop :=
  ∀ z ∈ S, ∃ n : ℕ, n ≠ 0 ∧ z ^ n = 1

/-! ## §1 多重集基本引理 -/

lemma multiset_sum_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Multiset ℂ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.sum_add, ih]

lemma multiset_card_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Multiset ℂ) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.card_add, ih]

lemma multiset_count_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Multiset ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).count x = ∑ i ∈ s, (f i).count x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp [Finset.sum_insert ha, Multiset.count_add, ih]

/-- 显式互异元列表含于 `S` 且基数相等 ⇒ `S` 等于该列表。 -/
lemma multiset_sum_nsmul (n : ℕ) (T : Multiset ℂ) :
    (n • T).sum = n • T.sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Multiset.sum_add, ih, succ_nsmul]

lemma eq_of_nodup_le_card {S L : Multiset ℂ} (hL : L.Nodup)
    (hmem : ∀ x ∈ L, x ∈ S) (hcard : S.card ≤ L.card) : S = L := by
  apply Eq.symm
  apply Multiset.eq_of_le_of_card_le _ hcard
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ L
  · rw [Multiset.count_eq_one_of_mem hL hx]
    exact Multiset.count_pos.mpr (hmem x hx)
  · rw [Multiset.count_eq_zero.mpr hx]
    exact Nat.zero_le _

/-! ## §2 类系数与 Mann 刚性 -/

/-- 按指数模 `s` 分组的类系数
`A_r = ∑_{e≡r (mod s)} c_e (ζ^s)^{e/s}`。 -/
noncomputable def classCoeff (ζ : ℂ) (c : ℕ → ℕ) (M s r : ℕ) : ℂ :=
  ∑ e ∈ (range M).filter (fun e => e % s = r), (c e : ℂ) * (ζ ^ s) ^ (e / s)

/-- 类多项式 `A(X) = ∑_{r<s} A_r X^r`。 -/
noncomputable def classPoly (ζ : ℂ) (c : ℕ → ℕ) (M s : ℕ) : ℂ[X] :=
  ∑ r ∈ range s, monomial r (classCoeff ζ c M s r)

lemma coeff_classPoly {ζ : ℂ} {c : ℕ → ℕ} {M s r : ℕ} (hr : r < s) :
    (classPoly ζ c M s).coeff r = classCoeff ζ c M s r := by
  simp [classPoly, finsetSum_coeff, coeff_monomial, hr]

lemma coeff_classPoly_of_ge {ζ : ℂ} {c : ℕ → ℕ} {M s n : ℕ}
    (hn : s ≤ n) : (classPoly ζ c M s).coeff n = 0 := by
  rw [classPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro r hr
  rw [mem_range] at hr
  rw [coeff_monomial]
  exact if_neg (by omega)

lemma natDegree_classPoly_lt {ζ : ℂ} {c : ℕ → ℕ} {M s : ℕ}
    (hs : 0 < s) : (classPoly ζ c M s).natDegree < s := by
  have h := (natDegree_le_iff_coeff_eq_zero
    (p := classPoly ζ c M s) (n := s - 1)).mpr
    (fun n hn => coeff_classPoly_of_ge (by omega))
  omega

/-- `η^s = ζ^s` 时 `A(η) = ∑_e c_e η^e`。 -/
lemma eval_classPoly {ζ η : ℂ} {c : ℕ → ℕ} {M s : ℕ} (hs : 0 < s)
    (hη : η ^ s = ζ ^ s) :
    (classPoly ζ c M s).eval η = ∑ e ∈ range M, (c e : ℂ) * η ^ e := by
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := range M) (t := range s) (g := fun e => e % s)
    (fun e _ => mem_range.mpr (Nat.mod_lt e hs))
    (f := fun e => (c e : ℂ) * η ^ e)
  rw [← hfiber]
  simp only [classPoly, eval_finsetSum, eval_monomial, classCoeff]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  simp only [mem_filter, mem_range] at he
  have hdecomp : η ^ e = (ζ ^ s) ^ (e / s) * η ^ r := by
    conv_lhs => rw [← Nat.div_add_mod e s]
    rw [pow_add, pow_mul, hη, he.2]
  rw [hdecomp]
  ring

/-- 有理系数计数多项式在一切本原 `M` 次根处消失
（分圆多项式整除）。 -/
lemma eval_count_eq_zero_of_primitive {M : ℕ} {ζ η : ℂ} {c : ℕ → ℕ}
    (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (hsum : ∑ e ∈ range M, (c e : ℂ) * ζ ^ e = 0)
    (hη : IsPrimitiveRoot η M) :
    ∑ e ∈ range M, (c e : ℂ) * η ^ e = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  let P : ℚ[X] := ∑ e ∈ range M, monomial e (c e : ℚ)
  have hevalP : ∀ z : ℂ, (P.map (algebraMap ℚ ℂ)).eval z
      = ∑ e ∈ range M, (c e : ℂ) * z ^ e := by
    intro z
    simp [P]
  have hmin : minpoly ℚ ζ = cyclotomic M ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hM)).symm
  have hdvd : cyclotomic M ℚ ∣ P := by
    rw [← hmin]
    apply minpoly.dvd
    rw [aeval_def, ← eval_map, hevalP]
    exact hsum
  obtain ⟨Q, hQ⟩ := hdvd
  have hηroot : (cyclotomic M ℂ).eval η = 0 :=
    hη.isRoot_cyclotomic hM
  have : (P.map (algebraMap ℚ ℂ)).eval η = 0 := by
    rw [hQ, Polynomial.map_mul, map_cyclotomic, eval_mul, hηroot,
      zero_mul]
  rwa [hevalP] at this

lemma pow_inj_of_le {ζ : ℂ} {M a b : ℕ} (hζ : IsPrimitiveRoot ζ M)
    (hM : 0 < M) (ha : 0 < a) (haM : a ≤ M) (hb : 0 < b)
    (hbM : b ≤ M) (h : ζ ^ a = ζ ^ b) : a = b := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  wlog hab : a ≤ b generalizing a b with H
  · exact (H hb hbM ha haM h.symm (le_of_not_ge hab)).symm
  have hdiff : ζ ^ (b - a) = 1 := by
    have h1 : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hab, mul_one]
      exact h.symm
    exact mul_left_cancel₀ (pow_ne_zero a hζ0) h1
  have hdvd : M ∣ b - a := (hζ.pow_eq_one_iff_dvd (b - a)).mp hdiff
  have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- **Mann 刚性（素数层）**：`s ∣ M` 素数。
`s ∣ M/s` 时每类系数为零；`s ∤ M/s` 时类系数成比例
`A_r = A_{s-1} α^{s-1-r}`（`α^s = ζ^s`，`α ≠ 0`）。 -/
lemma mann_class {M s : ℕ} {ζ : ℂ} {c : ℕ → ℕ}
    (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M) (hs : s.Prime)
    (hsM : s ∣ M)
    (hsum : ∑ e ∈ range M, (c e : ℂ) * ζ ^ e = 0) :
    (s ∣ M / s → ∀ r < s, classCoeff ζ c M s r = 0) ∧
    (¬ s ∣ M / s → ∃ α : ℂ, α ≠ 0 ∧ α ^ s = ζ ^ s ∧
      ∀ r < s, classCoeff ζ c M s r
        = classCoeff ζ c M s (s - 1) * α ^ (s - 1 - r)) := by
  set m := M / s with hm
  have hspos : 0 < s := hs.pos
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hM hsM) hspos
  have hMsm : M = s * m := (Nat.mul_div_cancel' hsM).symm
  have hmsm : m * s = M := by rw [mul_comm]; exact hMsm.symm
  let η : ℕ → ℂ := fun t => ζ ^ (1 + m * t)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  have hηs : ∀ t, (η t) ^ s = ζ ^ s := by
    intro t
    show (ζ ^ (1 + m * t)) ^ s = ζ ^ s
    rw [← pow_mul]
    have hexp : (1 + m * t) * s = s + M * t := by
      rw [← hmsm]; ring
    rw [hexp, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hηne : ∀ t, η t ≠ 0 := fun t => pow_ne_zero _ hζ0
  have hprim_iff : ∀ t, IsPrimitiveRoot (η t) M
      ↔ ¬ s ∣ 1 + m * t ∨ s ∣ m := by
    intro t
    show IsPrimitiveRoot (ζ ^ (1 + m * t)) M ↔ _
    rw [hζ.pow_iff_coprime hM]
    constructor
    · intro hcop
      by_contra hcon
      push Not at hcon
      exact Nat.not_coprime_of_dvd_of_dvd hs.one_lt hcon.1 hsM hcop
    · intro h
      apply Nat.coprime_of_dvd
      intro ℓ hℓ hℓ1 hℓM
      have hℓp : ℓ.Prime := hℓ
      by_cases hℓm : ℓ ∣ m
      · have hℓone : ℓ ∣ 1 := by
          have hd := Nat.dvd_sub hℓ1 (dvd_mul_of_dvd_left hℓm t)
          simpa using hd
        exact hℓp.not_dvd_one hℓone
      · have hℓs : ℓ ∣ s := by
          rw [hMsm] at hℓM
          rcases (hℓp.dvd_mul.mp hℓM) with h1 | h1
          · exact h1
          · exact absurd h1 hℓm
        have hℓeq : ℓ = s :=
          (Nat.prime_dvd_prime_iff_eq hℓp hs).mp hℓs
        rcases h with hnot | hsm
        · exact hnot (hℓeq ▸ hℓ1)
        · exact hℓm (hℓeq ▸ hsm)
  have hevalη : ∀ t, (¬ s ∣ 1 + m * t ∨ s ∣ m) →
      (classPoly ζ c M s).eval (η t) = 0 := by
    intro t ht
    rw [eval_classPoly hspos (hηs t)]
    exact eval_count_eq_zero_of_primitive hζ hM hsum
      ((hprim_iff t).mpr ht)
  have hbound : ∀ t < s, 1 + m * t ≤ M := by
    intro t ht
    have h1 : m * t ≤ m * (s - 1) :=
      Nat.mul_le_mul_left m (by omega)
    have h2 : m * (s - 1) = M - m := by
      rw [Nat.mul_sub, mul_one, hmsm]
    omega
  have hηinj : Set.InjOn η (range s) := by
    intro t ht t' ht' h
    rw [mem_coe, mem_range] at ht ht'
    have hexp : 1 + m * t = 1 + m * t' :=
      pow_inj_of_le hζ hM (by positivity) (hbound t ht)
        (by positivity) (hbound t' ht') h
    have : m * t = m * t' := by omega
    exact Nat.mul_left_cancel hmpos this
  constructor
  · intro hsm r hr
    have hA : classPoly ζ c M s = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
        _ ((range s).image η)
      · intro x hx
        rw [mem_image] at hx
        obtain ⟨t, _, rfl⟩ := hx
        exact hevalη t (Or.inr hsm)
      · rw [card_image_of_injOn hηinj, card_range]
        exact natDegree_classPoly_lt hspos
    have hcoeff : (classPoly ζ c M s).coeff r = classCoeff ζ c M s r :=
      coeff_classPoly hr
    rw [hA] at hcoeff
    simpa using hcoeff.symm
  · intro hsm
    have hm0 : (m : ZMod s) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hsm
    haveI : NeZero s := ⟨hspos.ne'⟩
    haveI : Fact s.Prime := ⟨hs⟩
    set t0 := (-(m : ZMod s)⁻¹).val with ht0def
    have ht0 : t0 < s := ZMod.val_lt _
    have ht0eq : (t0 : ZMod s) = -(m : ZMod s)⁻¹ := by
      simp [ht0def]
    have hdvd0 : s ∣ 1 + m * t0 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ht0eq]
      simp [mul_inv_cancel₀ hm0]
    have huniq : ∀ t < s, s ∣ 1 + m * t → t = t0 := by
      intro t ht hdvd
      have h1 : ((1 + m * t : ℕ) : ZMod s) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have h2 : ((1 + m * t0 : ℕ) : ZMod s) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd0
      push_cast at h1 h2
      have hmt : (m : ZMod s) * (t : ZMod s)
          = (m : ZMod s) * (t0 : ZMod s) := by
        linear_combination h1 - h2
      have hteq : (t : ZMod s) = (t0 : ZMod s) :=
        mul_left_cancel₀ hm0 hmt
      have hval := congrArg ZMod.val hteq
      rwa [ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt ht0]
        at hval
    refine ⟨η t0, hηne t0, hηs t0, ?_⟩
    let P : ℂ[X] := ∑ r ∈ range s, monomial r ((η t0) ^ (s - 1 - r))
    have hcoeffP : ∀ r < s, P.coeff r = (η t0) ^ (s - 1 - r) := by
      intro r hr
      simp [P, finsetSum_coeff, coeff_monomial, hr]
    have hcoeffPge : ∀ n, s ≤ n → P.coeff n = 0 := by
      intro n hn
      rw [show P = ∑ r ∈ range s, monomial r ((η t0) ^ (s - 1 - r))
        from rfl, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro r hr
      rw [mem_range] at hr
      rw [coeff_monomial]
      exact if_neg (by omega)
    set B : ℂ[X] := classPoly ζ c M s
      - C (classCoeff ζ c M s (s - 1)) * P with hBdef
    have hBdeg : B.natDegree < s - 1 := by
      have hle : B.natDegree ≤ s - 2 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        by_cases hns : s ≤ n
        · simp [hBdef, coeff_classPoly_of_ge hns, hcoeffPge n hns]
        · have hn' : n = s - 1 := by omega
          subst hn'
          have hlt : s - 1 < s := by omega
          simp [hBdef, coeff_classPoly hlt, hcoeffP (s - 1) hlt]
      have := hs.two_le
      omega
    have hBeval : ∀ t < s, t ≠ t0 → B.eval (η t) = 0 := by
      intro t ht htne
      have hnot : ¬ s ∣ 1 + m * t :=
        fun hd => htne (huniq t ht hd)
      have hAeval := hevalη t (Or.inl hnot)
      have hPeval : P.eval (η t) = 0 := by
        have hgeom : P.eval (η t) * (η t - η t0)
            = (η t) ^ s - (η t0) ^ s := by
          have hsum_eq : P.eval (η t)
              = ∑ r ∈ range s, (η t) ^ r * (η t0) ^ (s - 1 - r) := by
            simp only [P, eval_finsetSum, eval_monomial]
            apply Finset.sum_congr rfl
            intro r _
            ring
          rw [hsum_eq]
          exact (Commute.all (η t) (η t0)).geom_sum₂_mul s
        rw [hηs t, hηs t0, sub_self] at hgeom
        rcases mul_eq_zero.mp hgeom with h | h
        · exact h
        · exfalso
          apply htne
          apply hηinj (by rw [mem_coe, mem_range]; exact ht)
            (by rw [mem_coe, mem_range]; exact ht0)
          exact sub_eq_zero.mp h
      simp [hBdef, hAeval, hPeval]
    have hB : B = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
        _ (((range s).image η).erase (η t0))
      · intro x hx
        rw [mem_erase] at hx
        obtain ⟨hxne, hximg⟩ := hx
        rw [mem_image] at hximg
        obtain ⟨t, ht, rfl⟩ := hximg
        apply hBeval t (mem_range.mp ht)
        intro hteq
        apply hxne
        rw [hteq]
      · rw [card_erase_of_mem
          (mem_image.mpr ⟨t0, mem_range.mpr ht0, rfl⟩),
          card_image_of_injOn hηinj, card_range]
        exact hBdeg
    intro r hr
    have hcoeff := congrArg (fun Q : ℂ[X] => Q.coeff r) hB
    simp only [hBdef, coeff_sub, coeff_C_mul, coeff_classPoly hr,
      hcoeffP r hr, coeff_zero] at hcoeff
    exact sub_eq_zero.mp hcoeff

/-! ## §3 最小公共阶、计数与类子多重集 -/

lemma exists_minimal_conductor {R : Multiset ℂ}
    (hroot : AllRootsOfUnity R) :
    ∃ M : ℕ, 0 < M ∧ (∀ z ∈ R, z ^ M = 1) ∧
      ∀ M' : ℕ, 0 < M' → (∀ z ∈ R, z ^ M' = 1) → M ≤ M' := by
  have key : ∀ R : Multiset ℂ, AllRootsOfUnity R →
      ∃ M : ℕ, 0 < M ∧ ∀ z ∈ R, z ^ M = 1 := by
    intro R
    induction R using Multiset.induction with
    | empty =>
        intro _
        exact ⟨1, one_pos, by simp⟩
    | cons a s ih =>
        intro hroot
        obtain ⟨n, hn, hna⟩ := hroot a (by simp)
        obtain ⟨M, hM, hMs⟩ := ih
          (fun z hz => hroot z (Multiset.mem_cons_of_mem hz))
        refine ⟨n * M, Nat.mul_pos (Nat.pos_of_ne_zero hn) hM, ?_⟩
        intro z hz
        rw [Multiset.mem_cons] at hz
        rcases hz with rfl | hz
        · rw [pow_mul, hna, one_pow]
        · rw [mul_comm, pow_mul, hMs z hz, one_pow]
  obtain ⟨M0, hM0, hR0⟩ := key R hroot
  classical
  let P : ℕ → Prop := fun M => 0 < M ∧ ∀ z ∈ R, z ^ M = 1
  have hexP : ∃ M, P M := ⟨M0, hM0, hR0⟩
  exact ⟨Nat.find hexP, (Nat.find_spec hexP).1,
    (Nat.find_spec hexP).2,
    fun M' hM' h' => Nat.find_min' hexP ⟨hM', h'⟩⟩

lemma sum_count_pow_card {R : Multiset ℂ} {M : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (hR : ∀ z ∈ R, z ^ M = 1) :
    ∑ e ∈ range M, R.count (ζ ^ e) = R.card := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hsub : R.toFinset ⊆ (range M).image (ζ ^ ·) := by
    intro z hz
    rw [Multiset.mem_toFinset] at hz
    obtain ⟨e, he, hze⟩ := hζ.eq_pow_of_pow_eq_one (hR z hz)
    exact mem_image.mpr ⟨e, mem_range.mpr he, hze⟩
  have hinj : Set.InjOn (ζ ^ ·) (range M) := by
    intro a ha b hb h
    rw [mem_coe, mem_range] at ha hb
    exact hζ.pow_inj ha hb h
  calc ∑ e ∈ range M, R.count (ζ ^ e)
      = ∑ v ∈ (range M).image (ζ ^ ·), R.count v :=
        (Finset.sum_image (f := fun v => R.count v) hinj).symm
    _ = ∑ v ∈ R.toFinset, R.count v := by
        apply (Finset.sum_subset hsub _).symm
        intro v _ hv
        rw [Multiset.mem_toFinset] at hv
        exact Multiset.count_eq_zero.mpr hv
    _ = R.card := Multiset.toFinset_sum_count_eq R

lemma sum_count_pow_sum {R : Multiset ℂ} {M : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (hR : ∀ z ∈ R, z ^ M = 1) :
    ∑ e ∈ range M, (R.count (ζ ^ e) : ℂ) * ζ ^ e = R.sum := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hsub : R.toFinset ⊆ (range M).image (ζ ^ ·) := by
    intro z hz
    rw [Multiset.mem_toFinset] at hz
    obtain ⟨e, he, hze⟩ := hζ.eq_pow_of_pow_eq_one (hR z hz)
    exact mem_image.mpr ⟨e, mem_range.mpr he, hze⟩
  have hinj : Set.InjOn (ζ ^ ·) (range M) := by
    intro a ha b hb h
    rw [mem_coe, mem_range] at ha hb
    exact hζ.pow_inj ha hb h
  have hsum_toFinset : R.sum
      = ∑ v ∈ R.toFinset, (R.count v : ℂ) * v := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq R]
    rw [multiset_sum_finset_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp [multiset_sum_nsmul, nsmul_eq_mul]
  rw [hsum_toFinset]
  calc ∑ e ∈ range M, (R.count (ζ ^ e) : ℂ) * ζ ^ e
      = ∑ v ∈ (range M).image (ζ ^ ·), (R.count v : ℂ) * v :=
        (Finset.sum_image (f := fun v => (R.count v : ℂ) * v) hinj).symm
    _ = ∑ v ∈ R.toFinset, (R.count v : ℂ) * v := by
        apply (Finset.sum_subset hsub _).symm
        intro v _ hv
        rw [Multiset.mem_toFinset] at hv
        rw [Multiset.count_eq_zero.mpr hv]
        simp

/-- 指数模 `s` 同余 `r` 的类子多重集。 -/
noncomputable def classSub (R : Multiset ℂ) (ζ : ℂ) (M s r : ℕ) :
    Multiset ℂ :=
  ∑ e ∈ (range M).filter (fun e => e % s = r),
    R.count (ζ ^ e) • {ζ ^ e}

lemma classSub_le {R : Multiset ℂ} {M s r : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) : classSub R ζ M s r ≤ R := by
  rw [Multiset.le_iff_count]
  intro x
  rw [classSub, multiset_count_finset_sum]
  by_cases hx : ∃ e < M, x = ζ ^ e
  · obtain ⟨e0, he0, rfl⟩ := hx
    by_cases hr : e0 % s = r
    · have hsum_eq : (∑ e ∈ (range M).filter (fun e => e % s = r),
            Multiset.count (ζ ^ e0) (R.count (ζ ^ e) • {ζ ^ e}))
          = R.count (ζ ^ e0) := by
        calc (∑ e ∈ (range M).filter (fun e => e % s = r),
              Multiset.count (ζ ^ e0) (R.count (ζ ^ e) • {ζ ^ e}))
            = Multiset.count (ζ ^ e0)
                (R.count (ζ ^ e0) • {ζ ^ e0}) := by
              apply Finset.sum_eq_single e0
              · intro e he hene
                rw [mem_filter, mem_range] at he
                have hne : ζ ^ e0 ≠ ζ ^ e := by
                  intro h
                  exact hene (hζ.pow_inj he.1 he0 h.symm)
                simp [Multiset.count_nsmul, Multiset.count_singleton,
                  hne]
              · intro hnot
                exact absurd (mem_filter.mpr ⟨mem_range.mpr he0, hr⟩)
                  hnot
          _ = R.count (ζ ^ e0) := by
              simp [Multiset.count_nsmul]
      rw [hsum_eq]
    · have hsum_eq : (∑ e ∈ (range M).filter (fun e => e % s = r),
            Multiset.count (ζ ^ e0) (R.count (ζ ^ e) • {ζ ^ e})) = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        rw [mem_filter, mem_range] at he
        have hene : e ≠ e0 := by
          intro h
          apply hr
          rw [← h]
          exact he.2
        have hne : ζ ^ e0 ≠ ζ ^ e := by
          intro h
          exact hene (hζ.pow_inj he.1 he0 h.symm)
        simp [Multiset.count_nsmul, Multiset.count_singleton, hne]
      rw [hsum_eq]
      exact Nat.zero_le _
  · push Not at hx
    have hsum_eq : (∑ e ∈ (range M).filter (fun e => e % s = r),
          Multiset.count x (R.count (ζ ^ e) • {ζ ^ e})) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [mem_filter, mem_range] at he
      have hne : x ≠ ζ ^ e := hx e he.1
      simp [Multiset.count_nsmul, Multiset.count_singleton, hne]
    rw [hsum_eq]
    exact Nat.zero_le _

lemma card_classSub {R : Multiset ℂ} {M s r : ℕ} {ζ : ℂ} :
    (classSub R ζ M s r).card
      = ∑ e ∈ (range M).filter (fun e => e % s = r),
          R.count (ζ ^ e) := by
  rw [classSub, multiset_card_finset_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [Multiset.card_nsmul]

lemma sum_classSub {R : Multiset ℂ} {M s r : ℕ} {ζ : ℂ} :
    (classSub R ζ M s r).sum
      = ∑ e ∈ (range M).filter (fun e => e % s = r),
          (R.count (ζ ^ e) : ℂ) * ζ ^ e := by
  rw [classSub, multiset_sum_finset_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [multiset_sum_nsmul, nsmul_eq_mul]

lemma sum_classSub_eq {R : Multiset ℂ} {M s r : ℕ} {ζ : ℂ}
    (hs : 0 < s) :
    (classSub R ζ M s r).sum
      = ζ ^ r * classCoeff ζ (fun e => R.count (ζ ^ e)) M s r := by
  rw [sum_classSub, classCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [mem_filter] at he
  have hpow : ζ ^ e = (ζ ^ s) ^ (e / s) * ζ ^ r := by
    conv_lhs => rw [← Nat.div_add_mod e s]
    rw [pow_add, pow_mul, he.2]
  rw [hpow]
  ring

/-- 每类系数皆零与最小性/最小阶矛盾。 -/
lemma false_of_all_classCoeff_zero {R : Multiset ℂ} {M s : ℕ}
    {ζ : ℂ} (hmin : MinimalVanishing R)
    (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M) (hs : s.Prime)
    (hsM : s ∣ M) (hR : ∀ z ∈ R, z ^ M = 1)
    (hMmin : ∀ M' : ℕ, 0 < M' → (∀ z ∈ R, z ^ M' = 1) → M ≤ M')
    (h1 : (1 : ℂ) ∈ R)
    (hzero : ∀ r < s,
      classCoeff ζ (fun e => R.count (ζ ^ e)) M s r = 0) : False := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hspos : 0 < s := hs.pos
  have hcard_classes : ∑ r ∈ range s, (classSub R ζ M s r).card
      = R.card := by
    rw [← sum_count_pow_card hζ hM hR]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := range M) (t := range s) (g := fun e => e % s)
      (fun e _ => mem_range.mpr (Nat.mod_lt e hspos))
      (f := fun e => R.count (ζ ^ e))
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro r _
    rw [card_classSub]
  have hc0 : 0 < R.count (ζ ^ 0) := by
    simp only [pow_zero]
    exact Multiset.count_pos.mpr h1
  have hcard0 : 0 < (classSub R ζ M s 0).card := by
    rw [card_classSub]
    refine lt_of_lt_of_le hc0 ?_
    exact Finset.single_le_sum (f := fun e => R.count (ζ ^ e)) (a := 0)
      (fun e _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_range.mpr hM, Nat.zero_mod s⟩)
  have hsupport : ∀ e < M, 0 < R.count (ζ ^ e) → e % s = 0 := by
    intro e heM hce
    by_contra hr
    set r := e % s with hrdef
    have hrs : r < s := Nat.mod_lt e hspos
    have hcardr : 0 < (classSub R ζ M s r).card := by
      rw [card_classSub]
      refine lt_of_lt_of_le hce ?_
      exact Finset.single_le_sum (f := fun e => R.count (ζ ^ e)) (a := e)
        (fun e _ => Nat.zero_le _)
        (mem_filter.mpr ⟨mem_range.mpr heM, rfl⟩)
    have hTsum : (classSub R ζ M s r).sum = 0 := by
      rw [sum_classSub_eq hspos, hzero r hrs, mul_zero]
    have hTeq : classSub R ζ M s r = R :=
      hmin.2.2 _ (classSub_le hζ)
        (fun h => by rw [h] at hcardr; simp at hcardr) hTsum
    have hge : (classSub R ζ M s 0).card
        + (classSub R ζ M s r).card ≤ R.card := by
      rw [← hcard_classes]
      have hsub : ({0, r} : Finset ℕ) ⊆ range s := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact mem_range.mpr hspos
        · exact mem_range.mpr hrs
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => Nat.zero_le ((classSub R ζ M s i).card))
      rwa [Finset.sum_pair (Ne.symm hr)] at hle
    rw [hTeq] at hge
    omega
  have hsmaller : ∀ z ∈ R, z ^ (M / s) = 1 := by
    intro z hz
    obtain ⟨e, heM, hze⟩ := hζ.eq_pow_of_pow_eq_one (hR z hz)
    have hce : 0 < R.count (ζ ^ e) := by
      rw [hze]
      exact Multiset.count_pos.mpr hz
    have he0 : e % s = 0 := hsupport e heM hce
    have hedvd : s ∣ e := Nat.dvd_of_mod_eq_zero he0
    have he_eq : e = s * (e / s) := (Nat.mul_div_cancel' hedvd).symm
    rw [← hze, ← pow_mul]
    have hexp : e * (M / s) = (e / s) * M := by
      calc e * (M / s) = ((e / s) * s) * (M / s) := by
            rw [Nat.div_mul_cancel hedvd]
        _ = (e / s) * (s * (M / s)) := by ring
        _ = (e / s) * M := by rw [Nat.mul_div_cancel' hsM]
    rw [hexp, mul_comm (e / s) M, pow_mul, hζ.pow_eq_one, one_pow]
  have hlt : M / s < M := Nat.div_lt_self hM hs.one_lt
  have hpos : 0 < M / s :=
    Nat.div_pos (Nat.le_of_dvd hM hsM) hspos
  have := hMmin (M / s) hpos hsmaller
  omega

/-- **Mann 推论**：最小阶无平方因子，素因子不超过长度。 -/
lemma conductor_squarefree_and_prime_le {R : Multiset ℂ}
    {M : ℕ} {ζ : ℂ} (hmin : MinimalVanishing R)
    (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (hR : ∀ z ∈ R, z ^ M = 1)
    (hMmin : ∀ M' : ℕ, 0 < M' → (∀ z ∈ R, z ^ M' = 1) → M ≤ M')
    (h1 : (1 : ℂ) ∈ R) :
    (∀ s : ℕ, s.Prime → s ∣ M → ¬ s ∣ M / s) ∧
    (∀ s : ℕ, s.Prime → s ∣ M → s ≤ R.card) := by
  have hsumcount : ∑ e ∈ range M,
      (R.count (ζ ^ e) : ℂ) * ζ ^ e = 0 := by
    rw [sum_count_pow_sum hζ hM hR]
    exact hmin.2.1
  have hsquarefree : ∀ s : ℕ, s.Prime → s ∣ M → ¬ s ∣ M / s := by
    intro s hs hsM hsdvd
    exact false_of_all_classCoeff_zero hmin hζ hM hs hsM hR hMmin h1
      ((mann_class hζ hM hs hsM hsumcount).1 hsdvd)
  refine ⟨hsquarefree, ?_⟩
  intro s hs hsM
  by_contra hgt
  push Not at hgt
  obtain ⟨α, hα0, -, hcoeff⟩ :=
    (mann_class hζ hM hs hsM hsumcount).2
      (hsquarefree s hs hsM)
  have hempty : ∃ r < s, ∀ e < M, e % s = r →
      R.count (ζ ^ e) = 0 := by
    by_contra hnot
    push Not at hnot
    have hcard_classes : ∑ r ∈ range s, (classSub R ζ M s r).card
        = R.card := by
      rw [← sum_count_pow_card hζ hM hR]
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := range M) (t := range s) (g := fun e => e % s)
        (fun e _ => mem_range.mpr (Nat.mod_lt e hs.pos))
        (f := fun e => R.count (ζ ^ e))
      rw [← hfiber]
      apply Finset.sum_congr rfl
      intro r _
      rw [card_classSub]
    have hge : s ≤ R.card := by
      have hs_eq : s = ∑ r ∈ range s, 1 := by simp
      rw [← hcard_classes]
      conv_lhs => rw [hs_eq]
      apply Finset.sum_le_sum
      intro r hr
      rw [mem_range] at hr
      obtain ⟨e, heM, her, hce⟩ := hnot r hr
      rw [card_classSub]
      refine lt_of_lt_of_le (Nat.pos_of_ne_zero hce) ?_
      exact Finset.single_le_sum (f := fun e => R.count (ζ ^ e)) (a := e)
        (fun e _ => Nat.zero_le _)
        (mem_filter.mpr ⟨mem_range.mpr heM, her⟩)
    omega
  obtain ⟨r, hrs, hr_empty⟩ := hempty
  have hcoeff_r : classCoeff ζ (fun e => R.count (ζ ^ e)) M s r
      = 0 := by
    rw [classCoeff]
    apply Finset.sum_eq_zero
    intro e he
    rw [mem_filter, mem_range] at he
    rw [hr_empty e he.1 he.2]
    simp
  have hcoeff_last : classCoeff ζ (fun e => R.count (ζ ^ e)) M s
      (s - 1) = 0 := by
    have h := hcoeff r hrs
    rw [hcoeff_r] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact h1
    · exact absurd h1 (pow_ne_zero _ hα0)
  exact false_of_all_classCoeff_zero hmin hζ hM hs hsM hR hMmin h1
    (fun t ht => by rw [hcoeff t ht, hcoeff_last, zero_mul])

/-! ## §4 六次根情形：对径对或三角形 -/

lemma nodup_le_of_mem {R L : Multiset ℂ} (hL : L.Nodup)
    (hmem : ∀ x ∈ L, x ∈ R) : L ≤ R := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ L
  · rw [Multiset.count_eq_one_of_mem hL hx]
    exact Multiset.count_pos.mpr (hmem x hx)
  · rw [Multiset.count_eq_zero.mpr hx]
    exact Nat.zero_le _

lemma pair_le_of_mem {R : Multiset ℂ} {a b : ℂ}
    (ha : a ∈ R) (hb : b ∈ R) (hne : a ≠ b) :
    ({a, b} : Multiset ℂ) ≤ R := by
  apply nodup_le_of_mem _ _
  · simp [Multiset.insert_eq_cons, Multiset.nodup_cons, hne]
  · intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

lemma im_ne_zero_of_sq_sub_add_one {ξ : ℂ}
    (h : ξ ^ 2 - ξ + 1 = 0) : ξ.im ≠ 0 := by
  intro him
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
    pow_two, Complex.mul_re, him, mul_zero, sub_zero,
    Complex.zero_re] at hre
  nlinarith [sq_nonneg (ξ.re - 1 / 2)]

/-- 根皆为六次根的最小消失多重集是对径对或三角形。 -/
lemma pair_or_triangle_of_sixth_roots {R : Multiset ℂ}
    (hmin : MinimalVanishing R) (hcard : R.card ≤ 6)
    (h6 : ∀ z ∈ R, z ^ 6 = 1) :
    IsPairPattern R ∨ IsTrianglePattern R := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ 6 :=
    ⟨Complex.exp (2 * Real.pi * Complex.I * (((1:ℕ):ℂ) / ((6:ℕ):ℂ))),
      Complex.isPrimitiveRoot_exp_of_coprime 1 6 (by norm_num)
        (by decide)⟩
  set a : ℕ → ℕ := fun e => R.count (ξ ^ e) with hadef
  have hcard_eq : ∑ e ∈ range 6, a e = R.card :=
    sum_count_pow_card hξ (by norm_num) h6
  have hsum_eq : ∑ e ∈ range 6, (a e : ℂ) * ξ ^ e = 0 := by
    rw [sum_count_pow_sum hξ (by norm_num) h6]
    exact hmin.2.1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hcard_eq hsum_eq
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by norm_num)
  have hξ3 : ξ ^ 3 = -1 := by
    have hsq : (ξ ^ 3) ^ 2 = 1 := by
      rw [← pow_mul]
      exact hξ.pow_eq_one
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h (hξ.pow_ne_one_of_pos_of_lt (by norm_num)
        (by norm_num))
    · exact h
  have hξ2 : ξ ^ 2 = ξ - 1 := by
    have hroot := hξ.isRoot_cyclotomic (show 0 < 6 by norm_num)
    rw [Polynomial.cyclotomic_six] at hroot
    simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X,
      eval_one] at hroot
    linear_combination hroot
  have hξ4 : ξ ^ 4 = -ξ := by
    calc ξ ^ 4 = ξ ^ 3 * ξ := by ring
      _ = -ξ := by rw [hξ3]; ring
  have hξ5 : ξ ^ 5 = 1 - ξ := by
    calc ξ ^ 5 = ξ ^ 3 * ξ ^ 2 := by ring
      _ = 1 - ξ := by rw [hξ3, hξ2]; ring
  rw [hξ2, hξ3, hξ4, hξ5] at hsum_eq
  simp only [pow_zero, pow_one, mul_one] at hsum_eq
  have hcoeff : (((a 0 : ℤ) - a 2 - a 3 + a 5 : ℤ) : ℂ)
      + (((a 1 : ℤ) + a 2 - a 4 - a 5 : ℤ) : ℂ) * ξ = 0 := by
    push_cast
    linear_combination hsum_eq
  have hX1 : (a 1 : ℤ) + a 2 - a 4 - a 5 = 0 := by
    have him := congrArg Complex.im hcoeff
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.zero_im, zero_mul, mul_zero,
      add_zero, zero_add] at him
    have him' : (((a 1 : ℤ) + a 2 - a 4 - a 5 : ℤ) : ℝ) * ξ.im
        = 0 := by exact_mod_cast him
    rcases mul_eq_zero.mp him' with h | h
    · exact_mod_cast h
    · exact absurd h (im_ne_zero_of_sq_sub_add_one (by
        linear_combination hξ2))
  have hX0 : (a 0 : ℤ) - a 2 - a 3 + a 5 = 0 := by
    rw [hX1] at hcoeff
    simp only [Int.cast_zero, zero_mul, add_zero] at hcoeff
    exact_mod_cast hcoeff
  -- 对径对情形
  have hpair_case : ∀ e : ℕ, 0 < a e → 0 < a (e + 3) →
      IsPairPattern R ∨ IsTrianglePattern R := by
    intro e hae hae3
    have hmem1 : ξ ^ e ∈ R := Multiset.count_pos.mp hae
    have hmem2 : -ξ ^ e ∈ R := by
      have h := Multiset.count_pos.mp hae3
      rwa [pow_add, hξ3, mul_neg, mul_one] at h
    have hne : ξ ^ e ≠ -ξ ^ e := by
      intro h
      have h0 : ξ ^ e = 0 := by
        have h2 : (2 : ℂ) * ξ ^ e = 0 := by linear_combination h
        simpa using h2
      exact pow_ne_zero e hξ0 h0
    by_cases hcard2 : R.card = 2
    · left
      refine ⟨ξ ^ e, pow_ne_zero e hξ0, ?_⟩
      apply eq_of_nodup_le_card _ _ _
      · simp [Multiset.insert_eq_cons, Multiset.nodup_cons, hne]
      · intro x hx
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem1
        · exact hmem2
      · rw [hcard2]
        simp [hne]
    · exfalso
      have hle := pair_le_of_mem hmem1 hmem2 hne
      have hTeq := hmin.2.2 _ hle (by simp [hne]) (by simp)
      have hcardeq : ({ξ ^ e, -ξ ^ e} : Multiset ℂ).card
          = R.card := by rw [hTeq]
      simp [hne] at hcardeq
      exact hcard2 hcardeq.symm
  by_cases hpair : (0 < a 0 ∧ 0 < a 3) ∨ (0 < a 1 ∧ 0 < a 4)
      ∨ (0 < a 2 ∧ 0 < a 5)
  · rcases hpair with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hpair_case 0 h h'
    · exact hpair_case 1 h h'
    · exact hpair_case 2 h h'
  push Not at hpair
  have hp0 : a 0 = 0 ∨ a 3 = 0 := by omega
  have hp1 : a 1 = 0 ∨ a 4 = 0 := by omega
  have hp2 : a 2 = 0 ∨ a 5 = 0 := by omega
  have hθ : (ξ ^ 2) ^ 2 + ξ ^ 2 + 1 = 0 := by
    have h4 : (ξ ^ 2) ^ 2 = ξ ^ 4 := by ring
    rw [h4, hξ4, hξ2]
    ring
  by_cases hx2pos : 0 < (a 2 : ℤ) - a 5
  · -- 正三角形 {1, ξ², ξ⁴}
    have ha : a 0 = a 2 ∧ a 4 = a 2 ∧ a 3 = 0 ∧ a 5 = 0
        ∧ a 1 = 0 ∧ 0 < a 2 := by omega
    have hcardR : R.card = 3 * a 2 := by omega
    have hmem : ∀ x ∈ ({1, ξ ^ 2, ξ ^ 4} : Multiset ℂ), x ∈ R := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have h : 0 < R.count (ξ ^ 0) := by
          show 0 < a 0; omega
        simpa using Multiset.count_pos.mp h
      · exact Multiset.count_pos.mp ha.2.2.2.2.2
      · have h : 0 < a 4 := by omega
        exact Multiset.count_pos.mp h
    have hnodup : ({1, ξ ^ 2, ξ ^ 4} : Multiset ℂ).Nodup := by
      have h02 : (1 : ℂ) ≠ ξ ^ 2 := by
        intro h
        have h' : ξ ^ 0 = ξ ^ 2 := by simpa using h
        have := hξ.pow_inj (show 0 < 6 by norm_num)
          (show 2 < 6 by norm_num) h'
        omega
      have h04 : (1 : ℂ) ≠ ξ ^ 4 := by
        intro h
        have h' : ξ ^ 0 = ξ ^ 4 := by simpa using h
        have := hξ.pow_inj (show 0 < 6 by norm_num)
          (show 4 < 6 by norm_num) h'
        omega
      have h24 : ξ ^ 2 ≠ ξ ^ 4 := by
        intro h
        have := hξ.pow_inj (show 2 < 6 by norm_num)
          (show 4 < 6 by norm_num) h
        omega
      simp [Multiset.insert_eq_cons, Multiset.nodup_cons, h02, h04, h24]
    have hsumT : ({1, ξ ^ 2, ξ ^ 4} : Multiset ℂ).sum = 0 := by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      rw [hξ2, hξ4]
      ring
    have ha2 : a 2 = 1 := by
      by_contra hne
      have hle := nodup_le_of_mem hnodup hmem
      have hTeq := hmin.2.2 _ hle (by simp) hsumT
      have hcardeq : ({1, ξ ^ 2, ξ ^ 4} : Multiset ℂ).card
          = R.card := by rw [hTeq]
      simp at hcardeq
      omega
    right
    refine ⟨1, ξ ^ 2, one_ne_zero, hθ, ?_⟩
    have hL : ({1, ξ ^ 2, ξ ^ 4} : Multiset ℂ)
        = {1, 1 * ξ ^ 2, 1 * (ξ ^ 2) ^ 2} := by
      rw [show (ξ ^ 2) ^ 2 = ξ ^ 4 from by ring]
      simp
    rw [← hL]
    apply eq_of_nodup_le_card hnodup hmem
    rw [hcardR, ha2]
    simp
  by_cases hx2neg : (a 2 : ℤ) - a 5 < 0
  · -- 负三角形 {-1, -ξ², -ξ⁴}
    have ha : a 3 = a 5 ∧ a 1 = a 5 ∧ a 0 = 0 ∧ a 2 = 0
        ∧ a 4 = 0 ∧ 0 < a 5 := by omega
    have hcardR : R.card = 3 * a 5 := by omega
    have hmem : ∀ x ∈ ({-1, -ξ ^ 2, -ξ ^ 4} : Multiset ℂ),
        x ∈ R := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have h : 0 < a 3 := by omega
        have h' := Multiset.count_pos.mp h
        rwa [hξ3] at h'
      · have heq : -ξ ^ 2 = ξ ^ 5 := by
          rw [hξ5, hξ2]; ring
        rw [heq]
        exact Multiset.count_pos.mp ha.2.2.2.2.2
      · have h : 0 < a 1 := by omega
        have heq : -ξ ^ 4 = ξ ^ 1 := by
          rw [hξ4, neg_neg, pow_one]
        rw [heq]
        exact Multiset.count_pos.mp h
    have hnodup : ({-1, -ξ ^ 2, -ξ ^ 4} : Multiset ℂ).Nodup := by
      have h02 : (1 : ℂ) ≠ ξ ^ 2 := by
        intro h
        have h' : ξ ^ 0 = ξ ^ 2 := by simpa using h
        have := hξ.pow_inj (show 0 < 6 by norm_num)
          (show 2 < 6 by norm_num) h'
        omega
      have h04 : (1 : ℂ) ≠ ξ ^ 4 := by
        intro h
        have h' : ξ ^ 0 = ξ ^ 4 := by simpa using h
        have := hξ.pow_inj (show 0 < 6 by norm_num)
          (show 4 < 6 by norm_num) h'
        omega
      have h24 : ξ ^ 2 ≠ ξ ^ 4 := by
        intro h
        have := hξ.pow_inj (show 2 < 6 by norm_num)
          (show 4 < 6 by norm_num) h
        omega
      simp [Multiset.insert_eq_cons, Multiset.nodup_cons, h02, h04, h24,
        (fun h => h02 (neg_inj.mp h)), (fun h => h04 (neg_inj.mp h)),
        (fun h => h24 (neg_inj.mp h))]
    have hsumT : ({-1, -ξ ^ 2, -ξ ^ 4} : Multiset ℂ).sum = 0 := by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      rw [hξ2, hξ4]
      ring
    have ha5 : a 5 = 1 := by
      by_contra hne
      have hle := nodup_le_of_mem hnodup hmem
      have hTeq := hmin.2.2 _ hle (by simp) hsumT
      have hcardeq : ({-1, -ξ ^ 2, -ξ ^ 4} : Multiset ℂ).card
          = R.card := by rw [hTeq]
      simp at hcardeq
      omega
    right
    refine ⟨-1, ξ ^ 2, by norm_num, hθ, ?_⟩
    have hL : ({-1, -ξ ^ 2, -ξ ^ 4} : Multiset ℂ)
        = {-1, -1 * ξ ^ 2, -1 * (ξ ^ 2) ^ 2} := by
      rw [show (ξ ^ 2) ^ 2 = ξ ^ 4 from by ring]
      simp
    rw [← hL]
    apply eq_of_nodup_le_card hnodup hmem
    rw [hcardR, ha5]
    simp
  · -- x2 = 0 迫使全零，与非空矛盾
    exfalso
    have ha : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0
        ∧ a 5 = 0 := by omega
    have hcard0 : R.card = 0 := by omega
    exact hmin.1 (Multiset.card_eq_zero.mp hcard0)

/-! ## §5 五整除情形：五边形或 exotic -/

lemma sum_card_classSub {R : Multiset ℂ} {M s : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M) (hs : 0 < s)
    (hR : ∀ z ∈ R, z ^ M = 1) :
    ∑ r ∈ range s, (classSub R ζ M s r).card = R.card := by
  rw [← sum_count_pow_card hζ hM hR]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := range M) (t := range s) (g := fun e => e % s)
    (fun e _ => mem_range.mpr (Nat.mod_lt e hs))
    (f := fun e => R.count (ζ ^ e))
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro r _
  rw [card_classSub]

lemma exists_mem_finset_sum_multiset {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → Multiset ℂ} {v : ℂ}
    (hv : v ∈ ∑ i ∈ s, f i) : ∃ i ∈ s, v ∈ f i := by
  induction s using Finset.induction with
  | empty => simp at hv
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.mem_add] at hv
      rcases hv with hv | hv
      · exact ⟨a, Finset.mem_insert_self a s, hv⟩
      · obtain ⟨i, hi, hvi⟩ := ih hv
        exact ⟨i, Finset.mem_insert_of_mem hi, hvi⟩

/-- 双根和为单位根 `w` 时，两根是 `w·(-ω²)`、`w·(-ω)`。 -/
lemma eq_exotic_pair {v v' w : ℂ} (hsum : v + v' = w)
    (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (hw : ‖w‖ = 1)
    (hw0 : w ≠ 0) :
    (v = w * (-ω3 ^ 2) ∧ v' = w * (-ω3))
      ∨ (v = w * (-ω3) ∧ v' = w * (-ω3 ^ 2)) := by
  set t : ℂ := v / w with htdef
  have ht_norm : ‖t‖ = 1 := by
    rw [htdef, norm_div, hv, hw, div_one]
  have ht0 : t ≠ 0 := by
    intro h
    rw [h] at ht_norm
    simp at ht_norm
  have ht' : v' / w = 1 - t := by
    rw [htdef]
    field_simp
    linear_combination hsum
  have h1t_norm : ‖1 - t‖ = 1 := by
    rw [← ht', norm_div, hv', hw, div_one]
  have hconj : (starRingEnd ℂ) t = t⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ht_norm]
    norm_num
  have hkey : (1 - t) * (1 - t⁻¹) = 1 := by
    have h := Complex.mul_conj (1 - t)
    rw [Complex.normSq_eq_norm_sq, h1t_norm] at h
    have hconj1 : (starRingEnd ℂ) (1 - t) = 1 - t⁻¹ := by
      simp [hconj]
    rw [hconj1] at h
    simpa using h
  have htinv : t + t⁻¹ = 1 := by
    have hexp : (1 - t) * (1 - t⁻¹) = 2 - (t + t⁻¹) := by
      field_simp
      ring
    rw [hexp] at hkey
    linear_combination -hkey
  have htquad : t ^ 2 - t + 1 = 0 := by
    have h := congrArg (· * t) htinv
    field_simp at h
    linear_combination h
  have hfactor : (t + ω3 ^ 2) * (t + ω3) = 0 := by
    linear_combination htquad + t * ω3_sq_add + ω3_pow_three
  have hv_eq : v = w * t := by
    rw [htdef, mul_div_cancel₀ v hw0]
  have hv'_eq : v' = w * (1 - t) := by
    rw [← ht', mul_div_cancel₀ v' hw0]
  rcases mul_eq_zero.mp hfactor with h | h
  · left
    have ht_eq : t = -ω3 ^ 2 := by linear_combination h
    refine ⟨by rw [hv_eq, ht_eq], ?_⟩
    rw [hv'_eq, ht_eq]
    congr 1
    linear_combination ω3_sq_add
  · right
    have ht_eq : t = -ω3 := by linear_combination h
    refine ⟨by rw [hv_eq, ht_eq], ?_⟩
    rw [hv'_eq, ht_eq]
    congr 1
    linear_combination ω3_sq_add

/-- `5 ∣ M` 时最小消失多重集是五边形或 exotic。 -/
lemma pentagon_or_exotic_of_five_dvd {R : Multiset ℂ}
    {M : ℕ} {ζ : ℂ} (hmin : MinimalVanishing R)
    (hcard : R.card ≤ 6) (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (hR : ∀ z ∈ R, z ^ M = 1)
    (hMmin : ∀ M' : ℕ, 0 < M' → (∀ z ∈ R, z ^ M' = 1) → M ≤ M')
    (h1 : (1 : ℂ) ∈ R) (h5 : 5 ∣ M) (h5sq : ¬ 5 ∣ M / 5) :
    IsPentagonPattern R ∨ IsExoticPattern R := by
  have hs5 : Nat.Prime 5 := by decide
  have hsumcount : ∑ e ∈ range M,
      (R.count (ζ ^ e) : ℂ) * ζ ^ e = 0 := by
    rw [sum_count_pow_sum hζ hM hR]
    exact hmin.2.1
  obtain ⟨α, hα0, hα5, hcoeff⟩ :=
    (mann_class hζ hM hs5 h5 hsumcount).2 h5sq
  have hA4 : classCoeff ζ (fun e => R.count (ζ ^ e)) M 5 4 ≠ 0 := by
    intro h
    exact false_of_all_classCoeff_zero hmin hζ hM hs5 h5 hR hMmin h1
      (fun r hr => by rw [hcoeff r hr, h, zero_mul])
  have hclass_nonempty : ∀ r < 5, 0 < (classSub R ζ M 5 r).card := by
    intro r hr
    by_contra hcard0
    push Not at hcard0
    have hcoeff_r : classCoeff ζ (fun e => R.count (ζ ^ e)) M 5 r
        = 0 := by
      rw [classCoeff]
      apply Finset.sum_eq_zero
      intro e he
      have hce : R.count (ζ ^ e) = 0 := by
        have hsum0 : ∑ e ∈ (range M).filter (fun e => e % 5 = r),
            R.count (ζ ^ e) = 0 := by
          rw [← card_classSub]
          exact Nat.eq_zero_of_le_zero hcard0
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun e _ => Nat.zero_le _)).mp hsum0 e he
      rw [hce]
      simp
    have hA4' : classCoeff ζ (fun e => R.count (ζ ^ e)) M 5 4
        = 0 := by
      have h := hcoeff r hr
      rw [hcoeff_r] at h
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1
      · exact absurd h1 (pow_ne_zero _ hα0)
    exact hA4 hA4'
  have hcard_classes : ∑ r ∈ range 5, (classSub R ζ M 5 r).card
      = R.card := sum_card_classSub hζ hM (by norm_num) hR
  set K : ℂ := classCoeff ζ (fun e => R.count (ζ ^ e)) M 5 4 * α ^ 4
    with hKdef
  set θ : ℂ := ζ / α with hθdef
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  have hK : K ≠ 0 := mul_ne_zero hA4 (pow_ne_zero 4 hα0)
  have hθ5 : θ ^ 5 = 1 := by
    rw [hθdef, div_pow, hα5, div_self (pow_ne_zero 5 hζ0)]
  have hθ0 : θ ≠ 0 := div_ne_zero hζ0 hα0
  have hζA : ∀ r < 5,
      ζ ^ r * classCoeff ζ (fun e => R.count (ζ ^ e)) M 5 r
        = K * θ ^ r := by
    intro r hr
    rw [hcoeff r hr, hKdef, hθdef, div_pow]
    have hαsplit : α ^ 4 = α ^ (4 - r) * α ^ r := by
      rw [← pow_add]
      congr 1
      omega
    rw [hαsplit]
    field_simp
  -- 单点类给出根 Kθ^r ∈ R，指数模 5 为 r
  have hsingleton : ∀ r < 5, (classSub R ζ M 5 r).card = 1 →
      ∃ e < M, e % 5 = r ∧ ζ ^ e = K * θ ^ r ∧ K * θ ^ r ∈ R := by
    intro r hr hcard1
    obtain ⟨v, hv⟩ := Multiset.card_eq_one.mp hcard1
    have hv_mem : v ∈ classSub R ζ M 5 r := by
      rw [hv]
      exact Multiset.mem_singleton_self v
    have hvR : v ∈ R :=
      Multiset.mem_of_le (classSub_le hζ) hv_mem
    have hv_eq : v = K * θ ^ r := by
      have hsum := sum_classSub_eq (R := R) (ζ := ζ) (M := M)
        (s := 5) (r := r) (by norm_num)
      rw [hv] at hsum
      simp only [Multiset.sum_singleton] at hsum
      rw [hsum, hζA r hr]
    have hv_mem' := hv_mem
    rw [classSub] at hv_mem'
    obtain ⟨e, he_filter, hv_e⟩ :=
      exists_mem_finset_sum_multiset hv_mem'
    rw [mem_filter, mem_range] at he_filter
    have hv_pow : v = ζ ^ e := by
      have h := hv_e
      rw [Multiset.mem_nsmul] at h
      obtain ⟨-, h⟩ := h
      exact Multiset.mem_singleton.mp h
    exact ⟨e, he_filter.1, he_filter.2, by rw [← hv_pow, hv_eq],
      by rw [← hv_eq]; exact hvR⟩
  have hθne_of_singletons : ∀ r1 r2 : ℕ, r1 < 5 → r2 < 5 →
      r1 ≠ r2 → (classSub R ζ M 5 r1).card = 1 →
      (classSub R ζ M 5 r2).card = 1 → θ ≠ 1 := by
    intro r1 r2 hr1 hr2 hrne hc1 hc2 hθ1
    obtain ⟨e1, he1M, he1mod, he1eq, -⟩ := hsingleton r1 hr1 hc1
    obtain ⟨e2, he2M, he2mod, he2eq, -⟩ := hsingleton r2 hr2 hc2
    rw [hθ1, one_pow, mul_one] at he1eq he2eq
    have heq : ζ ^ e1 = ζ ^ e2 := by rw [he1eq, he2eq]
    have := hζ.pow_inj he1M he2M heq
    omega
  have hc0 := hclass_nonempty 0 (by norm_num)
  have hc1 := hclass_nonempty 1 (by norm_num)
  have hc2 := hclass_nonempty 2 (by norm_num)
  have hc3 := hclass_nonempty 3 (by norm_num)
  have hc4 := hclass_nonempty 4 (by norm_num)
  have hsum5 : (classSub R ζ M 5 0).card
      + (classSub R ζ M 5 1).card + (classSub R ζ M 5 2).card
      + (classSub R ζ M 5 3).card + (classSub R ζ M 5 4).card
      = R.card := by
    have h := hcard_classes
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    omega
  have hcardR : R.card = 5 ∨ R.card = 6 := by omega
  -- θ 本原五次根时的互异性
  have hθprim : θ ≠ 1 → IsPrimitiveRoot θ 5 := by
    intro hθ1
    rw [IsPrimitiveRoot.iff_orderOf]
    have hdvd : orderOf θ ∣ 5 :=
      orderOf_dvd_of_pow_eq_one hθ5
    rcases (Nat.dvd_prime hs5).mp hdvd with h | h
    · exfalso
      apply hθ1
      exact orderOf_eq_one_iff.mp h
    · exact h
  rcases hcardR with hcard5 | hcard6
  · -- 五边形
    have hcards : ∀ r < 5, (classSub R ζ M 5 r).card = 1 := by
      intro r hr
      interval_cases r <;> omega
    have hθ1 : θ ≠ 1 :=
      hθne_of_singletons 0 1 (by norm_num) (by norm_num)
        (by norm_num) (hcards 0 (by norm_num))
        (hcards 1 (by norm_num))
    have hprim := hθprim hθ1
    have hne : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
        K * θ ^ i ≠ K * θ ^ j := by
      intro i j hi hj hij h
      have h' : θ ^ i = θ ^ j :=
        mul_left_cancel₀ hK h
      exact hij (hprim.pow_inj hi hj h')
    have hmem : ∀ x ∈ ({K, K * θ, K * θ ^ 2, K * θ ^ 3,
        K * θ ^ 4} : Multiset ℂ), x ∈ R := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · have h := (hsingleton 0 (by norm_num)
          (hcards 0 (by norm_num))).choose_spec.2.2.2
        simpa using h
      · have h := (hsingleton 1 (by norm_num)
          (hcards 1 (by norm_num))).choose_spec.2.2.2
        simpa using h
      · exact (hsingleton 2 (by norm_num)
          (hcards 2 (by norm_num))).choose_spec.2.2.2
      · exact (hsingleton 3 (by norm_num)
          (hcards 3 (by norm_num))).choose_spec.2.2.2
      · exact (hsingleton 4 (by norm_num)
          (hcards 4 (by norm_num))).choose_spec.2.2.2
    have hnodup : ({K, K * θ, K * θ ^ 2, K * θ ^ 3,
        K * θ ^ 4} : Multiset ℂ).Nodup := by
      have hL : ({K, K * θ, K * θ ^ 2, K * θ ^ 3, K * θ ^ 4}
          : Multiset ℂ)
          = {K * θ ^ 0, K * θ ^ 1, K * θ ^ 2, K * θ ^ 3,
            K * θ ^ 4} := by simp
      rw [hL]
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons,
        Multiset.mem_cons, Multiset.mem_singleton, not_or]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_,
        ?_⟩ <;>
        first
          | exact hne 0 1 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 0 2 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 0 3 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 0 4 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 1 2 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 1 3 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 1 4 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 2 3 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 2 4 (by norm_num) (by norm_num) (by norm_num)
          | exact hne 3 4 (by norm_num) (by norm_num) (by norm_num)
          | simp
    left
    refine ⟨K, θ, hK, hθ5, hθ1, ?_⟩
    apply eq_of_nodup_le_card hnodup hmem
    rw [hcard5]
    simp
  · -- exotic：一类两点、其余单点
    have hdisj :
        ((classSub R ζ M 5 0).card = 2
          ∧ (classSub R ζ M 5 1).card = 1
          ∧ (classSub R ζ M 5 2).card = 1
          ∧ (classSub R ζ M 5 3).card = 1
          ∧ (classSub R ζ M 5 4).card = 1)
        ∨ ((classSub R ζ M 5 1).card = 2
          ∧ (classSub R ζ M 5 0).card = 1
          ∧ (classSub R ζ M 5 2).card = 1
          ∧ (classSub R ζ M 5 3).card = 1
          ∧ (classSub R ζ M 5 4).card = 1)
        ∨ ((classSub R ζ M 5 2).card = 2
          ∧ (classSub R ζ M 5 0).card = 1
          ∧ (classSub R ζ M 5 1).card = 1
          ∧ (classSub R ζ M 5 3).card = 1
          ∧ (classSub R ζ M 5 4).card = 1)
        ∨ ((classSub R ζ M 5 3).card = 2
          ∧ (classSub R ζ M 5 0).card = 1
          ∧ (classSub R ζ M 5 1).card = 1
          ∧ (classSub R ζ M 5 2).card = 1
          ∧ (classSub R ζ M 5 4).card = 1)
        ∨ ((classSub R ζ M 5 4).card = 2
          ∧ (classSub R ζ M 5 0).card = 1
          ∧ (classSub R ζ M 5 1).card = 1
          ∧ (classSub R ζ M 5 2).card = 1
          ∧ (classSub R ζ M 5 3).card = 1) := by omega
    have hexotic_of : ∀ r0 : ℕ, r0 < 5 →
        (classSub R ζ M 5 r0).card = 2 →
        (∀ r < 5, r ≠ r0 → (classSub R ζ M 5 r).card = 1) →
        IsExoticPattern R := by
      intro r0 hr0 hcard_r0 hsingleton_cards
      set w : ℂ := K * θ ^ r0 with hwdef
      have hw0 : w ≠ 0 := mul_ne_zero hK (pow_ne_zero r0 hθ0)
      -- θ ≠ 1：两个单点类
      have hr1 : (r0 + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
      have hr2 : (r0 + 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
      have hr1ne : (r0 + 1) % 5 ≠ r0 := by omega
      have hr2ne : (r0 + 2) % 5 ≠ r0 := by omega
      have hr12ne : (r0 + 1) % 5 ≠ (r0 + 2) % 5 := by omega
      have hθ1 : θ ≠ 1 :=
        hθne_of_singletons _ _ hr1 hr2 hr12ne
          (hsingleton_cards _ hr1 hr1ne)
          (hsingleton_cards _ hr2 hr2ne)
      have hprim := hθprim hθ1
      -- 单点根 wθ^k ∈ R (k = 1..4)
      have hsing_mem : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → w * θ ^ k ∈ R := by
        intro k hk1 hk4
        set r := (r0 + k) % 5 with hrdef
        have hr : r < 5 := Nat.mod_lt _ (by norm_num)
        have hrne : r ≠ r0 := by omega
        have hmem := (hsingleton r hr
          (hsingleton_cards r hr hrne)).choose_spec.2.2.2
        have hθpow : θ ^ r = θ ^ (r0 + k) := by
          conv_rhs => rw [← Nat.div_add_mod (r0 + k) 5]
          rw [pow_add, pow_mul, hθ5, one_pow, one_mul]
        have heq : K * θ ^ r = w * θ ^ k := by
          rw [hθpow, hwdef, pow_add]
          ring
        rwa [heq] at hmem
      -- 双点类两根
      obtain ⟨v, v', hT⟩ := Multiset.card_eq_two.mp hcard_r0
      have hvR : v ∈ R := by
        apply Multiset.mem_of_le (classSub_le hζ)
        rw [hT]
        simp
      have hv'R : v' ∈ R := by
        apply Multiset.mem_of_le (classSub_le hζ)
        rw [hT]
        simp
      have hvsum : v + v' = w := by
        have hsum := sum_classSub_eq (R := R) (ζ := ζ) (M := M)
          (s := 5) (r := r0) (by norm_num)
        rw [hT] at hsum
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          at hsum
        rw [hsum, hζA r0 hr0]
      have hnormR : ∀ z ∈ R, ‖z‖ = 1 :=
        fun z hz => Complex.norm_eq_one_of_pow_eq_one (hR z hz)
          hM.ne'
      have hθnorm : ‖θ‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one hθ5 (by norm_num)
      have hKnorm : ‖K‖ = 1 := by
        have hmem := hsing_mem 1 (by norm_num) (by norm_num)
        have h := hnormR _ hmem
        simp only [hwdef, norm_mul, norm_pow, hθnorm, one_pow,
          mul_one] at h
        exact h
      have hwnorm : ‖w‖ = 1 := by
        rw [hwdef, norm_mul, norm_pow, hKnorm, hθnorm]
        simp
      have hpair := eq_exotic_pair hvsum (hnormR v hvR)
        (hnormR v' hv'R) hwnorm hw0
      -- 显式 exotic 列表
      have hmem : ∀ x ∈ ({w * θ, w * θ ^ 2, w * θ ^ 3, w * θ ^ 4,
          w * (-ω3 ^ 2), w * (-ω3)} : Multiset ℂ), x ∈ R := by
        intro x hx
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using hsing_mem 1 (by norm_num) (by norm_num)
        · exact hsing_mem 2 (by norm_num) (by norm_num)
        · exact hsing_mem 3 (by norm_num) (by norm_num)
        · exact hsing_mem 4 (by norm_num) (by norm_num)
        · rcases hpair with ⟨h, _⟩ | ⟨_, h⟩
          · rw [← h]; exact hvR
          · rw [← h]; exact hv'R
        · rcases hpair with ⟨_, h⟩ | ⟨h, _⟩
          · rw [← h]; exact hv'R
          · rw [← h]; exact hvR
      have hnodup : ({w * θ, w * θ ^ 2, w * θ ^ 3, w * θ ^ 4,
          w * (-ω3 ^ 2), w * (-ω3)} : Multiset ℂ).Nodup := by
        have hne_pow : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
            w * θ ^ i ≠ w * θ ^ j := by
          intro i j hi hj hij h
          have h' : θ ^ i = θ ^ j := mul_left_cancel₀ hw0 h
          exact hij (hprim.pow_inj hi hj h')
        have hne_exotic : ∀ i : ℕ, i < 5 →
            w * θ ^ i ≠ w * (-ω3 ^ 2)
            ∧ w * θ ^ i ≠ w * (-ω3) := by
          intro i _
          constructor
          · intro h
            have h' : θ ^ i = -ω3 ^ 2 := mul_left_cancel₀ hw0 h
            have hpow : (θ ^ i) ^ 5 = (-ω3 ^ 2) ^ 5 := by rw [h']
            rw [← pow_mul, mul_comm i 5, pow_mul, hθ5, one_pow] at hpow
            have hω : (-ω3 ^ 2) ^ 5 = -ω3 := by
              have : (-ω3 ^ 2) ^ 5 = -(ω3 ^ 3) ^ 3 * ω3 := by ring
              rw [this, ω3_pow_three]
              norm_num
            rw [hω] at hpow
            have him := congrArg Complex.im hpow
            simp [ω3_im] at him
          · intro h
            have h' : θ ^ i = -ω3 := mul_left_cancel₀ hw0 h
            have hpow : (θ ^ i) ^ 5 = (-ω3) ^ 5 := by rw [h']
            rw [← pow_mul, mul_comm i 5, pow_mul, hθ5, one_pow] at hpow
            have hω : (-ω3) ^ 5 = -ω3 ^ 2 := by
              have : (-ω3) ^ 5 = -(ω3 ^ 3) * ω3 ^ 2 := by ring
              rw [this, ω3_pow_three]
              norm_num
            rw [hω] at hpow
            have him := congrArg Complex.im hpow
            simp [ω3_sq_im] at him
        have hne_ω : w * (-ω3 ^ 2) ≠ w * (-ω3) := by
          intro h
          have h' : -ω3 ^ 2 = -ω3 := mul_left_cancel₀ hw0 h
          have him := congrArg Complex.im h'
          simp [ω3_im, ω3_sq_im] at him
          have hsqrt : 0 < Real.sqrt 3 :=
            Real.sqrt_pos.mpr (by norm_num)
          linarith
        have hL : ({w * θ, w * θ ^ 2, w * θ ^ 3, w * θ ^ 4,
            w * (-ω3 ^ 2), w * (-ω3)} : Multiset ℂ)
            = {w * θ ^ 1, w * θ ^ 2, w * θ ^ 3, w * θ ^ 4,
              w * (-ω3 ^ 2), w * (-ω3)} := by simp
        rw [hL]
        simp only [Multiset.insert_eq_cons, Multiset.nodup_cons,
          Multiset.mem_cons, Multiset.mem_singleton, not_or]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
          first
            | exact hne_pow 1 2 (by norm_num) (by norm_num)
                (by norm_num)
            | exact hne_pow 1 3 (by norm_num) (by norm_num)
                (by norm_num)
            | exact hne_pow 1 4 (by norm_num) (by norm_num)
                (by norm_num)
            | exact hne_pow 2 3 (by norm_num) (by norm_num)
                (by norm_num)
            | exact hne_pow 2 4 (by norm_num) (by norm_num)
                (by norm_num)
            | exact hne_pow 3 4 (by norm_num) (by norm_num)
                (by norm_num)
            | exact (hne_exotic 1 (by norm_num)).1
            | exact (hne_exotic 1 (by norm_num)).2
            | exact (hne_exotic 2 (by norm_num)).1
            | exact (hne_exotic 2 (by norm_num)).2
            | exact (hne_exotic 3 (by norm_num)).1
            | exact (hne_exotic 3 (by norm_num)).2
            | exact (hne_exotic 4 (by norm_num)).1
            | exact (hne_exotic 4 (by norm_num)).2
            | exact hne_ω
            | simp
      refine ⟨w, θ, hw0, hθ5, hθ1, ?_⟩
      apply eq_of_nodup_le_card hnodup hmem
      rw [hcard6]
      simp
    rcases hdisj with ⟨h2, h1, h1', h1'', h1'''⟩
      | ⟨h2, h1, h1', h1'', h1'''⟩
      | ⟨h2, h1, h1', h1'', h1'''⟩
      | ⟨h2, h1, h1', h1'', h1'''⟩
      | ⟨h2, h1, h1', h1'', h1'''⟩
    · right
      exact hexotic_of 0 (by norm_num) h2 (by
        intro r hr hrne
        interval_cases r <;> first | assumption | omega)
    · right
      exact hexotic_of 1 (by norm_num) h2 (by
        intro r hr hrne
        interval_cases r <;> first | assumption | omega)
    · right
      exact hexotic_of 2 (by norm_num) h2 (by
        intro r hr hrne
        interval_cases r <;> first | assumption | omega)
    · right
      exact hexotic_of 3 (by norm_num) h2 (by
        intro r hr hrne
        interval_cases r <;> first | assumption | omega)
    · right
      exact hexotic_of 4 (by norm_num) h2 (by
        intro r hr hrne
        interval_cases r <;> first | assumption | omega)

/-! ## §6 归一化最小分类与任意最小分类 -/

lemma factorization_thirty_apply {p : ℕ}
    (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    (Nat.factorization 30) p = 1 := by
  have h30 : (30 : ℕ) = 2 * 3 * 5 := rfl
  rw [h30, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp only [Finsupp.add_apply]
  have hself : ∀ q : ℕ, q.Prime → (Nat.factorization q) q = 1 :=
    fun q hq => by rw [hq.factorization]; simp
  rcases hp with rfl | rfl | rfl
  · rw [hself 2 (by decide),
      Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 3 by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 5 by norm_num)]
  · rw [Nat.factorization_eq_zero_of_not_dvd
        (show ¬3 ∣ 2 by norm_num),
      hself 3 (by decide),
      Nat.factorization_eq_zero_of_not_dvd (show ¬3 ∣ 5 by norm_num)]
  · rw [Nat.factorization_eq_zero_of_not_dvd
        (show ¬5 ∣ 2 by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (show ¬5 ∣ 3 by norm_num),
      hself 5 (by decide)]

lemma dvd_thirty_of_conductor {M : ℕ} (hM : 0 < M)
    (hsq : ∀ s : ℕ, s.Prime → s ∣ M → ¬ s ∣ M / s)
    (hprimele : ∀ s : ℕ, s.Prime → s ∣ M → s ≤ 6) :
    M ∣ 30 := by
  rw [← Nat.factorization_le_iff_dvd hM.ne' (by norm_num)]
  intro p
  by_cases hp : p.Prime
  · by_cases hpM : p ∣ M
    · have hp6 : p ≤ 6 := hprimele p hp hpM
      have hfact_le : M.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hpp : p ^ 2 ∣ M :=
          (hp.pow_dvd_iff_le_factorization hM.ne').mpr hgt
        have hpdvd : p ∣ M / p := by
          obtain ⟨k, hk⟩ := hpp
          refine ⟨k, ?_⟩
          rw [hk, pow_two, mul_assoc,
            Nat.mul_div_cancel_left _ hp.pos]
        exact hsq p hp hpM hpdvd
      interval_cases p <;>
        first
          | exact absurd hp (by decide)
          | (rw [factorization_thirty_apply (by decide)]; omega)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpM]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime M hp]
    exact Nat.zero_le _

/-- 归一化（含 1）最小消失多重集的分类。 -/
theorem minimal_classification_normalized {R : Multiset ℂ}
    (hmin : MinimalVanishing R) (hcard : R.card ≤ 6)
    (hroot : AllRootsOfUnity R) (h1 : (1 : ℂ) ∈ R) :
    IsPairPattern R ∨ IsTrianglePattern R
      ∨ IsPentagonPattern R ∨ IsExoticPattern R := by
  obtain ⟨M, hM, hR, hMmin⟩ := exists_minimal_conductor hroot
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M :=
    ⟨Complex.exp (2 * Real.pi * Complex.I * (((1:ℕ):ℂ) / (M:ℂ))),
      Complex.isPrimitiveRoot_exp_of_coprime 1 M hM.ne'
        (Nat.coprime_one_left M)⟩
  obtain ⟨hsq, hprimele⟩ :=
    conductor_squarefree_and_prime_le hmin hζ hM hR hMmin h1
  have hMdvd30 : M ∣ 30 :=
    dvd_thirty_of_conductor hM hsq
      (fun s hs hsM => le_trans (hprimele s hs hsM) hcard)
  by_cases h5 : 5 ∣ M
  · rcases pentagon_or_exotic_of_five_dvd hmin hcard hζ hM hR hMmin
        h1 h5 (hsq 5 (by decide) h5) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have hM6 : M ∣ 6 := by
      have hcop : Nat.Coprime M 5 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd
          (by decide : Nat.Prime 5)).mpr h5
      apply Nat.Coprime.dvd_of_dvd_mul_left hcop
      convert hMdvd30 using 1
    have h6 : ∀ z ∈ R, z ^ 6 = 1 := by
      obtain ⟨k, hk⟩ := hM6
      intro z hz
      rw [hk, pow_mul, hR z hz, one_pow]
    rcases pair_or_triangle_of_sixth_roots hmin hcard h6 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

lemma pairPattern_map_mul {S : Multiset ℂ} {z0 : ℂ}
    (hz0 : z0 ≠ 0) (h : IsPairPattern S) :
    IsPairPattern (S.map (· * z0)) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨a * z0, mul_ne_zero ha hz0, ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, neg_mul]

lemma trianglePattern_map_mul {S : Multiset ℂ} {z0 : ℂ}
    (hz0 : z0 ≠ 0) (h : IsTrianglePattern S) :
    IsTrianglePattern (S.map (· * z0)) := by
  obtain ⟨a, θ, ha, hθ, rfl⟩ := h
  refine ⟨a * z0, θ, mul_ne_zero ha hz0, hθ, ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, mul_right_comm]

lemma pentagonPattern_map_mul {S : Multiset ℂ} {z0 : ℂ}
    (hz0 : z0 ≠ 0) (h : IsPentagonPattern S) :
    IsPentagonPattern (S.map (· * z0)) := by
  obtain ⟨a, θ, ha, hθ5, hθ1, rfl⟩ := h
  refine ⟨a * z0, θ, mul_ne_zero ha hz0, hθ5, hθ1, ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, mul_right_comm]

lemma exoticPattern_map_mul {S : Multiset ℂ} {z0 : ℂ}
    (hz0 : z0 ≠ 0) (h : IsExoticPattern S) :
    IsExoticPattern (S.map (· * z0)) := by
  obtain ⟨a, θ, ha, hθ5, hθ1, rfl⟩ := h
  refine ⟨a * z0, θ, mul_ne_zero ha hz0, hθ5, hθ1, ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, mul_right_comm]

/-- **最小消失分类（长度 ≤ 6）**：对径对 / 三角形 /
五边形 / exotic 之一。 -/
theorem minimal_classification {S : Multiset ℂ}
    (hmin : MinimalVanishing S) (hcard : S.card ≤ 6)
    (hroot : AllRootsOfUnity S) :
    IsPairPattern S ∨ IsTrianglePattern S
      ∨ IsPentagonPattern S ∨ IsExoticPattern S := by
  obtain ⟨z0, hz0mem⟩ := Multiset.exists_mem_of_ne_zero hmin.1
  obtain ⟨n0, hn0, hz0root⟩ := hroot z0 hz0mem
  have hz0 : z0 ≠ 0 := by
    intro h
    rw [h] at hz0root
    simp [hn0] at hz0root
  set R : Multiset ℂ := S.map (· / z0) with hRdef
  have hS_eq : S = R.map (· * z0) := by
    rw [hRdef, Multiset.map_map]
    have hcomp : (· * z0) ∘ (· / z0) = id := by
      funext x
      simp [div_mul_cancel₀ x hz0]
    rw [hcomp, Multiset.map_id]
  have hcardR : R.card ≤ 6 := by
    rw [hRdef, Multiset.card_map]
    exact hcard
  have h1R : (1 : ℂ) ∈ R := by
    rw [hRdef, Multiset.mem_map]
    exact ⟨z0, hz0mem, div_self hz0⟩
  have hrootR : AllRootsOfUnity R := by
    intro z hz
    rw [hRdef, Multiset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨n, hn, hxroot⟩ := hroot x hx
    refine ⟨n * n0, mul_ne_zero hn hn0, ?_⟩
    rw [div_pow, pow_mul, hxroot, one_pow, mul_comm n n0,
      pow_mul, hz0root, one_pow, div_one]
  have hminR : MinimalVanishing R := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hmin.1
      rw [hS_eq, h]
      simp
    · have hsum : R.sum = S.sum / z0 := by
        rw [hRdef]
        simp [div_eq_mul_inv, Multiset.sum_map_mul_right]
      rw [hsum, hmin.2.1]
      simp
    · intro T hT hTne hTsum
      have hT'le : T.map (· * z0) ≤ S := by
        rw [hS_eq]
        exact Multiset.map_le_map hT
      have hT'ne : T.map (· * z0) ≠ 0 := by
        intro h
        apply hTne
        have hcard : (T.map (· * z0)).card = 0 := by rw [h]; simp
        rw [Multiset.card_map] at hcard
        exact Multiset.card_eq_zero.mp hcard
      have hT'sum : (T.map (· * z0)).sum = 0 := by
        rw [Multiset.sum_map_mul_right]
        simp [hTsum]
      have hT'eq : T.map (· * z0) = S :=
        hmin.2.2 _ hT'le hT'ne hT'sum
      have : T = (T.map (· * z0)).map (· / z0) := by
        rw [Multiset.map_map]
        have hcomp : (· / z0) ∘ (· * z0) = id := by
          funext x
          simp [mul_div_cancel_right₀ x hz0]
        rw [hcomp, Multiset.map_id]
      rw [this, hT'eq]
  rcases minimal_classification_normalized hminR hcardR hrootR h1R
    with h | h | h | h
  · rw [hS_eq]
    exact Or.inl (pairPattern_map_mul hz0 h)
  · rw [hS_eq]
    exact Or.inr (Or.inl (trianglePattern_map_mul hz0 h))
  · rw [hS_eq]
    exact Or.inr (Or.inr (Or.inl (pentagonPattern_map_mul hz0 h)))
  · rw [hS_eq]
    exact Or.inr (Or.inr (Or.inr (exoticPattern_map_mul hz0 h)))

/-! ## §7 长度 6 分类 -/

lemma exists_minimal_sub {S : Multiset ℂ} (hS : S ≠ 0)
    (hsum : S.sum = 0) (hroot : AllRootsOfUnity S) :
    ∃ T : Multiset ℂ, T ≤ S ∧ MinimalVanishing T
      ∧ AllRootsOfUnity T := by
  classical
  let 𝒯 : Multiset (Multiset ℂ) :=
    S.powerset.filter (fun T => T ≠ 0 ∧ T.sum = 0)
  have hS𝒯 : S ∈ 𝒯 :=
    Multiset.mem_filter.mpr
      ⟨Multiset.mem_powerset.mpr le_rfl, hS, hsum⟩
  have h𝒯ne : 𝒯 ≠ 0 := fun h => by
    rw [h] at hS𝒯
    simpa using hS𝒯
  obtain ⟨T, hT𝒯, hTmin⟩ :=
    Multiset.exists_min_image Multiset.card h𝒯ne
  rw [Multiset.mem_filter, Multiset.mem_powerset] at hT𝒯
  obtain ⟨hTS, hTne, hTsum⟩ := hT𝒯
  refine ⟨T, hTS, ⟨hTne, hTsum, ?_⟩,
    fun z hz => hroot z (Multiset.mem_of_le hTS hz)⟩
  intro U hUT hUne hUsum
  have hU𝒯 : U ∈ 𝒯 :=
    Multiset.mem_filter.mpr
      ⟨Multiset.mem_powerset.mpr (le_trans hUT hTS), hUne, hUsum⟩
  have hcard_le : T.card ≤ U.card := hTmin U hU𝒯
  exact Multiset.eq_of_le_of_card_le hUT hcard_le

lemma card_pairPattern {S : Multiset ℂ} (h : IsPairPattern S) :
    S.card = 2 := by
  obtain ⟨a, ha, rfl⟩ := h
  have hne : a ≠ -a := by
    intro h'
    have h0 : a = 0 := by
      have h2 : (2 : ℂ) * a = 0 := by linear_combination h'
      simpa using h2
    exact ha h0
  simp [hne]

lemma card_trianglePattern {S : Multiset ℂ}
    (h : IsTrianglePattern S) : S.card = 3 := by
  obtain ⟨a, θ, ha, hθ, rfl⟩ := h
  have hθ0 : θ ≠ 0 := by
    intro h'
    rw [h'] at hθ
    norm_num at hθ
  have hθ1 : θ ≠ 1 := by
    intro h'
    rw [h'] at hθ
    norm_num at hθ
  have hne1 : a ≠ a * θ := by
    intro h'
    have : θ = 1 := by
      have h'' : a * 1 = a * θ := by simpa using h'
      exact (mul_left_cancel₀ ha h'').symm
    exact hθ1 this
  have hne2 : a ≠ a * θ ^ 2 := by
    intro h'
    have hθ2 : θ ^ 2 = 1 := by
      have h'' : a * 1 = a * θ ^ 2 := by simpa using h'
      exact (mul_left_cancel₀ ha h'').symm
    rw [hθ2] at hθ
    have : θ = -2 := by linear_combination hθ
    rw [this] at hθ2
    norm_num at hθ2
  have hne3 : a * θ ≠ a * θ ^ 2 := by
    intro h'
    have hθ' : θ = θ ^ 2 := mul_left_cancel₀ ha h'
    have : θ * (1 - θ) = 0 := by linear_combination hθ'
    rcases mul_eq_zero.mp this with h'' | h''
    · exact hθ0 h''
    · apply hθ1
      linear_combination -h''
  simp

lemma card_pentagonPattern {S : Multiset ℂ}
    (h : IsPentagonPattern S) : S.card = 5 := by
  obtain ⟨a, θ, ha, hθ5, hθ1, rfl⟩ := h
  have hprim : IsPrimitiveRoot θ 5 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hdvd : orderOf θ ∣ 5 := orderOf_dvd_of_pow_eq_one hθ5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd
      with h | h
    · exfalso
      exact hθ1 (orderOf_eq_one_iff.mp h)
    · exact h
  have hne : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
      a * θ ^ i ≠ a * θ ^ j := by
    intro i j hi hj hij h
    exact hij (hprim.pow_inj hi hj (mul_left_cancel₀ ha h))
  simp

lemma card_exoticPattern {S : Multiset ℂ}
    (h : IsExoticPattern S) : S.card = 6 := by
  obtain ⟨a, θ, ha, hθ5, hθ1, rfl⟩ := h
  have hprim : IsPrimitiveRoot θ 5 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hdvd : orderOf θ ∣ 5 := orderOf_dvd_of_pow_eq_one hθ5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd
      with h | h
    · exfalso
      exact hθ1 (orderOf_eq_one_iff.mp h)
    · exact h
  have hne_pow : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
      a * θ ^ i ≠ a * θ ^ j := by
    intro i j hi hj hij h
    exact hij (hprim.pow_inj hi hj (mul_left_cancel₀ ha h))
  have hne_exotic : ∀ i : ℕ, i < 5 →
      a * θ ^ i ≠ a * (-ω3 ^ 2) ∧ a * θ ^ i ≠ a * (-ω3) := by
    intro i _
    constructor
    · intro h
      have h' : θ ^ i = -ω3 ^ 2 := mul_left_cancel₀ ha h
      have hpow : (θ ^ i) ^ 5 = (-ω3 ^ 2) ^ 5 := by rw [h']
      rw [← pow_mul, mul_comm i 5, pow_mul, hθ5, one_pow] at hpow
      have hω : (-ω3 ^ 2) ^ 5 = -ω3 := by
        have h' : (-ω3 ^ 2) ^ 5 = -(ω3 ^ 3) ^ 3 * ω3 := by ring
        rw [h', ω3_pow_three]
        norm_num
      rw [hω] at hpow
      have him := congrArg Complex.im hpow
      simp [ω3_im] at him
    · intro h
      have h' : θ ^ i = -ω3 := mul_left_cancel₀ ha h
      have hpow : (θ ^ i) ^ 5 = (-ω3) ^ 5 := by rw [h']
      rw [← pow_mul, mul_comm i 5, pow_mul, hθ5, one_pow] at hpow
      have hω : (-ω3) ^ 5 = -ω3 ^ 2 := by
        have h' : (-ω3) ^ 5 = -(ω3 ^ 3) * ω3 ^ 2 := by ring
        rw [h', ω3_pow_three]
        norm_num
      rw [hω] at hpow
      have him := congrArg Complex.im hpow
      simp [ω3_sq_im] at him
  have hne_ω : a * (-ω3 ^ 2) ≠ a * (-ω3) := by
    intro h
    have h' : -ω3 ^ 2 = -ω3 := mul_left_cancel₀ ha h
    have him := congrArg Complex.im h'
    simp [ω3_im, ω3_sq_im] at him
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have e1 : a * θ = a * θ ^ 1 := by simp
  rw [e1]
  simp

lemma sum_eq_zero_of_card_one_sub {S T : Multiset ℂ}
    (hTS : T ≤ S) (hsumS : S.sum = 0) (hsumT : T.sum = 0)
    (hcard : (S - T).card = 1)
    (hroot : AllRootsOfUnity S) : False := by
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hcard
  have hsum : (S - T).sum = 0 := by
    have h := add_tsub_cancel_of_le hTS
    have hsum2 : T.sum + (S - T).sum = S.sum := by
      rw [← Multiset.sum_add, h]
    rw [hsumT, hsumS] at hsum2
    simpa using hsum2
  rw [hz] at hsum
  simp only [Multiset.sum_singleton] at hsum
  have hz_mem : z ∈ S :=
    Multiset.mem_of_le (Multiset.sub_le_self _ _) (by rw [hz]; simp)
  obtain ⟨n, hn, hzroot⟩ := hroot z hz_mem
  rw [hsum, zero_pow hn] at hzroot
  exact one_ne_zero hzroot.symm

/-- **六元消失分类**：2+2+2 对径对 / 3+3 三角形 / exotic。 -/
theorem six_classification {S : Multiset ℂ}
    (hcard : S.card = 6) (hsum : S.sum = 0)
    (hroot : AllRootsOfUnity S) :
    (∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
      ∧ S = {a, -a, b, -b, c, -c})
    ∨ (∃ a b θ1 θ2 : ℂ, a ≠ 0 ∧ b ≠ 0
      ∧ θ1 ^ 2 + θ1 + 1 = 0 ∧ θ2 ^ 2 + θ2 + 1 = 0
      ∧ S = {a, a * θ1, a * θ1 ^ 2, b, b * θ2, b * θ2 ^ 2})
    ∨ IsExoticPattern S := by
  have hSne : S ≠ 0 := by
    intro h
    rw [h] at hcard
    simp at hcard
  obtain ⟨T, hTS, hTmin, hTroot⟩ :=
    exists_minimal_sub hSne hsum hroot
  have hTcard_le : T.card ≤ 6 := by
    have h := Multiset.card_le_card hTS
    omega
  have hUroot : ∀ U : Multiset ℂ, U ≤ S → AllRootsOfUnity U :=
    fun U hU z hz => hroot z (Multiset.mem_of_le hU hz)
  have hUsum : ∀ U : Multiset ℂ, U ≤ S → U.sum = 0 →
      (S - U).sum = 0 := by
    intro U hU hUsum
    have h := add_tsub_cancel_of_le hU
    have hsum2 : U.sum + (S - U).sum = S.sum := by
      rw [← Multiset.sum_add, h]
    rw [hUsum, hsum] at hsum2
    simpa using hsum2
  rcases minimal_classification hTmin hTcard_le hTroot
    with hT | hT | hT | hT
  · -- T 对径对，余 4 元
    obtain ⟨a, ha, rfl⟩ := hT
    set U : Multiset ℂ := S - {a, -a} with hUdef
    have hUcard : U.card = 4 := by
      rw [hUdef, Multiset.card_sub hTS,
        card_pairPattern ⟨a, ha, rfl⟩, hcard]
    have hUne : U ≠ 0 := by
      intro h
      rw [h] at hUcard
      simp at hUcard
    have hUsum0 : U.sum = 0 :=
      hUsum _ hTS (by simp)
    obtain ⟨T2, hT2U, hT2min, hT2root⟩ :=
      exists_minimal_sub hUne hUsum0
        (hUroot U (Multiset.sub_le_self _ _))
    have hT2card_le : T2.card ≤ 6 := by
      have h := Multiset.card_le_card hT2U
      omega
    rcases minimal_classification hT2min hT2card_le hT2root
      with hT2 | hT2 | hT2 | hT2
    · obtain ⟨b, hb, rfl⟩ := hT2
      set U2 : Multiset ℂ := U - {b, -b} with hU2def
      have hU2card : U2.card = 2 := by
        rw [hU2def, Multiset.card_sub hT2U,
          card_pairPattern ⟨b, hb, rfl⟩, hUcard]
      have hU2ne : U2 ≠ 0 := by
        intro h
        rw [h] at hU2card
        simp at hU2card
      have hU2sum : U2.sum = 0 := by
        have h := add_tsub_cancel_of_le hT2U
        have hsum2 : ({b, -b} : Multiset ℂ).sum + U2.sum
            = U.sum := by
          rw [← Multiset.sum_add, h]
        simp [hUsum0] at hsum2
        exact hsum2
      obtain ⟨T3, hT3U2, hT3min, hT3root⟩ :=
        exists_minimal_sub hU2ne hU2sum
          (hUroot U2 (le_trans (Multiset.sub_le_self _ _)
            (Multiset.sub_le_self _ _)))
      have hT3card_le : T3.card ≤ 6 := by
        have h := Multiset.card_le_card hT3U2
        omega
      rcases minimal_classification hT3min hT3card_le hT3root
        with hT3 | hT3 | hT3 | hT3
      · obtain ⟨c, hc, rfl⟩ := hT3
        have hU2eq : U2 = {c, -c} :=
          (Multiset.eq_of_le_of_card_le hT3U2 (by
            rw [card_pairPattern ⟨c, hc, rfl⟩, hU2card])).symm
        left
        refine ⟨a, b, c, ha, hb, hc, ?_⟩
        have hS1 : S = {a, -a} + U :=
          (add_tsub_cancel_of_le hTS).symm
        have hU1 : U = {b, -b} + U2 :=
          (add_tsub_cancel_of_le hT2U).symm
        rw [hS1, hU1, hU2eq]
        rfl
      · have h := Multiset.card_le_card hT3U2
        rw [card_trianglePattern hT3, hU2card] at h
        omega
      · have h := Multiset.card_le_card hT3U2
        rw [card_pentagonPattern hT3, hU2card] at h
        omega
      · have h := Multiset.card_le_card hT3U2
        rw [card_exoticPattern hT3, hU2card] at h
        omega
    · exfalso
      have hcard_sub : (U - T2).card = 1 := by
        rw [Multiset.card_sub hT2U,
          card_trianglePattern hT2, hUcard]
      exact sum_eq_zero_of_card_one_sub hT2U hUsum0 hT2min.2.1
        hcard_sub (hUroot U (Multiset.sub_le_self _ _))
    · have h := Multiset.card_le_card hT2U
      rw [card_pentagonPattern hT2, hUcard] at h
      omega
    · have h := Multiset.card_le_card hT2U
      rw [card_exoticPattern hT2, hUcard] at h
      omega
  · -- T 三角形，余 3 元
    obtain ⟨a, θ1, ha, hθ1, rfl⟩ := hT
    set U : Multiset ℂ := S - {a, a * θ1, a * θ1 ^ 2} with hUdef
    have hUcard : U.card = 3 := by
      rw [hUdef, Multiset.card_sub hTS,
        card_trianglePattern ⟨a, θ1, ha, hθ1, rfl⟩, hcard]
    have hUne : U ≠ 0 := by
      intro h
      rw [h] at hUcard
      simp at hUcard
    have hUsum0 : U.sum = 0 := by
      show (S - {a, a * θ1, a * θ1 ^ 2}).sum = 0
      apply hUsum _ hTS
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      have hθ : θ1 ^ 2 = -θ1 - 1 := by linear_combination hθ1
      rw [hθ]
      ring
    obtain ⟨T2, hT2U, hT2min, hT2root⟩ :=
      exists_minimal_sub hUne hUsum0
        (hUroot U (Multiset.sub_le_self _ _))
    have hT2card_le : T2.card ≤ 6 := by
      have h := Multiset.card_le_card hT2U
      omega
    rcases minimal_classification hT2min hT2card_le hT2root
      with hT2 | hT2 | hT2 | hT2
    · exfalso
      have hcard_sub : (U - T2).card = 1 := by
        rw [Multiset.card_sub hT2U,
          card_pairPattern hT2, hUcard]
      exact sum_eq_zero_of_card_one_sub hT2U hUsum0 hT2min.2.1
        hcard_sub (hUroot U (Multiset.sub_le_self _ _))
    · obtain ⟨b, θ2, hb, hθ2, rfl⟩ := hT2
      have hUeq : U = {b, b * θ2, b * θ2 ^ 2} :=
        (Multiset.eq_of_le_of_card_le hT2U (by
          rw [card_trianglePattern ⟨b, θ2, hb, hθ2, rfl⟩,
            hUcard])).symm
      right
      left
      refine ⟨a, b, θ1, θ2, ha, hb, hθ1, hθ2, ?_⟩
      have hS1 : S = {a, a * θ1, a * θ1 ^ 2} + U :=
        (add_tsub_cancel_of_le hTS).symm
      rw [hS1, hUeq]
      rfl
    · have h := Multiset.card_le_card hT2U
      rw [card_pentagonPattern hT2, hUcard] at h
      omega
    · have h := Multiset.card_le_card hT2U
      rw [card_exoticPattern hT2, hUcard] at h
      omega
  · -- T 五边形，余 1 元不可能
    exfalso
    have hcard_sub : (S - T).card = 1 := by
      rw [Multiset.card_sub hTS, card_pentagonPattern hT,
        hcard]
    exact sum_eq_zero_of_card_one_sub hTS hsum hTmin.2.1
      hcard_sub hroot
  · -- T exotic，T = S
    right
    right
    have hTeq : T = S :=
      Multiset.eq_of_le_of_card_le hTS (by
        rw [card_exoticPattern hT, hcard])
    rwa [hTeq] at hT

/-! ## §8 六项真例（含 exotic） -/

/-- 本原五次根 `ζ₅ = exp(2πi/5)`。 -/
noncomputable def ζ5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((1:ℕ):ℂ) / ((5:ℕ):ℂ)))

theorem isPrimitiveRoot_ζ5 : IsPrimitiveRoot ζ5 5 :=
  Complex.isPrimitiveRoot_exp_of_coprime 1 5 (by norm_num)
    (by decide)

theorem ζ5_pow_five : ζ5 ^ 5 = 1 := isPrimitiveRoot_ζ5.pow_eq_one

theorem ζ5_ne_one : ζ5 ≠ 1 :=
  isPrimitiveRoot_ζ5.ne_one (by norm_num)

theorem ζ5_ne_zero : ζ5 ≠ 0 :=
  isPrimitiveRoot_ζ5.ne_zero (by norm_num)

theorem sum_pentagon_ζ5 :
    ({1, ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4} : Multiset ℂ).sum = 0 := by
  have h := isPrimitiveRoot_ζ5.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  linear_combination h


lemma ω3_re : ω3.re = -1 / 2 := by simp [ω3]

lemma ω3_sq_re : (ω3 ^ 2).re = -1 / 2 := by
  have h : ω3 ^ 2 = -1 - ω3 := by linear_combination ω3_sq_add
  rw [h]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, ω3_re]
  norm_num

lemma ne_of_im_ne {x y : ℂ} (h : x.im ≠ y.im) : x ≠ y :=
  fun h' => h (congrArg Complex.im h')

lemma ne_of_re_ne {x y : ℂ} (h : x.re ≠ y.re) : x ≠ y :=
  fun h' => h (congrArg Complex.re h')

theorem card_six_values₁ :
    ({1, -1, ω3, -ω3, ω3 ^ 2, -ω3 ^ 2} : Multiset ℂ).card = 6 := by
  simp

theorem card_six_values₂ :
    ({1, ω3, ω3 ^ 2, -1, -ω3, -ω3 ^ 2} : Multiset ℂ).card = 6 := by
  simp

/-- 真例 1：对径对。 -/
theorem example_pair :
    IsPairPattern ({1, -1} : Multiset ℂ)
      ∧ ({1, -1} : Multiset ℂ).sum = 0
      ∧ ({1, -1} : Multiset ℂ).card = 2 :=
  ⟨⟨1, one_ne_zero, rfl⟩, by simp, by simp⟩

/-- 真例 2：三角形。 -/
theorem example_triangle :
    IsTrianglePattern ({1, ω3, ω3 ^ 2} : Multiset ℂ)
      ∧ ({1, ω3, ω3 ^ 2} : Multiset ℂ).sum = 0
      ∧ ({1, ω3, ω3 ^ 2} : Multiset ℂ).card = 3 := by
  refine ⟨⟨1, ω3, one_ne_zero, ω3_sq_add, by simp⟩, ?_,
    card_trianglePattern ⟨1, ω3, one_ne_zero, ω3_sq_add, by simp⟩⟩
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  linear_combination ω3_sq_add

/-- 真例 3：五边形。 -/
theorem example_pentagon :
    IsPentagonPattern ({1, ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4}
      : Multiset ℂ)
      ∧ ({1, ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4} : Multiset ℂ).sum = 0
      ∧ ({1, ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4} : Multiset ℂ).card
        = 5 :=
  ⟨⟨1, ζ5, one_ne_zero, ζ5_pow_five, ζ5_ne_one, by simp⟩,
    sum_pentagon_ζ5,
    card_pentagonPattern
      ⟨1, ζ5, one_ne_zero, ζ5_pow_five, ζ5_ne_one, by simp⟩⟩

/-- 真例 4：exotic（一五边形根换成两本原六次根）。 -/
theorem example_exotic :
    IsExoticPattern ({ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4,
        -ω3 ^ 2, -ω3} : Multiset ℂ)
      ∧ ({ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4,
        -ω3 ^ 2, -ω3} : Multiset ℂ).sum = 0
      ∧ ({ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4,
        -ω3 ^ 2, -ω3} : Multiset ℂ).card = 6 := by
  have hpat : IsExoticPattern ({ζ5, ζ5 ^ 2, ζ5 ^ 3, ζ5 ^ 4,
      -ω3 ^ 2, -ω3} : Multiset ℂ) :=
    ⟨1, ζ5, one_ne_zero, ζ5_pow_five, ζ5_ne_one, by simp⟩
  refine ⟨hpat, ?_, card_exoticPattern hpat⟩
  have h := isPrimitiveRoot_ζ5.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  linear_combination h - ω3_sq_add

/-- 真例 5：2+2+2 三对径对。 -/
theorem example_three_pairs :
    (∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
      ∧ ({1, -1, ω3, -ω3, ω3 ^ 2, -ω3 ^ 2} : Multiset ℂ)
        = {a, -a, b, -b, c, -c})
      ∧ ({1, -1, ω3, -ω3, ω3 ^ 2, -ω3 ^ 2}
        : Multiset ℂ).sum = 0
      ∧ ({1, -1, ω3, -ω3, ω3 ^ 2, -ω3 ^ 2}
        : Multiset ℂ).card = 6 := by
  exact ⟨⟨1, ω3, ω3 ^ 2, one_ne_zero, ω3_ne_zero,
    pow_ne_zero 2 ω3_ne_zero, rfl⟩, by simp, card_six_values₁⟩

/-- 真例 6：3+3 两三角形。 -/
theorem example_two_triangles :
    (∃ a b θ1 θ2 : ℂ, a ≠ 0 ∧ b ≠ 0
      ∧ θ1 ^ 2 + θ1 + 1 = 0 ∧ θ2 ^ 2 + θ2 + 1 = 0
      ∧ ({1, ω3, ω3 ^ 2, -1, -ω3, -ω3 ^ 2} : Multiset ℂ)
        = {a, a * θ1, a * θ1 ^ 2, b, b * θ2, b * θ2 ^ 2})
      ∧ ({1, ω3, ω3 ^ 2, -1, -ω3, -ω3 ^ 2}
        : Multiset ℂ).sum = 0
      ∧ ({1, ω3, ω3 ^ 2, -1, -ω3, -ω3 ^ 2}
        : Multiset ℂ).card = 6 := by
  refine ⟨⟨1, -1, ω3, ω3, one_ne_zero, by norm_num, ω3_sq_add,
    ω3_sq_add, by simp⟩, ?_, ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    ring
  · exact card_six_values₂

/-! ## §9 与 56A 接收器的接口

分类本身不闭合 Bell Thm 10.7/10.11/10.13/10.14 的伙伴
周期性与一致标记论证；下面只把分类接到 56A 的行消失上：
六点岸在伙伴非零差处的字符值多重集必为 2+2+2 / 3+3 /
exotic 之一。共补集仍走 56A 条件接收器（证书存在性未证），
Odd23 基数 6 无条件替换仍未闭合，残余 `{6,3p,6p}` 不变。 -/

/-- 六点岸字符值多重集的分类（56A 行消失 + 六元分类）。 -/
theorem shore_six_pattern {N : ℕ} [NeZero N]
    {S A : Finset (ZMod N)} (hS : S.card = 6)
    (hspec : SquareBatch56A.IsCyclicSpectralPair S A)
    {a a' : ZMod N} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    (∃ x y z : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0
      ∧ S.val.map (SquareBatch56A.cycChar (a' - a))
        = {x, -x, y, -y, z, -z})
    ∨ (∃ x y θ1 θ2 : ℂ, x ≠ 0 ∧ y ≠ 0
      ∧ θ1 ^ 2 + θ1 + 1 = 0 ∧ θ2 ^ 2 + θ2 + 1 = 0
      ∧ S.val.map (SquareBatch56A.cycChar (a' - a))
        = {x, x * θ1, x * θ1 ^ 2, y, y * θ2, y * θ2 ^ 2})
    ∨ IsExoticPattern
        (S.val.map (SquareBatch56A.cycChar (a' - a))) := by
  apply six_classification
  · rw [Multiset.card_map]
    exact hS
  · have h := SquareBatch56A.shore_char_sum_eq_zero hspec ha ha' hne
    rw [Finset.sum] at h
    exact h
  · intro z hz
    rw [Multiset.mem_map] at hz
    obtain ⟨s, -, rfl⟩ := hz
    refine ⟨N, NeZero.ne N, ?_⟩
    unfold SquareBatch56A.cycChar
    rw [← AddChar.map_nsmul_eq_pow]
    have h0 : N • ((a' - a) * s) = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [h0]
    simp

open SquareMissing in
/-- 56A 条件接收器原样保留：分类未证证书存在性，
不标 Odd23 基数 6 无条件闭合。 -/
theorem exists_common_six_of_certificate_57A {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hcert : SquareBatch53C.HasPackingCertificate53 S) :
    ∃ C' : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p),
        IsSpectralPair S Y →
        TilesWith Y C' :=
  SquareBatch56A.exists_common_six_of_certificate hS hcert

/-! ## 验收登记

* 已真证：Mann 素数层刚性（`s∣M/s` 类系数全零；
  `s∤M/s` 类系数成比例）、最小阶无平方因子且素因子 ≤ 长度、
  最小消失长度 ≤ 6 分类（对径对/三角形/五边形/exotic）、
  六元消失分类（2+2+2 / 3+3 / exotic）、六项真例
  （对径对、三角形、五边形、exotic、2+2+2、3+3）、
  六点岸字符值模式（56A 行消失接口）。
* 未证（精确残余）：Bell Thm 10.7 排除、Lemma 10.8–10.10、
  Thm 10.11 伙伴周期二分、Thm 10.13 一致纯阶标记、
  Thm 10.14 补集 `B(α,β)` 证书存在性；故 primitive 六点
  共补集本体与 Odd23 基数 6 无条件替换仍未闭合，
  残余 `{6,3p,6p}` 不变。Bell §10 case 记号本次未核到原文，
  本文件用描述性命名，不臆测 kind 名。
* 顶层双向仍条件，不标过 Lean。
-/

#check @mann_class
#check @conductor_squarefree_and_prime_le
#check @minimal_classification
#check @six_classification
#check @example_exotic
#check @shore_six_pattern
#print axioms mann_class
#print axioms conductor_squarefree_and_prime_le
#print axioms minimal_classification
#print axioms six_classification
#print axioms example_exotic
#print axioms shore_six_pattern
#print axioms exists_common_six_of_certificate_57A

end PaqBRC.SquareBatch57A
