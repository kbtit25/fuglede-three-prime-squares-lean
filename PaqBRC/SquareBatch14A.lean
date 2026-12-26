module

public import PaqBRC.SquareBatch13E
public import PaqBRC.FiberSaturation

@[expose] public section

/-!
# 三平方 batch14 A 路：T1+T2' ⇒ 数字补集本体 + 下游共同补集去 `hDig`

## 签名缺陷登记（`SquareBatch13E.T2DigitalComplementInput`）

coordination 任务原要求提供
`PaqBRC.SquareBatch13E.T2DigitalComplementInput` 并接入下游
`common_complement_of_t2_digital`。但该 `Input` 字面只有
`ReverseT2.FiniteT2'` 前提，没有 T1 / 铺砌 / 基数前提，单独为假：
(T2) 本身不蕴含基数条件。例如两轴集 `A = {(0,0), (0,2)} ⊂ ZMod 2 × ZMod 3`
（第三轴哑轴）的纯标记表为空（轴 0 纯和为 `2 ≠ 0`，轴 1 纯和为
`1 + ω² ≠ 0`），于是 `FiniteT2'` 空真（一切非零层级组合都要求某个
不存在的纯零点），但数字补集是全群，`|A|·|D| ≠ |G|`，不可能铺砌。
故**不硬证该字面 `Input`**。

正确关闭方式：下游 `common_complement_of_t2_digital` 本来就有
`htiles`（每版本真铺砌）前提。真铺砌经已证的
`ReverseT1.finiteT1_of_tiles` 给 T1，`LiT2Input` 给 T2'，于是
T1+T2' ⇒ 数字补集铺砌的本体定理（本文件 §3，
`existsUnique_add_digitalComplement`）逐版本适用，构造显式
`F = commonComplementF`（§4）后消费
`InactiveCarry.exists_common_complement`，得到与
`common_complement_of_t2_digital` 相同结论但去掉 `F` 与 `hDig`
参数的新定理 `common_complement_of_li_t2`。
`T2DigitalComplementInput` 不再被下游需要（字面为假、被绕过）；
仍存显式 Prop 只剩 `SquareBatch13E.LiT2Input`（及 13E §6 的
第 1/3 步残余签名，本几何实例已接）。

## 本体（§1–§3）

三轴群 `G = ZMod (q^a) × ZMod (r^b) × ZMod (p^B)`（轴序同
SquareBatch13E：轴 0 = `q^a`，轴 1 = `r^b`，轴 2 = `p^B`）。
数字补集 `D`：各轴标记层 `k`（`CRTBox.PureZero A i k`，即
`k ∈ pureLevels A i`）的数字为 0、未标记层自由；轴 `s^e` 上
`D_s = {x | ∀ j : Fin e, j+1 ∈ marks → digit x j = 0}`，
`digit` 用 `SupportTiling.digit`（`digit x j = x.val / s^j % s`），
即自由数字是 `s^(k-1)` 位（`k` 未标记）。注意与
`SupportTiling.Complement` 的 marks 约定（`j = L - k`，谱侧约定）
不同，不要混。

定理：`FiniteT1 A` + `ReverseT2.FiniteT2' A`（`q r p` 为素数；
两两不同其实不需要，三轴独立）⇒
`∀ z, ∃! w : A × D, w.1.val + w.2.val = z`
（`A` 非空由 T1 自动：`|A|` 是素数幂乘积 `> 0`）。
证明 Fourier：`ξ ≠ 0` 时 `fourier A ξ * fourier D ξ = 0`——
某轴分量阶 `s^k`（`k ≥ 1`）未标记则 `D` 该轴字符和为零
（`digit_{k-1}` 自由求和给出 `s` 次单位根几何和为零；
`D` 字符和按轴、轴内按 digit 因子化，digit 双射 +
`Finset.prod_sum`）；否则所有非平凡分量阶都标记，
`FiniteT2'` 给 `fourier A ξ = 0`。零频 `|A|·|D| = |G|` 由 T1
与 `|D| = ∏ s^(e - |marks|)` 算。最后 Fourier 反演
（正交关系 `sum_univ_productChar_eq_zero`）得表示数恒为 1。

禁令遵守：本体不调用旧 `FiniteT2`、通用 FKMS、Fan–Kiss、
`LiT2Input`（后者只出现在下游组装 §4 的显式前提里）。
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace PaqBRC.SquareBatch14A

open Finset
open PaqBRC.ReverseDirection
open PaqBRC.PrefixRankNorm
open PaqBRC.InactiveCarry

/-! ## 1. 单轴数字补集：定义、基数、字符和因子化 -/

/-- 单轴数字补集：标记层 `k ∈ M` 的数字位 `k-1` 取 0，其余位自由。
`M` 中超出 `[1, e]` 的层级不产生约束（`j + 1 ∈ M` 只看 `j < e`）。 -/
def axisComplement (s e : ℕ) [NeZero s] (M : Finset ℕ) :
    Finset (ZMod (s ^ e)) :=
  Finset.univ.filter (fun x => ∀ j : Fin e, j.val + 1 ∈ M →
    SupportTiling.digit x j = 0)

theorem mem_axisComplement {s e : ℕ} [NeZero s] {M : Finset ℕ}
    {x : ZMod (s ^ e)} :
    x ∈ axisComplement s e M ↔
      ∀ j : Fin e, j.val + 1 ∈ M → SupportTiling.digit x j = 0 := by
  simp [axisComplement]

/-- 单轴数字补集基数：`|D_s| = s^(e - |M|)`（`M ⊆ [1, e]`）。
经 `FiberSaturation.card_digitZero`（digit 双射计数）。 -/
theorem card_axisComplement {s e : ℕ} [NeZero s] {M : Finset ℕ}
    (hM : M ⊆ Finset.Icc 1 e) :
    (axisComplement s e M).card = s ^ (e - M.card) := by
  classical
  let S : Finset (Fin e) := Finset.univ.filter (fun j => j.val + 1 ∈ M)
  have hS : S.card = M.card := by
    have himage : S.image (fun j : Fin e => j.val + 1) = M := by
      ext k
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hk
        have hk' := hM hk
        rw [Finset.mem_Icc] at hk'
        exact ⟨⟨k - 1, by omega⟩, by
          show (k - 1) + 1 ∈ M
          rwa [Nat.sub_add_cancel hk'.1], by
          show (k - 1) + 1 = k
          omega⟩
    rw [← himage, Finset.card_image_of_injective]
    intro j₁ j₂ h
    apply Fin.ext
    change j₁.val + 1 = j₂.val + 1 at h
    omega
  have heq : axisComplement s e M
      = Finset.univ.filter (fun u : ZMod (s ^ e) =>
          ∀ j ∈ S, SupportTiling.digit u j = 0) := by
    ext x
    simp only [mem_axisComplement, Finset.mem_filter, Finset.mem_univ,
      true_and, S]
  rw [heq, FiberSaturation.card_digitZero, hS]

/-- 自然数的 `s` 进制 digit 展开（低位在前）。 -/
theorem nat_eq_sum_digits {s : ℕ} (hs : 0 < s) :
    ∀ (e n : ℕ), n < s ^ e →
      n = ∑ j : Fin e, (n / s ^ j.val % s) * s ^ j.val := by
  intro e
  induction e with
  | zero =>
    intro n hn
    simp [Nat.lt_one_iff.mp hn]
  | succ e ih =>
    intro n hn
    have hdiv : n / s < s ^ e := by
      rw [Nat.div_lt_iff_lt_mul hs]
      have : s ^ (e + 1) = s ^ e * s := pow_succ s e
      omega
    calc n = n % s + s * (n / s) := (Nat.mod_add_div n s).symm
      _ = (n / s ^ (0 : Fin (e + 1)).val % s) * s ^ (0 : Fin (e + 1)).val
          + ∑ j : Fin e, (n / s ^ j.succ.val % s) * s ^ j.succ.val := by
        rw [ih (n / s) hdiv, Finset.mul_sum]
        congr 1
        · simp
        · apply Finset.sum_congr rfl
          intro j _
          have h1 : n / s ^ j.succ.val = (n / s) / s ^ j.val := by
            show n / s ^ (j.val + 1) = (n / s) / s ^ j.val
            rw [pow_succ', Nat.div_div_eq_div_mul]
          rw [h1]
          show s * ((n / s / s ^ j.val % s) * s ^ j.val)
            = (n / s / s ^ j.val % s) * s ^ (j.val + 1)
          rw [pow_succ]
          ring
      _ = ∑ j : Fin (e + 1), (n / s ^ j.val % s) * s ^ j.val :=
        (Fin.sum_univ_succ
          (fun j : Fin (e + 1) => (n / s ^ j.val % s) * s ^ j.val)).symm

/-- `x.val` 的 digit 展开。 -/
theorem val_eq_sum_digit {s e : ℕ} [NeZero s] (x : ZMod (s ^ e)) :
    x.val = ∑ j : Fin e, (SupportTiling.digit x j).val * s ^ j.val :=
  nat_eq_sum_digits (NeZero.pos s) e x.val (ZMod.val_lt x)

/-- `AddChar` 对有限和的乘积化（归纳版）。 -/
theorem addChar_sum_eq_prod {A : Type*} [AddCommMonoid A]
    (ψ : AddChar A ℂ) {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (f : ι → A) :
    ψ (∑ i ∈ t, f i) = ∏ i ∈ t, ψ (f i) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih,
      Finset.prod_insert ha]

/-- 单点字符的 digit 因子化：
`stdAddChar (x * ξ) = ∏ j, stdAddChar (s^j • ξ) ^ (digit x j)`。 -/
theorem stdAddChar_mul_eq_prod_digit {s e : ℕ} [NeZero s]
    (x ξ : ZMod (s ^ e)) :
    ZMod.stdAddChar (x * ξ)
      = ∏ j : Fin e, (ZMod.stdAddChar (s ^ j.val • ξ)) ^
          (SupportTiling.digit x j).val := by
  have hx : x * ξ
      = ∑ j : Fin e, (SupportTiling.digit x j).val • (s ^ j.val • ξ) := by
    have h1 : x = ((∑ j : Fin e,
        (SupportTiling.digit x j).val * s ^ j.val : ℕ) : ZMod (s ^ e)) := by
      rw [← val_eq_sum_digit x, ZMod.natCast_zmod_val]
    conv_lhs => rw [h1]
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.cast_mul, mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul]
  rw [hx, addChar_sum_eq_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [AddChar.map_nsmul_eq_pow]

/-- `Finset.prod_sum` 的 `Fintype.piFinset` 形式。 -/
theorem prod_sum_piFinset {ι κ : Type*} [DecidableEq ι] [Fintype ι]
    (T : ι → Finset κ) (g : ι → κ → ℂ) :
    (∏ j, ∑ t ∈ T j, g j t)
      = ∑ w ∈ Fintype.piFinset T, ∏ j, g j (w j) := by
  rw [Finset.prod_sum, Finset.sum_univ_pi]
  apply Finset.sum_congr rfl
  intro w _
  exact Finset.prod_attach Finset.univ (fun j => g j (w j))

/-- 单轴数字补集字符和的 digit 因子化：每位独立求和，
标记位只取 digit 0（贡献 1），自由位取遍 `Fin s`。 -/
theorem axisCharSum_eq_prod {s e : ℕ} [NeZero s] (M : Finset ℕ)
    (ξ : ZMod (s ^ e)) :
    (∑ x ∈ axisComplement s e M, ZMod.stdAddChar (x * ξ))
      = ∏ j : Fin e, ∑ t ∈ (if j.val + 1 ∈ M then ({0} : Finset (Fin s))
          else Finset.univ),
          (ZMod.stdAddChar (s ^ j.val • ξ)) ^ t.val := by
  classical
  have hbij : Function.Bijective (SupportTiling.digit (p := s) (D := e)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨SupportTiling.digit_injective, ?_⟩
    simp [ZMod.card]
  let E : ZMod (s ^ e) ≃ (Fin e → Fin s) := Equiv.ofBijective _ hbij
  have hdigit : ∀ w : Fin e → Fin s, SupportTiling.digit (E.symm w) = w :=
    fun w => Equiv.apply_symm_apply E w
  have hmap : axisComplement s e M
      = (Fintype.piFinset (fun j : Fin e =>
          if j.val + 1 ∈ M then ({0} : Finset (Fin s)) else Finset.univ)).map
        ⟨E.symm, E.symm.injective⟩ := by
    ext x
    simp only [mem_axisComplement, Finset.mem_map, Fintype.mem_piFinset,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      refine ⟨SupportTiling.digit x, ?_, E.symm_apply_apply x⟩
      intro j
      show SupportTiling.digit x j ∈
        (if j.val + 1 ∈ M then ({0} : Finset (Fin s)) else Finset.univ)
      by_cases hj : j.val + 1 ∈ M
      · rw [ite_eq_left hj, Finset.mem_singleton]
        exact h j hj
      · rw [ite_eq_right hj]
        exact Finset.mem_univ _
    · rintro ⟨w, hw, rfl⟩
      intro j hj
      rw [hdigit]
      have hmem := hw j
      change w j ∈ (if j.val + 1 ∈ M then ({0} : Finset (Fin s))
        else Finset.univ) at hmem
      rw [ite_eq_left hj, Finset.mem_singleton] at hmem
      exact hmem
  rw [hmap, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [prod_sum_piFinset]
  apply Finset.sum_congr rfl
  intro w _
  rw [stdAddChar_mul_eq_prod_digit, hdigit]

/-- 未标记层级 `k`（`1 ≤ k ≤ e`）处频率阶为 `s^k` 时，
单轴数字补集字符和为零：第 `k-1` 位自由，
`ω = stdAddChar (s^(k-1) • ξ)` 是 `s` 次单位根且 `ω ≠ 1`，
几何和为零。 -/
theorem axisCharSum_eq_zero_of_unmarked {s e k : ℕ} [NeZero s]
    (hs : s.Prime)
    {M : Finset ℕ} (hk1 : 1 ≤ k) (hke : k ≤ e) (hkM : k ∉ M)
    {ξ : ZMod (s ^ e)} (hord : addOrderOf ξ = s ^ k) :
    (∑ x ∈ axisComplement s e M, ZMod.stdAddChar (x * ξ)) = 0 := by
  classical
  rw [axisCharSum_eq_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨k - 1, by omega⟩)
  have hj : (⟨k - 1, by omega⟩ : Fin e).val + 1 = k := by
    show k - 1 + 1 = k
    omega
  rw [hj, ite_eq_right hkM]
  set ω : ℂ := ZMod.stdAddChar (s ^ (k - 1) • ξ) with hω
  have hω1 : ω ≠ 1 := by
    intro h
    have hzero : s ^ (k - 1) • ξ = 0 := by
      apply ZMod.injective_stdAddChar (a₂ := 0)
      rw [← hω, h, AddChar.map_zero_eq_one]
    have hdvd : s ^ k ∣ s ^ (k - 1) := by
      rw [← hord]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    have hle : k ≤ k - 1 :=
      (Nat.pow_dvd_pow_iff_le_right hs.one_lt).mp hdvd
    omega
  have hωs : ω ^ s = 1 := by
    rw [hω, ← AddChar.map_nsmul_eq_pow, smul_smul]
    have hmul : s * s ^ (k - 1) = s ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    rw [hmul, ← hord, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hsum : (∑ t : Fin s, ω ^ t.val) = ∑ i ∈ Finset.range s, ω ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => ω ^ i) s
  rw [hsum]
  have hgeom := geom_sum_mul ω s
  rw [hωs, sub_self] at hgeom
  rcases mul_eq_zero.mp hgeom with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hω1

/-- 素数幂轴上元素阶必为素数幂 `s^k`（`k ≤ e`）。 -/
theorem exists_addOrderOf_eq_pow {s e : ℕ} (hs : s.Prime)
    (ξ : ZMod (s ^ e)) : ∃ k ≤ e, addOrderOf ξ = s ^ k := by
  letI : NeZero s := ⟨hs.pos.ne'⟩
  have hdvd : addOrderOf ξ ∣ s ^ e := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  exact (Nat.dvd_prime_pow hs).mp hdvd

/-- 非平凡频率的单轴全群字符和为零（平移论证）。 -/
theorem sum_stdAddChar_mul_eq_zero {n : ℕ} [NeZero n]
    {c : ZMod n} (hc : c ≠ 0) :
    (∑ t : ZMod n, ZMod.stdAddChar (t * c)) = 0 := by
  simpa [hc] using
    AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar n)

/-! ## 2. 三轴数字补集：定义、基数、Fourier 因子化 -/

/-- 三轴数字补集（标记表版）：轴 0/1/2 的标记表分别为
`M0 M1 M2`，各轴标记位 digit 取 0。 -/
def digitalComplementOfMarks {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p] (M0 M1 M2 : Finset ℕ) :
    Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :=
  axisComplement q a M0 ×ˢ
    (axisComplement r b M1 ×ˢ axisComplement p B M2)

/-- `A` 的数字补集：标记表取 `A` 自身的纯零点层级表
`pureLevels A i`（轴序 `q^a, r^b, p^B`）。 -/
noncomputable def digitalComplement {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (A : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B))) :
    Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :=
  digitalComplementOfMarks
    (pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B) A 0)
    (pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B) A 1)
    (pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B) A 2)

/-- 直积集的 Fourier 和按轴因子化。 -/
theorem fourier_product {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (S0 : Finset (ZMod m)) (S1 : Finset (ZMod n)) (S2 : Finset (ZMod k))
    (ξ : ZMod m × ZMod n × ZMod k) :
    fourier (S0 ×ˢ (S1 ×ˢ S2)) ξ
      = (∑ x ∈ S0, ZMod.stdAddChar (x * ξ.1))
        * (∑ y ∈ S1, ZMod.stdAddChar (y * ξ.2.1))
        * (∑ z ∈ S2, ZMod.stdAddChar (z * ξ.2.2)) := by
  have hsplit : (∑ x ∈ S0 ×ˢ (S1 ×ˢ S2), PaqBRC.productChar x ξ)
      = ∑ x ∈ S0, ∑ y ∈ S1, ∑ z ∈ S2,
          PaqBRC.productChar (x, y, z) ξ := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_product]
  unfold fourier
  rw [hsplit]
  calc (∑ x ∈ S0, ∑ y ∈ S1, ∑ z ∈ S2, PaqBRC.productChar (x, y, z) ξ)
      = ∑ x ∈ S0, ∑ y ∈ S1,
          (ZMod.stdAddChar (x * ξ.1) * ZMod.stdAddChar (y * ξ.2.1))
            * ∑ z ∈ S2, ZMod.stdAddChar (z * ξ.2.2) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        show (∑ z ∈ S2, (ZMod.stdAddChar (x * ξ.1)
            * ZMod.stdAddChar (y * ξ.2.1))
            * ZMod.stdAddChar (z * ξ.2.2)) = _
        rw [Finset.mul_sum]
    _ = ∑ x ∈ S0,
          (ZMod.stdAddChar (x * ξ.1)
            * ∑ y ∈ S1, ZMod.stdAddChar (y * ξ.2.1))
            * ∑ z ∈ S2, ZMod.stdAddChar (z * ξ.2.2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum S1 (fun y => ZMod.stdAddChar (y * ξ.2.1))
          (ZMod.stdAddChar (x * ξ.1)), Finset.sum_mul]
    _ = ((∑ x ∈ S0, ZMod.stdAddChar (x * ξ.1))
          * ∑ y ∈ S1, ZMod.stdAddChar (y * ξ.2.1))
          * ∑ z ∈ S2, ZMod.stdAddChar (z * ξ.2.2) := by
        rw [Finset.sum_mul, Finset.sum_mul]

/-- 数字补集的 Fourier 和按轴因子化为单轴字符和之积。 -/
theorem fourier_digitalComplementOfMarks {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p] (M0 M1 M2 : Finset ℕ)
    (ξ : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :
    fourier (digitalComplementOfMarks M0 M1 M2) ξ
      = (∑ x ∈ axisComplement q a M0, ZMod.stdAddChar (x * ξ.1))
        * (∑ y ∈ axisComplement r b M1, ZMod.stdAddChar (y * ξ.2.1))
        * (∑ z ∈ axisComplement p B M2, ZMod.stdAddChar (z * ξ.2.2)) :=
  fourier_product (axisComplement q a M0) (axisComplement r b M1)
    (axisComplement p B M2) ξ

/-- 纯零点层级表含于 `[1, 轴指数]`。 -/
theorem pureLevels_subset_Icc {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (A : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)))
    (i : Fin 3) :
    pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B) A i
      ⊆ Finset.Icc 1 (CRTBox.axes a b B i) := by
  intro k hk
  have hk' := ReverseT1.mem_pureLevels.mp hk
  exact Finset.mem_Icc.mpr ⟨hk'.1, hk'.2.1⟩

/-- 标记表版数字补集基数。 -/
theorem card_digitalComplementOfMarks {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p] {M0 M1 M2 : Finset ℕ}
    (hM0 : M0 ⊆ Finset.Icc 1 a) (hM1 : M1 ⊆ Finset.Icc 1 b)
    (hM2 : M2 ⊆ Finset.Icc 1 B) :
    (digitalComplementOfMarks (q := q) (r := r) (p := p)
        (a := a) (b := b) (B := B) M0 M1 M2).card
      = q ^ (a - M0.card) * r ^ (b - M1.card) * p ^ (B - M2.card) := by
  simp [digitalComplementOfMarks, Finset.card_product,
    card_axisComplement hM0, card_axisComplement hM1,
    card_axisComplement hM2, mul_assoc]

/-- `|A| · |D| = |G|`：T1 给 `|A|`，数字补集基数给 `|D|`，
每轴指数相加还原轴指数。 -/
theorem card_mul_card_digitalComplement {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    {A : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B))}
    (hT1 : FiniteT1 (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
      A) :
    A.card * (digitalComplement A).card = q ^ a * r ^ b * p ^ B := by
  classical
  set M0 := pureLevels (p := q) (q := r) (r := p) (a := a) (b := b)
    (c := B) A 0 with hM0def
  set M1 := pureLevels (p := q) (q := r) (r := p) (a := a) (b := b)
    (c := B) A 1 with hM1def
  set M2 := pureLevels (p := q) (q := r) (r := p) (a := a) (b := b)
    (c := B) A 2 with hM2def
  have hsub0 : M0 ⊆ Finset.Icc 1 a := by
    have h := pureLevels_subset_Icc A 0
    simpa [CRTBox.axes] using h
  have hsub1 : M1 ⊆ Finset.Icc 1 b := by
    have h := pureLevels_subset_Icc A 1
    simpa [CRTBox.axes] using h
  have hsub2 : M2 ⊆ Finset.Icc 1 B := by
    have h := pureLevels_subset_Icc A 2
    simpa [CRTBox.axes] using h
  have hcardA : A.card = q ^ M0.card * r ^ M1.card * p ^ M2.card := by
    unfold FiniteT1 at hT1
    rw [Fin.prod_univ_three] at hT1
    simpa [CRTBox.axes] using hT1
  have hcardD : (digitalComplement A).card
      = q ^ (a - M0.card) * r ^ (b - M1.card) * p ^ (B - M2.card) :=
    card_digitalComplementOfMarks hsub0 hsub1 hsub2
  have hle0 : M0.card ≤ a := by
    have h := Finset.card_le_card hsub0
    simpa using h
  have hle1 : M1.card ≤ b := by
    have h := Finset.card_le_card hsub1
    simpa using h
  have hle2 : M2.card ≤ B := by
    have h := Finset.card_le_card hsub2
    simpa using h
  rw [hcardA, hcardD]
  calc (q ^ M0.card * r ^ M1.card * p ^ M2.card)
        * (q ^ (a - M0.card) * r ^ (b - M1.card) * p ^ (B - M2.card))
      = (q ^ M0.card * q ^ (a - M0.card))
        * (r ^ M1.card * r ^ (b - M1.card))
        * (p ^ M2.card * p ^ (B - M2.card)) := by ring
    _ = q ^ a * r ^ b * p ^ B := by
        rw [← pow_add, ← pow_add, ← pow_add,
          Nat.add_sub_cancel' hle0, Nat.add_sub_cancel' hle1,
          Nat.add_sub_cancel' hle2]

/-! ## 3. 本体：T1 + T2' ⇒ 数字补集铺砌 -/

/-- 非零频率处 `fourier A ξ * fourier D ξ = 0`：某轴分量阶
未标记则 `D` 该轴字符和为零；否则三轴阶层级全标记（或为 0）
且不全为 0，`FiniteT2'` 给 `fourier A ξ = 0`。 -/
theorem fourier_mul_fourier_digitalComplement_eq_zero
    {q r p a b B : ℕ} [NeZero q] [NeZero r] [NeZero p]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    {A : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B))}
    (hT2 : ReverseT2.FiniteT2' (p := q) (q := r) (r := p)
      (a := a) (b := b) (c := B) A)
    {ξ : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)} (hξ : ξ ≠ 0) :
    fourier A ξ * fourier (digitalComplement A) ξ = 0 := by
  classical
  obtain ⟨α, hαa, hαord⟩ := exists_addOrderOf_eq_pow hq ξ.1
  obtain ⟨β, hβb, hβord⟩ := exists_addOrderOf_eq_pow hr ξ.2.1
  obtain ⟨γ, hγB, hγord⟩ := exists_addOrderOf_eq_pow hp ξ.2.2
  rw [digitalComplement, fourier_digitalComplementOfMarks]
  by_cases hα : 1 ≤ α ∧ α ∉ pureLevels (p := q) (q := r) (r := p)
      (a := a) (b := b) (c := B) A 0
  · have h0 := axisCharSum_eq_zero_of_unmarked hq hα.1 hαa hα.2 hαord
    rw [h0]; simp
  by_cases hβ : 1 ≤ β ∧ β ∉ pureLevels (p := q) (q := r) (r := p)
      (a := a) (b := b) (c := B) A 1
  · have h0 := axisCharSum_eq_zero_of_unmarked hr hβ.1 hβb hβ.2 hβord
    rw [h0]; simp
  by_cases hγ : 1 ≤ γ ∧ γ ∉ pureLevels (p := q) (q := r) (r := p)
      (a := a) (b := b) (c := B) A 2
  · have h0 := axisCharSum_eq_zero_of_unmarked hp hγ.1 hγB hγ.2 hγord
    rw [h0]; simp
  -- 三轴层级全标记或为 0，调用 FiniteT2'。
  have hα' : α = 0 ∨ CRTBox.PureZero A 0 α := by
    by_cases hα0 : α = 0
    · exact Or.inl hα0
    · refine Or.inr ?_
      have hmem : α ∈ pureLevels (p := q) (q := r) (r := p)
          (a := a) (b := b) (c := B) A 0 := by
        by_contra hnot
        exact hα ⟨Nat.one_le_iff_ne_zero.mpr hα0, hnot⟩
      exact (ReverseT1.mem_pureLevels.mp hmem).2.2
  have hβ' : β = 0 ∨ CRTBox.PureZero A 1 β := by
    by_cases hβ0 : β = 0
    · exact Or.inl hβ0
    · refine Or.inr ?_
      have hmem : β ∈ pureLevels (p := q) (q := r) (r := p)
          (a := a) (b := b) (c := B) A 1 := by
        by_contra hnot
        exact hβ ⟨Nat.one_le_iff_ne_zero.mpr hβ0, hnot⟩
      exact (ReverseT1.mem_pureLevels.mp hmem).2.2
  have hγ' : γ = 0 ∨ CRTBox.PureZero A 2 γ := by
    by_cases hγ0 : γ = 0
    · exact Or.inl hγ0
    · refine Or.inr ?_
      have hmem : γ ∈ pureLevels (p := q) (q := r) (r := p)
          (a := a) (b := b) (c := B) A 2 := by
        by_contra hnot
        exact hγ ⟨Nat.one_le_iff_ne_zero.mpr hγ0, hnot⟩
      exact (ReverseT1.mem_pureLevels.mp hmem).2.2
  have hpos : 0 < α + β + γ := by
    by_contra hnot
    push Not at hnot
    have hα0 : α = 0 := by omega
    have hβ0 : β = 0 := by omega
    have hγ0 : γ = 0 := by omega
    apply hξ
    have e1 : ξ.1 = 0 := by
      have h := addOrderOf_nsmul_eq_zero ξ.1
      rw [hαord, hα0, pow_zero, one_nsmul] at h
      exact h
    have e2 : ξ.2.1 = 0 := by
      have h := addOrderOf_nsmul_eq_zero ξ.2.1
      rw [hβord, hβ0, pow_zero, one_nsmul] at h
      exact h
    have e3 : ξ.2.2 = 0 := by
      have h := addOrderOf_nsmul_eq_zero ξ.2.2
      rw [hγord, hγ0, pow_zero, one_nsmul] at h
      exact h
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hA0 : fourier A ξ = 0 :=
    hT2 α β γ hαa hβb hγB hα' hβ' hγ' hpos ξ hαord hβord hγord
  rw [hA0, zero_mul]

/-- `productChar` 对称。 -/
theorem productChar_comm {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (x y : ZMod m × ZMod n × ZMod k) :
    PaqBRC.productChar x y = PaqBRC.productChar y x := by
  simp only [PaqBRC.productChar, mul_comm x.1 y.1, mul_comm x.2.1 y.2.1,
    mul_comm x.2.2 y.2.2]

/-- **本体定理（T1+T2' ⇒ 数字补集铺砌）**：`q r p` 为素数
（两两不同不需要），`A` 满足 `FiniteT1` 与修正版 `FiniteT2'`，
则 `A` 以自身纯标记表决定的数字补集 `digitalComplement A`
为补集真铺砌：每点恰有唯一表示 `a + d = z`。
证明 Fourier 反演：表示数
`N(z) = |G|⁻¹ Σ_ξ productChar (-z) ξ · fourier A ξ · fourier D ξ`，
非零频项由上条消失，零频项为 `|A|·|D| = |G|`。 -/
theorem existsUnique_add_digitalComplement
    {q r p a b B : ℕ} [NeZero q] [NeZero r] [NeZero p]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    {A : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B))}
    (hT1 : FiniteT1 (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
      A)
    (hT2 : ReverseT2.FiniteT2' (p := q) (q := r) (r := p)
      (a := a) (b := b) (c := B) A)
    (z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :
    ∃! w : A × digitalComplement A, w.1.val + w.2.val = z := by
  classical
  set D := digitalComplement A with hDdef
  set N : ℕ := q ^ a * r ^ b * p ^ B with hNdef
  have hNpos : 0 < N :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos a) (pow_pos hr.pos b))
      (pow_pos hp.pos B)
  have hcard : A.card * D.card = N := card_mul_card_digitalComplement hT1
  -- 表示数（复数形式）恒为 1。
  have hcount : (∑ w : A × D,
      if w.1.val + w.2.val = z then (1 : ℂ) else 0) = 1 := by
    have hortho : ∀ w : A × D,
        (if w.1.val + w.2.val = z then (1 : ℂ) else 0)
          = (N : ℂ)⁻¹ * ∑ ξ : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
              PaqBRC.productChar (w.1.val + w.2.val - z) ξ := by
      intro w
      by_cases hw : w.1.val + w.2.val = z
      · rw [ite_eq_left hw]
        have hsum : (∑ ξ : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
            PaqBRC.productChar (w.1.val + w.2.val - z) ξ) = N := by
          have hzero : w.1.val + w.2.val - z = 0 := sub_eq_zero.mpr hw
          rw [hzero]
          simp [PaqBRC.productChar, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, ZMod.card, N, mul_assoc]
        rw [hsum, inv_mul_cancel₀]
        exact_mod_cast hNpos.ne'
      · rw [ite_eq_right hw]
        have hne : w.1.val + w.2.val - z ≠ 0 :=
          sub_ne_zero.mpr hw
        have hsum : (∑ ξ : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
            PaqBRC.productChar (w.1.val + w.2.val - z) ξ) = 0 := by
          have h := sum_univ_productChar_eq_zero hne
          rw [Finset.sum_congr rfl
            (fun ξ _ => productChar_comm (w.1.val + w.2.val - z) ξ)]
          exact h
        rw [hsum, mul_zero]
    rw [Finset.sum_congr rfl (fun w _ => hortho w), ← Finset.mul_sum,
      Finset.sum_comm]
    have hterm : ∀ ξ : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
        (∑ w : A × D, PaqBRC.productChar (w.1.val + w.2.val - z) ξ)
          = PaqBRC.productChar (-z) ξ * (fourier A ξ * fourier D ξ) := by
      intro ξ
      have hsplit : ∀ x ∈ A, ∀ y ∈ D,
          PaqBRC.productChar (x + y - z) ξ
            = PaqBRC.productChar (-z) ξ
              * (PaqBRC.productChar x ξ
                * PaqBRC.productChar y ξ) := by
        intro x _ y _
        have he : x + y - z = (x + y) + (-z) := by
          rw [sub_eq_add_neg]
        rw [he, productChar_add_left, productChar_add_left]
        ring
      calc (∑ w : A × D, PaqBRC.productChar (w.1.val + w.2.val - z) ξ)
          = ∑ x ∈ A, ∑ y ∈ D, PaqBRC.productChar (x + y - z) ξ := by
            rw [Fintype.sum_prod_type]
            dsimp only
            rw [Finset.sum_coe_sort A
              (fun x => ∑ y : D, PaqBRC.productChar (x + y.val - z) ξ)]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_coe_sort D
              (fun y => PaqBRC.productChar (x + y - z) ξ)]
        _ = ∑ x ∈ A, ∑ y ∈ D, PaqBRC.productChar (-z) ξ
              * (PaqBRC.productChar x ξ * PaqBRC.productChar y ξ) :=
            Finset.sum_congr rfl fun x hx =>
              Finset.sum_congr rfl fun y hy => hsplit x hx y hy
        _ = ∑ x ∈ A, PaqBRC.productChar (-z) ξ
              * (PaqBRC.productChar x ξ
                * ∑ y ∈ D, PaqBRC.productChar y ξ) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = PaqBRC.productChar (-z) ξ * (fourier A ξ * fourier D ξ) := by
            rw [← Finset.mul_sum]
            congr 1
            unfold fourier
            rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ)]
    have hcollapse :
        (∑ ξ : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
          PaqBRC.productChar (-z) ξ * (fourier A ξ * fourier D ξ))
          = N := by
      rw [Finset.sum_eq_single 0]
      · simp [PaqBRC.productChar, fourier_zero, ← hcard]
      · intro ξ _ hξ
        rw [fourier_mul_fourier_digitalComplement_eq_zero hq hr hp hT2 hξ,
          mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ 0) hmem
    rw [hcollapse, inv_mul_cancel₀]
    exact_mod_cast hNpos.ne'
  -- 表示数 = 1 ⇒ 唯一表示。
  have hcard1 : (Finset.univ.filter
      (fun w : A × D => w.1.val + w.2.val = z)).card = 1 := by
    have h := hcount
    rw [← Finset.sum_filter] at h
    simp only [Finset.sum_const, nsmul_one] at h
    exact_mod_cast h
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
  have hwmem : w ∈ Finset.univ.filter
      (fun w : A × D => w.1.val + w.2.val = z) := by
    rw [hw]
    exact Finset.mem_singleton_self w
  refine ⟨w, (Finset.mem_filter.mp hwmem).2, ?_⟩
  intro w' hw'
  have hw'mem : w' ∈ Finset.univ.filter
      (fun w : A × D => w.1.val + w.2.val = z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'⟩
  rw [hw, Finset.mem_singleton] at hw'mem
  exact hw'mem

/-! ## 4. 下游接入：显式 `F` 与去 `hDig` 的共同补集 -/

/-- 轴 2 纯零点层级表即 `PrefixRankNorm.pureMarks · B`
（13E `pureLevels_variant_thd_card` 的集合版桥接）。 -/
theorem pureLevels_thd_eq_pureMarks {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (Z : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B))) :
    pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B) Z 2
      = pureMarks Z B := by
  ext ℓ
  rw [ReverseT1.mem_pureLevels, mem_pureMarks]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, by simpa [CRTBox.axes] using h2⟩, ?_⟩
    rw [CRTBox.pureZero_iff] at h3
    unfold PureMark
    rw [← h3]
    apply Finset.sum_congr rfl
    intro z _
    simp only [SquareBatch13E.equiv_two, CRTBox.axes]
    rfl
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, by simpa [CRTBox.axes] using h2, ?_⟩
    rw [CRTBox.pureZero_iff]
    unfold PureMark at h3
    rw [← h3]
    apply Finset.sum_congr rfl
    intro z _
    simp only [SquareBatch13E.equiv_two, CRTBox.axes]
    rfl

/-- 下游显式数字补集函数 `F`：轴 0/1 标记表取参考版本
`A0 = shiftedVariant d (fun _ _ => 0) X` 的 `pureLevels`
（横向表全族不变，13E `pureLevels_variant_fst/snd`），
轴 2 标记表取输入 `S`。 -/
noncomputable def commonComplementF {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p] (d : ℕ)
    (X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))) :
    Finset ℕ → Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B)) :=
  fun S => digitalComplementOfMarks
    (pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
      (shiftedVariant d (fun _ _ => 0) X) 0)
    (pureLevels (p := q) (q := r) (r := p) (a := a) (b := b) (c := B)
      (shiftedVariant d (fun _ _ => 0) X) 1)
    S

/-- 每版本的数字补集恰为 `F (pureMarks Aσ B)`：轴 0/1 表与参考
版本相同（横向纯和不变），轴 2 表即 `pureMarks`。 -/
theorem digitalComplement_shiftedVariant_eq {q r p a b B d : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))))
    (σ : ℕ → ℕ → ℕ) :
    digitalComplement (shiftedVariant d σ X)
      = commonComplementF d X (pureMarks (shiftedVariant d σ X) B) := by
  have e0 := SquareBatch13E.pureLevels_variant_fst σ (fun _ _ => 0) hinj
  have e1 := SquareBatch13E.pureLevels_variant_snd σ (fun _ _ => 0) hinj
  have e2 := pureLevels_thd_eq_pureMarks (shiftedVariant d σ X)
  simp only [digitalComplement, commonComplementF]
  rw [e0, e1, e2]

/-- **共同补集（去 `hDig` 版）**：签名仿
`SquareBatch13E.common_complement_of_t2_digital`，去掉 `F` 与
`hDig : T2DigitalComplementInput` 参数（该字面输入为假，见文件头
登记），`F` 取显式构造 `commonComplementF`。每版本真铺砌经
`ReverseT1.finiteT1_of_tiles` 得 T1、`LiT2Input` 得 T2'，
本体定理给 `F (pureMarks Aσ B)` 铺砌，再经
`InactiveCarry.exists_common_complement`（T1 预算固定标记数）
得全族共同补集 `F (forcedMarks d X B)`。
仍存显式 Prop：`SquareBatch13E.LiT2Input`（本定理前提）；
`T2DigitalComplementInput` 不再被下游需要。 -/
theorem common_complement_of_li_t2 {q r p a b B d : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hqr : q ≠ r) (hqp : q ≠ p) (hrp : r ≠ p) (hd : d ≤ B)
    {X : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ, Set.InjOn (shiftedPoint d τ)
      (↑X : Set (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))))
    (htiles : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (shiftedVariant d σ X))
    (hLi : SquareBatch13E.LiT2Input (p := p) (B := B) d X) :
    ∀ σ : ℕ → ℕ → ℕ,
      ∀ z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ B),
        ∃! w : shiftedVariant d σ X
            × commonComplementF d X (forcedMarks d X B),
          w.1.val + w.2.val = z := by
  apply exists_common_complement
    (f := (pureMarks (shiftedVariant d (fun _ _ => 0) X) B).card)
    hp hd hinj _ (commonComplementF d X)
  · intro σ z
    have hT1 := ReverseT1.finiteT1_of_tiles (p := q) (q := r) (r := p)
      (a := a) (b := b) (c := B) hq hr hp hqr hqp hrp (htiles σ)
    have hT2 := hLi σ (htiles σ)
    have h := existsUnique_add_digitalComplement hq hr hp hT1 hT2 z
    rwa [digitalComplement_shiftedVariant_eq hinj σ] at h
  · intro τ
    exact SquareBatch13E.pureMarks_card_variant_eq_of_tiles
      hq hr hp hqr hqp hrp hinj htiles τ (fun _ _ => 0)

/-! ## 5. 验收测试（真调用本体定理）

两例都在 `C4 × C3 × C5`（`q=2,a=2; r=3,b=1; p=5,B=1`）：
例 1 标记轴 0 层 2、轴 1 层 1、轴 2 无；
例 2 标记轴 0 层 1、轴 2 层 1、轴 1 无。
T1/T2' 显式验证，唯一表示结论经本体定理
`existsUnique_add_digitalComplement`。 -/

/-- 阶 2 元素的标准字符值为 `-1`。 -/
theorem stdAddChar_eq_neg_one {n : ℕ} [NeZero n] {w : ZMod n}
    (hw : w ≠ 0) (h2 : (2 : ℕ) • w = 0) :
    ZMod.stdAddChar w = -1 := by
  have hsq : (ZMod.stdAddChar w) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, h2, AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar w ≠ 1 := by
    intro h
    apply hw
    apply ZMod.injective_stdAddChar (a₂ := 0)
    rw [h, AddChar.map_zero_eq_one]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

/-- 直积集轴 0 纯零点因子化。 -/
theorem pureZero_product_fst {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (S0 : Finset (ZMod (q ^ a))) (S1 : Finset (ZMod (r ^ b)))
    (S2 : Finset (ZMod (p ^ B))) (k : ℕ) :
    CRTBox.PureZero (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (S0 ×ˢ (S1 ×ˢ S2)) 0 k
      ↔ (∑ x ∈ S0, ZMod.stdAddChar ((x.val : ZMod (q ^ k))))
          * S1.card * S2.card = 0 := by
  rw [CRTBox.pureZero_iff]
  simp only [SquareBatch13E.equiv_zero, CRTBox.axes, Matrix.cons_val_zero]
  rw [Finset.sum_product]
  simp [Finset.sum_const, nsmul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
  simp only [ZMod.cast_eq_val]
  exact Iff.rfl

/-- 直积集轴 1 纯零点因子化。 -/
theorem pureZero_product_snd {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (S0 : Finset (ZMod (q ^ a))) (S1 : Finset (ZMod (r ^ b)))
    (S2 : Finset (ZMod (p ^ B))) (k : ℕ) :
    CRTBox.PureZero (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (S0 ×ˢ (S1 ×ˢ S2)) 1 k
      ↔ S0.card * (∑ y ∈ S1, ZMod.stdAddChar ((y.val : ZMod (r ^ k))))
          * S2.card = 0 := by
  rw [CRTBox.pureZero_iff]
  simp only [SquareBatch13E.equiv_one, CRTBox.axes, Matrix.cons_val_one]
  rw [Finset.sum_product]
  simp [Finset.sum_product, Finset.sum_const, nsmul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
  simp only [ZMod.cast_eq_val]
  exact Iff.rfl

/-- 直积集轴 2 纯零点因子化。 -/
theorem pureZero_product_thd {q r p a b B : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (S0 : Finset (ZMod (q ^ a))) (S1 : Finset (ZMod (r ^ b)))
    (S2 : Finset (ZMod (p ^ B))) (k : ℕ) :
    CRTBox.PureZero (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (S0 ×ˢ (S1 ×ˢ S2)) 2 k
      ↔ S0.card * S1.card
          * (∑ z ∈ S2, ZMod.stdAddChar ((z.val : ZMod (p ^ k)))) = 0 := by
  rw [CRTBox.pureZero_iff]
  simp only [SquareBatch13E.equiv_two, CRTBox.axes, Matrix.cons_val_two]
  rw [Finset.sum_product]
  simp [Finset.sum_product, Finset.sum_const, nsmul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
  simp only [ZMod.cast_eq_val]
  exact Iff.rfl

/-- 例 1：`A = {0,2} × C3 × {0}`，标记轴 0 层 2、轴 1 层 1、轴 2 无，
`D = {0,1} × {0} × C5`。 -/
def testA1 : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1) × ZMod (5 ^ 1)) :=
  {0, 2} ×ˢ (Finset.univ ×ˢ {0})

theorem pureLevels_testA1_zero :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA1 0 = {2} := by
  ext k
  rw [ReverseT1.mem_pureLevels, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2' : k ≤ 2 := by simpa [CRTBox.axes] using h2
    interval_cases k
    · exfalso
      rw [show testA1 = {0, 2} ×ˢ (Finset.univ ×ˢ {0}) from rfl,
        pureZero_product_fst] at h3
      have hterm : ∀ x ∈ ({0, 2} : Finset (ZMod (2 ^ 2))),
          ZMod.stdAddChar ((x.val : ZMod (2 ^ 1))) = 1 := by
        intro x hx
        fin_cases hx <;> simp [show ((2 : ZMod (2 ^ 2)).val :
          ZMod (2 ^ 1)) = 0 from by decide]
      rw [Finset.sum_congr rfl hterm] at h3
      norm_num [Finset.sum_const, Finset.card_univ] at h3
    · rfl
  · intro hk
    subst hk
    refine ⟨by norm_num, by simp [CRTBox.axes], ?_⟩
    rw [show testA1 = {0, 2} ×ˢ (Finset.univ ×ˢ {0}) from rfl,
      pureZero_product_fst,
      Finset.sum_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 2)]
    have hneg : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 :=
      stdAddChar_eq_neg_one (by decide) (by decide)
    simp only [ZMod.natCast_zmod_val]
    simp [hneg]

theorem pureLevels_testA1_one :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA1 1 = {1} := by
  ext k
  rw [ReverseT1.mem_pureLevels, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    have h2' : k ≤ 1 := by simpa [CRTBox.axes] using h2
    omega
  · intro hk
    subst hk
    refine ⟨le_refl 1, by simp [CRTBox.axes], ?_⟩
    rw [show testA1 = {0, 2} ×ˢ (Finset.univ ×ˢ {0}) from rfl,
      pureZero_product_snd]
    have h0 : (∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ 1))),
        ZMod.stdAddChar ((y.val : ZMod (3 ^ 1)))) = 0 := by
      have h := sum_stdAddChar_mul_eq_zero (n := 3 ^ 1)
        (c := 1) (by decide)
      simp only [mul_one] at h
      rw [Finset.sum_congr rfl (fun y _ =>
        show ZMod.stdAddChar ((y.val : ZMod (3 ^ 1)))
            = ZMod.stdAddChar y from by
          rw [ZMod.natCast_zmod_val])]
      exact h
    rw [h0]
    simp

theorem pureLevels_testA1_two :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA1 2 = ∅ := by
  ext k
  rw [ReverseT1.mem_pureLevels]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2, h3⟩
  have h2' : k ≤ 1 := by simpa [CRTBox.axes] using h2
  have hk : k = 1 := by omega
  subst hk
  rw [show testA1 = {0, 2} ×ˢ (Finset.univ ×ˢ {0}) from rfl,
    pureZero_product_thd] at h3
  norm_num [Finset.card_product] at h3

theorem digitalComplement_testA1 :
    digitalComplement testA1
      = {0, 1} ×ˢ ({0} ×ˢ Finset.univ) := by
  have e0 : axisComplement 2 2 {2} = {0, 1} := by decide
  have e1 : axisComplement 3 1 {1} = {0} := by decide
  have e2 : axisComplement 5 1 ∅ = Finset.univ := by decide
  unfold digitalComplement digitalComplementOfMarks
  rw [pureLevels_testA1_zero, pureLevels_testA1_one,
    pureLevels_testA1_two, e0, e1, e2]

theorem finiteT1_testA1 :
    FiniteT1 (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA1 := by
  unfold FiniteT1
  rw [Fin.prod_univ_three, pureLevels_testA1_zero, pureLevels_testA1_one,
    pureLevels_testA1_two]
  norm_num [testA1, Finset.card_product, CRTBox.axes, Finset.card_univ]
  rw [Finset.card_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 2)]

theorem finiteT2_testA1 :
    ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 5)
      (a := 2) (b := 1) (c := 1) testA1 := by
  intro α β γ hα hβ hγ hα' hβ' hγ' hpos y hy1 hy2 hy3
  have hα1 : α ≠ 1 := by
    rintro rfl
    rcases hα' with h | h
    · simp at h
    · have hmem : (1 : ℕ) ∈ pureLevels (p := 2) (q := 3) (r := 5)
          (a := 2) (b := 1) (c := 1) testA1 0 :=
        ReverseT1.mem_pureLevels.mpr
          ⟨le_refl 1, by simp [CRTBox.axes], h⟩
      rw [pureLevels_testA1_zero] at hmem
      simp at hmem
  have hγ0 : γ = 0 := by
    by_contra hγne
    have hγ1 : γ = 1 := by omega
    subst hγ1
    rcases hγ' with h | h
    · simp at h
    · have hmem : (1 : ℕ) ∈ pureLevels (p := 2) (q := 3) (r := 5)
          (a := 2) (b := 1) (c := 1) testA1 2 :=
        ReverseT1.mem_pureLevels.mpr
          ⟨le_refl 1, by simp [CRTBox.axes], h⟩
      rw [pureLevels_testA1_two] at hmem
      simp at hmem
  rw [show testA1 = {0, 2} ×ˢ (Finset.univ ×ˢ {0}) from rfl,
    fourier_product]
  by_cases hβ1 : β = 1
  · have hy2ne : y.2.1 ≠ 0 := by
      intro h
      rw [h, hβ1] at hy2
      simp at hy2
    have h0 : (∑ t ∈ (Finset.univ : Finset (ZMod (3 ^ 1))),
        ZMod.stdAddChar (t * y.2.1)) = 0 :=
      sum_stdAddChar_mul_eq_zero hy2ne
    rw [h0]
    simp
  · have hβ0 : β = 0 := by omega
    have hα2 : α = 2 := by omega
    have hneg : ZMod.stdAddChar ((2 : ZMod (2 ^ 2)) * y.1) = -1 := by
      apply stdAddChar_eq_neg_one
      · intro hzero
        have hdvd : addOrderOf y.1 ∣ 2 := by
          rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
          have hcast : ((2 : ℕ) : ZMod (2 ^ 2)) = 2 := by decide
          rw [hcast]
          exact hzero
        rw [hy1, hα2] at hdvd
        norm_num at hdvd
      · have h4 : (2 ^ 2 : ℕ) • y.1 = 0 := by
          have h := addOrderOf_nsmul_eq_zero y.1
          rw [hy1, hα2] at h
          exact h
        have he : (2 : ℕ) • ((2 : ZMod (2 ^ 2)) * y.1)
            = (2 ^ 2 : ℕ) • y.1 := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
        rw [he, h4]
    rw [Finset.sum_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 2)]
    simp [hneg]

/-- 例 1 验收：标记表、`D` 显式集、T1、T2'，唯一表示经本体定理。 -/
theorem test1_package :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA1 0 = {2}
      ∧ pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA1 1 = {1}
      ∧ pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA1 2 = ∅
      ∧ digitalComplement testA1 = {0, 1} ×ˢ ({0} ×ˢ Finset.univ)
      ∧ FiniteT1 (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA1
      ∧ ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 5)
        (a := 2) (b := 1) (c := 1) testA1
      ∧ ∀ z : ZMod (2 ^ 2) × ZMod (3 ^ 1) × ZMod (5 ^ 1),
          ∃! w : testA1 × digitalComplement testA1,
            w.1.val + w.2.val = z :=
  ⟨pureLevels_testA1_zero, pureLevels_testA1_one, pureLevels_testA1_two,
    digitalComplement_testA1, finiteT1_testA1, finiteT2_testA1,
    fun z => existsUnique_add_digitalComplement (by norm_num)
      (by norm_num) (by norm_num) finiteT1_testA1 finiteT2_testA1 z⟩

/-- 例 2：`A = {0,1} × {0} × C5`，标记轴 0 层 1、轴 2 层 1、轴 1 无，
`D = {0,2} × C3 × {0}`。 -/
def testA2 : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 1) × ZMod (5 ^ 1)) :=
  {0, 1} ×ˢ ({0} ×ˢ Finset.univ)

theorem pureLevels_testA2_zero :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA2 0 = {1} := by
  ext k
  rw [ReverseT1.mem_pureLevels, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2' : k ≤ 2 := by simpa [CRTBox.axes] using h2
    interval_cases k
    · rfl
    · exfalso
      rw [show testA2 = {0, 1} ×ˢ ({0} ×ˢ Finset.univ) from rfl,
        pureZero_product_fst,
        Finset.sum_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 1)] at h3
      simp only [ZMod.natCast_zmod_val] at h3
      norm_num at h3
      have hneg1 : ZMod.stdAddChar (1 : ZMod (2 ^ 2)) = -1 := by
        rw [add_comm] at h3
        exact eq_neg_of_add_eq_zero_left h3
      have hsq : (ZMod.stdAddChar (1 : ZMod (2 ^ 2))) ^ 2 = -1 := by
        rw [← AddChar.map_nsmul_eq_pow,
          show (2 : ℕ) • (1 : ZMod (2 ^ 2)) = 2 from by decide]
        exact stdAddChar_eq_neg_one (by decide) (by decide)
      rw [hneg1] at hsq
      norm_num at hsq
  · intro hk
    subst hk
    refine ⟨le_refl 1, by simp [CRTBox.axes], ?_⟩
    rw [show testA2 = {0, 1} ×ˢ ({0} ×ˢ Finset.univ) from rfl,
      pureZero_product_fst,
      Finset.sum_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 1)]
    have hneg : ZMod.stdAddChar (1 : ZMod (2 ^ 1)) = -1 :=
      stdAddChar_eq_neg_one (by decide) (by decide)
    simp [show ((1 : ZMod (2 ^ 2)).val : ZMod (2 ^ 1)) = 1 from by decide,
      hneg]

theorem pureLevels_testA2_one :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA2 1 = ∅ := by
  ext k
  rw [ReverseT1.mem_pureLevels]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2, h3⟩
  have h2' : k ≤ 1 := by simpa [CRTBox.axes] using h2
  have hk : k = 1 := by omega
  subst hk
  rw [show testA2 = {0, 1} ×ˢ ({0} ×ˢ Finset.univ) from rfl,
    pureZero_product_snd] at h3
  norm_num [Finset.card_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 1)] at h3

theorem pureLevels_testA2_two :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA2 2 = {1} := by
  ext k
  rw [ReverseT1.mem_pureLevels, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    have h2' : k ≤ 1 := by simpa [CRTBox.axes] using h2
    omega
  · intro hk
    subst hk
    refine ⟨le_refl 1, by simp [CRTBox.axes], ?_⟩
    rw [show testA2 = {0, 1} ×ˢ ({0} ×ˢ Finset.univ) from rfl,
      pureZero_product_thd]
    have h0 : (∑ z ∈ (Finset.univ : Finset (ZMod (5 ^ 1))),
        ZMod.stdAddChar ((z.val : ZMod (5 ^ 1)))) = 0 := by
      have h := sum_stdAddChar_mul_eq_zero (n := 5 ^ 1)
        (c := 1) (by decide)
      simp only [mul_one] at h
      rw [Finset.sum_congr rfl (fun z _ =>
        show ZMod.stdAddChar ((z.val : ZMod (5 ^ 1)))
            = ZMod.stdAddChar z from by
          rw [ZMod.natCast_zmod_val])]
      exact h
    rw [h0]
    simp

theorem digitalComplement_testA2 :
    digitalComplement testA2
      = {0, 2} ×ˢ (Finset.univ ×ˢ {0}) := by
  have e0 : axisComplement 2 2 {1} = {0, 2} := by decide
  have e1 : axisComplement 3 1 ∅ = Finset.univ := by decide
  have e2 : axisComplement 5 1 {1} = {0} := by decide
  unfold digitalComplement digitalComplementOfMarks
  rw [pureLevels_testA2_zero, pureLevels_testA2_one,
    pureLevels_testA2_two, e0, e1, e2]

theorem finiteT1_testA2 :
    FiniteT1 (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
      testA2 := by
  unfold FiniteT1
  rw [Fin.prod_univ_three, pureLevels_testA2_zero, pureLevels_testA2_one,
    pureLevels_testA2_two]
  norm_num [testA2, Finset.card_product, CRTBox.axes, Finset.card_univ]
  rw [Finset.card_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 1)]

theorem finiteT2_testA2 :
    ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 5)
      (a := 2) (b := 1) (c := 1) testA2 := by
  intro α β γ hα hβ hγ hα' hβ' hγ' hpos y hy1 hy2 hy3
  have hα2 : α ≠ 2 := by
    rintro rfl
    rcases hα' with h | h
    · simp at h
    · have hmem : (2 : ℕ) ∈ pureLevels (p := 2) (q := 3) (r := 5)
          (a := 2) (b := 1) (c := 1) testA2 0 :=
        ReverseT1.mem_pureLevels.mpr
          ⟨by norm_num, by simp [CRTBox.axes], h⟩
      rw [pureLevels_testA2_zero] at hmem
      simp at hmem
  have hβ0 : β = 0 := by
    by_contra hβne
    have hβ1 : β = 1 := by omega
    subst hβ1
    rcases hβ' with h | h
    · simp at h
    · have hmem : (1 : ℕ) ∈ pureLevels (p := 2) (q := 3) (r := 5)
          (a := 2) (b := 1) (c := 1) testA2 1 :=
        ReverseT1.mem_pureLevels.mpr
          ⟨le_refl 1, by simp [CRTBox.axes], h⟩
      rw [pureLevels_testA2_one] at hmem
      simp at hmem
  rw [show testA2 = {0, 1} ×ˢ ({0} ×ˢ Finset.univ) from rfl,
    fourier_product]
  by_cases hγ1 : γ = 1
  · have hy3ne : y.2.2 ≠ 0 := by
      intro h
      rw [h, hγ1] at hy3
      simp at hy3
    have h0 : (∑ t ∈ (Finset.univ : Finset (ZMod (5 ^ 1))),
        ZMod.stdAddChar (t * y.2.2)) = 0 :=
      sum_stdAddChar_mul_eq_zero hy3ne
    rw [h0]
    simp
  · have hγ0 : γ = 0 := by omega
    have hα1 : α = 1 := by omega
    have hy1eq : y.1 = 2 := by
      have h2smul : (2 : ℕ) • y.1 = 0 := by
        have h := addOrderOf_nsmul_eq_zero y.1
        rw [hy1, hα1, pow_one] at h
        exact h
      have hy1ne : y.1 ≠ 0 := by
        intro h
        rw [h, hα1] at hy1
        simp at hy1
      have hdec : ∀ w : ZMod (2 ^ 2), (2 : ℕ) • w = 0 → w ≠ 0
          → w = 2 := by decide
      exact hdec y.1 h2smul hy1ne
    have hneg : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 :=
      stdAddChar_eq_neg_one (by decide) (by decide)
    rw [Finset.sum_pair (by decide : (0 : ZMod (2 ^ 2)) ≠ 1)]
    simp [hy1eq, hneg]

/-- 例 2 验收：标记表、`D` 显式集、T1、T2'，唯一表示经本体定理。 -/
theorem test2_package :
    pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA2 0 = {1}
      ∧ pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA2 1 = ∅
      ∧ pureLevels (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA2 2 = {1}
      ∧ digitalComplement testA2 = {0, 2} ×ˢ (Finset.univ ×ˢ {0})
      ∧ FiniteT1 (p := 2) (q := 3) (r := 5) (a := 2) (b := 1) (c := 1)
        testA2
      ∧ ReverseT2.FiniteT2' (p := 2) (q := 3) (r := 5)
        (a := 2) (b := 1) (c := 1) testA2
      ∧ ∀ z : ZMod (2 ^ 2) × ZMod (3 ^ 1) × ZMod (5 ^ 1),
          ∃! w : testA2 × digitalComplement testA2,
            w.1.val + w.2.val = z :=
  ⟨pureLevels_testA2_zero, pureLevels_testA2_one, pureLevels_testA2_two,
    digitalComplement_testA2, finiteT1_testA2, finiteT2_testA2,
    fun z => existsUnique_add_digitalComplement (by norm_num)
      (by norm_num) (by norm_num) finiteT1_testA2 finiteT2_testA2 z⟩

/-! ## 6. 已知真被动分支：第 1 步输入实例 + 第 3 步回提全链

`InactiveCarry` 反射删位几何是已知真被动分支：证据谓词取
两条零族本身时 `Step1RawPerBinInput` 是普通定理（平凡实例），
第 1 步平移族真谱对由 13E `step1_family_of_zero_families` 给；
再接 §4 共同补集与 13E 第 3 步 carry 回提，得原岸唯一表示。
全链显式前提只剩 `htiles`（每版本真铺砌）与 `LiT2Input`；
其它被动几何（missing / period 等）从自身证据导出零族仍是
`Step1RawPerBinInput E` 显式 Prop，不硬改。 -/

/-- 真被动分支（零族证据）的第 1 步输入：普通定理。 -/
theorem step1RawPerBinInput_zeroFamilies {q r p a b B d : ℕ}
    [NeZero q] [NeZero r] [NeZero p] :
    SquareBatch13E.Step1RawPerBinInput (p := p) (m := q ^ a)
      (k := r ^ b) (B := B)
      (fun X Y => ReflectTrue.RowZeroFamily d X Y ∧ ReflectTrue.ColZeroFamily d X Y) d :=
  fun _X _Y _hs hE => hE

/-- **真被动分支全链回提**：真谱对 + 两条零族（第 1 步）+
每版本真铺砌 + `LiT2Input`（T2）⇒ 原集 `X` 以共同数字补集
`commonComplementF d X (forcedMarks d X B)` 的全纤维原像为补集
唯一铺砌原群（第 2 步共同补集 §4 + 第 3 步 carry 回提 13E）。
不经 `T2DigitalComplementInput`、通用 FKMS、Fan–Kiss。 -/
theorem passive_lift_of_li_t2 {q r p a b B d : ℕ}
    [NeZero q] [NeZero r] [NeZero p]
    (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hqr : q ≠ r) (hqp : q ≠ p) (hrp : r ≠ p) (hd : d ≤ B)
    {X Y : Finset (ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)))}
    (hs : IsSpectralPair X Y)
    (hA : ReflectTrue.RowZeroFamily d X Y) (_hB : ReflectTrue.ColZeroFamily d X Y)
    (htiles : ∀ σ : ℕ → ℕ → ℕ,
      CRTBox.Tiles (p := q) (q := r) (r := p) (A := a) (B := b) (C := B)
        (shiftedVariant d σ X))
    (hLi : SquareBatch13E.LiT2Input (p := p) (B := B) d X) :
    ∀ z : ZMod (q ^ a) × ZMod (r ^ b) × ZMod (p ^ (B + 1)),
      ∃! w : X × {t : ZMod (q ^ a) × ZMod (r ^ b)
          × ZMod (p ^ (B + 1)) //
          ReflectDigit.deleteAxis d t
            ∈ commonComplementF d X (forcedMarks d X B)},
        w.1.val + w.2.val = z :=
  SquareBatch13E.step3_lift_of_common_complement hd
    (fun σ => injOn_shiftedPoint hd hs hA σ)
    (common_complement_of_li_t2 hq hr hp hqr hqp hrp hd
      (fun σ => injOn_shiftedPoint hd hs hA σ) htiles hLi)

/-! ## 7. 公理核查 -/

#print axioms existsUnique_add_digitalComplement
#print axioms common_complement_of_li_t2
#print axioms passive_lift_of_li_t2
#print axioms test1_package
#print axioms test2_package

end PaqBRC.SquareBatch14A
