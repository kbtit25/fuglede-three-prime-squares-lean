module

public import PaqBRC.SquareBatch59A2
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section

/-!
# 三平方 batch60 项 60A2：证书存在性 + Odd23/BinaryClose 余基数

派单：batch60（对方 commit `61a29ec`，基线 batch59 `741f0d2`）60A2，
A2a / A2b 两子块。60A1（Bell Thm 10.11 周期二分）并行未交，
本文件**不假定**其周期分支已核销；A2a 做的是周期分支喂入后
Thm 10.13/10.14 落点的精确刻画与其中可无条件核销的一类差。

## 本文件真证内容

### A2a（`|S| = 6` 证书存在性，Bell 10.13/10.14 落点）
1. **纯第三轴差无条件非零**（§1）：`S ⊆ Red 2 3 p`、`p` 素、
   `p ∤ |S|`（六点时 `p ≠ 2,3` 自动）⇒ `Ŝ(0,0,d₃) ≠ 0`
   （`d₃ ≠ 0`）。论证：第三坐标计数多项式在原始 `p` 根处
   消失 ⇒ 系数全等（`Φ_p` 整除次数 `< p` 的整系数多项式，
   本文件内证 `coeff_eq_of_sum_pow_eq_zero60`）⇒ `p ∣ |S|`，
   矛盾。这是 `digitB 2 2 p` 差集三类中纯第三轴一类的
   无条件核销，不依赖伙伴存在、更不依赖 60A1。
2. **`digitB` 证书 iff 标记范围非零**（§2）：
   `digitB 2 2 p` 的非零差恰分三类——`Mark2` 类
   （`d₁ ∈ {1,3}`、`d₂ ∈ {0,1,2,7,8}`）、`d₁ = 0` 的
   `Mark3` 类（`d₂ ∈ {1,2,7,8}`）、纯第三轴类（已核销）。
   故六点岸 `S` 以 `digitB 2 2 p` 为打包证书 ⟺ 前两类
   标记范围内 `Ŝ` 处处非零（`digitB_certificate_iff60`，
   两方向真证：差实现 + 59A2 `digitB_packing_of_nonzero59`
   消费）。这把 59A2 的「一切非零差非零」接收器锐化为
   Bell 一致标记真正需要供给的范围；标记范围非零本身
   （10.13 一致性 ⇒ 非零）仍是上游卡点，不冒充。
3. **伙伴投影单射**（§2）：六点岸真伙伴 `Y` 的前两坐标
   投影单射（同投影两元之差为纯第三轴，`Ŝ` 在其上非零，
   与 Gram 正交矛盾）；BinaryClose `qr`（奇基数）同理经
   符号纯轴非零（§1）得伙伴前两坐标投影单射。

### A2b（余基数：primitive aperiodic `3p/6p`、BinaryClose `qr/2qr`）
4. **任意轴全纤维回提**（§3）：59A2 第三轴全纤维回提经坐标
   置换搬运推广到第一/二轴（`fibreShore1/fibreShore2` +
   通用置换搬运 `common_image_of_equiv60`，谱性/铺砌/共补集
   三者真搬运）。
5. **全轴纤维不可能表**（§4）：Odd23 基数 `6/3p/6p` 的岸
   不可能是第一/二轴全纤维（基数算术），基数 `6` 也不可能
   第三轴全纤维；BinaryClose 基数 `qr` 不可能是任一轴全纤维，
   `2qr` 不可能是第一/二轴全纤维。故全轴周期子支已被
   59A2 第三轴回提穷尽，剩余周期只能是真子群周期
   （二阶/三阶元不变），其基数整除约束真证（§5：
   `(2,0,0)` 不变 ⇒ 基数偶、`(0,3,0)` 不变 ⇒ `3 ∣` 基数、
   BinaryClose `(0,0,1)` 不变 ⇒ 基数偶；`3p/qr` 岸无二阶
   周期、`2qr`（`q,r ≠ 3`）无三阶周期）。
6. **组装输入弱化**（§6）：Odd23 组装的基数 6 输入由
   「有证书」弱化为标记范围非零，`3p/6p` 输入弱化为
   「非全轴纤维形时共补集」（全轴纤维形已核销/排除）；
   BinaryClose `2qr` 输入同理弱化。真正闭合后重接
   Odd23/BinaryClose 消去输入的接口即此形。

## 残余登记（未证，不冒充）
* Bell Thm 10.11（60A1）、10.13 一致标记 ⇒ 标记范围
  `Ŝ` 非零（A2a 本体剩余）、primitive aperiodic `3p/6p`
  与 BinaryClose `qr/2qr` 非全轴纤维形本体未证。
* 不恢复 54C 已证假的 `CertificateSupplyOdd23/BinaryClose`；
  periodic 结果不标一般。顶层双向仍条件，不标过 Lean。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch60A2

open Finset Polynomial
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch59A2

/-! ## §1 纯轴 Fourier 非零（分圆系数全等 + 符号奇基数） -/

/-- **素数纯模式系数全等**：`ζ` 原始 `p` 根、整系数
`∑ C_j ζ^j = 0`（`j < p`）⇒ 所有 `C_j` 相等。
`Φ_p` 整除次数 `< p` 的计数多项式，商为常数，
`Φ_p` 系数全为 1。 -/
theorem coeff_eq_of_sum_pow_eq_zero60 {p : ℕ} (hp : p.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (C : Fin p → ℤ)
    (hC : ∑ j : Fin p, (C j : ℂ) * ζ ^ j.val = 0) :
    ∀ j k : Fin p, C j = C k := by
  classical
  set P : ℤ[X] := ∑ j : Fin p, Polynomial.C (C j) * X ^ j.val with hPdef
  have hP : aeval ζ P = 0 := by
    rw [hPdef, map_sum, ← hC]
    apply Finset.sum_congr rfl
    intro j _
    simp [map_mul, map_pow]
  have hdvd : cyclotomic p ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hP
  obtain ⟨Q, hQ⟩ := hdvd
  have hdegP : P.natDegree ≤ p - 1 := by
    rw [hPdef]
    apply natDegree_sum_le_of_forall_le
    intro j _
    calc (Polynomial.C (C j) * X ^ j.val).natDegree
        ≤ j.val := natDegree_C_mul_X_pow_le _ _
      _ ≤ p - 1 := by
          have := j.isLt
          omega
  have hdegΦ : (cyclotomic p ℤ).natDegree = p - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hp]
  have hQdeg : Q.natDegree = 0 := by
    by_contra hne
    have hQpos : 1 ≤ Q.natDegree := Nat.one_le_iff_ne_zero.mpr hne
    have hmul : P.natDegree =
        (cyclotomic p ℤ).natDegree + Q.natDegree := by
      rw [hQ]
      exact natDegree_mul (cyclotomic.monic p ℤ).ne_zero
        (fun hQ0 => by rw [hQ0] at hQpos; simp at hQpos)
    omega
  obtain ⟨c, hc⟩ : ∃ c : ℤ, Q = Polynomial.C c :=
    ⟨Q.coeff 0, eq_C_of_natDegree_eq_zero hQdeg⟩
  have hcoeff : ∀ j : Fin p, P.coeff j.val = C j := by
    intro j
    rw [hPdef]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have hkj : k.val ≠ j.val := fun h => hk (Fin.ext h)
      simp [Ne.symm hkj]
    · simp
  have hΦcoeff : ∀ j : Fin p, (cyclotomic p ℤ).coeff j.val = 1 := by
    intro j
    haveI : Fact p.Prime := ⟨hp⟩
    rw [cyclotomic_prime]
    simp only [finsetSum_coeff, coeff_X_pow]
    rw [Finset.sum_eq_single j.val]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      rw [Finset.mem_range] at hmem
      have := j.isLt
      omega
  intro j k
  have h1 : P.coeff j.val = c := by
    rw [hQ, hc, mul_comm, coeff_C_mul, hΦcoeff j, mul_one]
  have h0 : P.coeff k.val = c := by
    rw [hQ, hc, mul_comm, coeff_C_mul, hΦcoeff k, mul_one]
  rw [hcoeff j] at h1
  rw [hcoeff k] at h0
  rw [h1, h0]

/-- `stdAddChar d` 是原始 `addOrderOf d` 根。 -/
theorem stdAddChar_isPrimitiveRoot60 {n : ℕ} [NeZero n] (d : ZMod n) :
    IsPrimitiveRoot (ZMod.stdAddChar d) (addOrderOf d) := by
  constructor
  · have hz : addOrderOf d • d = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [← AddChar.map_nsmul_eq_pow, hz, AddChar.map_zero_eq_one]
  · intro m hm
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one]
    exact hm

/-- **纯第三轴 Fourier 非零**（A2a 无条件核销的一类差）：
`S ⊆ Red 2 3 p`、`p` 素、`p ∤ |S|` ⇒ `Ŝ(0,0,d₃) ≠ 0`
（`d₃ ≠ 0`）。六点岸 `p ≠ 2,3` 时 `p ∤ 6` 自动成立。 -/
theorem fourierSum_pure_third_ne_zero60 {p : ℕ} [NeZero p]
    (hp : p.Prime) {S : Finset (Red 2 3 p)}
    (hcard : ¬ p ∣ S.card) {d3 : ZMod p} (hd3 : d3 ≠ 0) :
    SquareBatch53C.fourierSum53 S (0, 0, d3) ≠ 0 := by
  classical
  intro hzero
  -- 第三坐标计数
  set C : Fin p → ℤ := fun j =>
    ((S.filter (fun s =>
      (⟨s.2.2.val, ZMod.val_lt s.2.2⟩ : Fin p) = j)).card : ℤ)
    with hCdef
  set ζ : ℂ := ZMod.stdAddChar d3 with hζdef
  have hord : addOrderOf d3 = p := by
    have hdvd : addOrderOf d3 ∣ p := by
      have h := addOrderOf_dvd_natCard (x := d3)
      rwa [Nat.card_eq_fintype_card, ZMod.card] at h
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · exfalso
      apply hd3
      have h1 : (1 : ℕ) • d3 = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])
      simpa using h1
    · exact h
  have hζ : IsPrimitiveRoot ζ p := by
    simp only [hζdef, ← hord]
    exact stdAddChar_isPrimitiveRoot60 d3
  have hsum : ∑ j : Fin p, (C j : ℂ) * ζ ^ j.val = 0 := by
    have hterm : ∀ s : Red 2 3 p,
        productChar s (0, 0, d3) = ζ ^ s.2.2.val := by
      intro s
      have h1 : ζ ^ s.2.2.val =
          ZMod.stdAddChar (s.2.2.val • d3) := by
        rw [hζdef, AddChar.map_nsmul_eq_pow]
      have h2 : s.2.2.val • d3 = s.2.2 * d3 := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      simp only [productChar, mul_zero, AddChar.map_zero_eq_one,
        one_mul]
      rw [h1, h2]
    have hfiber : (∑ j : Fin p,
          ∑ s ∈ S.filter (fun s =>
            (⟨s.2.2.val, ZMod.val_lt s.2.2⟩ : Fin p) = j),
            productChar s (0, 0, d3)) =
        ∑ s ∈ S, productChar s (0, 0, d3) := by
      apply Finset.sum_fiberwise_of_maps_to
      intro s _
      exact Finset.mem_univ _
    calc ∑ j : Fin p, (C j : ℂ) * ζ ^ j.val
        = ∑ j : Fin p,
            ∑ s ∈ S.filter (fun s =>
              (⟨s.2.2.val, ZMod.val_lt s.2.2⟩ : Fin p) = j),
              productChar s (0, 0, d3) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_congr rfl (fun s _ => hterm s)]
          have hval : ∀ s ∈ S.filter (fun s =>
              (⟨s.2.2.val, ZMod.val_lt s.2.2⟩ : Fin p) = j),
              ζ ^ s.2.2.val = ζ ^ j.val := by
            intro s hs
            have h := (Finset.mem_filter.mp hs).2
            have hv : s.2.2.val = j.val := congrArg Fin.val h
            rw [hv]
          rw [Finset.sum_congr rfl hval, Finset.sum_const,
            nsmul_eq_mul]
          rfl
      _ = ∑ s ∈ S, productChar s (0, 0, d3) := hfiber
      _ = 0 := hzero
  -- 系数全等 ⇒ p ∣ |S|
  have hall := coeff_eq_of_sum_pow_eq_zero60 hp hζ C hsum
  have hsumC : ∑ j : Fin p, C j = (S.card : ℤ) := by
    have h1 : ∑ j : Fin p, C j =
        ((∑ j : Fin p, (S.filter (fun s =>
          (⟨s.2.2.val, ZMod.val_lt s.2.2⟩ : Fin p) = j)).card :
          ℕ) : ℤ) := by
      rw [Nat.cast_sum]
    rw [h1]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise
      (fun s _ => Finset.mem_univ
        (⟨s.2.2.val, ZMod.val_lt s.2.2⟩ : Fin p))).symm
  obtain ⟨j0⟩ : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
  have hconst : ∀ j : Fin p, C j = C j0 := fun j => hall j j0
  rw [Finset.sum_congr rfl (fun j _ => hconst j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsumC
  apply hcard
  have hdvd : (p : ℤ) ∣ (S.card : ℤ) := ⟨C j0, hsumC.symm⟩
  exact Int.natCast_dvd_natCast.mp hdvd

/-- **符号纯轴非零**：`Ŝ(d)` 每项为 `±1` 且 `|S|` 奇
⇒ `Ŝ(d) ≠ 0`（和为奇整数）。 -/
theorem fourierSum_sign_ne_zero60 {m n k : ℕ} [NeZero m] [NeZero n]
    [NeZero k] {S : Finset (ZMod m × ZMod n × ZMod k)}
    {d : ZMod m × ZMod n × ZMod k}
    (hterm : ∀ s ∈ S, productChar s d = 1 ∨ productChar s d = -1)
    (hodd : Odd S.card) :
    SquareBatch53C.fourierSum53 S d ≠ 0 := by
  classical
  intro hzero
  set E := S.filter (fun s => productChar s d = 1) with hEdef
  have hsum : SquareBatch53C.fourierSum53 S d =
      (E.card : ℂ) - ((S.card - E.card : ℕ) : ℂ) := by
    unfold SquareBatch53C.fourierSum53
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun s => productChar s d = 1) (fun s => productChar s d)]
    have hE : ∑ s ∈ E, productChar s d = (E.card : ℂ) := by
      rw [Finset.sum_congr rfl (fun s hs =>
        (Finset.mem_filter.mp hs).2 : ∀ s ∈ E,
          productChar s d = 1)]
      simp
    have hEc : ∑ s ∈ S.filter (fun s => ¬ productChar s d = 1),
        productChar s d = -((S.card - E.card : ℕ) : ℂ) := by
      have hneg : ∀ s ∈ S.filter (fun s => ¬ productChar s d = 1),
          productChar s d = -1 := by
        intro s hs
        obtain ⟨hsS, hsne⟩ := Finset.mem_filter.mp hs
        rcases hterm s hsS with h | h
        · exact absurd h hsne
        · exact h
      rw [Finset.sum_congr rfl hneg, Finset.sum_const,
        nsmul_eq_mul]
      have hcard : (S.filter
          (fun s => ¬ productChar s d = 1)).card =
          S.card - E.card := by
        have h : (S.filter (fun s => productChar s d = 1)).card +
            (S.filter (fun s => ¬ productChar s d = 1)).card =
            S.card :=
          Finset.card_filter_add_card_filter_not _
        have hEcard : E.card =
            (S.filter (fun s => productChar s d = 1)).card := rfl
        omega
      rw [hcard]
      simp
    rw [hE, hEc]
    ring
  rw [hsum] at hzero
  have hle : E.card ≤ S.card :=
    Finset.card_filter_le _ _
  have heq : E.card = S.card - E.card := by
    have h : (E.card : ℂ) = ((S.card - E.card : ℕ) : ℂ) := by
      have := sub_eq_zero.mp hzero
      exact this
    exact_mod_cast h
  obtain ⟨a, ha⟩ := hodd
  omega

/-! ## §2 A2a：`digitB` 证书 iff 标记范围非零 -/

/-- `digitB 2 2 p` 成员刻画：第一坐标 `∈ {0,1}`、第二
坐标 `∈ {0,1,2}`、第三坐标任意。 -/
theorem mem_digitB22_60 {p : ℕ} [NeZero p] {c : Red 2 3 p} :
    c ∈ digitB 2 2 p ↔
      c.1 ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) ∧
        c.2.1 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
  have h1 : digitAxis2 2 = ({0, 1} : Finset (ZMod (2 ^ 2))) := by
    decide
  have h2 : digitAxis3 2 = ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
    decide
  unfold digitB
  rw [h1, h2]
  simp only [Finset.mem_product, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨ha, hb, -⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha, hb, c.2.2.val, ZMod.val_lt c.2.2,
      ZMod.natCast_zmod_val c.2.2⟩

/-- `digitB` 差范围：`c, c' ∈ digitB 2 2 p` ⇒ 差的第一
坐标 `∈ {0,1,3}`、第二坐标 `∈ {0,1,2,7,8}`。 -/
theorem digitB22_diff_range60 {p : ℕ} [NeZero p]
    {c c' : Red 2 3 p} (hc : c ∈ digitB 2 2 p)
    (hc' : c' ∈ digitB 2 2 p) :
    (c - c').1 ∈ ({0, 1, 3} : Finset (ZMod (2 ^ 2))) ∧
      (c - c').2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) := by
  obtain ⟨hc1, hc2⟩ := mem_digitB22_60.mp hc
  obtain ⟨hc1', hc2'⟩ := mem_digitB22_60.mp hc'
  constructor
  · have hcases : ∀ a b : ZMod (2 ^ 2),
        a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
        b ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
        a - b ∈ ({0, 1, 3} : Finset (ZMod (2 ^ 2))) := by decide
    exact hcases c.1 c'.1 hc1 hc1'
  · have hcases : ∀ a b : ZMod (3 ^ 2),
        a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
        b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
        a - b ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) := by
      decide
    exact hcases c.2.1 c'.2.1 hc2 hc2'

/-- 标记范围差实现：`d₁ ∈ {1,3}` 或 `d₁ = 0`、
`d₂ ∈ {0,1,2,7,8}` 的差 `d` 是 `digitB 2 2 p` 两元之差，
且两元不同（当 `d ≠ 0` 的坐标条件成立时）。 -/
theorem digitB22_diff_realize60 {p : ℕ} [NeZero p]
    {d : Red 2 3 p}
    (hd1 : d.1 ∈ ({0, 1, 3} : Finset (ZMod (2 ^ 2))))
    (hd2 : d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2)))) :
    ∃ c ∈ digitB 2 2 p, ∃ c' ∈ digitB 2 2 p, c - c' = d := by
  have h1 : ∀ a : ZMod (2 ^ 2),
      a ∈ ({0, 1, 3} : Finset (ZMod (2 ^ 2))) →
      ∃ u ∈ ({0, 1} : Finset (ZMod (2 ^ 2))),
        ∃ v ∈ ({0, 1} : Finset (ZMod (2 ^ 2))), u - v = a := by
    decide
  have h2 : ∀ a : ZMod (3 ^ 2),
      a ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
      ∃ u ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))),
        ∃ v ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))), u - v = a := by
    decide
  obtain ⟨u1, hu1, v1, hv1, hdiff1⟩ := h1 d.1 hd1
  obtain ⟨u2, hu2, v2, hv2, hdiff2⟩ := h2 d.2.1 hd2
  refine ⟨(u1, u2, d.2.2), mem_digitB22_60.mpr ⟨hu1, hu2⟩,
    (v1, v2, 0), mem_digitB22_60.mpr ⟨hv1, hv2⟩, ?_⟩
  apply Prod.ext
  · exact hdiff1
  · apply Prod.ext
    · exact hdiff2
    · simp

/-- **`digitB` 证书 iff 标记范围非零**（A2a 精确落点）：
六点岸 `S ⊆ Red 2 3 p`（`p` 素 `≠ 2,3`）以数字补集
`digitB 2 2 p` 为打包证书 ⟺ `Ŝ` 在 `Mark2` 类差
（`d₁ ∈ {1,3}`，`d₂ ∈ {0,1,2,7,8}`）与 `d₁ = 0` 的
`Mark3` 类差（`d₂ ∈ {1,2,7,8}`）上处处非零。纯第三轴
类由 §1 无条件核销，不出现在右端。标记范围非零本身
是 Bell 10.13 一致性需供给的内容，本定理不冒充它。 -/
theorem digitB_certificate_iff60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6) :
    SquareBatch53C.PackingCertificate53 S (digitB 2 2 p) ↔
      (∀ d : Red 2 3 p,
        d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
        d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0) ∧
      (∀ d : Red 2 3 p, d.1 = 0 →
        d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0) := by
  constructor
  · intro hcert
    constructor
    · intro d hd1 hd2
      have hd1' : d.1 ∈ ({0, 1, 3} : Finset (ZMod (2 ^ 2))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 ⊢
        tauto
      obtain ⟨c, hc, c', hc', hdiff⟩ :=
        digitB22_diff_realize60 hd1' hd2
      have hne : c ≠ c' := by
        intro h
        rw [h, sub_self] at hdiff
        have : d.1 = 0 := by rw [← hdiff]; rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd1
        rcases hd1 with h1 | h1 <;> rw [h1] at this <;>
          exact absurd this (by decide)
      have := hcert.2 c hc c' hc' hne
      rwa [hdiff] at this
    · intro d hd1 hd2
      have hd1' : d.1 ∈ ({0, 1, 3} : Finset (ZMod (2 ^ 2))) := by
        rw [hd1]; simp
      have hd2' : d.2.1 ∈
          ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd2 ⊢
        tauto
      obtain ⟨c, hc, c', hc', hdiff⟩ :=
        digitB22_diff_realize60 hd1' hd2'
      have hne : c ≠ c' := by
        intro h
        rw [h, sub_self] at hdiff
        have : d.2.1 = 0 := by rw [← hdiff]; rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd2
        rcases hd2 with h1 | h1 | h1 | h1 <;> rw [h1] at this <;>
          exact absurd this (by decide)
      have := hcert.2 c hc c' hc' hne
      rwa [hdiff] at this
  · rintro ⟨hmark2, hmark3⟩
    have hpdvd : ¬ p ∣ S.card := by
      rw [hS]
      intro hdvd
      have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p
      · exact hp2 rfl
      · exact hp3 rfl
      · exact (by decide : ¬ Nat.Prime 4) hp
      · norm_num at hdvd
      · exact (by decide : ¬ Nat.Prime 6) hp
    have hpack := digitB_packing_of_nonzero59 (α := 0) (β := 0)
      hS (p := p) (S := S) ?_
    · exact hpack.1
    · intro c hc c' hc' hne
      obtain ⟨hd1, hd2⟩ := digitB22_diff_range60 hc hc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd1
      rcases hd1 with h1 | h1 | h1
      · -- d₁ = 0：Mark3 类或纯第三轴
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd2
        rcases hd2 with h2 | h2 | h2 | h2 | h2
        · -- 纯第三轴：§1 核销
          have hd3 : (c - c').2.2 ≠ 0 := by
            intro h3
            apply hne
            have hdiff0 : c - c' = 0 :=
              Prod.ext h1 (Prod.ext h2 h3)
            exact eq_of_sub_eq_zero hdiff0
          have hdeq : c - c' = (0, 0, (c - c').2.2) :=
            Prod.ext h1 (Prod.ext h2 rfl)
          rw [hdeq]
          exact fourierSum_pure_third_ne_zero60 hp hpdvd hd3
        · exact hmark3 (c - c') h1 (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto)
        · exact hmark3 (c - c') h1 (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto)
        · exact hmark3 (c - c') h1 (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto)
        · exact hmark3 (c - c') h1 (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto)
      · exact hmark2 (c - c') (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto) hd2
      · exact hmark2 (c - c') (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto) hd2

/-- 标记范围非零 ⇒ 六点岸有打包证书且同一数字补集
铺砌一切真伙伴（A2a 消费形）。 -/
theorem digitB_tiles_of_marking60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hmark2 : ∀ d : Red 2 3 p,
      d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
      d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
      SquareBatch53C.fourierSum53 S d ≠ 0)
    (hmark3 : ∀ d : Red 2 3 p, d.1 = 0 →
      d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
      SquareBatch53C.fourierSum53 S d ≠ 0) :
    SquareBatch53C.HasPackingCertificate53 S ∧
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y ↑(digitB 2 2 p) := by
  have hcert := (digitB_certificate_iff60 hp hp2 hp3 hS).mpr
    ⟨hmark2, hmark3⟩
  exact ⟨⟨digitB 2 2 p, hcert⟩, fun Y hs =>
    SquareBatch53C.tilesWith_of_certificate hcert hs⟩

/-- **六点伙伴前两坐标投影单射**：`|S| = 6`、真伙伴 `Y`
⇒ `Y` 中前两坐标相同的两元相等（差为纯第三轴，
`Ŝ` 在其上非零，与 Gram 正交矛盾）。 -/
theorem partner_proj_injective60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S Y : Finset (Red 2 3 p)} (hS : S.card = 6)
    (hs : IsSpectralPair S Y)
    {y y' : Red 2 3 p} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (h1 : y.1 = y'.1) (h2 : y.2.1 = y'.2.1) : y = y' := by
  by_contra hne
  have hd3 : (y' - y).2.2 ≠ 0 := by
    intro h3
    apply hne
    have hd1 : (y' - y).1 = 0 := by
      show y'.1 - y.1 = 0
      rw [← h1, sub_self]
    have hd2 : (y' - y).2.1 = 0 := by
      show y'.2.1 - y.2.1 = 0
      rw [← h2, sub_self]
    have hdiff0 : y' - y = 0 := Prod.ext hd1 (Prod.ext hd2 h3)
    exact (eq_of_sub_eq_zero hdiff0).symm
  have horth := hs.orthogonal y hy y' hy' hne
  rw [SquareBatch13C.gram_eq_sum_char] at horth
  have hpdvd : ¬ p ∣ S.card := by
    rw [hS]
    intro hdvd
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact (by decide : ¬ Nat.Prime 4) hp
    · norm_num at hdvd
    · exact (by decide : ¬ Nat.Prime 6) hp
  have hdeq : y' - y = (0, 0, (y' - y).2.2) := by
    apply Prod.ext
    · show y'.1 - y.1 = 0
      rw [← h1, sub_self]
    · apply Prod.ext
      · show y'.2.1 - y.2.1 = 0
        rw [← h2, sub_self]
      · rfl
  have hsum : SquareBatch53C.fourierSum53 S (y' - y) = 0 := horth
  rw [hdeq] at hsum
  exact fourierSum_pure_third_ne_zero60 hp hpdvd hd3 hsum

/-- **BinaryClose 奇基数伙伴投影单射**：`S ⊆ Red q r 2`、
`|S|` 奇（如 `qr`）、真伙伴 `Y` ⇒ `Y` 前两坐标投影单射
（差为 `(0,0,1)` 时 `Ŝ` 为奇整数和，非零）。 -/
theorem partner_proj_injective_binary60 {q r : ℕ} [NeZero q]
    [NeZero r] {S Y : Finset (Red q r 2)} (hodd : Odd S.card)
    (hs : IsSpectralPair S Y)
    {y y' : Red q r 2} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (h1 : y.1 = y'.1) (h2 : y.2.1 = y'.2.1) : y = y' := by
  by_contra hne
  have hd3 : (y' - y).2.2 = 1 := by
    have hcases : ∀ a b : ZMod 2, a ≠ b → b - a = 1 := by decide
    apply hcases
    intro h3
    apply hne
    exact Prod.ext h1 (Prod.ext h2 h3)
  have horth := hs.orthogonal y hy y' hy' hne
  rw [SquareBatch13C.gram_eq_sum_char] at horth
  have hdeq : y' - y = (0, 0, 1) := by
    apply Prod.ext
    · show y'.1 - y.1 = 0
      rw [← h1, sub_self]
    · apply Prod.ext
      · show y'.2.1 - y.2.1 = 0
        rw [← h2, sub_self]
      · exact hd3
  have hsum : SquareBatch53C.fourierSum53 S (y' - y) = 0 := horth
  rw [hdeq] at hsum
  have hterm : ∀ s ∈ S, productChar s (0, 0, (1 : ZMod 2)) = 1 ∨
      productChar s (0, 0, (1 : ZMod 2)) = -1 := by
    intro s _
    have hneg : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
      have h2 : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        have he : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
        rw [he]
        simp
      rcases sq_eq_one_iff.mp h2 with h | h
      · exfalso
        have h' : ZMod.stdAddChar (1 : ZMod 2) =
            ZMod.stdAddChar (0 : ZMod 2) := by
          rw [h]; simp
        exact absurd (ZMod.injective_stdAddChar h') (by decide)
      · exact h
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases s.2.2 with h | h
    · left
      simp [productChar, h]
    · right
      simp [productChar, h, hneg]
  exact fourierSum_sign_ne_zero60 hterm hodd hsum

/-! ## §3 A2b：坐标置换搬运与任意轴全纤维回提 -/

variable {m n k m' n' k' : ℕ} [NeZero m] [NeZero n] [NeZero k]
  [NeZero m'] [NeZero n'] [NeZero k']

/-- 铺砌沿加性双射搬运。 -/
theorem tilesWith_image60
    {f : (ZMod m × ZMod n × ZMod k) →
      (ZMod m' × ZMod n' × ZMod k')}
    {g : (ZMod m' × ZMod n' × ZMod k') →
      (ZMod m × ZMod n × ZMod k)}
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (hfadd : ∀ x y, f (x + y) = f x + f y)
    {Y : Finset (ZMod m × ZMod n × ZMod k)}
    {C : Set (ZMod m × ZMod n × ZMod k)}
    (h : TilesWith Y C) :
    TilesWith (Y.image f) (f '' C) := by
  intro z
  obtain ⟨a, ha, huniq⟩ := h (g z)
  refine ⟨(⟨f a.1.val,
      Finset.mem_image.mpr ⟨a.1.val, a.1.property, rfl⟩⟩,
    ⟨f a.2.val, ⟨a.2.val, a.2.property, rfl⟩⟩), ?_, ?_⟩
  · show f a.1.val + f a.2.val = z
    rw [← hfadd, ha, hgf]
  · rintro ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ hb
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨c0, hc0, rfl⟩ := hc'
    have hsum : y0 + c0 = g z := by
      have hb' : f y0 + f c0 = z := hb
      rw [← hfadd] at hb'
      have := congrArg g hb'
      rwa [hfg] at this
    have hpair := huniq (⟨y0, hy0⟩, ⟨c0, hc0⟩) hsum
    have hy_eq : y0 = a.1.val :=
      congrArg (fun x => x.1.val) hpair
    have hc_eq : c0 = a.2.val :=
      congrArg (fun x => x.2.val) hpair
    exact Prod.ext (Subtype.ext (congrArg f hy_eq))
      (Subtype.ext (congrArg f hc_eq))

/-- 共补集沿坐标置换（加性双射 + 字符不变）搬运：
`S` 有全族共补集 ⇒ `S.image f` 有全族共补集。 -/
theorem common_image_of_equiv60
    {f : (ZMod m × ZMod n × ZMod k) →
      (ZMod m' × ZMod n' × ZMod k')}
    {g : (ZMod m' × ZMod n' × ZMod k') →
      (ZMod m × ZMod n × ZMod k)}
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (hfadd : ∀ x y, f (x + y) = f x + f y)
    (hgadd : ∀ x y, g (x + y) = g x + g y)
    (hchar : ∀ x y, productChar (f x) (f y) = productChar x y)
    {S : Finset (ZMod m × ZMod n × ZMod k)}
    (h : ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair S Y → TilesWith Y C) :
    ∃ C' : Set (ZMod m' × ZMod n' × ZMod k'),
      ∀ Y' : Finset (ZMod m' × ZMod n' × ZMod k'),
        IsSpectralPair (S.image f) Y' → TilesWith Y' C' := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨f '' C, fun Y' hs' => ?_⟩
  have hfinj : Function.Injective f :=
    Function.LeftInverse.injective hfg
  have hginj : Function.Injective g :=
    Function.LeftInverse.injective hgf
  have hcharg : ∀ a b, productChar (g a) (g b) =
      productChar a b := by
    intro a b
    have := hchar (g a) (g b)
    rw [hgf, hgf] at this
    exact this.symm
  have hs : IsSpectralPair S (Y'.image g) := by
    have h1 := IsSpectralTable.image hs' g g
      hginj.injOn hginj.injOn (fun a _ b _ => hcharg a b)
    have himg : (S.image f).image g = S := by
      rw [Finset.image_image]
      have : g ∘ f = id := funext hfg
      rw [this, Finset.image_id]
    rwa [himg] at h1
  have htiles := hC (Y'.image g) hs
  have h2 := tilesWith_image60 hfg hgf hfadd htiles
  have himg2 : (Y'.image g).image f = Y' := by
    rw [Finset.image_image]
    have : f ∘ g = id := funext hgf
    rw [this, Finset.image_id]
  rwa [himg2] at h2

/-- 坐标轮换 `(x₁,x₂,x₃) ↦ (x₂,x₃,x₁)`（第一轴搬到第三轴）。 -/
def rot60 (x : ZMod m × ZMod n × ZMod k) :
    ZMod n × ZMod k × ZMod m :=
  (x.2.1, x.2.2, x.1)

/-- 轮换逆 `(y₁,y₂,y₃) ↦ (y₃,y₁,y₂)`。 -/
def rot60' (y : ZMod n × ZMod k × ZMod m) :
    ZMod m × ZMod n × ZMod k :=
  (y.2.2, y.1, y.2.1)

/-- 第二/三轴交换 `(x₁,x₂,x₃) ↦ (x₁,x₃,x₂)`（第二轴搬到第三轴）。 -/
def swap60 (x : ZMod m × ZMod n × ZMod k) :
    ZMod m × ZMod k × ZMod n :=
  (x.1, x.2.2, x.2.1)

theorem rot60'_rot60 (x : ZMod m × ZMod n × ZMod k) :
    rot60' (rot60 x) = x := rfl

theorem rot60_rot60' (y : ZMod n × ZMod k × ZMod m) :
    rot60 (rot60' y) = y := rfl

theorem swap60_swap60 (x : ZMod m × ZMod n × ZMod k) :
    swap60 (swap60 x) = x := rfl

theorem rot60_add (x y : ZMod m × ZMod n × ZMod k) :
    rot60 (x + y) = rot60 x + rot60 y := rfl

theorem rot60'_add (x y : ZMod n × ZMod k × ZMod m) :
    rot60' (x + y) = rot60' x + rot60' y := rfl

theorem swap60_add (x y : ZMod m × ZMod n × ZMod k) :
    swap60 (x + y) = swap60 x + swap60 y := rfl

theorem productChar_rot60 (x y : ZMod m × ZMod n × ZMod k) :
    productChar (rot60 x) (rot60 y) = productChar x y := by
  simp only [rot60, productChar]
  ring

theorem productChar_rot60' (x y : ZMod n × ZMod k × ZMod m) :
    productChar (rot60' x) (rot60' y) = productChar x y := by
  simp only [rot60', productChar]
  ring

theorem productChar_swap60 (x y : ZMod m × ZMod n × ZMod k) :
    productChar (swap60 x) (swap60 y) = productChar x y := by
  simp only [swap60, productChar]
  ring

/-- 第一轴全纤维岸：`S = {x | (x₂,x₃) ∈ S₀}`（沿第一轴整纤维）。 -/
def fibreShore1 (S₀ : Finset (ZMod n × ZMod k)) :
    Finset (ZMod m × ZMod n × ZMod k) :=
  Finset.univ.filter (fun x => (x.2.1, x.2.2) ∈ S₀)

/-- 第二轴全纤维岸：`S = {x | (x₁,x₃) ∈ S₀}`（沿第二轴整纤维）。 -/
def fibreShore2 (S₀ : Finset (ZMod m × ZMod k)) :
    Finset (ZMod m × ZMod n × ZMod k) :=
  Finset.univ.filter (fun x => (x.1, x.2.2) ∈ S₀)

theorem image_rot60_fibreShore1 (S₀ : Finset (ZMod n × ZMod k)) :
    (fibreShore1 S₀).image rot60 =
      (fibreShore S₀ : Finset (ZMod n × ZMod k × ZMod m)) := by
  ext y
  simp only [fibreShore1, fibreShore, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨rot60' y, hy, rot60_rot60' y⟩

theorem image_swap60_fibreShore2 (S₀ : Finset (ZMod m × ZMod k)) :
    (fibreShore2 S₀).image swap60 =
      (fibreShore S₀ : Finset (ZMod m × ZMod k × ZMod n)) := by
  ext y
  simp only [fibreShore2, fibreShore, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨swap60 y, hy, swap60_swap60 y⟩

theorem card_fibreShore1 (S₀ : Finset (ZMod n × ZMod k)) :
    (fibreShore1 S₀ : Finset (ZMod m × ZMod n × ZMod k)).card =
      S₀.card * m := by
  have hinj : Function.Injective
      (rot60 : (ZMod m × ZMod n × ZMod k) →
        (ZMod n × ZMod k × ZMod m)) :=
    Function.LeftInverse.injective rot60'_rot60
  rw [← Finset.card_image_of_injective _ hinj,
    image_rot60_fibreShore1, card_fibreShore]

theorem card_fibreShore2 (S₀ : Finset (ZMod m × ZMod k)) :
    (fibreShore2 S₀ : Finset (ZMod m × ZMod n × ZMod k)).card =
      S₀.card * n := by
  have hinj : Function.Injective
      (swap60 : (ZMod m × ZMod n × ZMod k) →
        (ZMod m × ZMod k × ZMod n)) :=
    Function.LeftInverse.injective swap60_swap60
  rw [← Finset.card_image_of_injective _ hinj,
    image_swap60_fibreShore2, card_fibreShore]

/-- **第一轴全纤维回提**：商岸 `embedShore S₀` 有全族共补集
⇒ 第一轴全纤维岸 `fibreShore1 S₀` 有全族共补集
（59A2 第三轴回提 + 轮换搬运）。 -/
theorem exists_common_fibreShore1 {S₀ : Finset (ZMod n × ZMod k)}
    (hS₀ : S₀.Nonempty)
    (hquot : ∃ C₀ : Set (ZMod n × ZMod k × ZMod 1),
      ∀ Z : Finset (ZMod n × ZMod k × ZMod 1),
        IsSpectralPair (embedShore S₀) Z → TilesWith Z C₀) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair (fibreShore1 S₀) Y → TilesWith Y C := by
  have h3 := exists_common_fibreShore59 (m := n) (n := k) (k := m) hS₀ hquot
  have hback := common_image_of_equiv60
    (f := rot60') (g := rot60) rot60_rot60' rot60'_rot60
    rot60'_add rot60_add productChar_rot60' h3
  have himg : (fibreShore S₀ :
        Finset (ZMod n × ZMod k × ZMod m)).image rot60' =
      fibreShore1 S₀ := by
    ext x
    simp only [fibreShore, fibreShore1, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨rot60 x, hx, rot60'_rot60 x⟩
  rwa [himg] at hback

/-- **第二轴全纤维回提**：同上，第二轴版。 -/
theorem exists_common_fibreShore2 {S₀ : Finset (ZMod m × ZMod k)}
    (hS₀ : S₀.Nonempty)
    (hquot : ∃ C₀ : Set (ZMod m × ZMod k × ZMod 1),
      ∀ Z : Finset (ZMod m × ZMod k × ZMod 1),
        IsSpectralPair (embedShore S₀) Z → TilesWith Z C₀) :
    ∃ C : Set (ZMod m × ZMod n × ZMod k),
      ∀ Y : Finset (ZMod m × ZMod n × ZMod k),
        IsSpectralPair (fibreShore2 S₀) Y → TilesWith Y C := by
  have h3 := exists_common_fibreShore59 (m := m) (n := k) (k := n) hS₀ hquot
  have hback := common_image_of_equiv60
    (f := swap60) (g := swap60) swap60_swap60 swap60_swap60
    swap60_add swap60_add productChar_swap60 h3
  have himg : (fibreShore S₀ :
        Finset (ZMod m × ZMod k × ZMod n)).image swap60 =
      fibreShore2 S₀ := by
    ext x
    simp only [fibreShore, fibreShore2, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨swap60 x, hx, swap60_swap60 x⟩
  rwa [himg] at hback

/-! ## §4 全轴纤维不可能表（残余基数） -/

/-- Odd23 第一轴全纤维基数 `4|S₀|` 不可能是 `6/3p/6p`
（`p` 奇素数）。 -/
theorem odd23_fibreShore1_card_ne60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2)
    (S₀ : Finset (ZMod (3 ^ 2) × ZMod p)) :
    (fibreShore1 S₀ : Finset (Red 2 3 p)).card ≠ 6 ∧
      (fibreShore1 S₀ : Finset (Red 2 3 p)).card ≠ 3 * p ∧
      (fibreShore1 S₀ : Finset (Red 2 3 p)).card ≠ 6 * p := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
  rw [card_fibreShore1]
  refine ⟨by omega, by omega, by omega⟩

/-- Odd23 第二轴全纤维基数 `9|S₀|` 不可能是 `6/3p/6p`
（`p ≠ 3` 素数）。 -/
theorem odd23_fibreShore2_card_ne60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp3 : p ≠ 3)
    (S₀ : Finset (ZMod (2 ^ 2) × ZMod p)) :
    (fibreShore2 S₀ : Finset (Red 2 3 p)).card ≠ 6 ∧
      (fibreShore2 S₀ : Finset (Red 2 3 p)).card ≠ 3 * p ∧
      (fibreShore2 S₀ : Finset (Red 2 3 p)).card ≠ 6 * p := by
  rw [card_fibreShore2]
  have h3p : ¬ (3 : ℕ) ∣ p := by
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · norm_num at h
    · exact hp3 h.symm
  refine ⟨by omega, fun h => h3p (by omega),
    fun h => h3p (by omega)⟩

/-- Odd23 第三轴全纤维基数 `p|S₀|` 不可能是 `6`
（`p` 素 `≠ 2,3`）。故六点岸无任一轴全纤维形，
周期只能是真子群周期。 -/
theorem odd23_fibreShore_card_ne_six60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2))) :
    (fibreShore S₀ : Finset (Red 2 3 p)).card ≠ 6 := by
  rw [card_fibreShore]
  intro h
  have hdvd : p ∣ 6 := ⟨S₀.card, by rw [mul_comm]; exact h.symm⟩
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hge := hp.two_le
  interval_cases p
  · exact hp2 rfl
  · exact hp3 rfl
  · exact (by decide : ¬ Nat.Prime 4) hp
  · norm_num at hdvd
  · exact (by decide : ¬ Nat.Prime 6) hp

/-- BinaryClose 第一轴全纤维基数 `q²|S₀|` 不可能是
`qr/2qr`（`q r` 不同奇素数）。 -/
theorem binary_fibreShore1_card_ne60 {q r : ℕ} [NeZero q]
    [NeZero r] (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2)
    (hqr : q ≠ r) (S₀ : Finset (ZMod (r ^ 2) × ZMod 2)) :
    (fibreShore1 S₀ : Finset (Red q r 2)).card ≠ q * r ∧
      (fibreShore1 S₀ : Finset (Red q r 2)).card ≠ 2 * q * r := by
  have hcard : (fibreShore1 S₀ : Finset (Red q r 2)).card =
      S₀.card * q ^ 2 := card_fibreShore1 S₀
  have hqpos := hq.pos
  have hq2le := hq.two_le
  constructor
  · intro h
    rw [hcard] at h
    have h' : q * (S₀.card * q) = q * r := by
      calc q * (S₀.card * q) = S₀.card * q ^ 2 := by ring
        _ = q * r := h
    have h'' : S₀.card * q = r := Nat.mul_left_cancel hqpos h'
    have hdvd : q ∣ r := ⟨S₀.card, by linear_combination -h''⟩
    rcases (Nat.dvd_prime hr).mp hdvd with h1 | h1
    · omega
    · exact hqr h1
  · intro h
    rw [hcard] at h
    have h' : q * (S₀.card * q) = q * (2 * r) := by
      calc q * (S₀.card * q) = S₀.card * q ^ 2 := by ring
        _ = q * (2 * r) := by linear_combination h
    have h'' : S₀.card * q = 2 * r := Nat.mul_left_cancel hqpos h'
    have hdvd : q ∣ 2 * r := ⟨S₀.card, by linear_combination -h''⟩
    rcases (hq.dvd_mul.mp hdvd) with h1 | h1
    · rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h2 | h2
      · omega
      · exact hq2 h2
    · rcases (Nat.dvd_prime hr).mp h1 with h2 | h2
      · omega
      · exact hqr h2

/-- BinaryClose 第二轴全纤维基数 `r²|S₀|` 不可能是
`qr/2qr`。 -/
theorem binary_fibreShore2_card_ne60 {q r : ℕ} [NeZero q]
    [NeZero r] (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hqr : q ≠ r) (S₀ : Finset (ZMod (q ^ 2) × ZMod 2)) :
    (fibreShore2 S₀ : Finset (Red q r 2)).card ≠ q * r ∧
      (fibreShore2 S₀ : Finset (Red q r 2)).card ≠ 2 * q * r := by
  have hcard : (fibreShore2 S₀ : Finset (Red q r 2)).card =
      S₀.card * r ^ 2 := card_fibreShore2 S₀
  have hrpos := hr.pos
  have hr2le := hr.two_le
  constructor
  · intro h
    rw [hcard] at h
    have h' : r * (S₀.card * r) = r * q := by
      calc r * (S₀.card * r) = S₀.card * r ^ 2 := by ring
        _ = r * q := by linear_combination h
    have h'' : S₀.card * r = q := Nat.mul_left_cancel hrpos h'
    have hdvd : r ∣ q := ⟨S₀.card, by linear_combination -h''⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | h1
    · omega
    · exact hqr h1.symm
  · intro h
    rw [hcard] at h
    have h' : r * (S₀.card * r) = r * (2 * q) := by
      calc r * (S₀.card * r) = S₀.card * r ^ 2 := by ring
        _ = r * (2 * q) := by linear_combination h
    have h'' : S₀.card * r = 2 * q := Nat.mul_left_cancel hrpos h'
    have hdvd : r ∣ 2 * q := ⟨S₀.card, by linear_combination -h''⟩
    rcases (hr.dvd_mul.mp hdvd) with h1 | h1
    · rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h2 | h2
      · omega
      · exact hr2 h2
    · rcases (Nat.dvd_prime hq).mp h1 with h2 | h2
      · omega
      · exact hqr h2.symm

/-- **BinaryClose `qr` 岸无任一轴全纤维形**（第三轴由
59A2 `card_qr_ne_fibreShore59`，第一/二轴由上两条）。 -/
theorem binary_qr_no_axis_fibre60 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r) {S : Finset (Red q r 2)} (hS : S.card = q * r) :
    (∀ S₀ : Finset (ZMod (r ^ 2) × ZMod 2), S ≠ fibreShore1 S₀) ∧
      (∀ S₀ : Finset (ZMod (q ^ 2) × ZMod 2),
        S ≠ fibreShore2 S₀) ∧
      (∀ S₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        S ≠ fibreShore S₀) := by
  refine ⟨fun S₀ h => ?_, fun S₀ h => ?_, fun S₀ h => ?_⟩
  · exact (binary_fibreShore1_card_ne60 hq hr hq2 hqr S₀).1
      (by rw [← h]; exact hS)
  · exact (binary_fibreShore2_card_ne60 hq hr hr2 hqr S₀).1
      (by rw [← h]; exact hS)
  · exact card_qr_ne_fibreShore59 hq hq2 hr hr2 S₀
      (by rw [← h]; exact hS)

/-! ## §5 真子群周期形状与基数整除 -/

/-- **二阶周期形状**（Odd23）：`S` 在 `(2,0,0)` 平移下不变
⇒ `S = D ∪ (D + (2,0,0))` 两块不交、`|S| = 2|D|`。
六点时 `|D| = 3`；`3p`（奇）时不可能。 -/
theorem period200_shape60 {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)}
    (h : ∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S) :
    ∃ D : Finset (Red 2 3 p),
      S = D ∪ D.image (· + (2, 0, 0)) ∧
        Disjoint D (D.image (· + (2, 0, 0))) ∧
        S.card = 2 * D.card := by
  classical
  set D := S.filter (fun x => x.1 ∈ ({0, 1} : Finset (ZMod (2 ^ 2))))
    with hDdef
  have hSeq : S = D ∪ D.image (· + (2, 0, 0)) := by
    ext x
    simp only [hDdef, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · intro hx
      have hcases : ∀ a : ZMod (2 ^ 2),
          a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) ∨
            a ∈ ({2, 3} : Finset (ZMod (2 ^ 2))) := by decide
      rcases hcases x.1 with h1 | h1
      · exact Or.inl ⟨hx, h1⟩
      · refine Or.inr ⟨x - (2, 0, 0), ⟨?_, ?_⟩, sub_add_cancel x _⟩
        · have hmem : x - (2, 0, 0) + (2, 0, 0) ∈ S := by
            rwa [sub_add_cancel]
          exact (h (x - (2, 0, 0))).mpr hmem
        · have hdec : ∀ a : ZMod (2 ^ 2),
              a ∈ ({2, 3} : Finset (ZMod (2 ^ 2))) →
              a - 2 ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) := by decide
          have := hdec x.1 h1
          convert this using 2
    · rintro (⟨hx, -⟩ | ⟨y, ⟨hy, -⟩, rfl⟩)
      · exact hx
      · exact (h y).mp hy
  have hdisj : Disjoint D (D.image (· + (2, 0, 0))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hxS, hx1⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    obtain ⟨hyS, hy1⟩ := Finset.mem_filter.mp hy
    have hdec : ∀ a b : ZMod (2 ^ 2),
        a ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
        b ∈ ({0, 1} : Finset (ZMod (2 ^ 2))) →
        a ≠ b + 2 := by decide
    apply hdec x.1 y.1 hx1 hy1
    have : x.1 = (y + (2, 0, 0) : Red 2 3 p).1 := by rw [← hyx]
    convert this using 2
  refine ⟨D, hSeq, hdisj, ?_⟩
  rw [hSeq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _
      (fun a b hab => add_right_cancel hab)]
  omega

/-- **三阶周期形状**（Odd23）：`S` 在 `(0,3,0)` 平移下不变
⇒ 三块不交分解、`|S| = 3|D|`。六点时 `|D| = 2`。 -/
theorem period030_shape60 {p : ℕ} [NeZero p]
    {S : Finset (Red 2 3 p)}
    (h : ∀ x, x ∈ S ↔ x + (0, 3, 0) ∈ S) :
    ∃ D : Finset (Red 2 3 p),
      S = D ∪ D.image (· + (0, 3, 0)) ∪
          D.image (· + ((0, 3, 0) + (0, 3, 0))) ∧
        S.card = 3 * D.card := by
  classical
  set t : Red 2 3 p := (0, 3, 0) with htdef
  set D := S.filter
    (fun x => x.2.1 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2)))) with hDdef
  have hmem_sub : ∀ x : Red 2 3 p, x ∈ S → x - t ∈ S := by
    intro x hx
    have hmem : x - t + t ∈ S := by rwa [sub_add_cancel]
    exact (h (x - t)).mpr hmem
  have hSeq : S = D ∪ D.image (· + t) ∪ D.image (· + (t + t)) := by
    ext x
    simp only [hDdef, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · intro hx
      have hcases : ∀ a : ZMod (3 ^ 2),
          a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) ∨
            a ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) ∨
            a ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      rcases hcases x.2.1 with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · refine Or.inl (Or.inr ⟨x - t, ⟨hmem_sub x hx, ?_⟩,
          sub_add_cancel x t⟩)
        have hdec : ∀ a : ZMod (3 ^ 2),
            a ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) →
            a - 3 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by decide
        have := hdec x.2.1 h1
        convert this using 2
      · refine Or.inr ⟨x - (t + t), ⟨?_, ?_⟩, sub_add_cancel x _⟩
        · have h1' : x - t ∈ S := hmem_sub x hx
          have h2' : x - t - t ∈ S := hmem_sub (x - t) h1'
          have heq : x - t - t = x - (t + t) := by
            rw [sub_sub]
          rwa [heq] at h2'
        · have hdec : ∀ a : ZMod (3 ^ 2),
              a ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) →
              a - 6 ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) := by
            decide
          have := hdec x.2.1 h1
          convert this using 2
          rfl
    · rintro ((⟨hx, -⟩ | ⟨y, ⟨hy, -⟩, rfl⟩) |
        ⟨y, ⟨hy, -⟩, rfl⟩)
      · exact hx
      · exact (h y).mp hy
      · have h1' : y + t ∈ S := (h y).mp hy
        have h2' : y + t + t ∈ S := (h (y + t)).mp h1'
        have heq : y + (t + t) = y + t + t := by rw [add_assoc]
        rwa [heq]
  have hdisj1 : Disjoint D (D.image (· + t)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨-, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    obtain ⟨-, hy2⟩ := Finset.mem_filter.mp hy
    have hdec : ∀ a b : ZMod (3 ^ 2),
        a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
        b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
        a ≠ b + 3 := by decide
    apply hdec x.2.1 y.2.1 hx2 hy2
    have : x.2.1 = (y + t : Red 2 3 p).2.1 := by rw [← hyx]
    convert this using 2
  have hdisj2 : Disjoint (D ∪ D.image (· + t))
      (D.image (· + (t + t))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    obtain ⟨-, hy2⟩ := Finset.mem_filter.mp hy
    have hx2 : x.2.1 ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by
      have hdec : ∀ b : ZMod (3 ^ 2),
          b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          b + 6 ∈ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      have := hdec y.2.1 hy2
      have heq : x.2.1 = y.2.1 + 6 := by
        have h1 : x.2.1 = (y + (t + t) : Red 2 3 p).2.1 := by
          rw [← hyx]
        convert h1 using 2
        rfl
      rwa [heq]
    rcases Finset.mem_union.mp hx with hxD | hxI
    · obtain ⟨-, hx2'⟩ := Finset.mem_filter.mp hxD
      have hdec : ∀ a : ZMod (3 ^ 2),
          a ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
          a ∉ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      exact hdec x.2.1 hx2' hx2
    · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hxI
      obtain ⟨-, hz2⟩ := Finset.mem_filter.mp hz
      have hx2' : x.2.1 ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) := by
        have hdec : ∀ b : ZMod (3 ^ 2),
            b ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 2))) →
            b + 3 ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) := by decide
        have := hdec z.2.1 hz2
        have heq : x.2.1 = z.2.1 + 3 := by
          have h1 : x.2.1 = (z + t : Red 2 3 p).2.1 := by
            rw [← hzx]
          convert h1 using 2
        rwa [heq]
      have hdec : ∀ a : ZMod (3 ^ 2),
          a ∈ ({3, 4, 5} : Finset (ZMod (3 ^ 2))) →
          a ∉ ({6, 7, 8} : Finset (ZMod (3 ^ 2))) := by decide
      exact hdec x.2.1 hx2' hx2
  refine ⟨D, hSeq, ?_⟩
  rw [hSeq, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1,
    Finset.card_image_of_injective _
      (fun a b hab => add_right_cancel hab),
    Finset.card_image_of_injective _
      (fun a b hab => add_right_cancel hab)]
  omega

/-- **BinaryClose 二阶周期形状**：`S ⊆ Red q r 2` 在
`(0,0,1)` 平移下不变 ⇒ `|S|` 偶。故 `qr` 岸无此周期。 -/
theorem period001_shape60 {q r : ℕ} [NeZero q] [NeZero r]
    {S : Finset (Red q r 2)}
    (h : ∀ x, x ∈ S ↔ x + (0, 0, 1) ∈ S) :
    ∃ D : Finset (Red q r 2),
      S = D ∪ D.image (· + (0, 0, 1)) ∧ S.card = 2 * D.card := by
  classical
  set D := S.filter (fun x => x.2.2 = 0) with hDdef
  have hSeq : S = D ∪ D.image (· + (0, 0, 1)) := by
    ext x
    simp only [hDdef, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · intro hx
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hcases x.2.2 with h1 | h1
      · exact Or.inl ⟨hx, h1⟩
      · refine Or.inr ⟨x - (0, 0, 1), ⟨?_, ?_⟩, sub_add_cancel x _⟩
        · have hmem : x - (0, 0, 1) + (0, 0, 1) ∈ S := by
            rwa [sub_add_cancel]
          exact (h (x - (0, 0, 1))).mpr hmem
        · show (x - (0, 0, 1) : Red q r 2).2.2 = 0
          have : x.2.2 - 1 = 0 := by rw [h1]; decide
          convert this using 2
    · rintro (⟨hx, -⟩ | ⟨y, ⟨hy, -⟩, rfl⟩)
      · exact hx
      · exact (h y).mp hy
  have hdisj : Disjoint D (D.image (· + (0, 0, 1))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨-, hx3⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    obtain ⟨-, hy3⟩ := Finset.mem_filter.mp hy
    have heq : x.2.2 = y.2.2 + 1 := by
      have h1 : x.2.2 = (y + (0, 0, 1) : Red q r 2).2.2 := by
        rw [← hyx]
      convert h1 using 2
    rw [hx3, hy3] at heq
    exact absurd heq (by decide)
  refine ⟨D, hSeq, ?_⟩
  rw [hSeq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _
      (fun a b hab => add_right_cancel hab)]
  omega

/-- `3p` 岸无二阶周期 `(2,0,0)`（基数奇）。 -/
theorem not_period200_of_card_3p60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) {S : Finset (Red 2 3 p)}
    (hS : S.card = 3 * p) :
    ¬ ∀ x, x ∈ S ↔ x + (2, 0, 0) ∈ S := by
  intro h
  obtain ⟨D, -, -, hcard⟩ := period200_shape60 h
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
  omega

/-- `qr` 岸无二阶周期 `(0,0,1)`（基数奇）。 -/
theorem not_period001_of_card_qr60 {q r : ℕ} [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {S : Finset (Red q r 2)} (hS : S.card = q * r) :
    ¬ ∀ x, x ∈ S ↔ x + (0, 0, 1) ∈ S := by
  intro h
  obtain ⟨D, -, hcard⟩ := period001_shape60 h
  obtain ⟨c, hc⟩ :=
    (hq.odd_of_ne_two hq2).mul (hr.odd_of_ne_two hr2)
  omega

/-! ## §6 组装输入弱化（重接 Odd23/BinaryClose 消去接口） -/

/-- **Odd23 组装（60A2 弱化输入形）**：基数 6 输入为标记
范围非零（§2，非「有证书」）；`3p` 输入只剩非第三轴
全纤维形（全纤维形 59A2 已核销，第一/二轴全纤维形
§4 不可能）；`6p` 输入只剩非第三轴全纤维形 + 商岸
证书。非残余基数走 55A。 -/
theorem exists_common_odd23_of_marking_inputs60 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {S : Finset (Red 2 3 p)} (hS : S.Nonempty)
    (hmark : S.card = 6 →
      (∀ d : Red 2 3 p,
        d.1 ∈ ({1, 3} : Finset (ZMod (2 ^ 2))) →
        d.2.1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0) ∧
      (∀ d : Red 2 3 p, d.1 = 0 →
        d.2.1 ∈ ({1, 2, 7, 8} : Finset (ZMod (3 ^ 2))) →
        SquareBatch53C.fourierSum53 S d ≠ 0))
    (h3p : S.card = 3 * p →
      (∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S ≠ fibreShore S₀) →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C)
    (h6p : S.card = 6 * p →
      (∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S ≠ fibreShore S₀) →
      ∃ C : Set (Red 2 3 p),
        ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
          TilesWith Y C)
    (h6p_quot : ∀ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
      S = fibreShore S₀ →
      SquareBatch53C.HasPackingCertificate53 (embedShore S₀)) :
    ∃ C : Set (Red 2 3 p),
      ∀ Y : Finset (Red 2 3 p), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  by_cases hcard6 : S.card = 6
  · obtain ⟨hm2, hm3⟩ := hmark hcard6
    exact SquareBatch53C.exists_common_of_certificate
      (digitB_tiles_of_marking60 hp hp2 hp3 hcard6 hm2 hm3).1
  by_cases hcard3p : S.card = 3 * p
  · by_cases hfibre : ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S = fibreShore S₀
    · obtain ⟨S₀, rfl⟩ := hfibre
      have hS₀ : S₀.card = 3 := by
        have h := hcard3p
        rw [card_fibreShore] at h
        have h' : p * S₀.card = p * 3 := by
          linear_combination h
        exact Nat.mul_left_cancel hp.pos h'
      exact (exists_common_odd23_periodic_3p59 hS₀).2
    · push_neg at hfibre
      exact h3p hcard3p hfibre
  by_cases hcard6p : S.card = 6 * p
  · by_cases hfibre : ∃ S₀ : Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2)),
        S = fibreShore S₀
    · obtain ⟨S₀, hSeq⟩ := hfibre
      have hS₀ : S₀.card = 6 := by
        have h := hcard6p
        rw [hSeq, card_fibreShore] at h
        have h' : p * S₀.card = p * 6 := by
          linear_combination h
        exact Nat.mul_left_cancel hp.pos h'
      rw [hSeq]
      exact (exists_common_odd23_periodic_6p59 hS₀
        (h6p_quot S₀ hSeq)).2
    · push_neg at hfibre
      exact h6p hcard6p hfibre
  · exact SquareBatch55A.exists_common_odd23_of_card_not_residual55
      hp hp2 hp3 hS ⟨hcard6, hcard3p, hcard6p⟩

/-- **BinaryClose 组装（60A2 弱化输入形）**：`qr` 输入
不变（任一轴全纤维形已排除，§4，本体仍未证）；
`2qr` 输入只剩非第三轴全纤维形 + 商岸共补集
（第一/二轴全纤维形 §4 不可能，第三轴全纤维形
59A2 回提核销）。非残余基数走 54C。 -/
theorem exists_common_binaryClose_of_inputs60 {q r : ℕ}
    [NeZero q] [NeZero r]
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {S : Finset (Red q r 2)} (hS : S.Nonempty)
    (hqr_in : S.card = q * r →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C)
    (h2qr : S.card = 2 * q * r →
      (∀ S₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        S ≠ fibreShore S₀) →
      ∃ C : Set (Red q r 2),
        ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
          TilesWith Y C)
    (h2qr_quot : ∀ S₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      S = fibreShore S₀ →
      ∃ C₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod 1),
        ∀ Z : Finset (ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod 1),
          IsSpectralPair (embedShore S₀) Z → TilesWith Z C₀) :
    ∃ C : Set (Red q r 2),
      ∀ Y : Finset (Red q r 2), IsSpectralPair S Y →
        TilesWith Y C := by
  classical
  by_cases hcardqr : S.card = q * r
  · exact hqr_in hcardqr
  by_cases hcard2qr : S.card = 2 * q * r
  · by_cases hfibre : ∃ S₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        S = fibreShore S₀
    · obtain ⟨S₀, hSeq⟩ := hfibre
      have hS₀ne : S₀.Nonempty := by
        rw [← Finset.card_pos]
        by_contra hcon
        push_neg at hcon
        interval_cases h : S₀.card
        · rw [hSeq, card_fibreShore, h] at hcard2qr
          simp at hcard2qr
          have := hq.pos
          have := hr.pos
          omega
      rw [hSeq]
      exact exists_common_fibreShore59 hS₀ne
        (h2qr_quot S₀ hSeq)
    · push_neg at hfibre
      exact h2qr hcard2qr hfibre
  · exact SquareBatch54C.exists_common_binaryClose_of_card_not_residual'
      hq hr hq2 hr2 hqr hS ⟨hcardqr, hcard2qr⟩

/-! ## §7 真例（真调用，非空真） -/

/-- 例一：数字岸 `I₂ ×ˢ I₃ ×ˢ {0} ⊆ Red 2 3 5` 的标记范围
非零由 §2 iff 正方向从 59A2 数字证书读出，再经
`digitB_tiles_of_marking60` 重构证书并铺砌真伙伴
（59A2 例一伙伴）——iff 两方向真消费。 -/
theorem example60_digit_marking_roundtrip :
    TilesWith (({0, 2} : Finset (ZMod (2 ^ 2))) ×ˢ
        ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ {0} :
        Finset (Red 2 3 5)) ↑(digitB 2 2 5) := by
  have hcard : (SquareBatch53C.intervalFinset53 2 ×ˢ
      SquareBatch53C.intervalFinset53 3 ×ˢ {0} :
      Finset (Red 2 3 5)).card = 6 := by
    rw [Finset.card_product, Finset.card_product,
      SquareBatch53C.card_intervalFinset53 (by norm_num),
      SquareBatch53C.card_intervalFinset53 (by norm_num)]
    decide
  obtain ⟨hm2, hm3⟩ :=
    (digitB_certificate_iff60 (by norm_num) (by norm_num)
      (by norm_num) hcard).mp digitB_certificate59
  exact (digitB_tiles_of_marking60 (by norm_num) (by norm_num)
    (by norm_num) hcard hm2 hm3).2 _ example59_digit_spectral

/-- 例二：第一轴全纤维真实例。商岸三点
`{(0,0),(1,0),(0,1)} ⊆ ZMod 9 × ZMod 5` 的第一轴全纤维岸
`⊆ Red 2 3 5` 基数 `12` 且有全族共补集
（§3 回提 + 55A 三点）。 -/
theorem example60_fibreShore1_three :
    (fibreShore1 ({(0, 0), (1, 0), (0, 1)} :
        Finset (ZMod (3 ^ 2) × ZMod 5)) :
      Finset (Red 2 3 5)).card = 12 ∧
      ∃ C : Set (Red 2 3 5),
        ∀ Y : Finset (Red 2 3 5),
          IsSpectralPair (fibreShore1
            ({(0, 0), (1, 0), (0, 1)} :
              Finset (ZMod (3 ^ 2) × ZMod 5))) Y →
            TilesWith Y C := by
  refine ⟨by rw [card_fibreShore1]; decide, ?_⟩
  apply exists_common_fibreShore1 (by decide)
  apply SquareBatch55A.exists_common_complement_card_three
  rw [card_embedShore]
  decide

/-- 例三：六点数字岸真伙伴投影单射（§2 真调用，`p = 5`）。 -/
theorem example60_partner_proj_injective :
    ∀ y ∈ (({0, 2} : Finset (ZMod (2 ^ 2))) ×ˢ
        ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ {0} :
        Finset (Red 2 3 5)),
      ∀ y' ∈ (({0, 2} : Finset (ZMod (2 ^ 2))) ×ˢ
        ({0, 3, 6} : Finset (ZMod (3 ^ 2))) ×ˢ {0} :
        Finset (Red 2 3 5)),
        y.1 = y'.1 → y.2.1 = y'.2.1 → y = y' := by
  have hcard : (SquareBatch53C.intervalFinset53 2 ×ˢ
      SquareBatch53C.intervalFinset53 3 ×ˢ {0} :
      Finset (Red 2 3 5)).card = 6 := by
    rw [Finset.card_product, Finset.card_product,
      SquareBatch53C.card_intervalFinset53 (by norm_num),
      SquareBatch53C.card_intervalFinset53 (by norm_num)]
    decide
  intro y hy y' hy' h1 h2
  exact partner_proj_injective60 (by norm_num) (by norm_num)
    (by norm_num) hcard example59_digit_spectral hy hy' h1 h2

/-- 例四：`Red 3 5 2` 基数 `15 = qr` 岸无任一轴全纤维形
且无二阶周期 `(0,0,1)`（§4/§5 真调用）。 -/
theorem example60_qr_no_axis_fibre_no_period
    {S : Finset (Red 3 5 2)} (hS : S.card = 3 * 5) :
    (∀ S₀ : Finset (ZMod (5 ^ 2) × ZMod 2), S ≠ fibreShore1 S₀) ∧
      ¬ ∀ x, x ∈ S ↔ x + (0, 0, 1) ∈ S :=
  ⟨(binary_qr_no_axis_fibre60 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hS).1,
    not_period001_of_card_qr60 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hS⟩

/-! ## 验收登记

* 已真证：纯第三轴 Fourier 非零（分圆系数全等）、符号
  纯轴非零、`digitB` 证书 iff 标记范围非零、标记范围
  非零 ⇒ 数字补集铺砌一切伙伴、六点/BinaryClose 奇基数
  伙伴投影单射；坐标置换搬运、第一/二轴全纤维回提；
  Odd23 `6/3p/6p` 与 BinaryClose `qr/2qr` 全轴纤维
  不可能表；二阶/三阶周期形状与基数整除；Odd23/
  BinaryClose 组装输入弱化；四真例。
* 未证（残余）：Bell 10.11（60A1 并行）、10.13 一致标记
  ⇒ 标记范围非零、primitive aperiodic `3p/6p` 非全纤维形、
  BinaryClose `qr` 本体与 `2qr` 非全纤维形。未恢复已证假
  `CertificateSupply`，periodic 不标一般，顶层双向仍条件。
-/

#check @coeff_eq_of_sum_pow_eq_zero60
#check @fourierSum_pure_third_ne_zero60
#check @fourierSum_sign_ne_zero60
#check @mem_digitB22_60
#check @digitB22_diff_range60
#check @digitB22_diff_realize60
#check @digitB_certificate_iff60
#check @digitB_tiles_of_marking60
#check @partner_proj_injective60
#check @partner_proj_injective_binary60
#check @tilesWith_image60
#check @common_image_of_equiv60
#check @exists_common_fibreShore1
#check @exists_common_fibreShore2
#check @odd23_fibreShore1_card_ne60
#check @odd23_fibreShore2_card_ne60
#check @odd23_fibreShore_card_ne_six60
#check @binary_fibreShore1_card_ne60
#check @binary_fibreShore2_card_ne60
#check @binary_qr_no_axis_fibre60
#check @period200_shape60
#check @period030_shape60
#check @period001_shape60
#check @not_period200_of_card_3p60
#check @not_period001_of_card_qr60
#check @exists_common_odd23_of_marking_inputs60
#check @exists_common_binaryClose_of_inputs60
#check @example60_digit_marking_roundtrip
#check @example60_fibreShore1_three
#check @example60_partner_proj_injective
#check @example60_qr_no_axis_fibre_no_period
#print axioms coeff_eq_of_sum_pow_eq_zero60
#print axioms fourierSum_pure_third_ne_zero60
#print axioms fourierSum_sign_ne_zero60
#print axioms digitB_certificate_iff60
#print axioms digitB_tiles_of_marking60
#print axioms partner_proj_injective60
#print axioms partner_proj_injective_binary60
#print axioms common_image_of_equiv60
#print axioms exists_common_fibreShore1
#print axioms exists_common_fibreShore2
#print axioms binary_qr_no_axis_fibre60
#print axioms period200_shape60
#print axioms period030_shape60
#print axioms period001_shape60
#print axioms exists_common_odd23_of_marking_inputs60
#print axioms exists_common_binaryClose_of_inputs60
#print axioms example60_digit_marking_roundtrip
#print axioms example60_fibreShore1_three
#print axioms example60_partner_proj_injective
#print axioms example60_qr_no_axis_fibre_no_period

end PaqBRC.SquareBatch60A2
