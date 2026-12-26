module

public import PaqBRC.SquareBatch6A

@[expose] public section

/-!
# 三平方支线第七批 A 路：215/216 三卡点攻坚

纸稿：`~/workspace/fuglede_square/纸稿/note-215.md`（§3 单位锚
相对分离、§5 错误一元排除与正确一元全局化、§6 unitless 片）、
`note-216.md`（§2 二元开关）。分支图第六批节：剩余
`AtlasSliceSupply215`、`MixedBinMomentSupply215`、
`SwitchMergedPeriodic216`。门槛线不动；只新建本文件。

## 本批结果

1. **`MixedBinMomentSupply215` 无条件闭合**
   （`mixedBinMomentSupply215_proved`），连带
   `UnitAdditiveSupply215` 闭合、215 锚支只剩周期出口。
   核心：相对分圆基线性无关
   `coeff_eq_zero_of_prime_sq_sum`（极小多项式次数下界，
   分圆维数比）+ 两步 bin 分离 + 两次去缩放。
2. **216 开关**：交叉锚支关闭（Mixed 本体与开关矩非零
   矛盾）；三分 `CrossAnchor Y ∨ PeriodQ Y ∨
   NoCrossAnchor Y` 真证；`SwitchMergedPeriodic216`
   缩到 `SwitchPeriodCore216` + `SwitchNoCrossCore216`。
3. **215 图册**：交叉锚支经加性⇒周期路由到周期核；
   `AtlasSliceSupply215` 缩到 `AtlasPeriodCore215` +
   `AtlasNoCrossCore215`（纸稿 §5 原假设：两岸无交叉锚；
   缺错误一元 dependency-removal、正确一元全局化、
   unitless 片图册）。锚片非错误一元第一步已证
   （`exists_lowR_ne_of_noCrossAnchorX_of_lt` 及镜像）。

含 2 真调用例：`example_binMoment_one_one_univ_325`
（`Sq 3 2 5` 全集经去缩放新入口）。
-/

namespace PaqBRC.SquareBatch7A

open Finset PaqBRC.SquareBranches PaqBRC.SquareBatch2A
  PaqBRC.SquareBatch3A PaqBRC.SquareBatch4B PaqBRC.SquareBatch5A
  PaqBRC.SquareBatch6A

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 相对分圆基线性无关（215 §3「relative B,C isolate
each retained H prefix」的代数核心） -/

/-- **相对基分离**：`ω` 为 `s²` 本原根，系数在
`K = ℚ(η)`（`η` 为 `H` 本原根）中，且
`φ(lcm(s²,H)) = s·φ(H)`（即 `[K(ω):K] ≥ s`，如
`H = s·r²`、`H = sr`，`r ≠ s` 素数），则
`∑_{a<s} C a · ω^a = 0 ⇒ C a = 0`。
经极小多项式次数下界（分圆维数比）真证。 -/
theorem coeff_eq_zero_of_prime_sq_sum {s H : ℕ} [NeZero s] [NeZero H]
    (hs : s.Prime) {ω η : ℂ}
    (hω : IsPrimitiveRoot ω (s ^ 2)) (hη : IsPrimitiveRoot η H)
    (htot : (Nat.lcm (s ^ 2) H).totient = s * H.totient)
    (C : ℕ → ℂ)
    (hC : ∀ a < s, C a ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ))
    (hz : ∑ a ∈ range s, C a * ω ^ a = 0)
    {a : ℕ} (ha : a < s) : C a = 0 := by
  classical
  let K := IntermediateField.adjoin ℚ ({η} : Set ℂ)
  let L := IntermediateField.adjoin K ({ω} : Set ℂ)
  have hηint : IsIntegral ℚ η :=
    IsIntegral.of_pow (NeZero.pos H) (hη.pow_eq_one ▸ isIntegral_one)
  have hωint : IsIntegral K ω :=
    IsIntegral.of_pow (pow_pos hs.pos 2) (hω.pow_eq_one ▸ isIntegral_one)
  let : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional hηint
  let : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional hωint
  let : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  have hKcyc : IsCyclotomicExtension {H} ℚ K := by
    change IsCyclotomicExtension {H} ℚ
      (IntermediateField.adjoin ℚ {η}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      hηint.isAlgebraic]
    exact hη.adjoin_isCyclotomicExtension ℚ
  have hKdim : Module.finrank ℚ K = H.totient :=
    IsCyclotomicExtension.finrank K
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos H))
  have hLdim : Module.finrank K L = (minpoly K ω).natDegree :=
    IntermediateField.adjoin.finrank hωint
  let ηK : K := IntermediateField.AdjoinSimple.gen ℚ η
  let ωL : L := IntermediateField.AdjoinSimple.gen K ω
  have hηK : IsPrimitiveRoot ηK H :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
  have hωL : IsPrimitiveRoot ωL (s ^ 2) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hω
  have hηL : IsPrimitiveRoot (algebraMap K L ηK) H :=
    hηK.map_of_injective (algebraMap K L).injective
  have hlcm : 0 < Nat.lcm (s ^ 2) H :=
    Nat.lcm_pos (pow_pos hs.pos 2) (NeZero.pos H)
  have hlower := hωL.lcm_totient_le_finrank (K := ℚ) hηL
    (Polynomial.cyclotomic.irreducible_rat hlcm)
  rw [htot, ← Module.finrank_mul_finrank ℚ K L, hKdim, hLdim] at hlower
  have hHpos : 0 < H.totient := Nat.totient_pos.mpr (NeZero.pos H)
  have hdeg : s ≤ (minpoly K ω).natDegree := by
    apply Nat.le_of_mul_le_mul_left _ hHpos
    calc H.totient * s = s * H.totient := by ring
      _ ≤ H.totient * (minpoly K ω).natDegree := hlower
  -- 多项式 P = ∑_{a<s} C a X^a，次数 < s，ω 为根 ⇒ P = 0
  let c : ℕ → K := fun a => if h : a < s then ⟨C a, hC a h⟩ else 0
  let P : Polynomial K := ∑ a ∈ range s, Polynomial.monomial a (c a)
  have hcval : ∀ a < s, ((c a : K) : ℂ) = C a := by
    intro a ha'
    simp [c, ha']
  have hev : Polynomial.aeval ω P = 0 := by
    rw [map_sum]
    rw [← hz]
    apply sum_congr rfl
    intro a ha'
    rw [mem_range] at ha'
    simp [Polynomial.aeval_monomial, hcval a ha']
  have hPdeg : P.natDegree < s := by
    apply Nat.lt_of_le_pred hs.pos
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha'
    rw [mem_range] at ha'
    exact (Polynomial.natDegree_monomial_le (c a)).trans
      (Nat.le_pred_of_lt ha')
  have hP0 : P = 0 := by
    by_contra hne
    have hdvd := minpoly.dvd K ω hev
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    omega
  have hcoeff : P.coeff a = c a := by
    rw [Polynomial.finsetSum_coeff]
    rw [sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Polynomial.coeff_monomial, hba]
    · intro hcon
      exact absurd (mem_range.mpr ha) hcon
  rw [hP0] at hcoeff
  simp only [Polynomial.coeff_zero] at hcoeff
  have := congrArg (fun x : K => (x : ℂ)) hcoeff.symm
  simpa [hcval a ha] using this

/-- `χ(k·↑n) = χ(k)^n`（`ZMod (s^2)` 字符）。 -/
theorem stdAddChar_mul_natCast_pow {s : ℕ} [NeZero s]
    (k : ZMod (s ^ 2)) (n : ℕ) :
    ZMod.stdAddChar (k * ((n : ℕ) : ZMod (s ^ 2))) =
      (ZMod.stdAddChar k) ^ n := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp [nsmul_eq_mul, mul_comm]

/-- `χ(k)^s = ζ_s^{k.val}`。 -/
theorem stdAddChar_pow_prime {s : ℕ} [NeZero s] (k : ZMod (s ^ 2)) :
    (ZMod.stdAddChar k) ^ s =
      (ZMod.stdAddChar (1 : ZMod s)) ^ k.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k, stdAddChar_natCast_pow]
  rw [← pow_mul, mul_comm k.val s, pow_mul, zeta_sq_pow]

/-- 低位非零 ⇒ `χ(k)` 为 `s²` 本原根。 -/
theorem prim_stdAddChar_of_val_mod_ne {s : ℕ} [NeZero s] (hs : s.Prime)
    {k : ZMod (s ^ 2)} (hk : k.val % s ≠ 0) :
    IsPrimitiveRoot (ZMod.stdAddChar k) (s ^ 2) := by
  have hndvd : ¬ s ∣ k.val := fun h =>
    hk (Nat.mod_eq_zero_of_dvd h)
  have hcop : Nat.Coprime k.val (s ^ 2) :=
    ((hs.coprime_iff_not_dvd.mpr hndvd).symm).pow_right 2
  conv_lhs => rw [← ZMod.natCast_zmod_val k, stdAddChar_natCast_pow]
  exact (CoarseChar.prim (s ^ 2)).pow_of_coprime k.val hcop

/-- totient 比：`φ(lcm(s², s·t²)) = s·φ(s·t²)`（`s ≠ t` 素数）。 -/
theorem totient_lcm_prime_sq_mul {s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hst : s ≠ t) :
    (Nat.lcm (s ^ 2) (s * t ^ 2)).totient = s * (s * t ^ 2).totient := by
  have hcop_sq : Nat.Coprime (s ^ 2) (t ^ 2) :=
    ((Nat.coprime_primes hs ht).mpr hst).pow 2 2
  have hcop : Nat.Coprime s (t ^ 2) :=
    ((Nat.coprime_primes hs ht).mpr hst).pow_right 2
  have hlcm : Nat.lcm (s ^ 2) (s * t ^ 2) = s ^ 2 * t ^ 2 := by
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact dvd_mul_right _ _
      · use s; ring
    · exact hcop_sq.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
        (dvd_trans (dvd_mul_left (t ^ 2) s) (Nat.dvd_lcm_right _ _))
  rw [hlcm, Nat.totient_mul hcop_sq, Nat.totient_mul hcop,
    Nat.totient_prime_pow hs (by norm_num : 0 < 2),
    Nat.totient_prime hs]
  ring

/-- totient 比：`φ(lcm(s², t·s)) = s·φ(t·s)`（`s ≠ t` 素数）。 -/
theorem totient_lcm_prime_sq_mul' {s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hst : s ≠ t) :
    (Nat.lcm (s ^ 2) (t * s)).totient = s * (t * s).totient := by
  have hcop_sq : Nat.Coprime (s ^ 2) t :=
    (((Nat.coprime_primes hs ht).mpr hst).pow_left 2)
  have hcop : Nat.Coprime t s :=
    (Nat.coprime_primes ht hs).mpr (Ne.symm hst)
  have hlcm : Nat.lcm (s ^ 2) (t * s) = t * s ^ 2 := by
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · use t; ring
      · use s; ring
    · rw [mul_comm]
      exact hcop_sq.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
        (dvd_trans (dvd_mul_right t s) (Nat.dvd_lcm_right _ _))
  rw [hlcm, Nat.totient_mul (hcop.pow_right 2), Nat.totient_mul hcop,
    Nat.totient_prime_pow hs (by norm_num : 0 < 2),
    Nat.totient_prime hs]
  ring

/-- bin 矩在分圆域 `ℚ(ζ_H)` 中（`q ∣ H`、`r ∣ H`）。 -/
theorem binMoment_mem_adjoin {H : ℕ} [NeZero H] (hqH : q ∣ H)
    (hrH : r ∣ H) (S : Finset (Sq p q r)) (s b c v w : ℕ) :
    binMoment S s b c v w ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  apply sum_mem
  intro j _
  apply sum_mem
  intro t _
  apply mul_mem
  apply mul_mem
  · have h := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ))
      (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))))
    simpa using h
  · have heq : (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j =
        ZMod.stdAddChar (((v * j : ℕ) : ZMod q)) := by
      rw [stdAddChar_natCast_pow, pow_mul]
    rw [heq]
    exact CoarseChar.memField hqH _
  · have heq : (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t =
        ZMod.stdAddChar (((w * t : ℕ) : ZMod r)) := by
      rw [stdAddChar_natCast_pow, pow_mul]
    rw [heq]
    exact CoarseChar.memField hrH _

/-- **215 §3 bin 分离本体**：折叠矩在满阶频率 `k`
（`B²、C²` 两轴低位皆非零）为零 ⇒ 每低位 bin 的混合矩
（频率 `k.1.val, k.2.val`）为零。相对基
`{ω^a ω'^c}` 在 `ℚ(ζ_q, ζ_r)` 上线性无关，两步分离。 -/
theorem binMoment_eq_zero_of_foldMoment_eq_zero (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) {S : Finset (Sq p q r)} {s : ℕ}
    {k : Haddr q r} (hkq : k.1.val % q ≠ 0) (hkr : k.2.val % r ≠ 0)
    (hz : foldMoment S s k = 0) {b c : ℕ} (hb : b < q) (hc : c < r) :
    binMoment S s b c k.1.val k.2.val = 0 := by
  classical
  set ω : ℂ := ZMod.stdAddChar k.1 with hωdef
  set ω' : ℂ := ZMod.stdAddChar k.2 with hω'def
  have hωprim : IsPrimitiveRoot ω (q ^ 2) :=
    prim_stdAddChar_of_val_mod_ne hq hkq
  have hω'prim : IsPrimitiveRoot ω' (r ^ 2) :=
    prim_stdAddChar_of_val_mod_ne hr hkr
  -- 第一步：按 B 低位 a 分组，C a = ∑_c binMoment(a,c)·ω'^c
  have hgroup : ∑ a ∈ range q,
      (∑ c' ∈ range r, binMoment S s a c' k.1.val k.2.val * ω' ^ c') *
        ω ^ a = 0 := by
    have hterm : ∀ a j c' t : ℕ,
        (foldWeight S s (((a + q * j : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          charH k (((a + q * j : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2))) =
        ((foldWeight S s (((a + q * j : ℕ) : ZMod (q ^ 2)),
          ((c' + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ k.1.val) ^ j *
          (ZMod.stdAddChar (1 : ZMod r) ^ k.2.val) ^ t) *
          ω' ^ c' * ω ^ a := by
      intro a j c' t
      have e1 : ZMod.stdAddChar (k.1 * ((a + q * j : ℕ) : ZMod (q ^ 2))) =
          ω ^ a * (ZMod.stdAddChar (1 : ZMod q) ^ k.1.val) ^ j := by
        rw [stdAddChar_mul_natCast_pow, pow_add, pow_mul,
          stdAddChar_pow_prime]
      have e2 : ZMod.stdAddChar (k.2 * ((c' + r * t : ℕ) : ZMod (r ^ 2))) =
          ω' ^ c' * (ZMod.stdAddChar (1 : ZMod r) ^ k.2.val) ^ t := by
        rw [stdAddChar_mul_natCast_pow, pow_add, pow_mul,
          stdAddChar_pow_prime]
      unfold charH
      rw [e1, e2]
      ring
    have hexpand : foldMoment S s k =
        ∑ a ∈ range q, ∑ j ∈ range q, ∑ c' ∈ range r,
          ∑ t ∈ range r,
          (foldWeight S s (((a + q * j : ℕ) : ZMod (q ^ 2)),
            ((c' + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            charH k (((a + q * j : ℕ) : ZMod (q ^ 2)),
              ((c' + r * t : ℕ) : ZMod (r ^ 2))) := by
      unfold foldMoment
      rw [Fintype.sum_prod_type, sum_zmod_sq]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro j _
      exact sum_zmod_sq _
    rw [← hz, hexpand]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_mul, Finset.sum_comm]
    apply sum_congr rfl
    intro c' _
    unfold binMoment
    rw [mul_assoc, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    rw [hterm a j c' t]
    ring
  -- 第一步分离：C b = 0（系数在 ℚ(ζ_{q r²})）
  haveI : NeZero (q * r ^ 2) :=
    ⟨mul_ne_zero hq.ne_zero (pow_ne_zero 2 hr.ne_zero)⟩
  have hCmem : ∀ a < q,
      (∑ c' ∈ range r, binMoment S s a c' k.1.val k.2.val * ω' ^ c') ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (q * r ^ 2))} : Set ℂ) := by
    intro a _
    apply sum_mem
    intro c' _
    apply mul_mem
    · exact binMoment_mem_adjoin (dvd_mul_right q (r ^ 2))
        ⟨q * r, by ring⟩ S s a c' k.1.val k.2.val
    · exact pow_mem (CoarseChar.memField (dvd_mul_left (r ^ 2) q) k.2) c'
  have hCb : (∑ c' ∈ range r,
      binMoment S s b c' k.1.val k.2.val * ω' ^ c') = 0 :=
    coeff_eq_zero_of_prime_sq_sum hq hωprim
      (CoarseChar.prim (q * r ^ 2))
      (totient_lcm_prime_sq_mul hq hr hqr) _ hCmem hgroup hb
  -- 第二步分离：binMoment(b,c) = 0（系数在 ℚ(ζ_{qr})）
  haveI : NeZero (q * r) := ⟨mul_ne_zero hq.ne_zero hr.ne_zero⟩
  have hFmem : ∀ c' < r, binMoment S s b c' k.1.val k.2.val ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (q * r))} : Set ℂ) := by
    intro c' _
    exact binMoment_mem_adjoin (dvd_mul_right q r) (dvd_mul_left r q)
      S s b c' k.1.val k.2.val
  exact coeff_eq_zero_of_prime_sq_sum hr hω'prim
    (CoarseChar.prim (q * r))
    (totient_lcm_prime_sq_mul' hr hq (Ne.symm hqr)) _ hFmem hCb hc

/-- bin 矩去缩放：频率 `(v,w)`（`q∤v`、`r∤w`）为零
⇒ `(1,1)` 为零（两次 `unscale_prime`）。 -/
theorem binMoment_one_one_eq_zero_of_eq_zero (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) {S : Finset (Sq p q r)} {s b c v w : ℕ}
    (hv : ¬ q ∣ v) (hw : ¬ r ∣ w)
    (hz : binMoment S s b c v w = 0) :
    binMoment S s b c 1 1 = 0 := by
  classical
  -- 先去 q 缩放：binMoment 1 w = 0
  have h1 : binMoment S s b c 1 w = 0 := by
    have hGmem : ∀ j ∈ range q,
        (∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t) ∈
          IntermediateField.adjoin ℚ
            ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
      intro j _
      apply sum_mem
      intro t _
      apply mul_mem
      · have h := IntermediateField.algebraMap_mem
          (IntermediateField.adjoin ℚ
            ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ))
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))))
        simpa using h
      · have heq : (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t =
            ZMod.stdAddChar (((w * t : ℕ) : ZMod r)) := by
          rw [stdAddChar_natCast_pow, pow_mul]
        rw [heq]
        exact CoarseChar.memField (dvd_refl r) _
    have hsum : ∑ j ∈ range q, (ZMod.stdAddChar (1 : ZMod q) ^ v) ^ j *
        (∑ t ∈ range r,
          (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t) = 0 := by
      rw [← hz]
      unfold binMoment
      apply sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    have h := unscale_prime hq ((Nat.coprime_primes hq hr).mpr hqr)
      (range q) (fun j => j)
      (fun j => ∑ t ∈ range r,
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t)
      (fun j hj => mem_range.mp hj) hGmem v hv hsum
    rw [← h]
    unfold binMoment
    apply sum_congr rfl
    intro j _
    rw [pow_one, Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    ring
  -- 再去 r 缩放
  have hHmem : ∀ t ∈ range r,
      (∑ j ∈ range q,
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j) ∈
        IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ) := by
    intro t _
    apply sum_mem
    intro j _
    apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod q)} : Set ℂ))
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))))
      simpa using h
    · have heq : (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j =
          ZMod.stdAddChar (((1 * j : ℕ) : ZMod q)) := by
        rw [stdAddChar_natCast_pow, pow_mul]
      rw [heq]
      exact CoarseChar.memField (dvd_refl q) _
  have hsum : ∑ t ∈ range r, (ZMod.stdAddChar (1 : ZMod r) ^ w) ^ t *
      (∑ j ∈ range q,
        (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
          ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j) = 0 := by
    rw [← h1]
    unfold binMoment
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have h := unscale_prime hr
    ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr))
    (range r) (fun t => t)
    (fun t => ∑ j ∈ range q,
      (foldWeight S s (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q) ^ 1) ^ j)
    (fun t ht => mem_range.mp ht) hHmem w hw hsum
  rw [← h]
  unfold binMoment
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  rw [pow_one, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- 交叉锚 ⇒ 对岸每 bin 混合矩 `(1,1)` 为零（215 §3 本体，
单侧版；锚矩零 4B + bin 分离 + 去缩放）。 -/
theorem binMoment_one_one_eq_zero_of_crossAnchor (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hcross : CrossAnchor X)
    {s b c : ℕ} (hslt : s < p) (hb : b < q) (hc : c < r) :
    binMoment Y s b c 1 1 = 0 := by
  obtain ⟨x₀, -, x', hx', hline, hlow, hQ, hR⟩ := hcross
  have hne2 : x'.2 ≠ x₀.2 := by
    intro h
    apply hQ
    unfold lowQ
    rw [congrArg Prod.fst h]
  have hfold : foldMoment Y s (x'.2 - x₀.2) = 0 :=
    foldMoment_eq_zero_of_unit_anchor hp hq hr hpq hpr hs hx' hlow
      hline hne2 hslt
  obtain ⟨hkq, hkr⟩ := unit_anchor_cross_freq hQ hR
  have hbin := binMoment_eq_zero_of_foldMoment_eq_zero hq hr hqr
    hkq hkr hfold hb hc
  exact binMoment_one_one_eq_zero_of_eq_zero hq hr hqr
    (fun h => hkq (Nat.mod_eq_zero_of_dvd h))
    (fun h => hkr (Nat.mod_eq_zero_of_dvd h)) hbin

/-- **`MixedBinMomentSupply215` 无条件闭合**（215 §3）。 -/
theorem mixedBinMomentSupply215_proved : MixedBinMomentSupply215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs _ _ _ _ _ _ _ _
  constructor
  · intro hcross s hslt b hb c hc
    exact binMoment_one_one_eq_zero_of_crossAnchor hp hq hr hpq hpr
      hqr hs hcross hslt hb hc
  · intro hcross s hslt b hb c hc
    exact binMoment_one_one_eq_zero_of_crossAnchor hp hq hr hpq hpr
      hqr hs.symm hcross hslt hb hc

/-- **`UnitAdditiveSupply215` 无条件闭合**（6A 缩减 + 本批本体）。 -/
theorem unitAdditiveSupply215_proved : UnitAdditiveSupply215 :=
  unitAdditiveSupply215_of_mixedBinMoment mixedBinMomentSupply215_proved

/-- 215 锚支只剩周期出口：`PeriodWedgeExit215 ⇒ WedgeAnchor215`。 -/
theorem wedgeAnchor215_of_periodExit (hexit : PeriodWedgeExit215) :
    WedgeAnchor215 :=
  wedgeAnchor215_of_supplies unitAdditiveSupply215_proved hexit

/-! ## 2. 216 §2 开关：交叉锚情形关闭 + 剩余核拆分 -/

/-- 开关上下文中 `Y` 每立方 `P/Q` 线并（`r` 奇、缺纯 `R` 顶，
3A 剥离 + 2A 方向限制）。 -/
theorem lineUnionPQ_cube_Y_of_switch_context (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hq2 : q = 2) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hfpX : FullPrimPair X)
    (hnRY : ¬ PureTopR Y) :
    ∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube Y a b c) := by
  intro a ha b hb c hc
  have hr2 : r ≠ 2 := fun h => hqr (by rw [hq2, h])
  exact lineUnionPQ_of_lineUnion_not_pureTopR hr
    (fun y hy => (mem_filter.mp hy).1)
    (lineUnion_cube_of_not_pureTopR_odd hp hq hr hpq hpr hqr hr2
      hs hfpX hnRY ha hb hc) hnRY

/-- **216 开关交叉锚情形关闭**：`CrossAnchor Y` ⇒ 开关 bin
矩为零（本批 Mixed 本体），与 4B 开关矩非零矛盾，故合并
周期结论空真成立。 -/
theorem switchMergedPeriodic_of_crossAnchorY (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hq2 : q = 2) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hcross : CrossAnchor Y)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    {U : Finset (Fin p)} {V : Finset (Fin r)}
    (hV : V.Nonempty) (hV' : V ≠ Finset.univ)
    (hcube : cube X a b c = switchSetQ a b c U V ∨
      cube X a b c = switchSetQ a b c Uᶜ Vᶜ) :
    ∀ j < q, ∀ t < r, ∀ t' < r,
      foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t : ℕ) : ZMod (r ^ 2))) =
      foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
        ((c + r * t' : ℕ) : ZMod (r ^ 2))) := by
  exfalso
  have hzero : binMoment X a b c 1 1 = 0 :=
    binMoment_one_one_eq_zero_of_crossAnchor hp hq hr hpq hpr hqr
      hs.symm hcross ha hb hc
  exact absurd hzero
    (binMoment_switchCube_ne_zero ha hb hc hq2 hr hV hV' hcube
      hr.not_dvd_one)

/-- 开关三分：`CrossAnchor Y ∨ PeriodQ Y ∨ NoCrossAnchor Y`
（有 `P` 线锚则或交叉或 no-cross；无 `P` 线则 `Y` 全
`Q` 线并 ⇒ 整顶 `Q` 周期）。 -/
theorem switch_trichotomy (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hq2 : q = 2)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hfpX : FullPrimPair X) (hnRY : ¬ PureTopR Y) :
    CrossAnchor Y ∨ PeriodQ Y ∨ NoCrossAnchor Y := by
  classical
  have hLUy := lineUnionPQ_cube_Y_of_switch_context hp hq hr hpq hpr
    hqr hq2 hs hfpX hnRY
  by_cases hline : ∃ y₀ ∈ Y, ∀ i < p, shiftTopP y₀ i ∈ Y
  · obtain ⟨y₀, hy₀, hliney₀⟩ := hline
    by_cases hcross : CrossAnchor Y
    · exact Or.inl hcross
    · refine Or.inr (Or.inr ⟨y₀, hy₀, hliney₀, fun y' hy' hlow => ?_⟩)
      by_contra hcon
      push Not at hcon
      exact hcross ⟨y₀, hy₀, y', hy', hliney₀, hlow, hcon.1, hcon.2⟩
  · exact Or.inr (Or.inl
      (periodQ_of_lineUnionPQ_no_lineP hp hq hr hLUy hline))

/-- **最小卡点（216 §2 周期支，未证）**：开关型 + `PeriodQ Y`
（`Y` 无 `P` 线、全 `Q` 线）⇒ 合并权重周期。纸稿 scope
check：此支需对岸单位图 + cap `n = BC` 排除开关。 -/
def SwitchPeriodCore216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y → PeriodQ Y →
      ∀ a < p, ∀ b < q, ∀ c < r, ∀ U : Finset (Fin p),
        ∀ V : Finset (Fin r), V.Nonempty → V ≠ Finset.univ →
        (cube X a b c = switchSetQ a b c U V ∨
          cube X a b c = switchSetQ a b c Uᶜ Vᶜ) →
        ∀ j < q, ∀ t < r, ∀ t' < r,
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t' : ℕ) : ZMod (r ^ 2)))

/-- **最小卡点（216 §2 no-cross 支，未证）**：开关型 +
`NoCrossAnchor Y` + `¬ CrossAnchor Y` ⇒ 合并权重周期。
纸稿：单位图比较实现每 `B` 顶差与满 `C²`、相对分离 bin。 -/
def SwitchNoCrossCore216 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → q = 2 →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      SquareStar.FullMarginal X → SquareStar.FullMarginal Y →
      FullPrimPair X → FullPrimPair Y →
      PureTopP X → PureTopP Y → PureTopR X → ¬ PureTopQ X →
      PureTopQ Y → ¬ PureTopR Y →
      NoCrossAnchor Y → ¬ CrossAnchor Y →
      ∀ a < p, ∀ b < q, ∀ c < r, ∀ U : Finset (Fin p),
        ∀ V : Finset (Fin r), V.Nonempty → V ≠ Finset.univ →
        (cube X a b c = switchSetQ a b c U V ∨
          cube X a b c = switchSetQ a b c Uᶜ Vᶜ) →
        ∀ j < q, ∀ t < r, ∀ t' < r,
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t : ℕ) : ZMod (r ^ 2))) =
          foldWeight X a (((b + q * j : ℕ) : ZMod (q ^ 2)),
            ((c + r * t' : ℕ) : ZMod (r ^ 2)))

/-- **缩减蕴含（216 开关）**：周期核 + no-cross 核
⇒ `SwitchMergedPeriodic216`（交叉锚支已在本文件关闭，
三分真证）。 -/
theorem switchMergedPeriodic216_of_cores
    (hper : SwitchPeriodCore216) (hnc : SwitchNoCrossCore216) :
    SwitchMergedPeriodic216 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr hq2 X Y hs hfmX hfmY
    hfpX hfpY hPX hPY hRX hnQX hQY hnRY a ha b hb c hc U V hV hV'
    hcube
  rcases switch_trichotomy hp hq hr hpq hpr hqr hq2 hs hfpX hnRY with
    hcross | hperY | hncY
  · exact switchMergedPeriodic_of_crossAnchorY hp hq hr hpq hpr hqr
      hq2 hs hcross ha hb hc hV hV' hcube
  · exact hper hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY hperY a ha b hb c hc U V hV hV' hcube
  · have hncross : ¬ CrossAnchor Y := by
      intro hcross
      exact absurd (binMoment_one_one_eq_zero_of_crossAnchor hp hq hr
        hpq hpr hqr hs.symm hcross ha hb hc)
        (binMoment_switchCube_ne_zero ha hb hc hq2 hr hV hV' hcube
          hr.not_dvd_one)
    exact hnc hp hq hr hpq hpr hqr hq2 hs hfmX hfmY hfpX hfpY
      hPX hPY hRX hnQX hQY hnRY hncY hncross a ha b hb c hc U V hV
      hV' hcube

/-- 216 开关核心只剩两核：周期核 + no-cross 核 ⇒ `SwitchCore216`。 -/
theorem switchCore216_of_cores (hper : SwitchPeriodCore216)
    (hnc : SwitchNoCrossCore216) : SwitchCore216 :=
  switchCore216_of_mergedPeriodic
    (switchMergedPeriodic216_of_cores hper hnc)

/-! ## 3. 215 §5–§6 图册：交叉锚路由到周期支 + 剩余核拆分 -/

/-- **最小卡点（215 图册周期支，未证）**：交叉型 +
`N = p²qr` + 两岸 no-cross 锚 + 整顶周期
（`PeriodQ X ∨ PeriodR Y`，交叉锚经本批 Mixed 本体
路由至此）⇒ 每片正确一元或图册形。纸稿 §6 周期出口
（207 canonical / 二元小包）+ 图册形导出。 -/
def AtlasPeriodCore215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      X.card = p ^ 2 * q * r →
      NoCrossAnchor X → NoCrossAnchor Y →
      (PeriodQ X ∨ PeriodR Y) →
      (∀ u < p, (∃ b₀ < q, SliceLowQUnary X u b₀) ∨
        AtlasSliceX X u) ∧
      (∀ s < p, (∃ c₀ < r, SliceLowRUnary Y s c₀) ∨
        AtlasSliceY Y s)

/-- **最小卡点（215 §5 no-cross 图册支，未证）**：交叉型 +
`N = p²qr` + 两岸 no-cross 锚 + 两岸无交叉锚
（纸稿 §5 原假设）⇒ 每片正确一元或图册形。缺失式：
错误一元 dependency-removal 排除（cap 支已证：
`q<r` 时 `X` 片非 `C` 低一元、`r<q` 时 `Y` 片非
`B` 低一元）、正确一元全局化（单位图 rank-one 配对）、
unitless 片图册形（对岸比较迫使 `A` 顶标签全覆盖）。 -/
def AtlasNoCrossCore215 : Prop :=
  ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
    p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ {X Y : Finset (Sq p q r)},
      IsSpectralPair X Y →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPQ (cube X a b c)) →
      (∀ a < p, ∀ b < q, ∀ c < r, LineUnionPR (cube Y a b c)) →
      PureTopP X → PureTopP Y → PureTopQ X → PureTopR Y →
      ¬ PureTopR X → ¬ PureTopQ Y →
      X.card = p ^ 2 * q * r →
      NoCrossAnchor X → NoCrossAnchor Y →
      ¬ CrossAnchor X → ¬ CrossAnchor Y →
      (∀ u < p, (∃ b₀ < q, SliceLowQUnary X u b₀) ∨
        AtlasSliceX X u) ∧
      (∀ s < p, (∃ c₀ < r, SliceLowRUnary Y s c₀) ∨
        AtlasSliceY Y s)

/-- **缩减蕴含（215 图册）**：周期核 + no-cross 核
⇒ `AtlasSliceSupply215`。交叉锚支经本批
`UnitAdditiveSupply215` 本体 + 5A 加性⇒周期真证路由
到周期核（纸稿 §3 ⇒ §6 出口），不再是独立缺失式。 -/
theorem atlasSliceSupply215_of_cores (hper : AtlasPeriodCore215)
    (hnc : AtlasNoCrossCore215) : AtlasSliceSupply215 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hLUx hLUy
    hPX hPY hQX hRY hnRX hnQY hcard hncX hncY
  by_cases hcrossX : CrossAnchor X
  · obtain ⟨haddY, -⟩ := unitAdditiveSupply215_proved hp hq hr hpq
      hpr hqr hs hLUx hLUy hPX hPY hQX hRY hnRX hnQY
    exact hper hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
      hnRX hnQY hcard hncX hncY
      (Or.inr (periodR_of_unitBinAdditive hp hq hr hLUy hnQY
        (haddY hcrossX)))
  · by_cases hcrossY : CrossAnchor Y
    · obtain ⟨-, haddX⟩ := unitAdditiveSupply215_proved hp hq hr hpq
        hpr hqr hs hLUx hLUy hPX hPY hQX hRY hnRX hnQY
      exact hper hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
        hnRX hnQY hcard hncX hncY
        (Or.inl (periodQ_of_unitBinAdditive hp hq hr hLUx hnRX
          (haddX hcrossY)))
    · exact hnc hp hq hr hpq hpr hqr hs hLUx hLUy hPX hPY hQX hRY
        hnRX hnQY hcard hncX hncY hcrossX hcrossY

/-- 图册供给只剩两核 ⇒ `AtlasSupply215`（6A 缩减合流）。 -/
theorem atlasSupply215_of_cores (hper : AtlasPeriodCore215)
    (hnc : AtlasNoCrossCore215) : AtlasSupply215 :=
  atlasSupply215_of_sliceSupply (atlasSliceSupply215_of_cores hper hnc)

/-- **215 §5 锚片非错误一元（X 侧，`q < r`）**：no-cross
锚片质量 `qr`、cap 排除 `C` 低一元 ⇒ 锚片有真点
`lowR` 不同（由 no-cross 其 `lowQ` 与锚相同）——单位图
全局化的第一步输入。 -/
theorem exists_lowR_ne_of_noCrossAnchorX_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hPY : PureTopP Y)
    (hnRX : ¬ PureTopR X) (hcard : X.card = p ^ 2 * q * r)
    (hqr : q < r) (hncX : NoCrossAnchor X) :
    ∃ x₀ ∈ X, (∀ i < p, shiftTopP x₀ i ∈ X) ∧
      ∃ x' ∈ X, lowP x' = lowP x₀ ∧ lowQ x' = lowQ x₀ ∧
        lowR x' ≠ lowR x₀ := by
  classical
  obtain ⟨x₀, hx₀, hline, hcross⟩ := hncX
  refine ⟨x₀, hx₀, hline, ?_⟩
  have hmass : ∑ h : Haddr q r, foldWeight X (lowP x₀) h =
      (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs hPY hcard (lowP_lt hp.pos x₀)
  have hnot : ¬ SliceLowRUnary X (lowP x₀) (lowR x₀) :=
    not_lowR_unary_of_mass hp.pos hq.pos hr.pos hnRX
      (lowR_lt hr.pos x₀) hmass hqr
  unfold SliceLowRUnary at hnot
  push Not at hnot
  obtain ⟨x', hx', hlow, hR⟩ := hnot
  refine ⟨x', hx', hlow, ?_, hR⟩
  rcases hcross x' hx' hlow with hQ | hReq
  · exact hQ
  · exact absurd hReq hR

/-- **215 §5 锚片非错误一元（Y 侧镜像，`r < q`）**。 -/
theorem exists_lowQ_ne_of_noCrossAnchorY_of_lt (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) {X Y : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hPX : PureTopP X)
    (hnQY : ¬ PureTopQ Y) (hcard : X.card = p ^ 2 * q * r)
    (hrq : r < q) (hncY : NoCrossAnchor Y) :
    ∃ y₀ ∈ Y, (∀ i < p, shiftTopP y₀ i ∈ Y) ∧
      ∃ y' ∈ Y, lowP y' = lowP y₀ ∧ lowR y' = lowR y₀ ∧
        lowQ y' ≠ lowQ y₀ := by
  classical
  obtain ⟨y₀, hy₀, hline, hcross⟩ := hncY
  refine ⟨y₀, hy₀, hline, ?_⟩
  have hcardY : Y.card = p ^ 2 * q * r := by
    rw [← hs.card_eq, hcard]
  have hmass : ∑ h : Haddr q r, foldWeight Y (lowP y₀) h =
      (q : ℚ) * r :=
    slice_mass_eq_of_card hp hs.symm hPX hcardY (lowP_lt hp.pos y₀)
  have hnot : ¬ SliceLowQUnary Y (lowP y₀) (lowQ y₀) :=
    not_lowQ_unary_of_mass hp.pos hq.pos hr.pos hnQY
      (lowQ_lt hq.pos y₀) hmass hrq
  unfold SliceLowQUnary at hnot
  push Not at hnot
  obtain ⟨y', hy', hlow, hQ⟩ := hnot
  refine ⟨y', hy', hlow, ?_, hQ⟩
  rcases hcross y' hy' hlow with hQeq | hR
  · exact absurd hQeq hQ
  · exact hR

/-! ## 4. 真调用例（含 2）与验收 -/

/-- 例（含 2，`Sq 3 2 5`）：全集 bin 矩频率 `(1,2)` 为零
（合并周期几何和）经新入口去缩放得 `(1,1)` 为零。 -/
theorem example_binMoment_one_one_univ_325 :
    binMoment (Finset.univ : Finset (Sq 3 2 5)) 0 0 0 1 1 = 0 := by
  apply binMoment_one_one_eq_zero_of_eq_zero (p := 3) (q := 2) (r := 5)
    (v := 1) (w := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  apply binMoment_eq_zero_of_mergedPeriodicR (p := 3) (q := 2)
    (r := 5) (by norm_num) (by norm_num) (by norm_num)
  · intro j hj t ht t' ht'
    have hw : ∀ j' < 2, ∀ t'' < 5,
        foldWeight (Finset.univ : Finset (Sq 3 2 5)) 0
          (((0 + 2 * j' : ℕ) : ZMod (2 ^ 2)),
            ((0 + 5 * t'' : ℕ) : ZMod (5 ^ 2))) = 1 := by
      intro j' hj' t'' ht''
      have h := (foldWeight_eq_one_iff_line (p := 3) (q := 2)
        (r := 5) (by norm_num)
        (x₀ := mkTop (p := 3) (q := 2) (r := 5) 0 0 0 0 j' t'')
        (mem_univ _)).mpr (fun i _ => mem_univ _)
      rw [lowP_mkTop (by norm_num) (by norm_num)] at h
      exact h
    rw [hw j hj t ht, hw j hj t' ht']
  · norm_num

#check @coeff_eq_zero_of_prime_sq_sum
#check @binMoment_eq_zero_of_foldMoment_eq_zero
#check @binMoment_one_one_eq_zero_of_crossAnchor
#check @mixedBinMomentSupply215_proved
#check @unitAdditiveSupply215_proved
#check @wedgeAnchor215_of_periodExit
#check @switchMergedPeriodic_of_crossAnchorY
#check @switch_trichotomy
#check @switchMergedPeriodic216_of_cores
#check @switchCore216_of_cores
#check @atlasSliceSupply215_of_cores
#check @atlasSupply215_of_cores
#check @exists_lowR_ne_of_noCrossAnchorX_of_lt
#check @exists_lowQ_ne_of_noCrossAnchorY_of_lt
#check @example_binMoment_one_one_univ_325
#print axioms coeff_eq_zero_of_prime_sq_sum
#print axioms binMoment_eq_zero_of_foldMoment_eq_zero
#print axioms binMoment_one_one_eq_zero_of_crossAnchor
#print axioms mixedBinMomentSupply215_proved
#print axioms unitAdditiveSupply215_proved
#print axioms wedgeAnchor215_of_periodExit
#print axioms switchMergedPeriodic_of_crossAnchorY
#print axioms switch_trichotomy
#print axioms switchMergedPeriodic216_of_cores
#print axioms switchCore216_of_cores
#print axioms atlasSliceSupply215_of_cores
#print axioms atlasSupply215_of_cores
#print axioms exists_lowR_ne_of_noCrossAnchorX_of_lt
#print axioms exists_lowQ_ne_of_noCrossAnchorY_of_lt
#print axioms example_binMoment_one_one_univ_325

end PaqBRC.SquareBatch7A
