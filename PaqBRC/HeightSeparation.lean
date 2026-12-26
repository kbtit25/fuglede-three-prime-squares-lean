module


public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Analysis.Complex.Basic

@[expose] public section


set_option autoImplicit false

namespace PaqBRC.HeightSeparation

open Polynomial IntermediateField

/-- The relative minimal-polynomial fact used in Lemma 3.1. The only
separation assumption is coprimality of the orders; no size inequality occurs. -/
theorem coprime_cyclotomic_minpoly
    (q H : ℕ) [NeZero q] [NeZero H] (hcop : Nat.Coprime q H)
    (ω η : ℂ) (hω : IsPrimitiveRoot ω q) (hη : IsPrimitiveRoot η H) :
    minpoly (IntermediateField.adjoin ℚ {η}) ω =
      cyclotomic q (IntermediateField.adjoin ℚ {η}) := by
  let K := IntermediateField.adjoin ℚ ({η} : Set ℂ)
  let L := IntermediateField.adjoin K ({ω} : Set ℂ)
  have hηint : IsIntegral ℚ η :=
    IsIntegral.of_pow (NeZero.pos H) (hη.pow_eq_one ▸ isIntegral_one)
  have hωint : IsIntegral K ω :=
    IsIntegral.of_pow (NeZero.pos q) (hω.pow_eq_one ▸ isIntegral_one)
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hηint
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hωint
  let : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  have hKcyc : IsCyclotomicExtension {H} ℚ K := by
    change IsCyclotomicExtension {H} ℚ (IntermediateField.adjoin ℚ {η}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hηint.isAlgebraic]
    exact hη.adjoin_isCyclotomicExtension ℚ
  have hKdim : Module.finrank ℚ K = H.totient :=
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (NeZero.pos H))
  have hLdim : Module.finrank K L = (minpoly K ω).natDegree :=
    IntermediateField.adjoin.finrank hωint
  let ηK : K := IntermediateField.AdjoinSimple.gen ℚ η
  let ωL : L := IntermediateField.AdjoinSimple.gen K ω
  have hηK : IsPrimitiveRoot ηK H := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact hη
  have hωL : IsPrimitiveRoot ωL q := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact hω
  have hηL : IsPrimitiveRoot (algebraMap K L ηK) H :=
    hηK.map_of_injective (algebraMap K L).injective
  have hlcm : 0 < Nat.lcm q H := by
    rw [hcop.lcm_eq_mul]
    exact Nat.mul_pos (NeZero.pos q) (NeZero.pos H)
  have hlower := hωL.lcm_totient_le_finrank (K := ℚ) hηL
    (cyclotomic.irreducible_rat hlcm)
  rw [hcop.lcm_eq_mul, Nat.totient_mul hcop,
    ← Module.finrank_mul_finrank ℚ K L, hKdim, hLdim] at hlower
  have hdegree : q.totient ≤ (minpoly K ω).natDegree := by
    have hHpos : 0 < H.totient := Nat.totient_pos.mpr (NeZero.pos H)
    nlinarith
  have heval : aeval ω (cyclotomic q K) = 0 := by
    rw [aeval_def, ← eval_map, map_cyclotomic]
    exact hω.isRoot_cyclotomic (NeZero.pos q)
  change minpoly K ω = cyclotomic q K
  symm
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hωint)
    (cyclotomic.monic q K) (minpoly.dvd K ω heval)
    (by simpa only [natDegree_cyclotomic] using hdegree)

/-- If each low word has an omitted top digit (possibly depending on the word),
a vanishing relation splits separately at every exact height. -/
theorem equal_top_digit_coefficients
    {I : Type*} [Fintype I] (r D H : ℕ) [NeZero H] (hr : r.Prime)
    (hc : Nat.Coprime r H) (ω η : ℂ)
    (hw : IsPrimitiveRoot ω (r ^ (D+1))) (he : IsPrimitiveRoot η H)
    (h : I → Fin (r ^ (D+1))) (c : I → IntermediateField.adjoin ℚ {η})
    (hz : ∑ i, (c i : ℂ) * ω ^ (h i).val = 0) :
    ∀ a b b', a < r^D → b < r → b' < r →
      (∑ i, if (h i).val = a+r^D*b then c i else 0) =
        ∑ i, if (h i).val = a+r^D*b' then c i else 0 := by
  classical
  let K := IntermediateField.adjoin ℚ ({η} : Set ℂ)
  let p : K[X] := ∑ i, monomial (h i).val (c i)
  have hp (n : ℕ) : p.coeff n = ∑ i, (if (h i).val = n then c i else 0) := by
    simp [p, finsetSum_coeff, coeff_monomial]
  have : NeZero r := ⟨hr.ne_zero⟩
  have hdeg : p.natDegree < r ^ (D+1) := by
    apply Nat.lt_of_le_pred (pow_pos hr.pos _)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le (c i)).trans (Nat.le_pred_of_lt (h i).isLt)
  have hev : aeval ω p = 0 := by simpa [p, aeval_monomial] using hz
  have hd : cyclotomic (r ^ (D+1)) K ∣ p := by
    rw [← coprime_cyclotomic_minpoly _ H (hc.pow_left _) ω η hw he]
    exact minpoly.dvd K ω hev
  intro a b b' ha hb hb'
  rw [← hp, ← hp]
  by_cases h0 : p = 0
  · simp [h0]
  obtain ⟨u, hu⟩ := hd
  have du : u.natDegree < r^D := by
    have un : u ≠ 0 := by intro e; simp [hu,e] at h0
    rw [hu, natDegree_mul (cyclotomic.monic _ K).ne_zero un, natDegree_cyclotomic,
      Nat.totient_prime_pow_succ hr, pow_succ, Nat.mul_sub, mul_one] at hdeg
    omega
  have block (a b : ℕ) (ha : a < r^D) (hb : b < r) :
      p.coeff (a + r^D * b) = u.coeff a := by
    rw [hu, cyclotomic_prime_pow_eq_geom_sum hr, Finset.sum_mul, finsetSum_coeff,
      Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)]
    · rw [← pow_mul, coeff_X_pow_mul]
    intro j _ hj
    rw [← pow_mul, coeff_X_pow_mul']
    rcases lt_or_gt_of_ne hj with hl | hl
    · have hle := Nat.mul_le_mul_left (r^D) hl
      rw [Nat.mul_succ] at hle
      split
      · apply coeff_eq_zero_of_natDegree_lt; omega
      · rfl
    · have hle := Nat.mul_le_mul_left (r^D) hl
      rw [Nat.mul_succ] at hle
      exact ite_eq_right (by omega)
  rw [block a b ha hb, block a b' ha hb']

/-- A missing high digit forces all the equal coefficients above its low word
to vanish. -/
theorem missing_digit_separation
    {I : Type*} [Fintype I] (r D H : ℕ) [NeZero H] (hr : r.Prime)
    (hc : Nat.Coprime r H) (ω η : ℂ)
    (hw : IsPrimitiveRoot ω (r ^ (D+1))) (he : IsPrimitiveRoot η H)
    (h : I → Fin (r ^ (D+1))) (c : I → IntermediateField.adjoin ℚ {η})
    (miss : ∀ a < r^D, ∃ b < r, ∀ i, (h i).val ≠ a + r^D * b)
    (hz : ∑ i, (c i : ℂ) * ω ^ (h i).val = 0) :
    ∀ n : ℕ, ∑ i, (if (h i).val = n then c i else 0) = 0 := by
  classical
  intro n
  by_cases hn : n < r^(D+1)
  · have hrD : 0 < r^D := pow_pos hr.pos _
    let a := n % r^D
    let b := n / r^D
    have ha : a < r^D := Nat.mod_lt _ hrD
    have hb : b < r := (Nat.div_lt_iff_lt_mul hrD).2 (by simpa [pow_succ, Nat.mul_comm] using hn)
    have hab : a + r^D*b = n := Nat.mod_add_div n _
    obtain ⟨b',hb',hm⟩ := miss a ha
    rw [← hab, equal_top_digit_coefficients r D H hr hc ω η hw he h c hz a b b' ha hb hb']
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (hm i)
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by
      intro heq; exact hn (heq ▸ (h i).isLt))

#print axioms equal_top_digit_coefficients
#print axioms missing_digit_separation
end PaqBRC.HeightSeparation
