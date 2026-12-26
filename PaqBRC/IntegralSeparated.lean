module

public import PaqBRC.ReflectAlgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-!
# `p`-adic separatedness of the ring of algebraic integers, and the ℂ form

This file supplies the two hypotheses of `PaqBRC.ReflectAlgebra.offBlock_eq_zero`
in the situation where the entries are (after clearing a denominator `M`)
algebraic integers in `ℂ`, rather than elements of a localisation at a prime
above `p`:

* `separated_integralClosure`: the ring `integralClosure ℤ ℂ` of algebraic
  integers is `p`-adically separated for every prime `p` — only `0` is
  divisible by every power of `p`.  Proof by norms: if `ξ` is an algebraic
  integer and `ξ / p ^ n` is an algebraic integer for every `n`, then the norm
  of `ξ` from `ℚ⟮ξ⟯` down to `ℚ` is an integer divisible by `p ^ (n * d)`
  (`d = [ℚ⟮ξ⟯ : ℚ] ≥ 1`) for every `n`, hence `0`, hence `ξ = 0`.

* `offBlock_eq_zero_complex`: if `B` is a complex matrix whose entries become
  algebraic integers after multiplication by a natural number `M` coprime to
  the odd prime `p`, and `p * (B * B) i j = (p - 2) * B i j` at off-block
  entries, then those entries vanish.  This is `offBlock_eq_zero` applied to
  `B' i j = M * B i j` viewed in `integralClosure ℤ ℂ`, where the identity
  reads `p * (B' * B') i j = (M * (p - 2)) * B' i j` and `M * (p - 2)` is
  coprime to `p` (Bézout in `ℤ`, transported to any ring).
-/

namespace PaqBRC

open IntermediateField

-- `FiniteDimensional` below is a `Prop`-valued class, but the instance must
-- be registered for `Module.finrank_pos` / `Algebra.norm_eq_zero_iff`.
set_option linter.style.haveILetI false in
/-- The ring of algebraic integers in `ℂ` is `p`-adically separated for every
prime `p`: an algebraic integer divisible by `p ^ n` for all `n` is `0`.
Norm argument in the finite extension `ℚ⟮ξ⟯ / ℚ`. -/
theorem separated_integralClosure (p : ℕ) (hp : p.Prime) :
    ReflectAlgebra.Separated (p : integralClosure ℤ ℂ) := by
  intro x hx
  have hxint : IsIntegral ℤ (x : ℂ) := (_root_.mem_integralClosure_iff ℤ ℂ).mp x.2
  have hxintQ : IsIntegral ℚ (x : ℂ) := hxint.tower_top
  haveI : FiniteDimensional ℚ ℚ⟮(x : ℂ)⟯ :=
    IntermediateField.adjoin.finiteDimensional hxintQ
  set d := Module.finrank ℚ ℚ⟮(x : ℂ)⟯ with hd_def
  have hd : 0 < d := Module.finrank_pos
  -- For each `n`, `ξ / p ^ n` is an algebraic integer, so its norm from
  -- `ℚ⟮ξ⟯` is an integer `m` with `p ^ (d * n) * m = Norm (ξ)`.
  have key : ∀ n : ℕ, ∃ m : ℤ, (p : ℚ) ^ (d * n) * (m : ℚ) =
      Algebra.norm ℚ (AdjoinSimple.gen ℚ (x : ℂ)) := by
    intro n
    obtain ⟨y, hy⟩ := hx n
    have hξ : (x : ℂ) = (p : ℂ) ^ n * (y : ℂ) := by
      have h := congrArg (fun z : integralClosure ℤ ℂ => (z : ℂ)) hy
      simpa using h
    have hpC : (p : ℂ) ^ n ≠ 0 :=
      pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hdivint : IsIntegral ℤ ((x : ℂ) / (p : ℂ) ^ n) := by
      rw [hξ, mul_div_cancel_left₀ _ hpC]
      exact (_root_.mem_integralClosure_iff ℤ ℂ).mp y.2
    set z : ℚ⟮(x : ℂ)⟯ := AdjoinSimple.gen ℚ (x : ℂ) / (p : ℚ⟮(x : ℂ)⟯) ^ n with hz_def
    have hzint : IsIntegral ℤ z := by
      apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ⟮(x : ℂ)⟯ ℂ)
        (FaithfulSMul.algebraMap_injective ℚ⟮(x : ℂ)⟯ ℂ)).mp
      have hmap : IsScalarTower.toAlgHom ℤ ℚ⟮(x : ℂ)⟯ ℂ z =
          (x : ℂ) / (p : ℂ) ^ n := by
        simp [hz_def, map_div₀]
      rw [hmap]
      exact hdivint
    have hnormint : IsIntegral ℤ (Algebra.norm ℚ z) :=
      Algebra.isIntegral_norm ℚ hzint
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnormint
    refine ⟨m, ?_⟩
    have hz_eq : (p : ℚ⟮(x : ℂ)⟯) ^ n * z = AdjoinSimple.gen ℚ (x : ℂ) :=
      mul_div_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero))
    have hnorm := congrArg (Algebra.norm ℚ) hz_eq
    simp only [map_mul, map_pow, Algebra.norm_natCast] at hnorm
    -- `hnorm : ((p : ℚ) ^ d) ^ n * Algebra.norm ℚ z = Norm (ξ)`, and
    -- `hm : algebraMap ℤ ℚ m = Algebra.norm ℚ z`.
    rw [← hm] at hnorm
    simpa [pow_mul] using hnorm
  obtain ⟨m₀, hm₀⟩ := key 0
  simp only [mul_zero, pow_zero, one_mul] at hm₀
  -- The integer `m₀ = Norm (ξ)` is divisible by `p ^ (d * n)` for all `n`,
  -- with `d ≥ 1`, so it is `0`.
  have hm₀eq : m₀ = 0 := by
    by_contra hm₀ne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt m₀.natAbs hp.one_lt
    obtain ⟨m, hm⟩ := key n
    have hinteq : (p : ℤ) ^ (d * n) * m = m₀ := by
      have h : (p : ℚ) ^ (d * n) * (m : ℚ) = (m₀ : ℚ) := hm.trans hm₀.symm
      exact_mod_cast h
    have hdvd : p ^ (d * n) ∣ m₀.natAbs := by
      apply Int.natCast_dvd_natCast.mp
      apply Int.dvd_natAbs.mpr
      push_cast
      exact ⟨m, hinteq.symm⟩
    have hle : p ^ (d * n) ≤ m₀.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hm₀ne) hdvd
    have hpow : p ^ n ≤ p ^ (d * n) :=
      pow_le_pow_right₀ hp.one_le (Nat.le_mul_of_pos_left n hd)
    omega
  have hN : Algebra.norm ℚ (AdjoinSimple.gen ℚ (x : ℂ)) = 0 := by
    rw [← hm₀, hm₀eq]
    simp
  have hgen : AdjoinSimple.gen ℚ (x : ℂ) = 0 := Algebra.norm_eq_zero_iff.mp hN
  have hx0 : (x : ℂ) = 0 := by
    have h := congrArg (algebraMap ℚ⟮(x : ℂ)⟯ ℂ) hgen
    simpa [AdjoinSimple.algebraMap_gen] using h
  exact Subtype.ext (by simpa using hx0)

/-- If the integer `c` is coprime to `p`, then its image in any commutative
ring is coprime to every power of `p`, in the divisibility form
`ReflectAlgebra.CoprimeToPow` consumes.  This is Bézout in `ℤ` transported
along `ℤ → R`. -/
theorem coprimeToPow_intCast {R : Type*} [CommRing R] {p : ℕ} {c : ℤ}
    (h : Nat.Coprime p c.natAbs) :
    ReflectAlgebra.CoprimeToPow (p : R) (c : R) := by
  have hcop : IsCoprime (p : R) (c : R) := by
    have hℤ : IsCoprime (p : ℤ) c := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using h
    have hcast := hℤ.intCast (R := R)
    simpa using hcast
  intro n x hx
  exact hcop.pow_left.dvd_of_dvd_mul_left hx

/-- ℂ form of the off-block vanishing: entries of `B` that are algebraic
integers after clearing a denominator `M` coprime to the odd prime `p`, and
satisfy `p * (B * B) i j = (p - 2) * B i j` off-block, vanish off-block. -/
theorem offBlock_eq_zero_complex {ι κ : Type*} [Fintype ι] (β : ι → κ)
    (B : Matrix ι ι ℂ) {p M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : ¬ p ∣ M)
    (hint : ∀ i j, IsIntegral ℤ ((M : ℂ) * B i j))
    (h : ∀ i j, β i ≠ β j → (p : ℂ) * (B * B) i j = ((p : ℂ) - 2) * B i j) :
    ∀ i j, β i ≠ β j → B i j = 0 := by
  have hM0 : M ≠ 0 := fun hM' => hM (hM' ▸ dvd_zero p)
  -- The cleared matrix, viewed in the ring of algebraic integers.
  set B' : Matrix ι ι (integralClosure ℤ ℂ) :=
    Matrix.of fun i j => ⟨(M : ℂ) * B i j, (_root_.mem_integralClosure_iff ℤ ℂ).mpr (hint i j)⟩
    with hB'_def
  have hB'coe : ∀ i j, ((B' i j : integralClosure ℤ ℂ) : ℂ) = (M : ℂ) * B i j :=
    fun i j => rfl
  -- The constant `c = M * (p - 2)` is coprime to `p`.
  have hcop : ReflectAlgebra.CoprimeToPow (p : integralClosure ℤ ℂ)
      (((M : ℤ) * ((p : ℤ) - 2) : ℤ) : integralClosure ℤ ℂ) := by
    apply coprimeToPow_intCast
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    -- `p ∣ (M * (p - 2)).natAbs` in `ℕ`, hence `p ∣ M * (p - 2)` in `ℤ`.
    have hdvdℤ : (p : ℤ) ∣ (M : ℤ) * ((p : ℤ) - 2) := by
      have h1 : ((p : ℕ) : ℤ) ∣ (((M : ℤ) * ((p : ℤ) - 2)).natAbs : ℤ) :=
        Int.natCast_dvd_natCast.mpr hdvd
      exact Int.dvd_natAbs.mp h1
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases (hprime.dvd_mul.mp hdvdℤ) with h1 | h1
    · exact hM (Int.natCast_dvd_natCast.mp (by exact_mod_cast h1))
    · -- `p ∣ p - 2` in `ℤ` forces `p ∣ 2`, hence `p = 2`.
      have h2 : (p : ℤ) ∣ 2 := by
        have hsub := dvd_sub (dvd_refl (p : ℤ)) h1
        have heq : (p : ℤ) - ((p : ℤ) - 2) = 2 := by ring
        rwa [heq] at hsub
      have h2nat : p ∣ 2 := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2nat)
  -- The off-block identity for `B'` in the ring of algebraic integers:
  -- `p * (B' * B') i j = (M * (p - 2)) * B' i j`, checked after coercion to `ℂ`.
  have hid : ∀ i j, β i ≠ β j →
      (p : integralClosure ℤ ℂ) * (B' * B') i j =
        (((M : ℤ) * ((p : ℤ) - 2) : ℤ) : integralClosure ℤ ℂ) * B' i j := by
    intro i j hij
    apply Subtype.ext
    have hBB : (((B' * B') i j : integralClosure ℤ ℂ) : ℂ) =
        (M : ℂ) ^ 2 * (B * B) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      push_cast [hB'coe]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hcoe : (((p : integralClosure ℤ ℂ) * (B' * B') i j :
        integralClosure ℤ ℂ) : ℂ) =
        (((((M : ℤ) * ((p : ℤ) - 2) : ℤ) : integralClosure ℤ ℂ) * B' i j :
        integralClosure ℤ ℂ) : ℂ) := by
      have hp_coe : ((p : integralClosure ℤ ℂ) : ℂ) = (p : ℂ) := by simp
      have hc_coe : ((((M : ℤ) * ((p : ℤ) - 2) : ℤ) : integralClosure ℤ ℂ) : ℂ) =
          (M : ℂ) * ((p : ℂ) - 2) := by norm_cast
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hBB, hB'coe, hp_coe, hc_coe]
      linear_combination (M : ℂ) ^ 2 * h i j hij
    exact hcoe
  intro i j hij
  have hB'0 : B' i j = 0 :=
    ReflectAlgebra.offBlock_eq_zero (separated_integralClosure p hp) hcop β B' hid i j hij
  have hMB : (M : ℂ) * B i j = 0 := by
    have h := congrArg (fun z : integralClosure ℤ ℂ => (z : ℂ)) hB'0
    simpa [hB'coe] using h
  exact (mul_eq_zero.mp hMB).resolve_left (Nat.cast_ne_zero.mpr hM0)

#check @separated_integralClosure
#check @coprimeToPow_intCast
#check @offBlock_eq_zero_complex
#print axioms separated_integralClosure
#print axioms coprimeToPow_intCast
#print axioms offBlock_eq_zero_complex

end PaqBRC
