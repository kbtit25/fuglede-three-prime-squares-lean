module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

/-!
# Reflection-deletion algebra core (note-168 §3, STATEMENT_MAP §6 item 3)

Pure algebra layer, decoupled from the weighted-chart / complementary-prefix
framework.  In note-168 §3 the dephased child projections split as
`K_t = A_t + B` with `A_t` block-diagonal in the removed digit `i ∈ Z/p` and
`B` the *common off-block part* (so `B` has zero block diagonal by
construction).  Summing the off-block parts of `K_t² = K_t` over `t` and using
`∑ A_t = Q_v`, `Q_v B = B Q_v = B` gives the identity

  `p * (B²)_off = (p - 2) * B`,

where `(B²)_off` means the entries of `B * B` at block pairs `I ≠ J` only;
the identity is *not* asserted inside a block.  The entries of `B` are
integral at every prime above `p` (after dividing by `N`), and for odd `p`
the factor `p - 2` is a `p`-adic unit, so the minimal valuation of the
off-block entries is forced to infinity and `B = 0`.  That vanishing is what
§5 feeds into the literal reflected deletion.

This file formalises exactly that valuation lift, abstractly.  The chart
framework only has to supply, for each prime above `p` (localisation or
completion `R` of the H-integer ring there):

* a matrix `B` over `R` — this *is* the integrality hypothesis: entries of
  `B` lying in `R` means valuation `≥ 0` at that prime;
* a block labelling `β : ι → κ` (in the paper, the removed digit `i`;
  `ι` indexes rows of the fixed `L`-slice, `κ = Z/p`);
* the off-block identity `π * (B * B) i j = c * B i j` for `β i ≠ β j`,
  with `π = p` and `c = p - 2`;
* `CoprimeToPow π c` (in the paper: `c = p - 2` is a unit at `p`, since
  `p` is odd) and `Separated π` (Krull intersection / `p`-adic separatedness
  of the local ring).

Conclusion: every off-block entry is `0` in `R`.  If moreover `B` has zero
block diagonal — true by construction in the paper, since `B` is defined as
the off-`i` part — then `B = 0` in `R`.  Passing from vanishing in every
such localisation back to vanishing of the original entries (injectivity of
the localisation maps on the ambient field) is outside this file, as is the
derivation of the identity from `K_t² = K_t`.

Two remarks on hypotheses, both sharp in the sense below:

* No symmetry, row-sum, or diagonal-vanishing hypothesis is needed for the
  off-block conclusion.  In `(B * B) i j = ∑ k, B i k * B k j` with
  `β i ≠ β j`, every summand contains an off-block factor: if `β k ≠ β i`
  it is `B i k`, else `β k = β i ≠ β j` and it is `B k j`.  Hence
  divisibility of all off-block entries by `π ^ n` self-improves to
  `π ^ (n + 1)`.  (The paper's faster recurrence `v ↦ 1 + 2v` uses the
  zero block diagonal to kill the `k`-in-`i`-or-`j`-block terms and get two
  off-block factors in the rest; `v ↦ v + 1` already diverges.)
* Oddness of `p` enters only through `CoprimeToPow π c`.  For `p = 2`,
  `c = 0`, the identity reads `2 * (B²)_off = 0` and `CoprimeToPow 2 0`
  fails, matching the paper's remark that the equation is vacuous at `p = 2`
  (the binary case there goes through the norm argument of §4 instead).

The final section instantiates the abstract lemmas at `R = ℤ_[p]`, `π = p`,
`c = p - 2` for an odd prime `p`, verifying the two abstract hypotheses
there.  The intended application has `R` a localisation of `O_H` at a prime
above `p`, not literally `ℤ_[p]`; the instantiation is a sanity check that
the abstract interface is inhabited by the standard `p`-adic ring.
-/

namespace PaqBRC.ReflectAlgebra

variable {R : Type*} [CommRing R] {π c : R}

/-- `π`-adic separatedness: only `0` is divisible by every power of `π`.
In the paper this is Krull intersection in the localisation at a prime
above `p` (or separatedness of its completion). -/
def Separated (π : R) : Prop :=
  ∀ x : R, (∀ n : ℕ, π ^ n ∣ x) → x = 0

/-- `c` is coprime to every power of `π`, in the divisibility form the
iteration consumes.  In the paper `π = p`, `c = p - 2`, and this holds
because `p - 2` is a unit at every prime above the odd prime `p`. -/
def CoprimeToPow (π c : R) : Prop :=
  ∀ (n : ℕ) (x : R), π ^ n ∣ c * x → π ^ n ∣ x

/-- A unit `c` is coprime to every power of `π`.  This is the form in which
the paper supplies the hypothesis (`p - 2` a `p`-adic unit for odd `p`). -/
theorem coprimeToPow_of_isUnit (hc : IsUnit c) : CoprimeToPow π c := by
  intro n x h
  obtain ⟨u, hu⟩ := hc
  obtain ⟨y, hy⟩ := h
  rw [← hu] at hy
  refine ⟨((u⁻¹ : Rˣ) : R) * y, ?_⟩
  calc x = ((u⁻¹ : Rˣ) : R) * (↑u * x) := by rw [← mul_assoc]; simp
    _ = π ^ n * (((u⁻¹ : Rˣ) : R) * y) := by rw [hy]; ring

/-- Scalar valuation lift: from `π * x ^ 2 = c * x` (the one-entry shadow of
`p * (B²)_off = (p - 2) * B`), `x` is divisible by `π ^ n` for every `n`,
i.e. its `π`-adic valuation is `≥ n` for all `n`.  Integrality of `x` is
encoded by `x ∈ R`. -/
theorem pow_dvd_of_scalar (hcop : CoprimeToPow π c) {x : R}
    (h : π * x ^ 2 = c * x) : ∀ n : ℕ, π ^ n ∣ x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    apply hcop
    obtain ⟨y, hy⟩ := ih
    refine ⟨π ^ n * y ^ 2, ?_⟩
    rw [← h, hy]
    ring

/-- Scalar version of the note-168 §3 conclusion: the identity
`π * x ^ 2 = c * x` in a `π`-adically separated ring, with `c` coprime to
`π`, forces `x = 0`. -/
theorem scalar_eq_zero (hsep : Separated π) (hcop : CoprimeToPow π c) {x : R}
    (h : π * x ^ 2 = c * x) : x = 0 :=
  hsep x (pow_dvd_of_scalar hcop h)

/-- Matrix valuation lift, block form matching note-168 §3: `β` is the
removed-digit block labelling, the identity is assumed only at off-block
entries, and every off-block entry of `B` is divisible by `π ^ n` for all
`n`.  No hypothesis on the block-diagonal entries (they need not vanish,
be symmetric, or satisfy row sums): each summand of `(B * B) i j` at an
off-block pair `(i, j)` contains an off-block factor, as explained in the
file header.  Entries lying in `R` is the integrality hypothesis. -/
theorem pow_dvd_offBlock (hcop : CoprimeToPow π c)
    {ι κ : Type*} [Fintype ι] (β : ι → κ) (B : Matrix ι ι R)
    (h : ∀ i j, β i ≠ β j → π * (B * B) i j = c * B i j) :
    ∀ (n : ℕ) (i j : ι), β i ≠ β j → π ^ n ∣ B i j := by
  intro n
  induction n with
  | zero => intro i j _; simp
  | succ n ih =>
    intro i j hij
    apply hcop
    rw [← h i j hij, Matrix.mul_apply]
    obtain ⟨y, hy⟩ : π ^ n ∣ ∑ k, B i k * B k j := by
      apply Finset.dvd_sum
      intro k _
      by_cases hk : β k = β i
      · have hkj : β k ≠ β j := by rw [hk]; exact hij
        exact Dvd.dvd.mul_left (ih k j hkj) _
      · exact Dvd.dvd.mul_right (ih i k (Ne.symm hk)) _
    refine ⟨y, ?_⟩
    rw [hy]
    ring

/-- Matrix main lemma: under the abstract hypotheses, all off-block entries
of `B` vanish.  This is the `B_off = 0` step of note-168 §3, in one
localisation `R` at a prime above `p`. -/
theorem offBlock_eq_zero (hsep : Separated π) (hcop : CoprimeToPow π c)
    {ι κ : Type*} [Fintype ι] (β : ι → κ) (B : Matrix ι ι R)
    (h : ∀ i j, β i ≠ β j → π * (B * B) i j = c * B i j) :
    ∀ i j, β i ≠ β j → B i j = 0 :=
  fun i j hij => hsep _ (fun n => pow_dvd_offBlock hcop β B h n i j hij)

/-- If in addition `B` has zero block diagonal — as in the paper, where `B`
is by construction the common off-`i` part of the `K_t` — then `B = 0`.
This is the `B = 0` conclusion of note-168 §3 that §5 consumes. -/
theorem eq_zero_of_blockDiag_eq_zero (hsep : Separated π)
    (hcop : CoprimeToPow π c)
    {ι κ : Type*} [Fintype ι] (β : ι → κ) (B : Matrix ι ι R)
    (h : ∀ i j, β i ≠ β j → π * (B * B) i j = c * B i j)
    (hdiag : ∀ i j, β i = β j → B i j = 0) :
    B = 0 := by
  ext i j
  by_cases hij : β i = β j
  · simpa using hdiag i j hij
  · simpa using offBlock_eq_zero hsep hcop β B h i j hij

/-- Entrywise specialisation (`β = id`): the identity at all `i ≠ j` alone,
with entries integral (in `R`), already forces every off-diagonal entry to
vanish — diagonal entries, symmetry and row sums are irrelevant. -/
theorem offDiag_eq_zero (hsep : Separated π) (hcop : CoprimeToPow π c)
    {ι : Type*} [Fintype ι] (B : Matrix ι ι R)
    (h : ∀ i j, i ≠ j → π * (B * B) i j = c * B i j) :
    ∀ i j, i ≠ j → B i j = 0 :=
  offBlock_eq_zero hsep hcop id B (fun i j hij => h i j hij)

/-! ### Instantiation at `ℤ_[p]`, odd prime `p`

Sanity check that the abstract interface is inhabited by the standard
`p`-adic ring with `π = p`, `c = p - 2`.  The paper's ring is a localisation
of `O_H` at a prime above `p`; there `Separated p` is Krull intersection and
`IsUnit (p - 2)` is oddness of `p`, to be supplied by the chart framework. -/

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- `ℤ_[p]` is `p`-adically separated: an element divisible by `p ^ n` for
all `n` has valuation `≥ n` for all `n`, hence is `0`. -/
theorem separated_padicInt : Separated (p : ℤ_[p]) := by
  intro x hx
  by_contra hx0
  have h := hx (PadicInt.valuation x + 1)
  rw [← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx0] at h
  omega

/-- For odd prime `p`, `p - 2` is a unit of `ℤ_[p]`: otherwise `p ∣ p - 2`
in `ℤ`, so `p ∣ 2`, so `p = 2`.  This is exactly where oddness enters
note-168 §3. -/
theorem isUnit_padicInt_sub_two (hp2 : p ≠ 2) :
    IsUnit ((p : ℤ_[p]) - 2) := by
  by_contra hcon
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at hcon
  have hdvd := hcon
  have hcast : ((p : ℤ_[p]) - 2) = (((p : ℤ) - 2 : ℤ) : ℤ_[p]) := by
    push_cast
    ring
  rw [hcast] at hdvd
  have hInt : (p : ℤ) ∣ (p : ℤ) - 2 := by
    have h := (PadicInt.pow_p_dvd_int_iff (p := p) 1 ((p : ℤ) - 2)).mp
      (by rwa [pow_one])
    rwa [pow_one] at h
  have h2 : (p : ℤ) ∣ 2 := by
    have h := dvd_sub (dvd_refl (p : ℤ)) hInt
    have heq : (p : ℤ) - ((p : ℤ) - 2) = 2 := by ring
    rwa [heq] at h
  have h2nat : p ∣ 2 := by exact_mod_cast h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2nat)

/-- Scalar conclusion over `ℤ_[p]`, `p` odd prime. -/
theorem scalar_eq_zero_padicInt (hp2 : p ≠ 2) {x : ℤ_[p]}
    (h : (p : ℤ_[p]) * x ^ 2 = ((p : ℤ_[p]) - 2) * x) : x = 0 :=
  scalar_eq_zero separated_padicInt
    (coprimeToPow_of_isUnit (isUnit_padicInt_sub_two hp2)) h

/-- Off-block vanishing over `ℤ_[p]`, `p` odd prime: the literal
`p * (B²)_off = (p - 2) * B` identity of note-168 §3 with `p`-integral
entries forces the off-block part to be zero. -/
theorem offBlock_eq_zero_padicInt (hp2 : p ≠ 2)
    {ι κ : Type*} [Fintype ι] (β : ι → κ) (B : Matrix ι ι ℤ_[p])
    (h : ∀ i j, β i ≠ β j →
      (p : ℤ_[p]) * (B * B) i j = ((p : ℤ_[p]) - 2) * B i j) :
    ∀ i j, β i ≠ β j → B i j = 0 :=
  offBlock_eq_zero separated_padicInt
    (coprimeToPow_of_isUnit (isUnit_padicInt_sub_two hp2)) β B h

/-- Full `B = 0` over `ℤ_[p]`, `p` odd prime, given zero block diagonal
(the paper's `B` is the off-`i` part by construction). -/
theorem eq_zero_padicInt (hp2 : p ≠ 2)
    {ι κ : Type*} [Fintype ι] (β : ι → κ) (B : Matrix ι ι ℤ_[p])
    (h : ∀ i j, β i ≠ β j →
      (p : ℤ_[p]) * (B * B) i j = ((p : ℤ_[p]) - 2) * B i j)
    (hdiag : ∀ i j, β i = β j → B i j = 0) :
    B = 0 :=
  eq_zero_of_blockDiag_eq_zero separated_padicInt
    (coprimeToPow_of_isUnit (isUnit_padicInt_sub_two hp2)) β B h hdiag

end Padic

#print axioms coprimeToPow_of_isUnit
#print axioms pow_dvd_of_scalar
#print axioms scalar_eq_zero
#print axioms pow_dvd_offBlock
#print axioms offBlock_eq_zero
#print axioms eq_zero_of_blockDiag_eq_zero
#print axioms offDiag_eq_zero
#print axioms separated_padicInt
#print axioms isUnit_padicInt_sub_two
#print axioms scalar_eq_zero_padicInt
#print axioms offBlock_eq_zero_padicInt
#print axioms eq_zero_padicInt

end PaqBRC.ReflectAlgebra
