module

public import PaqBRC.CRTTiling
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace PaqBRC.SupportTiling

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (r L : ι → ℕ) [∀ i, NeZero (r i)]
variable {X Y : Finset (Box r L)}

/-- For nonempty equal-size sets, support forces the entire cardinality to be
exhausted by the marked digits. No restriction on its prime divisors is input. -/
theorem cardinality_of_support (hp : ∀ i, Nat.Prime (r i)) (hi : Function.Injective r)
    (hne : X.Nonempty) (hc : X.card = Y.card) (hs : Support r L X Y) :
    X.card = ∏ i, r i ^ (marks r L Y i).card := by
  classical
  let S := marks r L Y
  have hd : (∏ i, r i ^ (S i).card) ∣ Y.card := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro i j h
      exact Nat.coprime_iff_isRelPrime.mp
        (((Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)).pow _ _)
    · intro i
      exact marks_dvd r L Y i (hp i)
  have hv : Covers r L S X := by
    intro x y hx
    obtain ⟨i,k,hk,hk',ho,hz⟩ := hs x y hx
    let j : Fin (L i) := ⟨L i-k, by omega⟩
    have hj : L i-j.val = k := by dsimp [j]; omega
    have hm : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj]; exact hz⟩
    refine ⟨i,⟨j,hm⟩,?_⟩
    change _ = r i ^ (L i-j.val)
    rw [hj]
    exact ho
  apply Nat.le_antisymm
  · have H := Fintype.card_le_of_injective _ (marked_injective r L S X (fun i => (hp i).one_lt) hv)
    rw [word_count, Fintype.card_coe] at H
    exact H
  · rw [hc]
    exact Nat.le_of_dvd (Finset.card_pos.mpr (Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hne))) hd

#print axioms cardinality_of_support
end PaqBRC.SupportTiling

namespace PaqBRC.CRTBox

variable {p q r A B C : ℕ} [NeZero p] [NeZero q] [NeZero r]
variable {X Y : Finset (Crt p q r A B C)}

/-- The unrestricted reduction target is support itself: as soon as it is
proved, no separate cardinality-factorization case split is needed. -/
theorem tiles_of_support_no_size (hp : ∀ i, Nat.Prime (axes p q r i))
    (hi : Function.Injective (axes p q r)) (hne : X.Nonempty)
    (hc : X.card = Y.card) (hs : Support X Y) : Tiles X := by
  let e := fun i => (SupportTiling.marks (axes p q r) (axes A B C) (boxImage Y) i).card
  have hd := SupportTiling.cardinality_of_support (axes p q r) (axes A B C)
    hp hi (Finset.Nonempty.map hne) (by simpa using hc) hs
  exact tiles_of_support hp hi hs e (by simpa [e] using hd) hc

#print axioms tiles_of_support_no_size
end PaqBRC.CRTBox
