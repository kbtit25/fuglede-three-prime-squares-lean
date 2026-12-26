module

public import PaqBRC.CommonBlock
public import PaqBRC.InactiveCarryExample

@[expose] public section

/-!
# True deletion supplied from the original spectral pair

Assembly of the zero-family supply chain (note-168 §§3–5):

* complementary-prefix projection (`partial_gram_zero`) gives `PrefixZero`;
* the common off-block `B` in `K_t = A_t + B` is common to all children
  (`childMoment_common_of_axis`), satisfies `p (B²)_off = (p-2) B`
  (`CommonBlock`), and is eliminated for odd `p` under the note-168 §3
  criterion (ii) `ChildDivisible` by algebraic-integer separatedness
  (`IntegralSeparated.offBlock_eq_zero_complex`);
* hence `RowZeroFamily`/`ColZeroFamily` are no longer parameters: the
  integration theorem below is called directly from the original spectral
  pair plus the criterion on both shores.

Honest boundaries:

* Criterion (ii) is an explicit hypothesis.  Criterion (i) (at least `f`
  higher witnessed orders) implying (ii) via note-168 §2 is **not**
  formalised here.
* For odd `p` with `p ∤ N` the criterion is vacuous, giving the
  unconditional spectator deletion `delete_spectral_pair_of_not_dvd`.
* `p = 2` is not covered by this route (the identity is vacuous); the
  binary case needs the norm replacement (note-168 §4), not formalised
  here.
* This does not prove the top-level threshold theorem.
-/

namespace PaqBRC.DeleteSupply

open Finset PaqBRC.ReflectTrue PaqBRC.ZeroFamilySupply PaqBRC.CommonBlock

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]

/-- Mirror: a row zero family for the swapped pair at digit `B - d` is a
column zero family at digit `d`. -/
theorem colZeroFamily_of_rowZeroFamily_mirror (hd : d ≤ B)
    {X Y : Finset (G m k p B)}
    (hA : RowZeroFamily (B - d) Y X) : ColZeroFamily d X Y := by
  intro y₁ hy₁ y₂ hy₂ hne hpair L i
  have hchild : child (B - d) X L i = dataFiber d X L i := by
    ext x
    simp [child, dataFiber, show B - (B - d) = d by omega]
  have h := hA y₁ hy₁ y₂ hy₂ hne hpair L i
  rw [hchild] at h
  rw [Finset.sum_congr rfl (g := fun x =>
      star (productChar y₁ x) * productChar y₂ x)
    (fun x _ => by rw [productChar_comm x y₁, productChar_comm x y₂])]
  exact h

/-- **Integration theorem.**  From the original ordinary spectral pair
(odd prime axis, coprime spectators) plus the note-168 §3 criterion (ii)
on both shores, reflected deletion at digit `d` (data) / `B - d`
(source) is injective on both shores, preserves cardinalities, and the
deleted pair is again an ordinary spectral pair.  The zero families are
supplied, not assumed. -/
theorem delete_spectral_pair_of_criterion (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hcritX : ChildDivisible d X Y)
    (hcritY : ChildDivisible (B - d) Y X) :
    IsSpectralPair (X.image (ReflectDigit.deleteAxis d))
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (X.image (ReflectDigit.deleteAxis d)).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card
      ∧ Set.InjOn (ReflectDigit.deleteAxis d) (↑X : Set (G m k p B))
      ∧ Set.InjOn (ReflectDigit.deleteAxis (B - d)) (↑Y : Set (G m k p B)) := by
  have hA : RowZeroFamily d X Y :=
    rowZeroFamily_of_criterion hp hp2 hcop hd hs hcritX
  have hA' : RowZeroFamily (B - d) Y X :=
    rowZeroFamily_of_criterion hp hp2 hcop (by omega) hs.symm hcritY
  have hB : ColZeroFamily d X Y :=
    colZeroFamily_of_rowZeroFamily_mirror hd hA'
  exact delete_spectral_pair_of_zero_families hd hs hA hB

/-- **Odd spectator deletion, unconditional.**  If `p` is odd and
`p ∤ N`, criterion (ii) is vacuous on both shores, so reflected deletion
applies to every ordinary spectral pair with no further hypothesis. -/
theorem delete_spectral_pair_of_not_dvd (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : Nat.Coprime p (m * k)) (hd : d ≤ B)
    {X Y : Finset (G m k p B)} (hs : IsSpectralPair X Y)
    (hN : ¬ p ∣ X.card) :
    IsSpectralPair (X.image (ReflectDigit.deleteAxis d))
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (X.image (ReflectDigit.deleteAxis d)).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card
      ∧ Set.InjOn (ReflectDigit.deleteAxis d) (↑X : Set (G m k p B))
      ∧ Set.InjOn (ReflectDigit.deleteAxis (B - d)) (↑Y : Set (G m k p B)) := by
  have hNY : ¬ p ∣ Y.card := hs.card_eq ▸ hN
  exact delete_spectral_pair_of_criterion hp hp2 hcop hd hs
    (childDivisible_of_not_dvd hp hN)
    (childDivisible_of_not_dvd hp hNY)

#check @colZeroFamily_of_rowZeroFamily_mirror
#check @delete_spectral_pair_of_criterion
#check @delete_spectral_pair_of_not_dvd
#print axioms colZeroFamily_of_rowZeroFamily_mirror
#print axioms delete_spectral_pair_of_criterion
#print axioms delete_spectral_pair_of_not_dvd

end PaqBRC.DeleteSupply
