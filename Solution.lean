module

public import Mathlib
public import PaqBRC.SquareBatch79C2

public section

/-! # Fuglede's conjecture for three prime squares

For each triple of pairwise distinct primes, including two, and every
nonempty subset of the additive cyclic group of order `p^2*q^2*r^2`,
existence of an ordinary Fourier spectrum is equivalent to tiling by
translations. The left condition uses equal cardinality and all off-diagonal
inner products of the standard Fourier character columns. The right condition
means there exists a set of translating elements such that every group
point has exactly one representation as the sum of one element from each set.
-/

namespace FugledeThreeSquares

attribute [-instance] PaqBRC.ParallelS4.instNeZeroNatHPowOfNat_paqBRC_1
  PaqBRC.ParallelS4.instNeZeroNatHPowOfNat_paqBRC_2
  PaqBRC.ParallelS4.instNeZeroNatHPowOfNat_paqBRC
  PaqBRC.SquareStar.instNeZeroNatHPowOfNat_paqBRC

/-- No cardinality, relative prime size, or additional spectral hypothesis. -/
theorem spectral_iff_tiles {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2))} (hX : X.Nonempty) :
    (∃ Y : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      Y.Nonempty ∧ X.card = Y.card ∧
        ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
          (∑ x ∈ X, star (ZMod.stdAddChar (x * y)) * ZMod.stdAddChar (x * z)) = 0) ↔
    (∃ T : Set (ZMod (p ^ 2 * q ^ 2 * r ^ 2)),
      ∀ a : ZMod (p ^ 2 * q ^ 2 * r ^ 2),
        ∃! w : X × T, w.1.val + w.2.val = a) := by
  constructor
  · rintro ⟨Y, hY, hc, ho⟩
    have hs : PaqBRC.CRTBridge.IsCyclicSpectralPair X Y := by
      exact ⟨hc, ho⟩
    exact (PaqBRC.SquareBatch79C2.cyclic_spectral_iff_tiles79
      hp hq hr hpq hpr hqr hX).mp ⟨Y, hY, hs⟩
  · intro ht
    obtain ⟨Y, hY, hs⟩ := (PaqBRC.SquareBatch79C2.cyclic_spectral_iff_tiles79
      hp hq hr hpq hpr hqr hX).mpr ht
    exact ⟨Y, hY, hs.card_eq, hs.orthogonal⟩

end FugledeThreeSquares
