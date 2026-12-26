module

public import PaqBRC.CoarseChar
public import PaqBRC.LowClassChar
public import PaqBRC.SpectralBlocks

@[expose] public section

namespace PaqBRC.MissingDigit

/-- From an original CRT spectral pair with a missing column low digit,
cross-class columns are already orthogonal over every exact row height.
The claim is about the original entries on original finite sets. -/
theorem exact_height_gram {m n r D : ℕ} [NeZero m] [NeZero n] [NeZero r]
    (hr : r.Prime) (hc : r.Coprime (m*n))
    {X Y : Finset (ZMod m × ZMod n × ZMod (r^(D+1)))}
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < r, ∀ y ∈ Y, y.2.2.val % r ≠ b)
    (y z : Y) (hne : y.val.2.2.val % r ≠ z.val.2.2.val % r) (d : ℕ) :
    (∑ x : X with x.val.2.2.val = d, star (productChar x.val y.val) *
        productChar x.val z.val) = 0 := by
  classical
  let h : X → ℕ := fun x => x.val.2.2.val % r^D
  let w : X → ℕ := fun x => x.val.2.2.val
  let i : Y → ℕ := fun u => u.val.2.2.val % r
  have hp : ∀ a u v, i u ≠ i v →
      (∑ x : X with h x = a, star (productChar x.val u.val) * productChar x.val v.val) = 0 := by
    intro a u v e
    by_cases ha : a < r^D
    · have hne' : u.val ≠ v.val := fun he => e (congrArg (fun t => t.2.2.val % r) he)
      have H := CoarseChar.restricted_gram hr hc X u.val v.val e
        (hs.orthogonal _ u.property _ v.property hne') a ha
      unfold Selector.gram at H
      rw [Finset.sum_filter] at H
      rw [Finset.sum_filter]
      rw [Finset.sum_coe_sort X (fun x =>
        if x.2.2.val % r^D = a then star (productChar x u.val) * productChar x v.val else 0)]
      exact H
    · apply Finset.sum_eq_zero
      intro x hx
      exact False.elim (ha ((Finset.mem_filter.mp hx).2 ▸
        Nat.mod_lt _ (pow_pos hr.pos _)))
  have hq : ∀ b x v, h x = h v → w x ≠ w v →
      (∑ u : Y with i u = b, productChar x.val u.val * star (productChar v.val u.val)) = 0 := by
    intro b x v e f
    have ne : v.val.2.2 ≠ x.val.2.2 := fun eq => f (congrArg ZMod.val eq.symm)
    have H := LowClassChar.restricted hr hc hs miss v.property x.property e.symm ne b
    unfold Selector.gram at H
    rw [Finset.sum_filter] at H
    rw [Finset.sum_filter]
    rw [Finset.sum_coe_sort Y (fun u =>
      if u.2.2.val % r = b then productChar x.val u * star (productChar v.val u) else 0)]
    convert H using 1
    apply Finset.sum_congr rfl
    intro u hu
    simp only [productChar, mul_comm]
  have hh := hs.refineBlocks (fun x y => productChar_norm x.val y.val)
    h w i hp hq (d % r^D) d y z hne
  have hf : (Finset.univ.filter (fun x : X => h x = d % r^D ∧ w x = d)) =
      Finset.univ.filter (fun x : X => x.val.2.2.val = d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, w]
    exact ⟨And.right, fun e => ⟨congrArg (· % r^D) e, e⟩⟩
  rwa [hf] at hh

#print axioms exact_height_gram
end PaqBRC.MissingDigit
