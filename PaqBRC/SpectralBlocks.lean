module

public import PaqBRC.FourierDuality
public import PaqBRC.BlockRefinement

@[expose] public section

namespace PaqBRC
open Matrix

/-- On an actual finite square spectral table, the restricted Gram
orthogonalities on the two sides refine to exact row heights. This uses
the original unscaled entries and their inverse, not a replacement table. -/
theorem IsSpectralTable.refineBlocks
    {R C H W I : Type*} [DecidableEq H] [DecidableEq W] [DecidableEq I]
    {χ : R → C → ℂ} {X : Finset R} {Y : Finset C}
    (hs : IsSpectralTable χ X Y)
    (hunit : ∀ x : X, ∀ y : Y, ‖χ x y‖ = 1)
    (h : X → H) (w : X → W) (i : Y → I)
    (hp : ∀ a y z, i y ≠ i z → (∑ x : X with h x = a, star (χ x y) * χ x z) = 0)
    (hq : ∀ b x z, h x = h z → w x ≠ w z →
      (∑ y : Y with i y = b, χ x y * star (χ z y)) = 0) :
    ∀ a d y z, i y ≠ i z →
      (∑ x : X with h x = a ∧ w x = d, star (χ x y) * χ x z) = 0 := by
  classical
  intro a d y z hyz
  have hn : (X.card : ℂ) ≠ 0 := by
    rw [hs.card_eq]
    exact_mod_cast (Finset.card_pos.mpr ⟨y.val, y.property⟩).ne'
  let A : Matrix X Y ℂ := Matrix.of fun x y => χ x y
  let B : Matrix Y X ℂ := Matrix.of fun y x => (X.card : ℂ)⁻¹ * star (χ x y)
  have hBA : B * A = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [A, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort X (fun a => star (χ a u) * χ a v)]
    split
    · next e =>
        subst v
        have hd : ∀ x ∈ X, star (χ x u) * χ x u = 1 := by
          intro x hx
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq, hunit ⟨x,hx⟩ u]
          simp
        rw [Finset.sum_congr rfl hd]
        simpa using inv_mul_cancel₀ hn
    · next e =>
        rw [show ∑ x ∈ X, star (χ x u) * χ x v = 0 from
          hs.orthogonal u u.property v v.property (fun he => e (Subtype.ext he)), mul_zero]
  have hAB : A * B = 1 := (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (show Fintype.card Y = Fintype.card X by simp [hs.card_eq]))).mp hBA
  have hc := BlockRefinement.transfer A B hAB h i (by
    intro a u v e
    rw [BlockRefinement.entry]
    simp only [A, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hp a u v e, mul_zero])
  have hj := BlockRefinement.transfer B A hBA i (fun x => (h x, w x)) (by
    intro b x v e
    by_cases f : h x = h v
    · rw [BlockRefinement.entry]
      simp only [A, B, Matrix.of_apply]
      calc
        _ = (X.card : ℂ)⁻¹ * (∑ u : Y with i u = b, χ x u * star (χ v u)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
        _ = 0 := by rw [hq b x v f (fun g => e (Prod.ext f g)), mul_zero]
    · exact hc b x v f)
  have hx := hj (a,d) y z hyz
  rw [BlockRefinement.entry] at hx
  simp only [A, B, Matrix.of_apply, Prod.mk.injEq, mul_assoc, ← Finset.mul_sum] at hx
  exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hn)

#print axioms IsSpectralTable.refineBlocks
end PaqBRC
