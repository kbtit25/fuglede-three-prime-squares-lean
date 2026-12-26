module

public import PaqBRC.SpectralPair
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace PaqBRC

theorem IsSpectralTable.transpose {R C : Type*} {χ : R → C → ℂ}
    {X : Finset R} {Y : Finset C} (h : IsSpectralTable χ X Y)
    (hu : ∀ x ∈ X, ∀ y ∈ Y, ‖χ x y‖ = 1) :
    IsSpectralTable (fun y x => χ x y) Y X := by
  classical
  refine ⟨h.card_eq.symm, ?_⟩
  intro x hx z hz hne
  have hn : (X.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  let A : Matrix X Y ℂ := Matrix.of fun a b => χ a b
  let B : Matrix Y X ℂ := Matrix.of fun b a => (X.card : ℂ)⁻¹ * star (χ a b)
  have hBA : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [A, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort X (fun a => star (χ a i) * χ a j)]
    split
    · next e =>
        subst j
        have hd : ∀ a ∈ X, star (χ a i) * χ a i = 1 := by
          intro a ha
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq, hu a ha i i.property]
          simp
        rw [Finset.sum_congr rfl hd]
        simpa using inv_mul_cancel₀ hn
    · next e =>
        rw [show ∑ a ∈ X, star (χ a i) * χ a j = 0 from
          h.orthogonal i i.property j j.property (fun he => e (Subtype.ext he)), mul_zero]
  have hAB : A * B = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (show Fintype.card Y = Fintype.card X by simp [h.card_eq]))).mp hBA
  have he := congrArg (fun M : Matrix X X ℂ => M ⟨z,hz⟩ ⟨x,hx⟩) hAB
  have hzx : (⟨z,hz⟩ : X) ≠ ⟨x,hx⟩ := fun e => hne (congrArg Subtype.val e.symm)
  change (A * B) ⟨z,hz⟩ ⟨x,hx⟩ = (1 : Matrix X X ℂ) ⟨z,hz⟩ ⟨x,hx⟩ at he
  rw [Matrix.mul_apply, Matrix.one_apply, if_neg hzx] at he
  apply (mul_eq_zero.mp (show (X.card : ℂ)⁻¹ * Selector.gram (fun y a => χ a y) Y x z = 0 from ?_)).resolve_left (inv_ne_zero hn)
  unfold Selector.gram
  rw [← Finset.sum_coe_sort, Finset.mul_sum, ← he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [A, B, Matrix.of_apply]
  ac_rfl

variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

theorem productChar_norm (x y : ZMod m × ZMod n × ZMod k) : ‖productChar x y‖ = 1 := by
  simp [productChar, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem IsSpectralPair.symm {X Y : Finset (ZMod m × ZMod n × ZMod k)}
    (h : IsSpectralPair X Y) : IsSpectralPair Y X := by
  have ht := h.transpose (fun x _ y _ => productChar_norm x y)
  have he : (fun y x : ZMod m × ZMod n × ZMod k => productChar x y) = productChar := by
    funext y x
    simp only [productChar, mul_comm]
  rw [he] at ht
  exact ht

#print axioms IsSpectralTable.transpose
#print axioms IsSpectralPair.symm
end PaqBRC
