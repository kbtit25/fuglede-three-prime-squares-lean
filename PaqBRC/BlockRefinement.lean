module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace PaqBRC.BlockRefinement
open Matrix
variable {R C H I W : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [DecidableEq H] [DecidableEq I] [DecidableEq W]

def cut (h : R → H) (a : H) : Matrix R R ℂ :=
  diagonal fun x => if h x = a then 1 else 0

theorem block (M : Matrix R R ℂ) (h : R → H) :
    (∀ x z, h x ≠ h z → M x z = 0) ↔ ∀ a, M * cut h a = cut h a * M := by
  constructor
  · intro hp a
    ext x z
    rw [cut, mul_diagonal, diagonal_mul]
    by_cases e : h x = h z
    · by_cases f : h z = a <;> simp [e, f]
    · simp [hp x z e]
  · intro hp x z e
    have he := congrArg (fun N : Matrix R R ℂ => N x z) (hp (h z))
    simpa [cut, mul_diagonal, diagonal_mul, e] using he

theorem transfer (U : Matrix R C ℂ) (V : Matrix C R ℂ) (hu : U * V = 1)
    (h : R → H) (i : C → I)
    (hp : ∀ a y z, i y ≠ i z → (V * cut h a * U) y z = 0) :
    ∀ b x z, h x ≠ h z → (U * cut i b * V) x z = 0 := by
  intro b
  apply (block _ h).mpr
  intro a
  have he := congrArg (fun N : Matrix C C ℂ => U * N * V)
    ((block _ i).mp (hp a) b)
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul] at he
  simpa only [Matrix.mul_assoc, hu, Matrix.mul_one] using he.symm

omit [Fintype C] [DecidableEq C] in
theorem entry (U : Matrix R C ℂ) (V : Matrix C R ℂ) (h : R → H) (a : H) (y z : C) :
    (V * cut h a * U) y z = ∑ x : R with h x = a, V y x * U x z := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : h x = a <;> simp [cut, mul_diagonal, e]

theorem refineGram (U : Matrix R C ℂ) (hu : U * Uᴴ = 1) (hv : Uᴴ * U = 1)
    (h : R → H) (w : R → W) (i : C → I)
    (hp : ∀ a y z, i y ≠ i z → (∑ x : R with h x = a, star (U x y) * U x z) = 0)
    (hq : ∀ b x z, h x = h z → w x ≠ w z →
      (∑ y : C with i y = b, U x y * star (U z y)) = 0) :
    ∀ a d y z, i y ≠ i z →
      (∑ x : R with h x = a ∧ w x = d, star (U x y) * U x z) = 0 := by
  have hc := transfer U Uᴴ hu h i (by simpa only [entry, conjTranspose_apply] using hp)
  have hj := transfer Uᴴ U hv i (fun x => (h x, w x)) (by
    intro b x z e
    by_cases f : h x = h z
    · rw [entry]
      exact hq b x z f (fun g => e (Prod.ext f g))
    · exact hc b x z f)
  intro a d y z e
  simpa only [entry, conjTranspose_apply, Prod.mk.injEq] using hj (a,d) y z e

end PaqBRC.BlockRefinement
