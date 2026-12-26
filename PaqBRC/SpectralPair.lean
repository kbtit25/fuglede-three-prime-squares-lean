module

public import PaqBRC.Selector
public import PaqBRC.VerticalCuts
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace PaqBRC

/-- Fourier kernel in the CRT product, with the actual standard characters. -/
noncomputable def productChar {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (x y : ZMod m × ZMod n × ZMod k) : ℂ :=
  ZMod.stdAddChar (x.1 * y.1) *
    ZMod.stdAddChar (x.2.1 * y.2.1) * ZMod.stdAddChar (x.2.2 * y.2.2)

/-- Equal cardinalities and actual orthogonal character columns. -/
structure IsSpectralTable {R C : Type*} (χ : R → C → ℂ)
    (X : Finset R) (Y : Finset C) : Prop where
  card_eq : X.card = Y.card
  orthogonal : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Selector.gram χ X y z = 0

abbrev IsSpectralPair {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (X Y : Finset (ZMod m × ZMod n × ZMod k)) :=
  IsSpectralTable productChar X Y

/-- Compiler-checked bridge from a selected square Gram matrix to the
unweighted Fourier-pair interface, keeping the exact selected elements. -/
theorem IsSpectralTable.of_square_gram {R C : Type*} [DecidableEq C]
    {χ : R → C → ℂ} {X : Finset R} {Y : Finset C}
    (hc : Y.card = X.card)
    (h : ∀ y ∈ Y, ∀ z ∈ Y,
      Selector.gram χ X y z = if y = z then (X.card : ℂ) else 0) :
    IsSpectralTable χ X Y :=
  ⟨hc.symm, fun y hy z hz hne => (h y hy z hz).trans (ite_eq_right hne)⟩

/-- Push a true square table along injective maps on each of its two sets.
The target table must be the same character kernel on every retained entry. -/
theorem IsSpectralTable.image {R C R' C' : Type*} [DecidableEq R'] [DecidableEq C']
    {χ : R → C → ℂ} {χ' : R' → C' → ℂ} {X : Finset R} {Y : Finset C}
    (h : IsSpectralTable χ X Y) (f : R → R') (g : C → C')
    (hf : Set.InjOn f (↑X : Set R)) (hg : Set.InjOn g (↑Y : Set C))
    (he : ∀ x ∈ X, ∀ y ∈ Y, χ' (f x) (g y) = χ x y) :
    IsSpectralTable χ' (X.image f) (Y.image g) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hf, Finset.card_image_of_injOn hg, h.card_eq]
  · intro y hy z hz hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    have huv : u ≠ v := fun e => hne (congrArg g e)
    unfold Selector.gram
    rw [Finset.sum_image hf]
    calc
      (∑ x ∈ X, star (χ' (f x) (g u)) * χ' (f x) (g v)) =
        Selector.gram χ X u v := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [he x hx u hu, he x hx v hv]
      _ = 0 := h.orthogonal u hu v hv huv

#print axioms IsSpectralTable.of_square_gram
#print axioms IsSpectralTable.image
end PaqBRC
