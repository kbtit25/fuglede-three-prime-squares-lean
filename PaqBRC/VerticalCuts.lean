module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Exact reset identities for v432, #130. The geometric separation input and
the conversion from the original cyclic digits are deliberately separate. -/

namespace PaqBRC.VerticalCuts

open scoped BigOperators

theorem summand_zero_of_all_resets {I : Type*} [Fintype I] [DecidableEq I]
    {D : Type*} [AddMonoid D] (ψ : AddChar D ℂ)
    (s : I → ℂ) (u : D) (hu : ψ u ≠ 1)
    (hz : ∀ shift : I → D, ∑ i, s i * ψ (shift i) = 0) (i : I) :
    s i = 0 := by
  classical
  let f : I → D := fun j => if j = i then u else 0
  have hsum : ∑ j, s j = 0 := by
    simpa [ψ.map_zero_eq_one] using hz (fun _ => 0)
  have herase : ∑ j ∈ (Finset.univ : Finset I).erase i, s j * ψ (f j) =
      ∑ j ∈ (Finset.univ : Finset I).erase i, s j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [f, (Finset.mem_erase.mp hj).1, ψ.map_zero_eq_one]
  have h₀ := Finset.sum_erase_add (Finset.univ : Finset I) s (Finset.mem_univ i)
  rw [hsum] at h₀
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => s j * ψ (f j))
    (Finset.mem_univ i)
  rw [hz f, herase] at h₁
  have hf : f i = u := by simp [f]
  rw [hf] at h₁
  have hp : s i * (ψ u - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact sub_eq_zero.mpr (add_left_cancel (h₁.trans h₀.symm))
  exact (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hu)

/-- The actual reduced cyclic character version of the all-resets separation
test. A nonzero difference in the remaining axis separates every class. -/
theorem component_zero_of_all_cyclic_resets
    {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} [NeZero m]
    (s : I → ℂ) (d : ZMod m) (hd : d ≠ 0)
    (hz : ∀ shift : I → ZMod m,
      ∑ i, s i * ZMod.stdAddChar (d * shift i) = 0) :
    ∀ i, s i = 0 := by
  let ψ : AddChar (ZMod m) ℂ := {
    toFun := fun x => ZMod.stdAddChar (d * x)
    map_zero_eq_one' := by simp [ZMod.stdAddChar.map_zero_eq_one]
    map_add_eq_mul' := fun x y => by rw [mul_add, ZMod.stdAddChar.map_add_eq_mul] }
  have hψ : ψ 1 ≠ 1 := by
    change ZMod.stdAddChar (d * 1) ≠ 1
    rw [mul_one]
    intro h
    apply hd
    exact (ZMod.injective_stdAddChar (N := m))
      (h.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m))).symm)
  exact summand_zero_of_all_resets ψ s 1 hψ hz

/-- Local kernel grouping: one vanishing horizontal moment at every exact
row height annihilates any phase factor depending only on that height. -/
theorem kernel_zero_from_exact_heights
    {R H : Type*} [Fintype R] [Fintype H] [DecidableEq H]
    (height : R → H) (base : R → ℂ) (phase : H → ℂ)
    (h : ∀ i, ∑ x ∈ Finset.univ.filter (fun x => height x = i), base x = 0) :
    ∑ x, base x * phase (height x) = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ height]
  apply Finset.sum_eq_zero
  intro i _
  calc
    (∑ x ∈ Finset.univ.filter (fun x => height x = i), base x * phase (height x)) =
      ∑ x ∈ Finset.univ.filter (fun x => height x = i), base x * phase i := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
    _ = 0 := by rw [← Finset.sum_mul, h i, zero_mul]

/-- Arbitrary independent resets preserve column orthogonality once the
genuine pre-cut geometry supplies same-class orthogonality and cross-class
zero moments at every exact reduced height. -/
theorem all_resets_orthogonal
    {R C I : Type*} [Fintype R] {m : ℕ} [NeZero m]
    (height : R → ZMod m) (classOf : C → I) (label : C → ZMod m)
    (base : C → C → R → ℂ)
    (same : ∀ c d, c ≠ d → classOf c = classOf d →
      ∑ x, base c d x * ZMod.stdAddChar (height x * (label d - label c)) = 0)
    (cross : ∀ c d, classOf c ≠ classOf d → ∀ i,
      ∑ x ∈ Finset.univ.filter (fun x => height x = i), base c d x = 0) :
    ∀ (shift : I → ZMod m) c d, c ≠ d →
      ∑ x, base c d x *
        ZMod.stdAddChar
          (height x * ((label d + shift (classOf d)) - (label c + shift (classOf c)))) = 0 := by
  intro shift c d hcd
  by_cases heq : classOf c = classOf d
  · rw [heq, add_sub_add_right_eq_sub]
    exact same c d hcd heq
  · exact kernel_zero_from_exact_heights height (base c d)
      (fun i => ZMod.stdAddChar (i * ((label d + shift (classOf d)) -
        (label c + shift (classOf c))))) (cross c d heq)

/-- A nonempty family of pairwise orthogonal phase columns cannot collide
when projected to concrete labels. In particular a finite set image does not
silently lose columns at a descent step. -/
theorem injective_of_orthogonal_phase_columns
    {R C L : Type*} [Fintype R] [Nonempty R]
    (label : C → L) (entry : R → L → ℂ)
    (hunit : ∀ x l, star (entry x l) * entry x l = 1)
    (horth : ∀ c d, c ≠ d →
      ∑ x, star (entry x (label c)) * entry x (label d) = 0) :
    Function.Injective label := by
  intro c d heq
  by_contra hne
  have h := horth c d hne
  rw [← heq] at h
  simp only [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.cast_eq_zero] at h
  exact (Fintype.card_pos.ne') h

#print axioms injective_of_orthogonal_phase_columns
#print axioms summand_zero_of_all_resets
#print axioms component_zero_of_all_cyclic_resets
#print axioms all_resets_orthogonal

end PaqBRC.VerticalCuts
