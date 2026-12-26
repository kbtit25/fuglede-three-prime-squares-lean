module

import Mathlib.Algebra.BigOperators.Ring.Finset

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Selection from wholly shared parents (#272), using the original, unscaled
complex matrix entries. No reweighting or replacement of rows or columns. -/
namespace PaqBRC.Selector
open Finset
variable {q : ℕ} {R C P H : Type*} [DecidableEq P] [DecidableEq H]

def select (Y : Finset C) (parent : C → P) (slot : C → Fin q) (pick : P → Fin q) :=
  Y.filter (fun y => slot y = pick (parent y))

def slice (X : Finset R) (digit : R → Fin q) (b : Fin q) :=
  X.filter (fun x => digit x = b)

def EqualSlots (Y : Finset C) (parent : C → P) (slot : C → Fin q) : Prop :=
  ∀ η : P, ∀ v w : Fin q,
    ((Y.filter (fun y => parent y = η)).filter (fun y => slot y = v)).card =
    ((Y.filter (fun y => parent y = η)).filter (fun y => slot y = w)).card

theorem select_count (Y : Finset C) (parent : C → P) (slot : C → Fin q)
    (pick : P → Fin q) (h : EqualSlots Y parent slot) :
    q * (select Y parent slot pick).card = Y.card := by
  have hsub : (↑(select Y parent slot pick) : Set C).MapsTo parent (Y.image parent) :=
    fun _ hy => mem_image_of_mem parent (mem_filter.mp hy).1
  rw [card_eq_sum_card_fiberwise hsub, card_eq_sum_card_image parent Y, Finset.mul_sum]
  refine sum_congr rfl fun η _ => ?_
  have hs : (select Y parent slot pick).filter (fun y => parent y = η) =
      (Y.filter (fun y => parent y = η)).filter (fun y => slot y = pick η) := by
    ext y
    by_cases e : parent y = η <;> simp [select, e]
  rw [hs]
  have ht : (↑(Y.filter (fun y => parent y = η)) : Set C).MapsTo slot
      (Finset.univ : Finset (Fin q)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise ht]
  conv_rhs => enter [2, v]; rw [h η v (pick η)]
  simp

def gram (χ : R → C → ℂ) (X : Finset R) (y z : C) : ℂ :=
  ∑ x ∈ X, star (χ x y) * χ x z

/-- The hypotheses on the unscaled character table express the conclusions
of the upstream shared-projection argument: q times each same-slot Gram
is N times the identity, and distinct parents do not interact on a slice. -/
theorem select_square [DecidableEq C] (X : Finset R) (Y : Finset C)
    (digit : R → Fin q) (parent : C → P) (slot : C → Fin q)
    (height : C → H) (χ : R → C → ℂ)
    (hXY : X.card = Y.card)
    (hrows : ∀ b, q * (slice X digit b).card = X.card)
    (hlevels : ∀ i, EqualSlots (Y.filter (fun y => height y = i)) parent slot)
    (hsame : ∀ b, ∀ y ∈ Y, ∀ z ∈ Y, parent y = parent z → slot y = slot z →
      (q : ℂ) * gram χ (slice X digit b) y z = if y = z then (X.card : ℂ) else 0)
    (hcross : ∀ b, ∀ y ∈ Y, ∀ z ∈ Y, parent y ≠ parent z →
      gram χ (slice X digit b) y z = 0)
    (pick : P → Fin q) (b : Fin q) :
    (select Y parent slot pick).card = (slice X digit b).card ∧
    q * (select Y parent slot pick).card = Y.card ∧
    (∀ i, q * ((select Y parent slot pick).filter (fun y => height y = i)).card =
      (Y.filter (fun y => height y = i)).card) ∧
    (∀ y ∈ select Y parent slot pick, ∀ z ∈ select Y parent slot pick,
      gram χ (slice X digit b) y z = if y = z then ((slice X digit b).card : ℂ) else 0) := by
  have hq : 0 < q := Nat.zero_lt_of_lt b.isLt
  have hlev : ∀ i, q * ((select Y parent slot pick).filter (fun y => height y = i)).card =
      (Y.filter (fun y => height y = i)).card := by
    intro i
    unfold select
    rw [Finset.filter_comm]
    exact select_count _ parent slot pick (hlevels i)
  have htot : q * (select Y parent slot pick).card = Y.card := by
    have hsub : (↑(select Y parent slot pick) : Set C).MapsTo height (Y.image height) :=
      fun _ hy => mem_image_of_mem height (mem_filter.mp hy).1
    rw [card_eq_sum_card_fiberwise hsub, card_eq_sum_card_image height Y, Finset.mul_sum]
    exact sum_congr rfl fun i _ => hlev i
  refine ⟨Nat.eq_of_mul_eq_mul_left hq (htot.trans (hXY.symm.trans (hrows b).symm)),
    htot, hlev, ?_⟩
  intro y hy z hz
  obtain ⟨hyY, hyv⟩ := mem_filter.mp hy
  obtain ⟨hzY, hzv⟩ := mem_filter.mp hz
  by_cases he : parent y = parent z
  · have hv : slot y = slot z := hyv.trans ((congrArg pick he).trans hzv.symm)
    apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hq.ne')
    rw [hsame b y hyY z hzY he hv]
    split
    · rw [← Nat.cast_mul, hrows b]
    · rw [mul_zero]
  · have hne : y ≠ z := fun e => he (congrArg parent e)
    rw [hcross b y hyY z hzY he, ite_eq_right hne]

#check @select_square
#print axioms select_square
end PaqBRC.Selector
