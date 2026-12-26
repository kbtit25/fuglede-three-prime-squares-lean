module

public import PaqBRC.PrimeBudget
public import PaqBRC.ResetGram
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PaqBRC.CRTBox

def axes (a b c : ℕ) : Fin 3 → ℕ := ![a,b,c]

instance axesNeZero (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    ∀ i, NeZero (axes p q r i) := by
  intro i
  fin_cases i
  · exact inferInstanceAs (NeZero p)
  · exact inferInstanceAs (NeZero q)
  · exact inferInstanceAs (NeZero r)

abbrev Crt (p q r A B C : ℕ) := ZMod (p^A) × ZMod (q^B) × ZMod (r^C)
abbrev Box (p q r A B C : ℕ) :=
  SupportTiling.Box (axes p q r) (axes A B C)

/-- The concrete product and its indexed digit box have the same additive
coordinates, without any CRT arithmetic or change of labels. -/
def equiv (p q r A B C : ℕ) :
    Crt p q r A B C ≃+ Box p q r A B C where
  toFun x i := Fin.cases x.1 (fun j => Fin.cases x.2.1 (fun k => Fin.cases x.2.2 (fun j0 => j0.elim0) k) j) i
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl

variable {p q r A B C : ℕ}

abbrev boxImage (X : Finset (Crt p q r A B C)) : Finset (Box p q r A B C) :=
  X.map (equiv p q r A B C).toEquiv.toEmbedding

def PureZero [NeZero p] [NeZero q] [NeZero r]
    (Y : Finset (Crt p q r A B C)) (i : Fin 3) (k : ℕ) : Prop :=
  SupportTiling.PureZero (axes p q r) (axes A B C) (boxImage Y) i k

def Support [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Crt p q r A B C)) : Prop :=
  SupportTiling.Support (axes p q r) (axes A B C) (boxImage X) (boxImage Y)

theorem pureZero_iff [NeZero p] [NeZero q] [NeZero r]
    (Y : Finset (Crt p q r A B C)) (i : Fin 3) (k : ℕ) :
    PureZero Y i k ↔ (∑ y ∈ Y,
      ZMod.stdAddChar (((equiv p q r A B C y i).val : ℕ) :
        ZMod ((axes p q r i)^k))) = 0 := by
  simp [PureZero, SupportTiling.PureZero, Finset.sum_map]

theorem support_iff [NeZero p] [NeZero q] [NeZero r]
    (X Y : Finset (Crt p q r A B C)) :
    Support X Y ↔ ∀ x ∈ X, ∀ z ∈ X, x ≠ z → ∃ i, ∃ k : ℕ, 0 < k ∧
      k ≤ axes A B C i ∧ addOrderOf ((equiv p q r A B C x) i -
        (equiv p q r A B C z) i) = (axes p q r i)^k ∧ PureZero Y i k := by
  constructor
  · intro h x hx z hz e
    exact h ⟨_, Finset.mem_map.mpr ⟨x,hx,rfl⟩⟩ ⟨_, Finset.mem_map.mpr ⟨z,hz,rfl⟩⟩
      (fun he => e ((equiv p q r A B C).injective (congrArg Subtype.val he)))
  · intro h x z e
    obtain ⟨u,hu,hu'⟩ := Finset.mem_map.mp x.property
    obtain ⟨v,hv,hv'⟩ := Finset.mem_map.mp z.property
    have euv : u ≠ v := by
      intro ee
      apply e
      apply Subtype.ext
      rw [← hu', ← hv', ee]
    obtain ⟨i,k,hk,hk',ho,hz⟩ := h u hu v hv euv
    refine ⟨i,k,hk,hk',?_ ,hz⟩
    rw [← hu', ← hv']
    exact ho

#print axioms support_iff
end PaqBRC.CRTBox
