module

public import PaqBRC.CRTBox

@[expose] public section

namespace PaqBRC.CRTBox

variable {p q r A B C : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- Actual unique translational tiling of the stated CRT group. -/
def Tiles (X : Finset (Crt p q r A B C)) : Prop :=
  ∃ T : Set (Crt p q r A B C), ∀ z : Crt p q r A B C,
    ∃! a : X × T, a.1.val + a.2.val = z

/-- A reflected-digit complement in the box induces an actual complement
in the CRT product via its additive equivalence. -/
theorem tiles_of_support {X Y : Finset (Crt p q r A B C)}
    (hprime : ∀ i, Nat.Prime (axes p q r i))
    (hinj : Function.Injective (axes p q r))
    (hs : Support X Y) (e : Fin 3 → ℕ)
    (hn : X.card = ∏ i, (axes p q r i)^e i) (hcard : X.card = Y.card) :
    Tiles X := by
  classical
  let E := equiv p q r A B C
  let S := SupportTiling.marks (axes p q r) (axes A B C) (boxImage Y)
  let T : Set (Crt p q r A B C) :=
    {x | SupportTiling.readDigits (axes p q r) (axes A B C) S (E x) = 0}
  have ht := SupportTiling.tiling_of_support_auto (axes p q r) (axes A B C)
    (boxImage Y) (boxImage X) hprime hinj hs e (by simpa using hn) (by simpa using hcard)
  let XE : X ≃ ↑(boxImage X) :=
    { toFun := fun x => ⟨E x, Finset.mem_map.mpr ⟨x, x.property, rfl⟩⟩
      invFun := fun x => ⟨E.symm x, by
        obtain ⟨u, hu, he⟩ := Finset.mem_map.mp x.property
        change E u = x.val at he
        rw [← he, E.symm_apply_apply]
        exact hu⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply x.val) }
  let TE : T ≃ SupportTiling.Complement (axes p q r) (axes A B C) S :=
    { toFun := fun x => ⟨E x, x.property⟩
      invFun := fun x => ⟨E.symm x, by
        change SupportTiling.readDigits (axes p q r) (axes A B C) S (E (E.symm x)) = 0
        rw [E.apply_symm_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply x.val) }
  let W := XE.prodCongr TE
  refine ⟨T, fun z => ?_⟩
  obtain ⟨a, ha, hua⟩ := ht (E z)
  have hW (w : X × T) : (W w).1.val + (W w).2.val = E (w.1.val + w.2.val) :=
    (E.map_add _ _).symm
  refine ⟨W.symm a, E.injective ?_, fun w hw => W.injective ?_⟩
  · rw [← hW, W.apply_symm_apply, ha]
  · rw [W.apply_symm_apply]
    apply hua
    rw [hW, hw]

#print axioms tiles_of_support
end PaqBRC.CRTBox
