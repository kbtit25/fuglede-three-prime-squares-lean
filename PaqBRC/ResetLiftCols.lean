module

public import PaqBRC.ResetGram
public import PaqBRC.ResetOrder
public import PaqBRC.CRTBox

@[expose] public section

namespace PaqBRC.MissingDigit
open CRTBox CyclicReduction
variable {p q r A B D : ℕ} [NeZero p] [NeZero q] [NeZero r]
variable {X Y : Finset (Crt p q r A B (D+1))}

theorem row_zero_lift (inj : Set.InjOn rowMap (↑X : Set (Crt p q r A B (D+1))))
    {i : Fin 3} {k : ℕ} (hd : k ≤ axes A B D i)
    (hz : PureZero (X.image rowMap) i k) : PureZero X i k := by
  rw [pureZero_iff, Finset.sum_image inj] at hz
  rw [pureZero_iff]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro x _
  fin_cases i
  · rfl
  · rfl
  · change k ≤ D at hd
    change ZMod.stdAddChar (x.2.2.val : ZMod (r^k)) =
      ZMod.stdAddChar ((reduce (m:=r^D) (r:=r) x.2.2).val : ZMod (r^k))
    congr 1
    apply ZMod.val_injective
    have he : reduce (m:=r^D) (r:=r) x.2.2 = (x.2.2.val : ZMod (r^D)) := by
      unfold reduce
      conv_lhs => rw [← ZMod.natCast_zmod_val x.2.2]
      exact map_natCast (ZMod.castHom (Nat.dvd_mul_right (r^D) r) (ZMod (r^D))) x.2.2.val
    simp only [he, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r hd)]

theorem reset_lift_cols (hr : r.Prime) (hc : r.Coprime (p^A*q^B))
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < r, ∀ y ∈ Y, lowDigit y ≠ b)
    (supp : ∀ s : ℕ → ZMod (r^D), Support (Y.image (colMap s)) (X.image rowMap)) :
    Support Y X := by
  rw [support_iff]
  intro y hy z hz hne
  let s : ℕ → ZMod (r^D) := fun a => if a = lowDigit y then colBase z - colBase y else 0
  have inj : Set.InjOn (colMap s) (↑Y : Set (Crt p q r A B (D+1))) :=
    Finset.card_image_iff.mp (reset_spectral_pair hr hc hs miss s).2.2
  obtain ⟨i,k,hk,hd,ho,hu⟩ := (support_iff _ _).mp (supp s) _
    (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hz)
    (fun e => hne (inj hy hz e))
  have hi : Set.InjOn rowMap (↑X : Set (Crt p q r A B (D+1))) := ResetRows.row_injective hr hc hs miss
  refine ⟨i,k,hk,?_,?_,row_zero_lift hi hd hu⟩
  · fin_cases i
    · exact hd
    · exact hd
    · exact Nat.le.step (show k ≤ D from hd)
  · fin_cases i
    · exact ho
    · exact ho
    · change addOrderOf (colBase y + s (lowDigit y) - (colBase z + s (lowDigit z))) = r^k at ho
      change addOrderOf (y.2.2-z.2.2) = r^k
      by_cases hl : lowDigit y = lowDigit z
      · rw [hl, add_sub_add_right_eq_sub] at ho
        exact (ResetOrder.vertical_order hr y.2.2 z.2.2 hl).trans ho
      · have eq : colBase y + s (lowDigit y) = colBase z + s (lowDigit z) := by
          simp [s, Ne.symm hl]
        rw [eq, sub_self, addOrderOf_zero] at ho
        exact False.elim ((Nat.one_lt_pow hk.ne' hr.one_lt).ne ho)

#print axioms reset_lift_cols
end PaqBRC.MissingDigit
