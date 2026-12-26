module

public import PaqBRC.CyclicReduction
public import PaqBRC.LowClassChar

@[expose] public section
namespace PaqBRC.ResetRows
open CyclicReduction
private theorem phase {m : ℕ} [NeZero m] (a b : ZMod m) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar b = ZMod.stdAddChar (b-a) := by
  have eq : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  calc
    _ = star (ZMod.stdAddChar a) * ZMod.stdAddChar (a + (b-a)) := by simp
    _ = _ := by rw [AddChar.map_add_eq_mul, ← mul_assoc, eq, one_mul]

theorem row_injective {m n r D : ℕ} [NeZero m] [NeZero n] [NeZero r]
    (hr : r.Prime) (hc : Nat.Coprime r (m*n))
    {X Y : Finset (ZMod m × ZMod n × ZMod (r^(D+1)))}
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < r, ∀ y ∈ Y, y.2.2.val % r ≠ b) :
    Set.InjOn (fun x : ZMod m × ZMod n × ZMod (r^(D+1)) =>
      (x.1,x.2.1,reduce (m:=r^D) (r:=r) x.2.2)) ↑X := by
  intro x hx z hz eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨h₁,h₂,h₃⟩ := eq
  refine Prod.ext h₁ (Prod.ext h₂ ?_)
  by_contra ne
  have val (a : ZMod (r^D*r)) : reduce (m:=r^D) (r:=r) a = (a.val : ZMod (r^D)) := by
    unfold reduce
    conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
  have lo : x.2.2.val ≡ z.2.2.val [MOD r^D] := (ZMod.natCast_eq_natCast_iff _ _ _).mp ((val x.2.2).symm.trans (h₃.trans (val z.2.2)))
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (hs.card_eq ▸ Finset.card_pos.mpr ⟨x,hx⟩ : 0 < Y.card)
  let j := w.2.2.val % r
  let F := Y.filter fun y => y.2.2.val % r = j
  have pos : 0 < F.card := Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
  have gram := LowClassChar.restricted hr hc hs miss hx hz lo ne j
  let d := z.2.2 - x.2.2
  have hd : r • d = 0 := by
    rw [nsmul_eq_mul, show d = _ from rfl, mul_sub, sub_eq_zero]
    have hh := lo.symm.mul_right' r
    rw [← pow_succ] at hh
    simpa [Nat.cast_mul, mul_comm] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  have const : Selector.gram productChar F x z = ∑ _y ∈ F, ZMod.stdAddChar (j • d) := by
    apply Finset.sum_congr rfl
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    have he : j • d = y.2.2*z.2.2-y.2.2*x.2.2 := by
      rw [← h, ← mul_sub]
      change _ = y.2.2 * d
      conv_rhs => rw [← ZMod.natCast_zmod_val y.2.2, ← nsmul_eq_mul, ← Nat.mod_add_div y.2.2.val r]
      rw [add_smul, mul_comm r, mul_smul, hd, smul_zero, add_zero]
    rw [he]
    simp only [productChar, star_mul, h₁,h₂]
    have unit {k : ℕ} [NeZero k] (a : ZMod k) :
        star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
      rw [phase, sub_self, AddChar.map_zero_eq_one]
    rw [← phase]
    calc
      _ = (star (ZMod.stdAddChar (y.1*z.1)) * ZMod.stdAddChar (y.1*z.1)) *
          (star (ZMod.stdAddChar (y.2.1*z.2.1)) * ZMod.stdAddChar (y.2.1*z.2.1)) *
          (star (ZMod.stdAddChar (y.2.2*x.2.2)) * ZMod.stdAddChar (y.2.2*z.2.2)) := by ring
      _ = _ := by rw [unit, unit, one_mul, one_mul]
  rw [Finset.sum_const, nsmul_eq_mul] at const
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') (by
    simp [ZMod.stdAddChar_apply])) (const.symm.trans gram)
#print axioms row_injective
end PaqBRC.ResetRows
