module

public import PaqBRC.FourierDuality
public import PaqBRC.PrimeBudget
public import PaqBRC.HeightSeparation

@[expose] public section
namespace PaqBRC.LowClassChar
open SupportTiling
private theorem phase {m : ℕ} [NeZero m] (a b : ZMod m) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar b = ZMod.stdAddChar (b-a) := by
  have eq : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  calc
    _ = star (ZMod.stdAddChar a) * ZMod.stdAddChar (a + (b-a)) := by simp
    _ = _ := by rw [AddChar.map_add_eq_mul, ← mul_assoc, eq, one_mul]

private theorem mem {m H : ℕ} [NeZero m] [NeZero H] {η : ℂ}
    (he : IsPrimitiveRoot η H) (hd : m ∣ H) (a : ZMod m) :
    ZMod.stdAddChar a ∈ IntermediateField.adjoin ℚ {η} := by
  have hz : ZMod.stdAddChar a ^ H = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff H m).mpr hd,
      zero_mul, AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := he.eq_pow_of_pow_eq_one hz
  rw [← hi]
  exact pow_mem (IntermediateField.subset_adjoin ℚ {η} (Set.mem_singleton η)) _

theorem restricted {m n r D : ℕ} [NeZero m] [NeZero n] [NeZero r]
    (hr : r.Prime) (hc : Nat.Coprime r (m*n))
    {X Y : Finset (ZMod m × ZMod n × ZMod (r^(D+1)))}
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < r, ∀ y ∈ Y, y.2.2.val % r ≠ b)
    {x z} (hx : x ∈ X) (hz : z ∈ X)
    (lo : x.2.2.val ≡ z.2.2.val [MOD r^D]) (ne : x.2.2 ≠ z.2.2) (j : ℕ) :
    Selector.gram productChar (Y.filter fun y => y.2.2.val % r = j) x z = 0 := by
  classical
  let d := z.2.2 - x.2.2
  let ω := ZMod.stdAddChar d
  have hw : IsPrimitiveRoot ω r := by
    have hd : r • d = 0 := by
      rw [nsmul_eq_mul, show d = _ from rfl, mul_sub, sub_eq_zero]
      have hh := lo.symm.mul_right' r
      rw [← pow_succ] at hh
      simpa [Nat.cast_mul, mul_comm] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
    have hp : addOrderOf d = r := by
      rcases (Nat.dvd_prime hr).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd) with h|h
      · exact False.elim (ne (sub_eq_zero.mp (show d = 0 by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)))).symm)
      exact h
    exact hp ▸ stdAddChar_isPrimitiveRoot_addOrder d
  let η := ZMod.stdAddChar (1 : ZMod (m*n))
  have he : IsPrimitiveRoot η (m*n) := by
    simpa only [ZMod.addOrderOf_one] using stdAddChar_isPrimitiveRoot_addOrder (1 : ZMod (m*n))
  let K := IntermediateField.adjoin ℚ {η}
  let c : Y → K := fun y => ⟨_, K.mul_mem
    (mem he (dvd_mul_right m n) (y.val.1*z.1-y.val.1*x.1))
    (mem he (dvd_mul_left n m) (y.val.2.1*z.2.1-y.val.2.1*x.2.1))⟩
  let h : Y → Fin (r^(0+1)) := fun y => ⟨y.val.2.2.val % r, by simpa using Nat.mod_lt y.val.2.2.val hr.pos⟩
  have eq (y : Y) : star (productChar y x) * productChar y z =
      (c y : ℂ) * ω ^ (h y).val := by
    have hv : ω ^ (h y).val = ZMod.stdAddChar (y.val.2.2*z.2.2-y.val.2.2*x.2.2) := by
      change ω ^ (y.val.2.2.val % r) = _
      rw [show ∀ a : ℕ, ω ^ (a % r) = ω ^ a by intro a; exact (congrArg (fun b => ω ^ (a % b)) hw.eq_orderOf).trans (pow_mod_orderOf ω a)]
      unfold ω
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, ← mul_sub]
    rw [hv]
    simp only [productChar, c, star_mul, ← phase]
    ring
  have ht := hs.symm.orthogonal x hx z hz (by rintro rfl; exact ne rfl)
  unfold Selector.gram at ht ⊢
  rw [← Finset.sum_coe_sort] at ht
  simp_rw [eq] at ht
  have sep := HeightSeparation.missing_digit_separation r 0 (m*n) hr hc ω η
    (by simpa using hw) he h c (by
      obtain ⟨b,hb,hm⟩ := miss
      intro a ha
      simp at ha
      exact ⟨b,hb,fun i => by simpa [ha,h] using hm i i.property⟩) ht j
  have sc := congrArg (K.val) sep
  rw [map_sum, map_zero] at sc
  rw [Finset.sum_filter, ← Finset.sum_coe_sort]
  simp_rw [eq]
  apply Eq.trans _ ((congrArg (fun a : ℂ => a * ω^j) sc).trans (zero_mul _))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (if (h i).val = j then _ else _) = _
  split
  · rename_i e; rw [e]; rfl
  · rw [map_zero, zero_mul]
#print axioms restricted
end PaqBRC.LowClassChar
