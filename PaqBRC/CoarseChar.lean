module

public import PaqBRC.PrimeBudget
public import PaqBRC.HeightSeparation
public import PaqBRC.SpectralPair

@[expose] public section
namespace PaqBRC.CoarseChar
open Finset SupportTiling

theorem coarse {I : Type*} [Fintype I] (r D H : ℕ) [NeZero H] (hr : r.Prime)
    (hc : Nat.Coprime r H) (ω η : ℂ)
    (hw : IsPrimitiveRoot ω (r ^ (D+1))) (he : IsPrimitiveRoot η H)
    (h : I → Fin (r ^ (D+1))) (c : I → IntermediateField.adjoin ℚ {η})
    (hz : ∑ i, (c i : ℂ) * ω ^ (h i).val = 0) (a : ℕ) (ha : a < r^D) :
    (∑ i, if (h i).val % r^D = a then (c i : ℂ) * ω ^ (h i).val else 0) = 0 := by
  classical
  have hp := pow_pos hr.pos D
  have heq := HeightSeparation.equal_top_digit_coefficients r D H hr hc ω η hw he h c hz
  let F (b : ℕ) := ∑ i, if (h i).val = a+r^D*b then (c i : ℂ) else 0
  have hf (b : ℕ) (hb : b ∈ range r) : F b = F 0 := by
    have hv := congrArg (IntermediateField.adjoin ℚ ({η} : Set ℂ)).val
        (heq a b 0 ha (mem_range.mp hb) hr.pos)
    simp only [map_sum, apply_ite, map_zero] at hv
    exact hv
  calc
    _ = ∑ b ∈ range r, F b * ω ^ (a+r^D*b) := by
      simp only [F, sum_mul, ite_mul, zero_mul]
      rw [sum_comm (s := range r)]
      apply sum_congr rfl
      intro i _
      let n := (h i).val
      have hb : n / r^D < r := (Nat.div_lt_iff_lt_mul hp).2 (by
        simpa [pow_succ, Nat.mul_comm] using (h i).isLt)
      have eq (b : ℕ) (e : n = a+r^D*b) : n % r^D = a ∧ n / r^D = b := by
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
          Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add]
        exact ⟨rfl,rfl⟩
      rw [sum_eq_single_of_mem _ (mem_range.mpr hb)]
      · by_cases e : n % r^D = a
        · have t : (h i).val = a + r^D*(n/r^D) := e ▸ (Nat.mod_add_div n _).symm
          rw [ite_eq_left e, ite_eq_left t, ← t]
        · rw [ite_eq_right e, ite_eq_right (fun t => e (eq _ t).1)]
      · exact fun b _ hne => ite_eq_right (fun t => hne (eq b t).2.symm)
    _ = F 0 * ω^a * ∑ b ∈ range r, (ω^(r^D))^b := by
      rw [mul_sum]
      exact sum_congr rfl fun b hb => by rw [hf b hb, pow_add, pow_mul, mul_assoc]
    _ = 0 := by
      have ht : IsPrimitiveRoot (ω^(r^D)) r := hw.pow (pow_pos hr.pos _) (pow_succ r D)
      rw [ht.geom_sum_eq_zero hr.one_lt, mul_zero]

variable {m n r D : ℕ} [NeZero m] [NeZero n] [NeZero r]

theorem prim (k : ℕ) [NeZero k] : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod k)) k := by
  simpa only [ZMod.addOrderOf_one] using stdAddChar_isPrimitiveRoot_addOrder (1 : ZMod k)

theorem memField {H : ℕ} [NeZero H] (hd : m ∣ H) (x : ZMod m) :
    ZMod.stdAddChar x ∈ IntermediateField.adjoin ℚ ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) := by
  have e : ZMod.stdAddChar x ^ H = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd,
      zero_mul, AddChar.map_zero_eq_one]
  obtain ⟨i,_,hi⟩ := (prim H).eq_pow_of_pow_eq_one e
  rw [← hi]
  exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) _

theorem diffPrim (hr : r.Prime) (y z : ZMod (r^(D+1))) (hne : y.val % r ≠ z.val % r) :
    IsPrimitiveRoot (ZMod.stdAddChar (z-y)) (r^(D+1)) := by
  have hc : r.Coprime (z-y).val := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    have hh := ZMod.val_add (z-y) y
    rw [sub_add_cancel] at hh
    apply hne
    rw [hh, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero D)),
      Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
  simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    using (prim (r^(D+1))).pow_of_coprime _ (hc.symm.pow_right (D+1))

theorem restricted_gram (hr : r.Prime) (hc : r.Coprime (m*n))
    (X : Finset (ZMod m × ZMod n × ZMod (r^(D+1))))
    (y z : ZMod m × ZMod n × ZMod (r^(D+1)))
    (hne : y.2.2.val % r ≠ z.2.2.val % r) (hz : Selector.gram productChar X y z = 0)
    (a : ℕ) (ha : a < r^D) :
    Selector.gram productChar (X.filter fun x => x.2.2.val % r^D = a) y z = 0 := by
  let η := ZMod.stdAddChar (1 : ZMod (m*n))
  let ω := ZMod.stdAddChar (z.2.2-y.2.2)
  let h (x : X) : Fin (r^(D+1)) := ⟨x.val.2.2.val, ZMod.val_lt _⟩
  let c (x : X) : IntermediateField.adjoin ℚ {η} :=
    ⟨ZMod.stdAddChar (x.val.1*(z.1-y.1)) * ZMod.stdAddChar (x.val.2.1*(z.2.1-y.2.1)),
      mul_mem (memField (dvd_mul_right m n) _) (memField (dvd_mul_left n m) _)⟩
  have e (x : X) : star (productChar x.val y) * productChar x.val z =
      (c x : ℂ) * ω ^ (h x).val := by
    simp only [productChar, c, h, ω, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val, mul_sub]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj, star_mul, Complex.star_def]
    ring
  unfold Selector.gram at *
  rw [← sum_coe_sort X (fun x => star (productChar x y) * productChar x z)] at hz
  simp only [e] at hz
  rw [sum_filter, ← sum_coe_sort X (fun x => if x.2.2.val % r^D = a then
    star (productChar x y) * productChar x z else 0)]
  simp only [e]
  exact coarse r D (m*n) hr hc ω η (diffPrim hr _ _ hne) (prim _) h c hz a ha

#print axioms restricted_gram
end PaqBRC.CoarseChar
