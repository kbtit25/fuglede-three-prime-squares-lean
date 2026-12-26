module

public import PaqBRC.ResetCharacters
public import PaqBRC.ResetRows

@[expose] public section

namespace PaqBRC.MissingDigit

open CyclicReduction

variable {m n r D : ℕ} [NeZero m] [NeZero n] [NeZero r]

private theorem unit_of_norm_one {a : ℂ} (h : ‖a‖ = 1) : star a * a = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, h]
  simp

private theorem char_norm {k : ℕ} [NeZero k] (a : ZMod k) :
    ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply, Circle.norm_coe]

/-- The arbitrary class resets preserve the off-diagonal Gram of the
original indexed sets before taking images in the smaller group. -/
theorem reset_orthogonal
    (hr : r.Prime) (hc : r.Coprime (m*n))
    {X Y : Finset (Old m n r D)}
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < r, ∀ y ∈ Y, lowDigit y ≠ b)
    (shift : ℕ → ZMod (r^D)) (y z : Y) (hne : y ≠ z) :
    (∑ x : X, star (productChar (rowMap x.val) (colMap shift y.val)) *
      productChar (rowMap x.val) (colMap shift z.val)) = 0 := by
  classical
  let oldP (s : ZMod (r^(D+1))) (u : Y) :=
    ZMod.stdAddChar (s * (lowDigit u.val : ZMod (r^(D+1))))
  let newP (s : ZMod (r^(D+1))) (u : Y) :=
    ZMod.stdAddChar (reduce (m := r^D) (r := r) s * shift (lowDigit u.val))
  let a (s : ZMod (r^(D+1))) := star (oldP s y) * oldP s z
  let b (s : ZMod (r^(D+1))) := star (newP s y) * newP s z
  let base (x : X) := star (productChar (rowMap x.val) (colMap (fun _ => 0) y.val)) *
    productChar (rowMap x.val) (colMap (fun _ => 0) z.val)
  let old (x : X) := star (productChar x.val y.val) * productChar x.val z.val
  let new (x : X) := star (productChar (rowMap x.val) (colMap shift y.val)) *
    productChar (rowMap x.val) (colMap shift z.val)
  have ho (x : X) : old x = base x * a x.val.2.2 := by
    unfold old base a oldP
    rw [oldCharacter_split x.val y.val, oldCharacter_split x.val z.val, star_mul]
    ac_rfl
  have hn (x : X) : new x = base x * b x.val.2.2 := by
    unfold new base b newP
    rw [newCharacter_shift shift x.val y.val, newCharacter_shift shift x.val z.val, star_mul]
    ac_rfl
  change ∑ x, new x = 0
  by_cases he : lowDigit y.val = lowDigit z.val
  · have ha (s : ZMod (r^(D+1))) : a s = 1 := by
      unfold a oldP
      rw [he]
      exact unit_of_norm_one (char_norm _)
    have hb (s : ZMod (r^(D+1))) : b s = 1 := by
      unfold b newP
      rw [he]
      exact unit_of_norm_one (char_norm _)
    have eo := hs.orthogonal y.val y.property z.val z.property
      (fun e => hne (Subtype.ext e))
    have eq (x : X) : new x = old x := by rw [ho, hn, ha, hb]
    simp only [eq, old, Finset.sum_coe_sort X
      (fun x => star (productChar x y.val) * productChar x z.val)]
    exact eo
  · have ha (s : ZMod (r^(D+1))) : star (a s) * a s = 1 := by
      apply unit_of_norm_one
      simp [a, oldP]
    have eq (x : X) :
        new x = old x * (star (a x.val.2.2) * b x.val.2.2) := by
      rw [ho, hn]
      calc
        _ = base x * ((star (a x.val.2.2) * a x.val.2.2) * b x.val.2.2) := by rw [ha, one_mul]
        _ = _ := by ac_rfl
    simp only [eq]
    apply VerticalCuts.kernel_zero_from_exact_heights (fun x : X => x.val.2.2) old
      (fun s => star (a s) * b s)
    intro s
    have hz := exact_height_gram hr hc hs miss y z he s.val
    have hf : (Finset.univ.filter (fun x : X => x.val.2.2 = s)) =
        Finset.univ.filter (fun x : X => x.val.2.2.val = s.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ZMod.val_injective _).eq_iff.symm
    rwa [hf]

/-- #130, genuine-pair part: every independent reset gives a smaller
CRT spectral pair of exactly the same cardinalities. -/
theorem reset_spectral_pair
    (hr : r.Prime) (hc : r.Coprime (m*n))
    {X Y : Finset (Old m n r D)}
    (hs : IsSpectralPair X Y)
    (miss : ∃ b < r, ∀ y ∈ Y, lowDigit y ≠ b)
    (shift : ℕ → ZMod (r^D)) :
    IsSpectralPair (X.image rowMap) (Y.image (colMap shift)) ∧
      (X.image rowMap).card = X.card ∧ (Y.image (colMap shift)).card = Y.card := by
  classical
  have hrI : Set.InjOn rowMap (↑X : Set (Old m n r D)) :=
    ResetRows.row_injective hr hc hs miss
  have hcI : Set.InjOn (colMap shift) (↑Y : Set (Old m n r D)) := by
    intro y hy z hz he
    let y' : Y := ⟨y,hy⟩
    let z' : Y := ⟨z,hz⟩
    letI : Nonempty X := by
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (hs.card_eq ▸ (show 0 < Y.card from
        Finset.card_pos.mpr ⟨y,hy⟩))
      exact ⟨⟨x,hx⟩⟩
    have hi := VerticalCuts.injective_of_orthogonal_phase_columns
      (fun u : Y => colMap shift u.val) (fun x : X => productChar (rowMap x.val))
      (fun x l => unit_of_norm_one (productChar_norm (rowMap x.val) l))
      (fun u v e => reset_orthogonal hr hc hs miss shift u v e)
    exact congrArg Subtype.val (hi (show colMap shift y'.val = colMap shift z'.val from he))
  have hrc := Finset.card_image_of_injOn hrI
  have hcc := Finset.card_image_of_injOn hcI
  refine ⟨⟨hrc.trans (hs.card_eq.trans hcc.symm), ?_⟩, hrc, hcc⟩
  intro y hy z hz he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  unfold Selector.gram
  rw [Finset.sum_image hrI]
  exact (Finset.sum_coe_sort X _).symm.trans
    (reset_orthogonal hr hc hs miss shift ⟨u,hu⟩ ⟨v,hv⟩
      (fun e => he (congrArg (fun a : Y => colMap shift a.val) e)))

#print axioms reset_spectral_pair
#print axioms reset_orthogonal
end PaqBRC.MissingDigit
