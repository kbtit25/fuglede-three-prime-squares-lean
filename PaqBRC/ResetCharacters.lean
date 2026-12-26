module

public import PaqBRC.MissingDigit
public import PaqBRC.CyclicReduction

@[expose] public section

namespace PaqBRC.MissingDigit

open CyclicReduction

variable {m n r D : ℕ} [NeZero m] [NeZero n] [NeZero r]

abbrev Old (m n r D : ℕ) := ZMod m × ZMod n × ZMod (r^(D+1))
abbrev New (m n r D : ℕ) := ZMod m × ZMod n × ZMod (r^D)

def lowDigit (y : Old m n r D) : ℕ := y.2.2.val % r

def rowMap (x : Old m n r D) : New m n r D :=
  (x.1, x.2.1, reduce (m := r^D) (r := r) x.2.2)

def colBase (y : Old m n r D) : ZMod (r^D) := (y.2.2.val / r : ℕ)

def colMap (shift : ℕ → ZMod (r^D)) (y : Old m n r D) : New m n r D :=
  (y.1, y.2.1, colBase y + shift (lowDigit y))

omit [NeZero m] [NeZero n] in
theorem colBase_val (y : Old m n r D) : (colBase y).val = y.2.2.val / r := by
  apply ZMod.val_natCast_of_lt
  apply (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr
  exact ZMod.val_lt _

omit [NeZero m] [NeZero n] in
theorem splitLabel (y : Old m n r D) :
    y.2.2 = (lowDigit y : ZMod (r^D*r)) + scaled (m := r^D) (r := r) (colBase y) := by
  rw [scaled, colBase_val, ← Nat.cast_mul, ← Nat.cast_add]
  have e : lowDigit y + y.2.2.val / r * r = y.2.2.val := by
    unfold lowDigit
    rw [Nat.mul_comm _ r, Nat.mod_add_div]
  exact (ZMod.natCast_zmod_val y.2.2).symm.trans
    (congrArg (fun a : ℕ => (a : ZMod (r^D*r))) e.symm)

omit [NeZero m] [NeZero n] in
theorem rowMap_height (x d : Old m n r D) (he : x.2.2.val = d.2.2.val) :
    (rowMap x).2.2 = (rowMap d).2.2 := by
  exact congrArg (reduce (m := r^D) (r := r)) (ZMod.val_injective _ he)

theorem oldCharacter_split (x y : Old m n r D) :
    productChar x y =
      productChar (rowMap x) (colMap (fun _ => 0) y) *
        ZMod.stdAddChar (x.2.2 * (lowDigit y : ZMod (r^(D+1)))) := by
  unfold productChar
  rw [show ZMod.stdAddChar (x.2.2 * y.2.2) =
      ZMod.stdAddChar (x.2.2 * (lowDigit y : ZMod (r^(D+1)))) *
        ZMod.stdAddChar (reduce (m := r^D) (r := r) x.2.2 * colBase y) by
    conv_lhs => rw [splitLabel y]
    exact character_split (m := r^D) (r := r) x.2.2 (colBase y) (lowDigit y)]
  change _ = (_ * _ * ZMod.stdAddChar
    (reduce (m := r^D) (r := r) x.2.2 * (colBase y + 0))) * _
  rw [add_zero]
  simp only [rowMap, colMap]
  ring

theorem newCharacter_shift (shift : ℕ → ZMod (r^D)) (x y : Old m n r D) :
    productChar (rowMap x) (colMap shift y) =
      productChar (rowMap x) (colMap (fun _ => 0) y) *
        ZMod.stdAddChar ((rowMap x).2.2 * shift (lowDigit y)) := by
  unfold productChar
  change _ * _ * ZMod.stdAddChar ((rowMap x).2.2 * (colBase y + shift (lowDigit y))) =
    (_ * _ * ZMod.stdAddChar ((rowMap x).2.2 * (colBase y + 0))) * _
  rw [add_zero, mul_add, AddChar.map_add_eq_mul]
  simp only [rowMap, colMap]
  ring

#print axioms oldCharacter_split
#print axioms newCharacter_shift
end PaqBRC.MissingDigit
