module

public import PaqBRC.HeightSeparation
public import PaqBRC.VerticalCuts

@[expose] public section

namespace PaqBRC.CyclicReduction

variable {m r : ℕ} [NeZero m] [NeZero (m*r)]

def reduce (x : ZMod (m*r)) : ZMod m :=
  ZMod.castHom (Nat.dvd_mul_right m r) (ZMod m) x

def scaled (u : ZMod m) : ZMod (m*r) := (u.val : ZMod (m*r)) * r

/-- The actual character on a scaled point factors through the quotient. -/
theorem character_scaled (x : ZMod (m*r)) (u : ZMod m) :
    ZMod.stdAddChar (x * scaled (r := r) u) =
      ZMod.stdAddChar (reduce (m := m) (r := r) x * u) := by
  let f := ZMod.castHom (Nat.dvd_mul_right m r) (ZMod m)
  have hx : reduce (m := m) (r := r) x = (x.val : ZMod m) := by
    change f x = _
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [hx, mul_comm x, mul_comm (x.val : ZMod m)]
  have hs : u * (x.val : ZMod m) = ((u.val * x.val : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hb : scaled (r := r) u * x = ((u.val * r * x.val : ℕ) : ZMod (m*r)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_mul, scaled]
  rw [hs, hb]
  simp only [← Int.cast_natCast (R := ZMod _), ZMod.stdAddChar_coe, Nat.cast_mul]
  congr 1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => NeZero.ne (m*r) (by simp [e]))
  field_simp
  push_cast
  ring

theorem character_split (x : ZMod (m*r)) (u : ZMod m) (i : ℕ) :
    ZMod.stdAddChar (x * ((i : ZMod (m*r)) + scaled (r := r) u)) =
      ZMod.stdAddChar (x * (i : ZMod (m*r))) *
        ZMod.stdAddChar (reduce (m := m) (r := r) x * u) := by
  rw [mul_add, AddChar.map_add_eq_mul, character_scaled]

#print axioms character_scaled
#print axioms character_split
end PaqBRC.CyclicReduction
