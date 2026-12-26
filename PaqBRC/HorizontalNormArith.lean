module

public import Mathlib.Tactic

@[expose] public section

/-!
# Arithmetic core of the horizontal norm (note-172 §1)

The analytic input `N ≤ K * r ^ S(d)` and the trie bound `S(d) ≤ f`
are not formalized here; this file proves the pure arithmetic step
that, when `r * M > K`, forces `S(d) = f` at every depth, which is
what makes the two pure-order lists reflected.
-/

namespace PaqBRC.HorizontalNormArith

/-- If `N = r^f * M ≤ K * r^S`, `S ≤ f`, and `K < r * M` (with `M > 0`),
then `S = f`.  (note-172 §1: `rM > K` forces `S(d) = f` for every `d`.) -/
theorem S_eq_f {r f M K S : ℕ} (hr : 0 < r) (hM : 0 < M)
    (hnorm : r ^ f * M ≤ K * r ^ S) (hS : S ≤ f) (hK : K < r * M) :
    S = f := by
  rcases eq_or_lt_of_le hS with h | h
  · exact h
  · exfalso
    have h1 : r ^ (S + 1) ≤ r ^ f :=
      Nat.pow_le_pow_right hr h
    have h2 : K * r ^ S < r * M * r ^ S :=
      Nat.mul_lt_mul_of_pos_right hK (pow_pos hr S)
    have h3 : r * M * r ^ S = M * r ^ (S + 1) := by
      rw [pow_succ]; ring
    have h4 : M * r ^ (S + 1) ≤ M * r ^ f :=
      Nat.mul_le_mul_left M h1
    have h5 : r ^ f * M = M * r ^ f := by ring
    omega

/-- Endpoint consequence: if `S(d) = f` at `d = 0` and `d = B` in the
form `bX 0 + bY B = f`, `bX B + bY 0 = f` with `bX 0 = bY 0 = 0`,
then both pure lists have size `f`. -/
theorem list_sizes_eq_f {bX bY : ℕ → ℕ} {B f : ℕ}
    (hX0 : bX 0 = 0) (hY0 : bY 0 = 0)
    (h0 : bX 0 + bY B = f) (hB : bX B + bY 0 = f) :
    bX B = f ∧ bY B = f := by
  omega

/-- Reflection from constant `S`: if `bX d + bY (B - d) = f` for all
`d ≤ B`, and the counting functions step by the indicator of the
pure lists, then `d + 1 ∈ I_X ↔ B - d ∈ I_Y`.  Stated with explicit
step hypotheses so it does not presuppose a list representation. -/
theorem reflected_of_S_const {bX bY : ℕ → ℕ} {B f : ℕ}
    {IX IY : ℕ → Prop} [DecidablePred IX] [DecidablePred IY]
    (hS : ∀ d ≤ B, bX d + bY (B - d) = f)
    (hstepX : ∀ d, bX (d + 1) = bX d + if IX (d + 1) then 1 else 0)
    (hstepY : ∀ d, bY (d + 1) = bY d + if IY (d + 1) then 1 else 0)
    {d : ℕ} (hd : d < B) : IX (d + 1) ↔ IY (B - d) := by
  have h1 := hS d (le_of_lt hd)
  have h2 := hS (d + 1) hd
  have hBd : B - d = (B - (d + 1)) + 1 := by omega
  rw [hstepX d] at h2
  have h3 : bY (B - d) = bY (B - (d + 1)) + if IY (B - d) then 1 else 0 := by
    conv_lhs => rw [hBd]
    rw [hstepY (B - (d + 1))]
    have hidx : B - (d + 1) + 1 = B - d := by omega
    rw [hidx]
  have key : (if IX (d + 1) then 1 else 0) = (if IY (B - d) then 1 else 0) := by
    set X := bX d with hXdef
    set Y1 := bY (B - d) with hY1def
    set Y2 := bY (B - (d + 1)) with hY2def
    have hsum : X + Y2 + (if IX (d + 1) then 1 else 0)
        = X + Y2 + (if IY (B - d) then 1 else 0) := by
      calc X + Y2 + (if IX (d + 1) then 1 else 0)
          = (X + (if IX (d + 1) then 1 else 0)) + Y2 := by ring
        _ = f := h2
        _ = X + Y1 := h1.symm
        _ = X + (Y2 + (if IY (B - d) then 1 else 0)) := by rw [h3]
        _ = X + Y2 + (if IY (B - d) then 1 else 0) := by ring
    exact Nat.add_left_cancel hsum
  by_cases hX : IX (d + 1) <;> by_cases hY : IY (B - d) <;>
    simp [hX, hY] at key ⊢

#print axioms S_eq_f
#print axioms list_sizes_eq_f
#print axioms reflected_of_S_const

end PaqBRC.HorizontalNormArith
