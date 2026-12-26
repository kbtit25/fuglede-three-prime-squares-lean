module

public import PaqBRC.SupportTiling
public import PaqBRC.CyclicReduction

@[expose] public section
namespace PaqBRC.ResetOrder
open SupportTiling
variable {r D k : ℕ} [NeZero r]

theorem order_power (hr : r.Prime) (x z : ZMod (r^D)) :
    ∃ j ≤ D, addOrderOf (x-z) = r^j := by
  apply (Nat.dvd_prime_pow hr).mp
  simpa using (order_mod x z (Nat.zero_le D)).mpr (by simp [Nat.mod_one])

theorem lift_order (hr : r.Prime) (x z : ZMod (r^(D+1))) (hk : 0 < k) (hd : k ≤ D)
    (h : addOrderOf ((x.val : ZMod (r^D)) - (z.val : ZMod (r^D))) = r^k) :
    addOrderOf (x-z) = r^(k+1) := by
  obtain ⟨j,hj,he⟩ := order_power hr x z
  have test (n : ℕ) (hn : n ≤ D) : k ≤ D-n ↔ j ≤ D+1-n := by
    have t := order_mod (x.val : ZMod (r^D)) (z.val : ZMod (r^D)) hn
    rw [h, Nat.pow_dvd_pow_iff_le_right hr.one_lt, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r hn), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r hn),
      ← order_mod x z (show n ≤ D+1 by omega), he, Nat.pow_dvd_pow_iff_le_right hr.one_lt] at t
    exact t
  have a := test (D-k) (by omega)
  have b := test (D-k+1) (by omega)
  rw [he, show j = k+1 by omega]

theorem vertical_order (hr : r.Prime) (y z : ZMod (r^(D+1))) (hl : y.val % r = z.val % r) :
    addOrderOf (y-z) = addOrderOf (((y.val/r : ℕ) : ZMod (r^D)) - ((z.val/r : ℕ) : ZMod (r^D))) := by
  obtain ⟨j,hj,he⟩ := order_power hr y z
  obtain ⟨i,hi,hf⟩ := order_power hr ((y.val/r : ℕ) : ZMod (r^D)) ((z.val/r : ℕ) : ZMod (r^D))
  have test (n : ℕ) (hn : n ≤ D) : i ≤ D-n ↔ j ≤ D-n := by
    have t := order_mod y z (Nat.succ_le_succ hn)
    rw [he, Nat.pow_dvd_pow_iff_le_right hr.one_lt, Nat.succ_sub_succ_eq_sub, pow_succ' r n,
      Nat.mod_mul, Nat.mod_mul (x := z.val), hl, Nat.add_left_cancel_iff,
      Nat.mul_right_inj (NeZero.ne r)] at t
    have u := order_mod ((y.val/r : ℕ) : ZMod (r^D)) ((z.val/r : ℕ) : ZMod (r^D)) hn
    rw [hf, Nat.pow_dvd_pow_iff_le_right hr.one_lt, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r hn), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow r hn)] at u
    exact u.trans t.symm
  have a := test (D-i) (by omega)
  have b := test (D-j) (by omega)
  rw [he, hf, show j = i by omega]

#print axioms lift_order
#print axioms vertical_order
end PaqBRC.ResetOrder
