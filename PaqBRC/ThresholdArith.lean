module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Threshold arithmetic for note-172 §4

Pure natural-number lemmas used in the case split of the separated-prime
theorem.  No spectral input: these are exactly the arithmetic steps of
note-172 §4 (threshold `r > p^(a-1) * q^(b-1)`, `K = p^a * q^b`).
-/

namespace PaqBRC.ThresholdArith

/-- If `p * q ∣ M` and `r > p^(a-1) * q^(b-1)` with `a, b ≥ 1`, then
`r * M > K = p^a * q^b`.  (note-172 §4, `pq ∣ M` branch: trimming applies.) -/
theorem rM_gt_K_of_pq_dvd {p q r a b M : ℕ} (hp : 0 < p) (hq : 0 < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr : p ^ (a - 1) * q ^ (b - 1) < r) (hM : p * q ∣ M) (hMpos : 0 < M) :
    p ^ a * q ^ b < r * M := by
  obtain ⟨t, ht⟩ := hM
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h] at ht; omega
    · exact h
  have hK : p ^ a * q ^ b = (p * q) * (p ^ (a - 1) * q ^ (b - 1)) := by
    have h1 : p ^ a = p * p ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha]
      rw [pow_succ']
    have h2 : q ^ b = q * q ^ (b - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hb]
      rw [pow_succ']
    rw [h1, h2]; ring
  rw [hK, ht]
  have : (p * q) * (p ^ (a - 1) * q ^ (b - 1)) < (p * q * t) * r := by
    have h3 : p ^ (a - 1) * q ^ (b - 1) < t * r := by
      calc p ^ (a - 1) * q ^ (b - 1) < r := hr
        _ ≤ t * r := Nat.le_mul_of_pos_left r htpos
    calc (p * q) * (p ^ (a - 1) * q ^ (b - 1))
        < (p * q) * (t * r) :=
          Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos hp hq)
      _ = (p * q * t) * r := by ring
  calc (p * q) * (p ^ (a - 1) * q ^ (b - 1)) < (p * q * t) * r := this
    _ = r * (p * q * t) := by ring

/-- If `a, b ≥ 2` then the threshold gives `r > p * q`.
(note-172 §4, `a, b ≥ 2` active-confinement branch.) -/
theorem pq_lt_r_of_two_le {p q r a b : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : p ^ (a - 1) * q ^ (b - 1) < r) : p * q < r := by
  have h1 : p ≤ p ^ (a - 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q ≤ q ^ (b - 1) := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc p * q ≤ p ^ (a - 1) * q ^ (b - 1) := Nat.mul_le_mul h1 h2
    _ < r := hr

/-- If `a, b ≥ 2` then `K = p^a * q^b < r * (r - 1)`.
(note-172 §4: `K < pqr ≤ r(r-1)`.) -/
theorem K_lt_r_mul_r_sub_one {p q r a b : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : p ^ (a - 1) * q ^ (b - 1) < r) :
    p ^ a * q ^ b < r * (r - 1) := by
  have hpq : p * q < r := pq_lt_r_of_two_le hp hq ha hb hr
  have hK : p ^ a * q ^ b = (p * q) * (p ^ (a - 1) * q ^ (b - 1)) := by
    have h1 : p ^ a = p * p ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a)]
      rw [pow_succ']
    have h2 : q ^ b = q * q ^ (b - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [pow_succ']
    rw [h1, h2]; ring
  rw [hK]
  calc (p * q) * (p ^ (a - 1) * q ^ (b - 1))
      < (p * q) * r := Nat.mul_lt_mul_of_pos_left hr (Nat.mul_pos (by omega) (by omega))
    _ ≤ (r - 1) * r := by
        apply Nat.mul_le_mul_right
        omega
    _ = r * (r - 1) := by ring

/-- Fibre-cap arithmetic, `a = 1` branch of note-172 §4:
if `p * q ^ v ∣ M` and `M ≤ p * q ^ min v b` (and `q ≥ 2`, `p ≥ 1`),
then `v ≤ b` and `M = p * q ^ v`. -/
theorem fibre_cap_eq {p q b v M : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hMpos : 0 < M) (hdvd : p * q ^ v ∣ M) (hcap : M ≤ p * q ^ min v b) :
    v ≤ b ∧ M = p * q ^ v := by
  have hdvd' := hdvd
  obtain ⟨t, ht⟩ := hdvd
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at ht; subst ht; simp at hcap
      have : 0 < p * q ^ min v b := Nat.mul_pos hp (pow_pos (show 0 < q by omega) _)
      omega
    · exact h
  have hle : p * q ^ v ≤ p * q ^ min v b := by
    rw [ht] at hcap
    calc p * q ^ v ≤ p * q ^ v * t := Nat.le_mul_of_pos_right _ htpos
      _ ≤ p * q ^ min v b := hcap
  have hvb : v ≤ b := by
    by_contra h
    push_neg at h
    have hmin : min v b = b := min_eq_right (le_of_lt h)
    rw [hmin] at hle
    have : q ^ b < q ^ v := Nat.pow_lt_pow_right hq h
    have : p * q ^ b < p * q ^ v :=
      Nat.mul_lt_mul_of_pos_left this (by omega)
    omega
  refine ⟨hvb, ?_⟩
  have hmin : min v b = v := min_eq_left hvb
  rw [hmin] at hcap
  have : p * q ^ v ≤ M := Nat.le_of_dvd hMpos hdvd'
  omega

/-- Binary `a = 1` fibre-cap arithmetic of note-172 §4:
if `M` is odd, `q ^ v ∣ M`, and `M ≤ 2 * q ^ min v b` with `q` odd,
then `v ≤ b` and `M = q ^ v`. -/
theorem binary_fibre_cap_eq {q b v M : ℕ} (hq : 3 ≤ q) (hqodd : Odd q)
    (hModd : Odd M) (hdvd : q ^ v ∣ M) (hcap : M ≤ 2 * q ^ min v b) :
    v ≤ b ∧ M = q ^ v := by
  have hdvd' := hdvd
  obtain ⟨t, ht⟩ := hdvd
  have htodd : Odd t := by
    rcases Nat.even_or_odd t with h | h
    · exfalso
      have : Even M := by rw [ht]; exact Even.mul_left h _
      exact Nat.not_even_iff_odd.mpr hModd this
    · exact h
  have htpos : 0 < t := htodd.pos
  have hvb : v ≤ b := by
    by_contra h
    push_neg at h
    have hmin : min v b = b := min_eq_right (le_of_lt h)
    rw [hmin] at hcap
    have h1 : q ^ v ≤ M := Nat.le_of_dvd hModd.pos hdvd'
    have h2 : q ^ b * q ≤ q ^ v := by
      calc q ^ b * q = q ^ (b + 1) := by rw [pow_succ]
        _ ≤ q ^ v := Nat.pow_le_pow_right (by omega) h
    have hA : 1 ≤ q ^ b := Nat.one_le_pow b q (by omega)
    nlinarith [hcap, h1, h2, hq, hA, Nat.mul_le_mul_left (q ^ b) (show 3 ≤ q by omega)]
  refine ⟨hvb, ?_⟩
  have hmin : min v b = v := min_eq_left hvb
  rw [hmin, ht] at hcap
  have ht1 : t = 1 := by
    have hqpos : 0 < q ^ v := by positivity
    have : t ≤ 2 := by
      by_contra h
      push_neg at h
      have : 2 * q ^ v < q ^ v * t := by
        have := Nat.mul_lt_mul_of_pos_left h hqpos
        simpa [mul_comm] using this
      omega
    rcases htodd with ⟨k, hk⟩
    omega
  rw [ht, ht1, mul_one]

/-- `p = 2`, `M` odd multiple of `q`, `M ≠ q` implies `M ≥ 3 * q`
(note-172 §4: "Else `M ≥ 3q > pq`"). -/
theorem three_q_le_of_odd_multiple {q M : ℕ} (hq : Odd q) (hM : Odd M)
    (hdvd : q ∣ M) (hne : M ≠ q) : 3 * q ≤ M := by
  obtain ⟨t, ht⟩ := hdvd
  have htodd : Odd t := by
    rcases Nat.even_or_odd t with h | h
    · exfalso
      have : Even M := by rw [ht]; exact Even.mul_left h _
      exact Nat.not_even_iff_odd.mpr hM this
    · exact h
  have ht1 : t ≠ 1 := by
    intro h; apply hne; rw [ht, h, mul_one]
  have ht3 : 3 ≤ t := by
    rcases htodd with ⟨k, hk⟩
    omega
  calc 3 * q ≤ t * q := Nat.mul_le_mul_right q ht3
    _ = M := by rw [ht]; ring

#print axioms rM_gt_K_of_pq_dvd
#print axioms pq_lt_r_of_two_le
#print axioms K_lt_r_mul_r_sub_one
#print axioms fibre_cap_eq
#print axioms binary_fibre_cap_eq
#print axioms three_q_le_of_odd_multiple

end PaqBRC.ThresholdArith
