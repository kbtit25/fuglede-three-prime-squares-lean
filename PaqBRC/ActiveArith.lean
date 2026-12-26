module

public import Mathlib.Tactic

@[expose] public section

/-!
# Active-stage arithmetic for Proposition `active` (threshold.tex)

Pure arithmetic / divisibility skeleton of the proof of Proposition `active`
in `fuglede_draft_1219/threshold.tex`: uniform exact `r` marginals of mass
`M`, per-child projection rank `M`, shared rank `h`, private rank `M - h`
divisible by `r`.  No spectral input is formalised here; each lemma below is
exactly one arithmetic step of that proof, with the interface to the
manuscript noted in its docstring.
-/

namespace PaqBRC.ActiveArith

/-- Manuscript step 1: "the private rank `M - h` is divisible by `r` …
This already proves the case `M < r`."
A multiple of `r` strictly below `r` is zero, so there is no private part:
`M = h`.  (Natural subtraction, with `h ≤ M`.) -/
theorem eq_of_dvd_sub_of_lt {r M h : ℕ} (hdvd : r ∣ M - h) (hhM : h ≤ M)
    (hMr : M < r) : M = h := by
  obtain ⟨t, ht⟩ := hdvd
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · rw [ht0, mul_zero] at ht
    omega
  · have hle : r ≤ r * t := Nat.le_mul_of_pos_right r htpos
    omega

/-- Manuscript step 3 (final sentence): "`M ≤ K`; if `M ≥ r` and
`K < r(r-1)` the strict squared inequality follows immediately."
Indeed `K - M ≤ K < r(r-1)`, so `(K-M)^2 < r^2 (r-1)^2 ≤ M r (r-1)^2`
using `r ≤ M`.  Checked at the boundary: for `r ≤ 2` the hypotheses are
inconsistent (`r = 1` forces `K < 0`; `r = 2` forces `2 ≤ M ≤ K < 2`), and
for `r ≥ 3` the estimate above is strict as stated — no correction needed.
Natural subtraction is safe since `M ≤ K`, and `r - 1` is safe since
`1 ≤ r`; the proof goes through `ℤ`. -/
theorem sq_sub_lt_of_lt_mul_pred {K M r : ℕ} (hK : K < r * (r - 1))
    (hMK : M ≤ K) (hrM : r ≤ M) (hr : 1 ≤ r) :
    (K - M) ^ 2 < M * r * (r - 1) ^ 2 := by
  have hr2 : 2 ≤ r := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      simp at hK
    · exact h
  have hcast : ((K - M : ℕ) : ℤ) = (K : ℤ) - M := Nat.cast_sub hMK
  have hcast' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hK' : (K : ℤ) < r * (r - 1) := by
    have := hK
    rw [← Nat.cast_lt (α := ℤ)] at this
    push_cast [Nat.cast_sub hr] at this
    linarith
  have hMK' : (M : ℤ) ≤ K := by exact_mod_cast hMK
  have hrM' : (r : ℤ) ≤ M := by exact_mod_cast hrM
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr2
  suffices h : ((K : ℤ) - M) ^ 2 < M * r * (r - 1) ^ 2 by
    rw [← Nat.cast_lt (α := ℤ)]
    push_cast [hcast, hcast']
    exact h
  nlinarith [sq_nonneg ((r : ℤ) - 1), sq_pos_of_pos (show (0 : ℤ) < r by linarith),
    mul_pos (show (0 : ℤ) < r by linarith) (show (0 : ℤ) < r - 1 by linarith),
    mul_le_mul_of_nonneg_right hrM' (sq_nonneg ((r : ℤ) - 1)),
    mul_lt_mul_of_pos_right hK' (mul_pos (show (0 : ℤ) < r by linarith) (show (0 : ℤ) < r - 1 by linarith))]

/-- Manuscript step 2 (confinement counting core), real-number form.
Interface with threshold.tex: `u = S_X / (r * A₀)`, `v = S_Y / (r * D₀)`
are the normalised confined-address counts, hence `0 ≤ u`, `0 ≤ v`;
`uv ≥ M * (M - h)` is the trace-of-product-of-complements inequality;
`M - h ≥ r` is "if a private component survives" (private rank divisible
by `r` and positive); `M + (r-1) * u ≤ K` and `M + (r-1) * v ≤ K` say the
distinct horizontal counts `M + (r-1)u`, `M + (r-1)v` do not exceed
`K = |H|`.  Conclusion: `(K-M)^2 ≥ M * r * (r-1)^2`, contradicting the
hypothesis `(K-M)^2 < M * r * (r-1)^2` of Proposition `active`.
Proof: `(r-1)u, (r-1)v ∈ [0, K-M]`, so `(r-1)^2 * uv ≤ (K-M)^2`, while
`uv ≥ M(M-h) ≥ M r`. -/
theorem sq_sub_ge_of_confinement {K M r h u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : 0 ≤ M) (hr : 1 ≤ r)
    (huv : M * (M - h) ≤ u * v) (hpriv : r ≤ M - h)
    (hcountX : M + (r - 1) * u ≤ K) (hcountY : M + (r - 1) * v ≤ K) :
    M * r * (r - 1) ^ 2 ≤ (K - M) ^ 2 := by
  have hr1 : (0 : ℝ) ≤ r - 1 := by linarith
  have hXu : (r - 1) * u ≤ K - M := by linarith
  have hYv : (r - 1) * v ≤ K - M := by linarith
  have hXu0 : 0 ≤ (r - 1) * u := mul_nonneg hr1 hu
  have hYv0 : 0 ≤ (r - 1) * v := mul_nonneg hr1 hv
  have hKM : 0 ≤ K - M := le_trans hXu0 hXu
  have hprod : ((r - 1) * u) * ((r - 1) * v) ≤ (K - M) * (K - M) :=
    mul_le_mul hXu hYv hYv0 hKM
  have huv' : M * r ≤ u * v :=
    le_trans (mul_le_mul_of_nonneg_left hpriv hM) huv
  nlinarith [mul_le_mul_of_nonneg_right huv' (sq_nonneg (r - 1))]

end PaqBRC.ActiveArith

#print axioms PaqBRC.ActiveArith.eq_of_dvd_sub_of_lt
#print axioms PaqBRC.ActiveArith.sq_sub_lt_of_lt_mul_pred
#print axioms PaqBRC.ActiveArith.sq_sub_ge_of_confinement
