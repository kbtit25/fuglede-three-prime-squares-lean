module

public import PaqBRC.DeleteSupply
public import PaqBRC.PureListReflection
public import PaqBRC.ActiveArith
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# F2: recursion, carry interface, and common/private (CP) active selection

Paper sources: note-168 §8 (exact paired local rectangles, common/private
decomposition, genuine active selection), note-169 §§3–4 (active middle
selection from common rays, sparse singleton budgets), note-172 §2
(inactive deletion iterated to `B = f`, terminal active criterion) and
§4 (strict bound eliminates the private block, giving a genuine
lower-dimensional spectral pair), `threshold.tex` Proposition `active`.

## Inputs (already proved elsewhere, used as black boxes)

* `PureListReflection.reflected_of_mul_gt`: in the branch `r * M > K`
  (`m * n < r * M`) the pure lists have size `f = v_r(N)` and are exactly
  reflected; recomputed at every genuine pair below.
* `DeleteSupply.delete_spectral_pair_of_criterion`: one true reflected
  deletion from the original pair plus note-168 §3 criterion (ii)
  (`ChildDivisible`) on both shores.
* `InactiveCarry.tiles_of_canonical_recursion` /
  `shifted_spectral_pair_of_zero_families`: shifted variants are genuine
  spectral pairs; a common canonical complement lifts by the
  target-dependent carry.
* `ActiveArith`: the arithmetic skeleton of Proposition `active`.

## What is proved here

1. **CP algebra core** (§1).  For a common/private decomposition
   `E, F_t` (mutually orthogonal idempotents, `t ∈ Fin r`), the dephased
   Gram `G = r • E + ∑ t, F t` of note-168 §8 satisfies
   `G * E = r • E` (shared singular value squared `= r`),
   `G * F t = F t` (private singular value squared `= 1`),
   `G * G = r^2 • E + ∑ t, F t`, and the trace identity.
   A strict operator bound `‖G v‖ ≤ c ‖v‖` with `c < r` forces `E = 0`
   (this is the exact point where note-172 §2's `‖K_local‖² ≤ K/M < r`
   kills the shared block); a Hermitian idempotent of trace `0` is `0`
   (the point where a vanishing private rank kills each `F t`).
   The construction of `E, F_t` from an actual rectangle, and the norm
   bound for the actual dephased matrix, are **not** reproved here.
2. **Private elimination arithmetic** (§2): Proposition `active`'s two
   alternatives (`M < r`, or the confinement inequality, in particular
   `K < r(r-1)`) force the private rank `M - h` to be `0`, via
   `ActiveArith`.  The confinement inputs `u, v` are explicit hypotheses.
3. **Inactive iteration to `B = f`** (§3): strong induction on the excess
   `E - f`.  Each round recomputes the pure lists by
   `reflected_of_mul_gt`, picks a missing reflected order, and deletes
   one digit by `delete_spectral_pair_of_criterion`; cardinality, `f`,
   `M` and the branch inequality are unchanged, the ambient exponent
   drops by one.  The one conditional input is
   `DeleteCriterionSupply`: criterion (ii) at the missing digit on both
   shores.  In note-172 §2 this is supplied by the CP shared-block
   vanishing (`E = 0` ⇒ child subtotals vanish ⇒ divisible); that
   implication for the actual rectangle is the precise remaining gap,
   **not** assumed away anywhere else.  Termination measure for the
   combined inactive/active recursion is the lexicographic pair
   `(N, E)` (inactive: `N` fixed, `E - 1`; active: `N / r`, `E - 1`),
   with the explicit well-founded measure `N * (E + 1)`.
4. **Real active selectors** (§4): whole-child selectors
   `activeSelect` (one actual child per actual parent, on the original
   points — no abstract column basis), their cardinality
   `r * card = N` under equal child slots, injectivity of digit
   deletion on a selector, and the deleted selector pair is a genuine
   spectral pair of size `N / r` under the explicit deleted-Gram
   interface that the no-private CP conclusion must supply.
5. **Recursion instance for `InactiveCarry`** (§5): `hbudget` is
   *derived* (variant pure-list size `= f` by `reflected_of_mul_gt`
   applied to the variant pair), `hinj` is derived, and `F`/`hcanon`
   are constructed from a lower-exponent canonical-family supply
   (the induction hypothesis at the same `N`, smaller exponent:
   canonical complement depending only on the pure list, uniformly
   over mates).  Compatibility: the lifted complement
   `F (forcedMarks d X B)` depends only on `X, d, F`, not on which
   spectral mate supplied `hcanon` — proved as a separate statement;
   the supply itself (common-family assertion, note-172 §3) remains
   the labelled gap.  Positive/negative acceptance examples are
   re-called verbatim.

## Next station

Supply `DeleteCriterionSupply` from the actual rectangle CP
decomposition plus the horizontal norm bound (shared `E = 0`), supply
the deleted-Gram interface of §4 from no-private CP, and prove the
canonical-family supply by the `(N, E)` lexicographic induction
(terminal two-primary rigidity).  Until then the top-level threshold
theorem is **not** proved and nothing here is labelled as such.
-/

namespace PaqBRC.ActiveRecursion

open Finset Matrix
open scoped Matrix ComplexOrder

/-! ## 1. Common/private projection algebra (note-168 §8) -/

/-- A common/private decomposition of a dephased child Gram family:
one shared projection `E` and private projections `F t`, `t ∈ Fin r`,
pairwise orthogonal idempotents.  In note-168 §8 these are the range
projectors of the dephased column-tag isometries: `E` is the identical
shared range, `F t` is private to tag `t` (and block-diagonal in the
row digit).  Constructing this from an actual rectangle is upstream;
everything in this section is the algebra that decomposition satisfies. -/
structure CPDecomp (r : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  E : Matrix ι ι ℂ
  F : Fin r → Matrix ι ι ℂ
  hE : E * E = E
  hF : ∀ t, F t * F t = F t
  hEF : ∀ t, E * F t = 0
  hFE : ∀ t, F t * E = 0
  hFF : ∀ s t, s ≠ t → F s * F t = 0

namespace CPDecomp

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CPDecomp r ι)

/-- The dephased Gram `K K* = r • E + ∑ t, F t` of note-168 §8. -/
noncomputable def gram : Matrix ι ι ℂ :=
  (r : ℂ) • C.E + ∑ t, C.F t

/-- Shared eigenvalue: `G * E = r • E` (shared singular value `√r`). -/
theorem gram_mul_E : C.gram * C.E = (r : ℂ) • C.E := by
  unfold gram
  rw [add_mul, Finset.sum_mul]
  simp [C.hE, C.hFE, smul_mul_assoc]

/-- Private eigenvalue: `G * F t = F t` (private singular value `1`). -/
theorem gram_mul_F (t : Fin r) : C.gram * C.F t = C.F t := by
  unfold gram
  rw [add_mul, Finset.sum_mul, smul_mul_assoc, C.hEF t, smul_zero, zero_add]
  rw [Finset.sum_eq_single t]
  · exact C.hF t
  · intro s _ hst
    exact C.hFF s t hst
  · simp

/-- `G² = r² • E + ∑ t, F t`: the squared singular values are `r²` on
the shared range (for `G = K K*` itself the eigenvalue is `r`) and `1`
on each private range. -/
theorem gram_mul_gram :
    C.gram * C.gram = ((r : ℂ) ^ 2) • C.E + ∑ t, C.F t := by
  calc C.gram * C.gram
      = C.gram * ((r : ℂ) • C.E) + ∑ t, C.gram * C.F t := by
        rw [show C.gram = (r : ℂ) • C.E + ∑ t, C.F t from rfl,
          mul_add, Finset.mul_sum]
    _ = ((r : ℂ) ^ 2) • C.E + ∑ t, C.F t := by
        congr 1
        · rw [mul_smul_comm, C.gram_mul_E, smul_smul]
          ring_nf
        · apply Finset.sum_congr rfl
          intro t _
          exact C.gram_mul_F t

/-- Trace of the dephased Gram: `tr G = r * tr E + ∑ t, tr (F t)`.
With `tr E = D` the shared rank and equal private traces this is the
rank bookkeeping `R = r * D + ∑ e_t` of note-168 §8. -/
theorem trace_gram :
    C.gram.trace = (r : ℂ) * C.E.trace + ∑ t, (C.F t).trace := by
  unfold gram
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  simp [smul_eq_mul]

/-- **Strict norm bound kills the shared block.**  If every vector
satisfies `‖G v‖ ≤ c * ‖v‖` with `c < r`, then `E = 0`.  This is the
algebraic content of note-172 §2: `‖K_local‖² ≤ K / M < r` leaves no
shared range, so the inactive cut has no defect.  The bound for the
actual dephased matrix is upstream input, stated here as `hbound`. -/
theorem E_eq_zero_of_norm_lt {c : ℝ} (hc : c < r)
    (hbound : ∀ v : ι → ℂ, ‖C.gram.mulVec v‖ ≤ c * ‖v‖) :
    C.E = 0 := by
  by_contra hE0
  obtain ⟨i, j, hij⟩ : ∃ i j, C.E i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hE0 (Matrix.ext fun i j => by simpa using h i j)
  classical
  set w : ι → ℂ := C.E.mulVec (Pi.single j 1) with hw
  have hwne : w ≠ 0 := by
    intro hzero
    apply hij
    have := congrFun hzero i
    simpa [hw, Matrix.mulVec_single_one] using this
  have hGw : C.gram.mulVec w = (r : ℂ) • w := by
    rw [hw, Matrix.mulVec_mulVec, C.gram_mul_E, Matrix.smul_mulVec]
  have hnorm : ‖C.gram.mulVec w‖ = (r : ℝ) * ‖w‖ := by
    rw [hGw, norm_smul]
    simp
  have hle := hbound w
  rw [hnorm] at hle
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have : (r : ℝ) ≤ c := le_of_mul_le_mul_right hle hwpos
  linarith

/-- A Hermitian idempotent of trace zero vanishes.  Applied to a
private block `F t`: vanishing private rank (trace) gives `F t = 0`,
not merely a rank estimate — the step from Proposition `active`'s
arithmetic to an actual whole-child selector. -/
theorem eq_zero_of_hermitian_idempotent_trace_zero
    {A : Matrix ι ι ℂ} (hA : Aᴴ = A) (hidem : A * A = A)
    (htrace : A.trace = 0) : A = 0 := by
  have h : (Aᴴ * A).trace = 0 := by rw [hA, hidem]; exact htrace
  rw [← Matrix.star_vec_dotProduct_vec, dotProduct_star_self_eq_zero,
    Matrix.vec_eq_zero_iff] at h
  exact h

/-- Private blocks vanish once their traces (private ranks) vanish. -/
theorem F_eq_zero_of_trace_zero (t : Fin r)
    (hHerm : (C.F t)ᴴ = C.F t) (htrace : (C.F t).trace = 0) :
    C.F t = 0 :=
  eq_zero_of_hermitian_idempotent_trace_zero hHerm (C.hF t) htrace

/-- The shared block vanishes once its trace (shared rank) vanishes. -/
theorem E_eq_zero_of_trace_zero
    (hHerm : C.Eᴴ = C.E) (htrace : C.E.trace = 0) :
    C.E = 0 :=
  eq_zero_of_hermitian_idempotent_trace_zero hHerm C.hE htrace

/-- Defect eigenvalues: if `P` is the paired row projection of
note-168 §8 (`P = ∑ t, D^t E D^{-t} + ∑ t, F t`), range inclusion
gives `P * E = E` and `P * F t = F t`; hence the defect `G - P` has
eigenvalue `r - 1` on the shared range and `0` on private ranges
(the `r - 1` / `-1` defect spectrum there is on the two shores). -/
theorem defect_mul_E {P : Matrix ι ι ℂ} (hPE : P * C.E = C.E) :
    (C.gram - P) * C.E = ((r : ℂ) - 1) • C.E := by
  rw [sub_mul, C.gram_mul_E, hPE, sub_smul, one_smul]

theorem defect_mul_F {P : Matrix ι ι ℂ} (t : Fin r)
    (hPF : P * C.F t = C.F t) :
    (C.gram - P) * C.F t = 0 := by
  rw [sub_mul, C.gram_mul_F t, hPF, sub_self]

end CPDecomp

/-! ## 2. Private elimination: Proposition `active` arithmetic

Uniform exact `r` marginals of mass `M`, per-child rank `M`, shared
rank `h`, private rank `M - h` divisible by `r` (equal private traces
in each physical tag).  Both alternatives of Proposition `active`
force `M - h = 0`.  The confinement quantities `u, v` (normalised
confined-address counts) and their inequalities are explicit inputs;
deriving them from the actual rectangle is upstream (note-172 §2,
`threshold.tex` proof of Proposition `active`). -/

/-- If the private rank is positive and divisible by `r`, it is `≥ r`. -/
theorem private_ge_of_pos {r M h : ℕ} (hdvd : r ∣ M - h) (hpos : 0 < M - h) :
    r ≤ M - h := by
  obtain ⟨t, ht⟩ := hdvd
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp at ht
    omega
  · rw [ht]
    exact Nat.le_mul_of_pos_right r htpos

/-- **No private part, `M < r` alternative** (directly `ActiveArith`). -/
theorem no_private_of_M_lt_r {r M h : ℕ} (hdvd : r ∣ M - h) (hhM : h ≤ M)
    (hMr : M < r) : M - h = 0 := by
  have := ActiveArith.eq_of_dvd_sub_of_lt hdvd hhM hMr
  omega

/-- **No private part, confinement alternative**: under
`(K - M)^2 < M * r * (r - 1)^2` (in particular when `K < r * (r - 1)`
and `M ≤ K`, by `ActiveArith.sq_sub_lt_of_lt_mul_pred`) together with
the confinement counting inputs, a surviving private component would
force the reverse inequality (`ActiveArith.sq_sub_ge_of_confinement`),
so `M - h = 0`.  This is the strict-bound elimination of the private
block in note-172 §4: what remains is purely shared, hence the
whole-child selectors of §4 below are genuine. -/
theorem no_private_of_confinement {r M h K : ℕ} {u v : ℝ}
    (hdvd : r ∣ M - h) (hhM : h ≤ M)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : (M : ℝ) * (M - h) ≤ u * v)
    (hcountX : (M : ℝ) + (r - 1) * u ≤ K)
    (hcountY : (M : ℝ) + (r - 1) * v ≤ K)
    (hstrict : (K - M) ^ 2 < M * r * (r - 1) ^ 2) :
    M - h = 0 := by
  by_contra hne
  have hpos : 0 < M - h := Nat.pos_of_ne_zero hne
  have hge : r ≤ M - h := private_ge_of_pos hdvd hpos
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos'
    · simp at hdvd
      omega
    · exact hpos'
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := by omega
    exact_mod_cast this
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hgeR : (r : ℝ) ≤ (M : ℝ) - h := by
    have hcast : ((M - h : ℕ) : ℝ) = (M : ℝ) - h :=
      Nat.cast_sub hhM
    have := (Nat.cast_le (α := ℝ)).mpr hge
    rwa [hcast] at this
  have hrev := ActiveArith.sq_sub_ge_of_confinement hu hv hM0 hr1 huv hgeR
    hcountX hcountY
  have hstrictR : ((K : ℝ) - M) ^ 2 < M * r * (r - 1) ^ 2 := by
    have h1 : (((K - M) ^ 2 : ℕ) : ℝ) < ((M * r * (r - 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hstrict
    by_cases hKM : M ≤ K
    · push_cast [Nat.cast_sub hKM] at h1
      rw [show ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 from by
        rw [Nat.cast_sub (show 1 ≤ r by omega)]; simp] at h1
      exact h1
    · -- `K < M`: then `(K - M)^2 = 0` in `ℕ` but the real square is
      -- still controlled by the counting inputs, which force `M ≤ K`
      -- unless `r = 1`, excluded since `r ≤ M - h ≤ M` and `hstrict`
      -- with `K < M` gives `0 < M * r * (r-1)^2`, so `r ≥ 2` and then
      -- `hcountX` with `u ≥ 0` gives `M ≤ K`, contradiction.
      exfalso
      have hr2 : 2 ≤ r := by
        by_contra hlt
        interval_cases r <;> simp at hstrict
      have hr1' : (1 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      have hMK : (M : ℝ) ≤ K := by
        have h1' : (0 : ℝ) ≤ ((r : ℝ) - 1) * u :=
          mul_nonneg (by linarith) hu
        linarith
      have : M ≤ K := by exact_mod_cast hMK
      omega
  linarith

/-- Corollary in the form used at the threshold: `K < r * (r - 1)`
(note-172 §4, `a, b ≥ 2` case) eliminates the private block. -/
theorem no_private_of_K_lt {r M h K : ℕ} {u v : ℝ}
    (hdvd : r ∣ M - h) (hhM : h ≤ M) (hMK : M ≤ K) (hr1 : 1 ≤ r)
    (hK : K < r * (r - 1))
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : (M : ℝ) * (M - h) ≤ u * v)
    (hcountX : (M : ℝ) + (r - 1) * u ≤ K)
    (hcountY : (M : ℝ) + (r - 1) * v ≤ K) :
    M - h = 0 := by
  rcases Nat.lt_or_ge M r with hMr | hrM
  · exact no_private_of_M_lt_r hdvd hhM hMr
  · exact no_private_of_confinement hdvd hhM hu hv huv hcountX hcountY
      (ActiveArith.sq_sub_lt_of_lt_mul_pred hK hMK hrM hr1)


/-! ## 3. Inactive iteration to `B = f` (note-172 §2)

Termination, stated once for the whole recursion: the lexicographic
pair `(N, E)` (point count, ambient `r`-exponent).  An inactive
deletion keeps `N` and sends `E ↦ E - 1`; an active selection sends
`N ↦ N / r` and `E ↦ E - 1`.  Both strictly decrease the explicit
measure `N * (E + 1)`, so the combined recursion is well-founded.
Within the inactive phase alone the measure is the excess `E - f`,
which is what the induction below uses; `f = v_r(N)`, `M = N / r^f`
and the branch inequality `m * n < r * M` are invariant because `N`
is. -/

/-- Lexicographic decrease `(N', E') <lex (N, E)`. -/
def LexLt (N' E' N E : ℕ) : Prop :=
  N' < N ∨ (N' = N ∧ E' < E)

/-- Inactive step: same point count, exponent drops by one. -/
theorem lexLt_inactive {N E : ℕ} (hE : 0 < E) : LexLt N (E - 1) N E :=
  Or.inr ⟨rfl, by omega⟩

/-- Active step: point count divided by `r ≥ 2`, exponent drops. -/
theorem lexLt_active {r N E : ℕ} (hr : 2 ≤ r) (hN : r ∣ N) (hNpos : 0 < N) :
    LexLt (N / r) (E - 1) N E := by
  left
  obtain ⟨t, rfl⟩ := hN
  rw [Nat.mul_div_cancel_left t (by omega : 0 < r)]
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at hNpos
    · exact ht
  nlinarith

/-- The explicit well-founded measure `N * (E + 1)` strictly decreases
along any lexicographic step with `N > 0` in the inactive case and
unconditionally in the active case `N' < N`. -/
theorem measure_lt_of_lexLt {N' E' N E : ℕ} (h : LexLt N' E' N E)
    (hN : 0 < N) (hE' : E' ≤ E) :
    N' * (E' + 1) < N * (E + 1) := by
  rcases h with hlt | ⟨rfl, hlt⟩
  · calc N' * (E' + 1) ≤ N' * (E + 1) :=
        Nat.mul_le_mul_left N' (by omega)
      _ < N * (E + 1) :=
        (Nat.mul_lt_mul_right (by omega)).mpr hlt
  · exact (Nat.mul_lt_mul_left hN).mpr (by omega)

/-- `f = v_r(N)` from `N = r^f * M`, `r ∤ M`. -/
theorem padicValNat_eq_of_card_eq {r f M N : ℕ} (hr : r.Prime)
    (hN : N = r ^ f * M) (hM : ¬ r ∣ M) :
    padicValNat r N = f := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · exact absurd (dvd_zero r) hM
    · exact hpos
  letI : Fact r.Prime := ⟨hr⟩
  rw [hN, padicValNat.mul (pow_ne_zero f hr.ne_zero) hMpos.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hM, add_zero]

/-- If the pure list at depth `E` has size `f < E`, some order in
`[1, E]` is missing: the digit to delete. -/
theorem exists_not_pureMark_of_pureCount_lt {m n r E f : ℕ}
    [NeZero m] [NeZero n] [NeZero r]
    {Z : Finset (PrefixRankNorm.G m n r E)}
    (h : PrefixRankNorm.pureCount Z E = f) (hfE : f < E) :
    ∃ s, 1 ≤ s ∧ s ≤ E ∧ ¬ PrefixRankNorm.PureMark Z s := by
  by_contra hcon
  push_neg at hcon
  have hmarks : PrefixRankNorm.pureMarks Z E = Finset.Icc 1 E := by
    ext s
    rw [PrefixRankNorm.mem_pureMarks]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    · intro hs
      rw [Finset.mem_Icc] at hs
      exact ⟨hs, hcon s hs.1 hs.2⟩
  have : PrefixRankNorm.pureCount Z E = E := by
    unfold PrefixRankNorm.pureCount
    rw [hmarks, Nat.card_Icc]
    omega
  omega

/-- If the pure list at depth `f` has size `f`, every order in
`[1, f]` is marked (terminal uniformity input). -/
theorem pureMark_all_of_pureCount_eq {m n r f : ℕ}
    [NeZero m] [NeZero n] [NeZero r]
    {Z : Finset (PrefixRankNorm.G m n r f)}
    (h : PrefixRankNorm.pureCount Z f = f) :
    ∀ s, 1 ≤ s → s ≤ f → PrefixRankNorm.PureMark Z s := by
  intro s hs1 hsf
  by_contra hnot
  have hsub : PrefixRankNorm.pureMarks Z f ⊆ (Finset.Icc 1 f).erase s := by
    intro t ht
    rw [PrefixRankNorm.mem_pureMarks] at ht
    rw [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, ht.1⟩
    intro hts
    subst hts
    exact hnot ht.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hs1, hsf⟩),
    Nat.card_Icc] at hcard
  unfold PrefixRankNorm.pureCount at h
  omega

/-- Uniform exact `r` marginals at the terminal exponent: if every
order `1 ≤ s ≤ f` is marked and `|Z| = r^f * M`, every depth-`t` bin
(`t ≤ f`) has exactly `r^(f-t) * M` points; at `t = f` each exact
`r` coordinate carries mass `M` (note-172 §2 terminal statement). -/
theorem card_lowBin_eq_of_all_marks {m n r f M : ℕ}
    [NeZero m] [NeZero n] [NeZero r] (hr : r.Prime)
    {Z : Finset (PrefixRankNorm.G m n r f)}
    (hmarks : ∀ s, 1 ≤ s → s ≤ f → PrefixRankNorm.PureMark Z s)
    (hcard : Z.card = r ^ f * M) :
    ∀ t ≤ f, ∀ L < r ^ t,
      (PrefixRankNorm.lowBin Z t L).card = r ^ (f - t) * M := by
  intro t
  induction t with
  | zero =>
    intro _ L hL
    have hL0 : L = 0 := by
      have : L < 1 := by simpa using hL
      omega
    subst hL0
    have hbin : PrefixRankNorm.lowBin Z 0 0 = Z := by
      ext z
      simp only [PrefixRankNorm.lowBin, Finset.mem_filter, pow_zero,
        Nat.mod_one, and_true]
    rw [hbin, hcard]
    simp
  | succ t ih =>
    intro ht L hL
    have ht' : t ≤ f := by omega
    have hmark : PrefixRankNorm.PureMark Z (t + 1) :=
      hmarks (t + 1) (by omega) ht
    set L0 := L % r ^ t with hL0
    set i := L / r ^ t with hi
    have hL0lt : L0 < r ^ t := Nat.mod_lt L (pow_pos hr.pos t)
    have hilt : i < r := by
      rw [hi, Nat.div_lt_iff_lt_mul (pow_pos hr.pos t)]
      calc L < r ^ (t + 1) := hL
        _ = r * r ^ t := by rw [pow_succ']
    have hLdecomp : L0 + i * r ^ t = L := by
      rw [hL0, hi, mul_comm (L / r ^ t) (r ^ t), Nat.mod_add_div]
    have hmul := PureListReflection.card_lowBin_eq_mul_child_of_pureMark
      hr hmark hL0lt hilt
    rw [hLdecomp] at hmul
    have hih := ih ht' L0 hL0lt
    rw [hih] at hmul
    have hpow : r ^ (f - t) = r * r ^ (f - (t + 1)) := by
      have : f - t = (f - (t + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hpow] at hmul
    have : r * (PrefixRankNorm.lowBin Z (t + 1) L).card
        = r * (r ^ (f - (t + 1)) * M) := by
      rw [← hmul]
      ring
    exact Nat.mul_left_cancel hr.pos this

/-- **Conditional input for the inactive iteration** (labelled, not
proved here): at every genuine pair in the branch `m * n < r * M`
with `|X| = r^f * M`, `r ∤ M`, and at every digit `d` whose reflected
orders are both missing (`¬ PureMark Y (E+1-d)`, `¬ PureMark X (d+1)`),
note-168 §3 criterion (ii) holds on both shores.  In note-172 §2 this
is supplied by the CP analysis: the dephased rectangle has
`‖K‖² ≤ K / M < r`, so the shared block `E` vanishes
(`CPDecomp.E_eq_zero_of_norm_lt` is that algebra step), the child
subtotals vanish, and vanishing implies `ChildDivisible` with
`α = 0`.  Constructing the CP decomposition of the actual rectangle
and the norm bound is the precise remaining gap for this input. -/
def DeleteCriterionSupply (r m n f M : ℕ) [NeZero r] [NeZero m] [NeZero n] :
    Prop :=
  ∀ (E : ℕ) [NeZero (r ^ (E + 1))],
    ∀ (X Y : Finset (PrefixRankNorm.G m n r (E + 1))) (d : ℕ), d ≤ E →
      IsSpectralPair X Y → X.Nonempty → X.card = r ^ f * M → ¬ r ∣ M →
      m * n < r * M →
      ¬ PrefixRankNorm.PureMark Y (E + 1 - d) →
      ¬ PrefixRankNorm.PureMark X (d + 1) →
      ZeroFamilySupply.ChildDivisible d X Y ∧
        ZeroFamilySupply.ChildDivisible (E - d) Y X

/-- Inactive iteration, induction on the excess `e = E - f`.  Each
round: recompute the pure lists at the current genuine pair
(`reflected_of_mul_gt`), choose a missing reflected order `s`, delete
digit `d = E - s` by the true deletion theorem (criterion supplied by
`DeleteCriterionSupply`), and recurse at exponent `E - 1` with the
same cardinality, same `f`, same `M`, same branch inequality. -/
theorem trim_aux {r m n f M : ℕ} [NeZero r] [NeZero m] [NeZero n]
    (hr : r.Prime) (hr2 : r ≠ 2) (hcop : Nat.Coprime r (m * n))
    (hsupply : DeleteCriterionSupply r m n f M) :
    ∀ (e E : ℕ) [NeZero (r ^ E)], E = f + e →
      ∀ X Y : Finset (PrefixRankNorm.G m n r E),
        IsSpectralPair X Y → X.Nonempty → X.card = r ^ f * M → ¬ r ∣ M →
        m * n < r * M →
        ∃ X' Y' : Finset (PrefixRankNorm.G m n r f),
          IsSpectralPair X' Y' ∧ X'.card = X.card ∧ X'.Nonempty := by
  intro e
  induction e with
  | zero =>
    intro E _ hE X Y hs hX _ _ _
    have hEf : E = f := by omega
    subst hEf
    exact ⟨X, Y, hs, rfl, hX⟩
  | succ e ih =>
    intro E _ hE X Y hs hX hN hM hK
    -- Current exponent `E = E' + 1` with `E' = f + e`.
    set E' := f + e with hE'
    have hEE' : E = E' + 1 := by omega
    subst hEE'
    -- Recompute the pure lists at this genuine pair.
    have hrefl := PureListReflection.reflected_of_mul_gt hr hcop hs hX hN hM hK
    have hpureY : PrefixRankNorm.pureCount Y (E' + 1) = f := hrefl.2.2.1
    have hfE : f < (E' + 1) := by omega
    obtain ⟨s, hs1, hsE, hsnot⟩ :=
      exists_not_pureMark_of_pureCount_lt hpureY hfE
    -- Delete digit `d = (E' + 1) - s`; reflected orders are `s` and `d + 1`.
    set d := (E' + 1) - s with hd
    have hdE' : d ≤ E' := by omega
    have hdE : d < (E' + 1) := by omega
    have hnotY : ¬ PrefixRankNorm.PureMark Y (E' + 1 - d) := by
      have : E' + 1 - d = s := by omega
      rw [this]
      exact hsnot
    have hnotX : ¬ PrefixRankNorm.PureMark X (d + 1) := by
      intro hmark
      have hiff := hrefl.2.2.2 d hdE
      have : (E' + 1) - d = s := by omega
      rw [this] at hiff
      exact hsnot (hiff.mp hmark)
    obtain ⟨hcritX, hcritY⟩ :=
      hsupply E' X Y d hdE' hs hX hN hM hK hnotY hnotX
    obtain ⟨hpair, hcardX, -, -, -⟩ :=
      DeleteSupply.delete_spectral_pair_of_criterion hr hr2 hcop hdE' hs
        hcritX hcritY
    -- Recurse at exponent `E'`, same cardinality.
    haveI : NeZero (r ^ E') := ⟨pow_ne_zero E' hr.ne_zero⟩
    have hX'ne : (X.image (ReflectDigit.deleteAxis d)).Nonempty := by
      rw [← Finset.card_pos, hcardX]
      exact Finset.card_pos.mpr hX
    obtain ⟨X'', Y'', hpair'', hcard'', hne''⟩ :=
      ih E' rfl _ _ hpair hX'ne (by rw [hcardX]; exact hN) hM hK
    exact ⟨X'', Y'', hpair'', by rw [hcard'', hcardX], hne''⟩

/-- **Inactive trim to `B = f`** (note-172 §2, conditional on
`DeleteCriterionSupply`): from any genuine pair in the branch
`r * M > K` at exponent `E ≥ f`, iterated true deletion reaches a
genuine pair at exponent exactly `f`, same cardinality, with both
pure lists of size `f`, exactly reflected, every order `1 ≤ s ≤ f`
marked on both shores, and uniform exact `r` marginals of mass `M`. -/
theorem trim_to_f {r m n f M E : ℕ} [NeZero r] [NeZero m] [NeZero n]
    [NeZero (r ^ E)]
    (hr : r.Prime) (hr2 : r ≠ 2) (hcop : Nat.Coprime r (m * n))
    (hsupply : DeleteCriterionSupply r m n f M)
    {X Y : Finset (PrefixRankNorm.G m n r E)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hN : X.card = r ^ f * M) (hM : ¬ r ∣ M) (hK : m * n < r * M)
    (hfE : f ≤ E) :
    ∃ X' Y' : Finset (PrefixRankNorm.G m n r f),
      IsSpectralPair X' Y' ∧ X'.card = X.card ∧ X'.Nonempty ∧
      padicValNat r X'.card = f ∧
      (∀ d ≤ f, PrefixRankNorm.pureCount X' d
          + PrefixRankNorm.pureCount Y' (f - d) = f) ∧
      PrefixRankNorm.pureCount X' f = f ∧
      PrefixRankNorm.pureCount Y' f = f ∧
      (∀ s, 1 ≤ s → s ≤ f → PrefixRankNorm.PureMark X' s) ∧
      (∀ s, 1 ≤ s → s ≤ f → PrefixRankNorm.PureMark Y' s) ∧
      (∀ L < r ^ f, (PrefixRankNorm.lowBin X' f L).card = M) ∧
      (∀ L < r ^ f, (PrefixRankNorm.lowBin Y' f L).card = M) := by
  obtain ⟨X', Y', hpair, hcard, hne⟩ :=
    trim_aux hr hr2 hcop hsupply (E - f) E (by omega) X Y hs hX hN hM hK
  have hN' : X'.card = r ^ f * M := by rw [hcard]; exact hN
  haveI : NeZero (r ^ f) := ⟨pow_ne_zero f hr.ne_zero⟩
  have hrefl := PureListReflection.reflected_of_mul_gt hr hcop hpair hne hN' hM hK
  have hmarksX := pureMark_all_of_pureCount_eq hrefl.2.1
  have hmarksY := pureMark_all_of_pureCount_eq hrefl.2.2.1
  have hYcard : Y'.card = r ^ f * M := by rw [← hpair.card_eq]; exact hN'
  refine ⟨X', Y', hpair, hcard, hne,
    padicValNat_eq_of_card_eq hr hN' hM,
    hrefl.1, hrefl.2.1, hrefl.2.2.1, hmarksX, hmarksY, ?_, ?_⟩
  · intro L hL
    have := card_lowBin_eq_of_all_marks hr hmarksX hN' f le_rfl L hL
    simpa using this
  · intro L hL
    have := card_lowBin_eq_of_all_marks hr hmarksY hYcard f le_rfl L hL
    simpa using this


/-! ## 4. Real active whole-child selectors (note-169 §§3–4)

The selector keeps actual original points: for each actual parent
(low prefix) it keeps the whole actual child with the chosen digit.
No abstract column basis, no resynthesis.  Cardinality and deletion
injectivity are proved here; spectrality of the deleted selector pair
is conditional on the explicit deleted-Gram interface, which is
exactly what the no-private CP conclusion (`F t = 0` in every
rectangle, §2 arithmetic) must supply — that derivation from the
actual rectangles is the labelled gap. -/

variable {r m n B d : ℕ} [NeZero r] [NeZero m] [NeZero n]

/-- The digit at position `d` as an element of `Fin r`. -/
def digFin (d : ℕ) (x : ZMod m × ZMod n × ZMod (r ^ (B + 1))) : Fin r :=
  ⟨ReflectTrue.dig d x, ReflectDigit.digitAt_lt⟩

/-- Whole-child selector: keep `x` iff its digit at `d` is the digit
chosen for its actual parent `low d x`. -/
def activeSelect (d : ℕ) (pick : ℕ → Fin r)
    (X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))) :
    Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1))) :=
  X.filter fun x => digFin d x = pick (ReflectTrue.low d x)

theorem mem_activeSelect {pick : ℕ → Fin r}
    {X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    {x : ZMod m × ZMod n × ZMod (r ^ (B + 1))} :
    x ∈ activeSelect d pick X ↔
      x ∈ X ∧ digFin d x = pick (ReflectTrue.low d x) :=
  Finset.mem_filter

theorem activeSelect_subset (pick : ℕ → Fin r)
    (X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))) :
    activeSelect d pick X ⊆ X :=
  Finset.filter_subset _ _

/-- Equal child slots from a pure mark at level `d + 1`: every actual
parent has all `r` children of equal cardinality (empty parents
included).  This is `child_card_eq_of_pureMark` in selector form. -/
theorem equalSlots_of_pureMark (hr : r.Prime)
    {X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hmark : PrefixRankNorm.PureMark X (d + 1)) :
    Selector.EqualSlots X (ReflectTrue.low d) (digFin d) := by
  intro L a b
  by_cases hL : L < r ^ d
  · have hbin : ∀ c : Fin r,
        (X.filter (fun x => ReflectTrue.low d x = L)).filter
            (fun x => digFin d x = c)
          = PrefixRankNorm.lowBin X (d + 1) (L + c.val * r ^ d) := by
      intro c
      ext x
      simp only [Finset.mem_filter, PrefixRankNorm.mem_lowBin]
      constructor
      · rintro ⟨⟨hx, hlow⟩, hdig⟩
        refine ⟨hx, ?_⟩
        rw [PureListReflection.child_residue_iff hr.pos hL c.isLt]
        exact ⟨hlow, by
          have := congrArg Fin.val hdig
          simpa [digFin, ReflectTrue.dig, ReflectDigit.digitAt] using this⟩
      · rintro ⟨hx, hres⟩
        rw [PureListReflection.child_residue_iff hr.pos hL c.isLt] at hres
        refine ⟨⟨hx, hres.1⟩, ?_⟩
        apply Fin.ext
        simpa [digFin, ReflectTrue.dig, ReflectDigit.digitAt] using hres.2
    rw [hbin a, hbin b]
    exact PureListReflection.child_card_eq_of_pureMark hr hmark hL a.isLt b.isLt
  · have hempty : ∀ c : Fin r,
        (X.filter (fun x => ReflectTrue.low d x = L)).filter
            (fun x => digFin d x = c) = ∅ := by
      intro c
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hlt : ReflectTrue.low d x < r ^ d :=
        Nat.mod_lt _ (pow_pos hr.pos d)
      omega
    rw [hempty a, hempty b]

/-- Selector cardinality: `r * |selector| = |X|` under equal slots. -/
theorem card_activeSelect (hr : r.Prime)
    {X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hmark : PrefixRankNorm.PureMark X (d + 1)) (pick : ℕ → Fin r) :
    r * (activeSelect d pick X).card = X.card :=
  Selector.select_count X (ReflectTrue.low d) (digFin d) pick
    (equalSlots_of_pureMark hr hmark)

/-- Digit deletion is injective on a whole-child selector: the deleted
point determines the parent, the parent determines the chosen digit,
and insertion recovers the point.  No spectral input needed. -/
theorem injOn_deleteAxis_activeSelect (hd : d ≤ B) (pick : ℕ → Fin r)
    (X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))) :
    Set.InjOn (ReflectDigit.deleteAxis d)
      (↑(activeSelect d pick X) :
        Set (ZMod m × ZMod n × ZMod (r ^ (B + 1)))) := by
  intro x hx z hz heq
  rw [Finset.mem_coe, mem_activeSelect] at hx hz
  have hlow : ReflectTrue.low d x = ReflectTrue.low d z := by
    have h1 : ReflectTrue.low d x
        = (ReflectDigit.deleteAxis d x).2.2.val % r ^ d := by
      unfold ReflectTrue.low ReflectDigit.deleteAxis
      rw [ReflectDigit.deleteDigit_val hd, ReflectDigit.deleteDigitNat_mod]
    have h2 : ReflectTrue.low d z
        = (ReflectDigit.deleteAxis d z).2.2.val % r ^ d := by
      unfold ReflectTrue.low ReflectDigit.deleteAxis
      rw [ReflectDigit.deleteDigit_val hd, ReflectDigit.deleteDigitNat_mod]
    rw [h1, h2, heq]
  have hdig : ReflectTrue.dig d x = ReflectTrue.dig d z := by
    have h : digFin d x = digFin d z := by rw [hx.2, hz.2, hlow]
    have h' := congrArg Fin.val h
    simpa [digFin] using h'
  calc x = InactiveCarry.insertAxis d (ReflectTrue.dig d x)
          (ReflectDigit.deleteAxis d x) :=
        (InactiveCarry.insertAxis_deleteAxis hd x).symm
    _ = InactiveCarry.insertAxis d (ReflectTrue.dig d z)
          (ReflectDigit.deleteAxis d z) := by rw [hdig, heq]
    _ = z := InactiveCarry.insertAxis_deleteAxis hd z

/-- **Active selection step** (note-169 §3, conditional on the
deleted-Gram interface): at aligned marked orders `d + 1` and
`B - d + 1`, for *every* independent choice of one whole actual child
per parent on each shore, the deleted selectors form a genuine
ordinary spectral pair at exponent `B`, of size `N / r`
(`r * card = N`), and the lexicographic measure `(N, B+1)` drops.
The interface `hgram` is the no-private CP conclusion in Gram form:
private blocks `F t = 0` in every rectangle (via §2) make the
selected local matrices partial isometries after rescaling; deriving
`hgram` from the actual rectangles is not done here. -/
theorem active_selector_pair (hr : r.Prime) (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hmarkX : PrefixRankNorm.PureMark X (d + 1))
    (hmarkY : PrefixRankNorm.PureMark Y (B - d + 1))
    (pickX pickY : ℕ → Fin r)
    (hgram : ∀ y₁ ∈ activeSelect (B - d) pickY Y,
      ∀ y₂ ∈ activeSelect (B - d) pickY Y, y₁ ≠ y₂ →
        ∑ x ∈ activeSelect d pickX X,
          star (productChar (ReflectDigit.deleteAxis d x)
              (ReflectDigit.deleteAxis (B - d) y₁))
            * productChar (ReflectDigit.deleteAxis d x)
              (ReflectDigit.deleteAxis (B - d) y₂) = 0) :
    IsSpectralPair
        ((activeSelect d pickX X).image (ReflectDigit.deleteAxis d))
        ((activeSelect (B - d) pickY Y).image
          (ReflectDigit.deleteAxis (B - d)))
      ∧ r * ((activeSelect d pickX X).image
          (ReflectDigit.deleteAxis d)).card = X.card
      ∧ r * ((activeSelect (B - d) pickY Y).image
          (ReflectDigit.deleteAxis (B - d))).card = Y.card
      ∧ LexLt ((activeSelect d pickX X).image
          (ReflectDigit.deleteAxis d)).card B X.card (B + 1) := by
  have hinjX := injOn_deleteAxis_activeSelect hd pickX X
  have hinjY := injOn_deleteAxis_activeSelect (Nat.sub_le B d) pickY Y
  have hcardX : ((activeSelect d pickX X).image
        (ReflectDigit.deleteAxis d)).card
      = (activeSelect d pickX X).card :=
    Finset.card_image_of_injOn hinjX
  have hcardY : ((activeSelect (B - d) pickY Y).image
        (ReflectDigit.deleteAxis (B - d))).card
      = (activeSelect (B - d) pickY Y).card :=
    Finset.card_image_of_injOn hinjY
  have hselX := card_activeSelect hr hmarkX pickX
  have hselY := card_activeSelect hr hmarkY pickY
  have hselEq : (activeSelect d pickX X).card
      = (activeSelect (B - d) pickY Y).card := by
    apply Nat.mul_left_cancel hr.pos
    rw [hselX, hselY, hs.card_eq]
  refine ⟨⟨by rw [hcardX, hcardY, hselEq], ?_⟩,
    by rw [hcardX]; exact hselX,
    by rw [hcardY]; exact hselY, ?_⟩
  · intro y' hy' z' hz' hne'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hyz : y ≠ z := fun e => hne' (congrArg _ e)
    unfold Selector.gram
    rw [Finset.sum_image (fun x hx x' hx' he =>
      hinjX (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
    exact hgram y hy z hz hyz
  · have hdvd : r ∣ X.card :=
      ⟨((activeSelect d pickX X).image (ReflectDigit.deleteAxis d)).card,
        by rw [hcardX]; exact hselX.symm⟩
    have hlex : LexLt (X.card / r) B X.card (B + 1) := by
      have h := lexLt_active (E := B + 1) hr.two_le hdvd
        (Finset.card_pos.mpr hX)
      simpa using h
    have hdiv : X.card / r
        = ((activeSelect d pickX X).image
            (ReflectDigit.deleteAxis d)).card := by
      rw [← hselX, hcardX, Nat.mul_div_cancel_left _ hr.pos]
    rw [hdiv] at hlex
    simpa using hlex

/-! ## 5. Recursion instance for `InactiveCarry`: `F`, `hcanon`, `hbudget`

The lower-exponent induction hypothesis is packaged as a
canonical-family supply: at exponent `B` and fixed size `N₀`, one
complement function `F` of the pure list alone works for *every*
genuine pair of that size, uniformly over mates.  This is the
common-family assertion of note-172 §3; it is an explicit hypothesis
here (to be discharged by the `(N, E)` lexicographic induction with
terminal two-primary rigidity), never derived from a single pair. -/

/-- Canonical-family supply at exponent `B`, size `N₀` (labelled
induction hypothesis, not proved here). -/
def CanonicalFamilySupply (r m n B N₀ : ℕ)
    [NeZero r] [NeZero m] [NeZero n] [NeZero (r ^ B)] : Prop :=
  ∃ F : Finset ℕ → Finset (PrefixRankNorm.G m n r B),
    ∀ Z W : Finset (PrefixRankNorm.G m n r B),
      IsSpectralPair Z W → Z.Nonempty → Z.card = N₀ →
      ∀ z' : PrefixRankNorm.G m n r B,
        ∃! a : Z × F (PrefixRankNorm.pureMarks Z B), a.1.val + a.2.val = z'

/-- **Real recursion instance**: given the true inactive cut (spectral
pair + both zero families), the branch data, and the lower canonical
supply, the original shore tiles by the target-dependent carry.
`hinj` and `hbudget` are *derived* — `hbudget` by recomputing the
pure list of each shifted variant pair via `reflected_of_mul_gt` —
and `F`/`hcanon` are constructed from the supply applied to the
variant pairs (same size `X.card`, smaller exponent: the
lexicographic step).  Nothing about a common complement is assumed
beyond the labelled supply. -/
theorem tiles_of_lower_canonical_supply {f M : ℕ} [NeZero (r ^ (B + 1))]
    [NeZero (r ^ B)]
    (hr : r.Prime) (hcop : Nat.Coprime r (m * n)) (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hs : IsSpectralPair X Y)
    (hA : ReflectTrue.RowZeroFamily d X Y)
    (hB : ReflectTrue.ColZeroFamily d X Y)
    (hX : X.Nonempty) (hN : X.card = r ^ f * M) (hM : ¬ r ∣ M)
    (hK : m * n < r * M)
    (hsupply : CanonicalFamilySupply r m n B X.card) :
    ∃ F : Finset ℕ → Finset (PrefixRankNorm.G m n r B),
      ReflectDigit.Tiles X ∧
      ∀ z : ZMod m × ZMod n × ZMod (r ^ (B + 1)),
        ∃! a : X × {t : ZMod m × ZMod n × ZMod (r ^ (B + 1)) //
            ReflectDigit.deleteAxis d t
              ∈ F (InactiveCarry.forcedMarks d X B)},
          a.1.val + a.2.val = z := by
  obtain ⟨F, hF⟩ := hsupply
  have hinj : ∀ τ : ℕ → ℕ → ℕ,
      Set.InjOn (InactiveCarry.shiftedPoint d τ)
        (↑X : Set (ZMod m × ZMod n × ZMod (r ^ (B + 1)))) :=
    fun τ => InactiveCarry.injOn_shiftedPoint hd hs hA τ
  -- Budget derived: each variant is a genuine pair of the same size
  -- in the same branch, so its pure list has size `f`.
  have hbudget : ∀ σ : ℕ → ℕ → ℕ,
      (PrefixRankNorm.pureMarks (InactiveCarry.shiftedVariant d σ X) B).card
        = f := by
    intro σ
    obtain ⟨hpair, hcard, -, -, -⟩ :=
      InactiveCarry.shifted_spectral_pair_of_zero_families hd hs hA hB σ
    have hne : (InactiveCarry.shiftedVariant d σ X).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact Finset.card_pos.mpr hX
    have hrefl := PureListReflection.reflected_of_mul_gt hr hcop hpair hne
      (by rw [hcard]; exact hN) hM hK
    exact hrefl.2.1
  -- Canonical complements from the supply, applied to variant pairs.
  have hcanon : ∀ σ : ℕ → ℕ → ℕ,
      ∀ z' : ZMod m × ZMod n × ZMod (r ^ B),
        ∃! a : InactiveCarry.shiftedVariant d σ X
            × F (PrefixRankNorm.pureMarks
                (InactiveCarry.shiftedVariant d σ X) B),
          a.1.val + a.2.val = z' := by
    intro σ z'
    obtain ⟨hpair, hcard, -, -, -⟩ :=
      InactiveCarry.shifted_spectral_pair_of_zero_families hd hs hA hB σ
    have hne : (InactiveCarry.shiftedVariant d σ X).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact Finset.card_pos.mpr hX
    exact hF _ _ hpair hne hcard z'
  exact ⟨F, InactiveCarry.tiles_of_canonical_recursion hr hd hinj hbudget
    F hcanon⟩

/-- **Compatibility across mates, single statement**: once the
canonical function `F` is fixed, the lifted complement
`F (forcedMarks d X B)` and the resulting unique-representation
statement depend only on `X, d, F` — two different spectral mates
supplying `hcanon` (e.g. via two different lower pairs) give the
identical lift.  The genuine gap is therefore exactly the uniform
supply of `F` (`CanonicalFamilySupply`), not compatibility between
mates; a complement depending on the mate would not suffice, and
none is used. -/
theorem common_complement_independent_of_mate {f : ℕ}
    (hr : r.Prime) (hd : d ≤ B)
    {X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hinj : ∀ τ : ℕ → ℕ → ℕ,
      Set.InjOn (InactiveCarry.shiftedPoint d τ)
        (↑X : Set (ZMod m × ZMod n × ZMod (r ^ (B + 1)))))
    (hbudget : ∀ σ : ℕ → ℕ → ℕ,
      (PrefixRankNorm.pureMarks (InactiveCarry.shiftedVariant d σ X) B).card
        = f)
    (F : Finset ℕ → Finset (ZMod m × ZMod n × ZMod (r ^ B)))
    (hcanon₁ hcanon₂ : ∀ σ : ℕ → ℕ → ℕ,
      ∀ z' : ZMod m × ZMod n × ZMod (r ^ B),
        ∃! a : InactiveCarry.shiftedVariant d σ X
            × F (PrefixRankNorm.pureMarks
                (InactiveCarry.shiftedVariant d σ X) B),
          a.1.val + a.2.val = z') :
    (∀ z : ZMod m × ZMod n × ZMod (r ^ (B + 1)),
        ∃! a : X × {t : ZMod m × ZMod n × ZMod (r ^ (B + 1)) //
            ReflectDigit.deleteAxis d t
              ∈ F (InactiveCarry.forcedMarks d X B)},
          a.1.val + a.2.val = z)
      ∧ (∀ z : ZMod m × ZMod n × ZMod (r ^ (B + 1)),
        ∃! a : X × {t : ZMod m × ZMod n × ZMod (r ^ (B + 1)) //
            ReflectDigit.deleteAxis d t
              ∈ F (InactiveCarry.forcedMarks d X B)},
          a.1.val + a.2.val = z) :=
  ⟨(InactiveCarry.tiles_of_canonical_recursion hr hd hinj hbudget F
      hcanon₁).2,
   (InactiveCarry.tiles_of_canonical_recursion hr hd hinj hbudget F
      hcanon₂).2⟩

/-- Same reduced set, same pure list: if two shifted variants coincide
as sets, their canonical complements `F (pureMarks · B)` coincide.
(Trivial, recorded so the compatibility obligation is pinned to the
uniform supply, not to this step.) -/
theorem pureMarks_eq_of_variant_eq {σ₁ σ₂ : ℕ → ℕ → ℕ}
    {X : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (h : InactiveCarry.shiftedVariant d σ₁ X
      = InactiveCarry.shiftedVariant d σ₂ X) :
    PrefixRankNorm.pureMarks (InactiveCarry.shiftedVariant d σ₁ X) B
      = PrefixRankNorm.pureMarks (InactiveCarry.shiftedVariant d σ₂ X) B := by
  rw [h]

/-! ## 6. Acceptance examples, really called -/

/-- Positive acceptance: `({0,3,6}, {0,1,2})` and the `B = 2, d = 1`
acceptance shore tile, by the actual recursion entry point. -/
theorem acceptance_positive :
    ReflectDigit.Tiles InactiveCarry.exampleX ∧
      ReflectDigit.Tiles InactiveCarryExample.acceptanceX :=
  ⟨InactiveCarryExample.example_tiles_via_recursion,
   InactiveCarryExample.acceptance_tiles_via_recursion⟩

/-- Negative acceptance: `{0,3,7} ⊂ ZMod 9` does not tile although its
deleted image does and deletion is injective there — the naive
combinatorial lift is excluded, so the spectral-side inputs above
cannot be dropped. -/
theorem acceptance_negative :
    ¬ ReflectDigit.Tiles ({0, 3, 7} : Finset (ZMod 9)) ∧
      ReflectDigit.Tiles
        (({0, 3, 7} : Finset (ZMod 9)).image
          (ReflectDigit.deleteDigit (p := 3) (n := 1) 0)) :=
  ⟨InactiveCarry.regression_037_missing_inputs.1,
   InactiveCarry.regression_037_missing_inputs.2.1⟩

#check @CPDecomp.gram_mul_E
#check @CPDecomp.gram_mul_F
#check @CPDecomp.E_eq_zero_of_norm_lt
#check @no_private_of_confinement
#check @no_private_of_K_lt
#check @trim_to_f
#check @active_selector_pair
#check @tiles_of_lower_canonical_supply
#check @common_complement_independent_of_mate
#check @acceptance_positive
#check @acceptance_negative
#print axioms CPDecomp.gram_mul_E
#print axioms CPDecomp.gram_mul_F
#print axioms CPDecomp.gram_mul_gram
#print axioms CPDecomp.E_eq_zero_of_norm_lt
#print axioms CPDecomp.F_eq_zero_of_trace_zero
#print axioms no_private_of_confinement
#print axioms no_private_of_K_lt
#print axioms trim_aux
#print axioms trim_to_f
#print axioms card_activeSelect
#print axioms injOn_deleteAxis_activeSelect
#print axioms active_selector_pair
#print axioms tiles_of_lower_canonical_supply
#print axioms common_complement_independent_of_mate
#print axioms acceptance_positive
#print axioms acceptance_negative

end PaqBRC.ActiveRecursion
