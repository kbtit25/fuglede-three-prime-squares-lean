module

public import PaqBRC.ReflectDigit
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Canonical complement lifting across a deleted digit (note-168 §5)

`ReflectDigit.fiber_uniform_not_sufficient` shows that fibre uniformity,
injectivity of digit deletion on `X`, and tiling of the deleted image do
**not** lift a tiling across a non-top digit: `{0, 3, 7} ⊂ ZMod 9` is a
counterexample.  This file proves the lift under the two extra inputs that
the spectral side supplies in note-168 §5, in the CRT product setting
`ZMod m × ZMod k × ZMod (p^(B+1))` with digit `d ≤ B` deleted in the third
axis (`deleteAxis d`, the `H = ZMod m × ZMod k` axes unchanged):

* (ii) *digit evidence*: on `X`, the deleted digit is determined by the
  `H`-coordinates and the low prefix below digit `d`.  This is the
  combinatorial shadow of the spectral carry data (relative high orders /
  T1 support data) of note-168 §5; it is assumed here, not derived from a
  spectral pair.  The counterexample `{0, 3, 7}` at `d = 0` fails it
  (low prefix trivial, but the units digits of `0` and `7` are `0 ≠ 1`;
  see `counterexample_digit_evidence_fails`).
* (iii) *canonical complement*: the deleted image `X'` tiles the small
  group with a complement `T'` invariant under the high shift
  `(0, 0, p^d)` in both directions.  The counterexample also has no such
  invariant complement (`counterexample_no_invariant_complement`).

The mechanism is the carry error of deletion
(`deleteAxis_add_error`): deleting digit `d` of a sum differs from the sum
of the deletions by `e • (0, 0, p^d)` with `e = c₂ - c₁ ∈ {-1, 0, 1}`,
where `c₁` is the carry out of the low prefix (below digit `d`) and `c₂`
is the carry out of digit `d` into the high part.  Invariance (iii)
absorbs this error into the complement downstairs, uniqueness downstairs
plus digit evidence (ii) gives injectivity of the sum map upstairs with
the full-fibre preimage complement `T = {t | deleteAxis d t ∈ T'}`, and
cardinality (`|T| = p * |T'|`, every `deleteAxis` fibre has `p` points)
gives bijectivity, hence `ReflectDigit.Tiles X`.

The mirrored statement for the other shore (digit `B - d`) and the
conjunction for both shores are `tiles_of_canonical_complement_lift_mirror`
and `both_shores_tiles_of_canonical_complements`.
-/

namespace PaqBRC.ComplementLift

open PaqBRC.ReflectDigit

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]

/-- The high shift in the small group: adding `p^d` in the third axis,
i.e. incrementing the part above the deleted digit by one. -/
def shiftAxis (d : ℕ) : ZMod m × ZMod k × ZMod (p ^ B) :=
  (0, 0, (p ^ d : ZMod (p ^ B)))

/-! ### Digit decomposition and the carry error -/

omit [NeZero p] in
/-- Three-part base-`p` decomposition around digit `d`:
`x = L + i * p^d + h * p * p^d` with `L` the low prefix, `i` digit `d`,
`h` the high part. -/
theorem val_decomp (x : ℕ) :
    x = x % p ^ d + digitAt p d x * p ^ d + (x / p ^ (d + 1)) * p * p ^ d := by
  have hdiv : x / p ^ d = digitAt p d x + p * (x / p ^ (d + 1)) := by
    have h₁ : (x / p ^ d) / p = x / p ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have h₂ := Nat.mod_add_div (x / p ^ d) p
    rw [h₁] at h₂
    exact h₂.symm
  calc x = x % p ^ d + (x / p ^ d) * p ^ d := by
        rw [mul_comm (x / p ^ d) (p ^ d)]; exact (Nat.mod_add_div x (p ^ d)).symm
    _ = x % p ^ d + digitAt p d x * p ^ d + (x / p ^ (d + 1)) * p * p ^ d := by
        rw [hdiv]; ring

/-- **Carry error of digit deletion (single axis).**  For `d ≤ B`,
deleting digit `d` of a sum in `ZMod (p^(B+1))` differs from the sum of
the deletions by `e * p^d` in `ZMod (p^B)`, where `e = c₂ - c₁ ∈
{-1, 0, 1}`, `c₁ ∈ {0, 1}` is the carry out of the low prefix below
digit `d` (`Lx + Lt = Lz + c₁ * p^d`) and `c₂ ∈ {0, 1}` is the carry
out of digit `d` into the high part (`i + j + c₁ = dig_z + p * c₂`).
The wraparound modulo `p^(B+1)` contributes a multiple of `p^B`
downstairs, hence vanishes. -/
theorem deleteDigit_add_error (hd : d ≤ B) (x t : ZMod (p ^ (B + 1))) :
    ∃ e : ℤ, (e = -1 ∨ e = 0 ∨ e = 1) ∧
      deleteDigit d (x + t) = deleteDigit d x + deleteDigit d t +
        (e : ZMod (p ^ B)) * (p ^ d : ZMod (p ^ B)) := by
  have hp : 0 < p := NeZero.pos p
  have hP : 0 < p ^ d := pow_pos hp d
  -- Wraparound: `x.val + t.val = (x + t).val + q * p^(B+1)`.
  have hzval : (x + t).val = (x.val + t.val) % p ^ (B + 1) := by
    have h : x + t = ((x.val + t.val : ℕ) : ZMod (p ^ (B + 1))) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h, ZMod.val_natCast]
  obtain ⟨q, hsum⟩ : ∃ q : ℕ, x.val + t.val = (x + t).val + q * p ^ (B + 1) := by
    refine ⟨(x.val + t.val) / p ^ (B + 1), ?_⟩
    rw [hzval, mul_comm]
    exact (Nat.mod_add_div _ _).symm
  -- Abbreviate low prefixes, digits, high parts.
  generalize hLa : x.val % p ^ d = La
  generalize hLb : t.val % p ^ d = Lb
  generalize hLz : (x + t).val % p ^ d = Lz
  generalize hi : digitAt p d x.val = i
  generalize hj : digitAt p d t.val = j
  generalize hdigz : digitAt p d (x + t).val = digz
  generalize hha : x.val / p ^ (d + 1) = ha
  generalize hhb : t.val / p ^ (d + 1) = hb
  generalize hhz : (x + t).val / p ^ (d + 1) = hz
  have hx_eq : x.val = La + i * p ^ d + ha * p * p ^ d := by
    have h := val_decomp (p := p) (d := d) x.val
    rwa [hLa, hi, hha] at h
  have ht_eq : t.val = Lb + j * p ^ d + hb * p * p ^ d := by
    have h := val_decomp (p := p) (d := d) t.val
    rwa [hLb, hj, hhb] at h
  have hz_eq : (x + t).val = Lz + digz * p ^ d + hz * p * p ^ d := by
    have h := val_decomp (p := p) (d := d) (x + t).val
    rwa [hLz, hdigz, hhz] at h
  have hLa_lt : La < p ^ d := by rw [← hLa]; exact Nat.mod_lt _ hP
  have hLb_lt : Lb < p ^ d := by rw [← hLb]; exact Nat.mod_lt _ hP
  have hLz_lt : Lz < p ^ d := by rw [← hLz]; exact Nat.mod_lt _ hP
  have hi_lt : i < p := by rw [← hi]; exact digitAt_lt
  have hj_lt : j < p := by rw [← hj]; exact digitAt_lt
  have hdigz_lt : digz < p := by rw [← hdigz]; exact digitAt_lt
  have hpow_mul : p ^ (B + 1) = p ^ (B + 1 - d) * p ^ d := by
    rw [← pow_add]; congr 1; omega
  -- Low carry `c₁`: `La + Lb = Lz + c₁ * p^d`, via casts to `ZMod (p^d)`.
  have hmod1 : (La + Lb) % p ^ d = Lz := by
    have hPd : ((p : ZMod (p ^ d))) ^ d = 0 := by
      have h : ((p ^ d : ℕ) : ZMod (p ^ d)) = 0 := ZMod.natCast_self _
      push_cast at h
      exact h
    have e1 : ((x.val : ℕ) : ZMod (p ^ d)) = (La : ZMod (p ^ d)) := by
      rw [hx_eq]; push_cast; simp [hPd]
    have e2 : ((t.val : ℕ) : ZMod (p ^ d)) = (Lb : ZMod (p ^ d)) := by
      rw [ht_eq]; push_cast; simp [hPd]
    have e3 : (((x + t).val : ℕ) : ZMod (p ^ d)) = (Lz : ZMod (p ^ d)) := by
      rw [hz_eq]; push_cast; simp [hPd]
    have esum : ((x.val + t.val : ℕ) : ZMod (p ^ d)) =
        (((x + t).val : ℕ) : ZMod (p ^ d)) := by
      have hzero : ((p : ZMod (p ^ d))) ^ (B + 1) = 0 := by
        have h : ((p ^ (B + 1) : ℕ) : ZMod (p ^ d)) = 0 := by
          rw [hpow_mul]; push_cast; simp [hPd]
        push_cast at h
        exact h
      rw [hsum]; push_cast; simp [hzero]
    have key : ((La + Lb : ℕ) : ZMod (p ^ d)) = (Lz : ZMod (p ^ d)) := by
      push_cast
      rw [← e1, ← e2, ← Nat.cast_add, esum, e3]
    have h := (ZMod.natCast_eq_natCast_iff (La + Lb) Lz (p ^ d)).mp key
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hLz_lt] at h
  obtain ⟨c₁, hc₁, hc₁le⟩ : ∃ c₁ : ℕ, La + Lb = Lz + c₁ * p ^ d ∧ c₁ ≤ 1 := by
    refine ⟨(La + Lb) / p ^ d, ?_, ?_⟩
    · have h := Nat.mod_add_div (La + Lb) (p ^ d)
      rw [hmod1, mul_comm (p ^ d) ((La + Lb) / p ^ d)] at h
      omega
    · by_contra hcon
      have hcon : 2 ≤ (La + Lb) / p ^ d := by omega
      have h2 : 2 * p ^ d ≤ ((La + Lb) / p ^ d) * p ^ d :=
        Nat.mul_le_mul_right _ hcon
      have h := Nat.mod_add_div (La + Lb) (p ^ d)
      rw [hmod1, mul_comm (p ^ d) ((La + Lb) / p ^ d)] at h
      omega
  -- Digit carry `c₂`: divide the sum equation by `p^d`, then read mod `p`.
  have hpow_exp : p ^ (B + 1) = p ^ (B - d) * p * p ^ d := by
    have h : B + 1 = (B - d) + 1 + d := by omega
    conv_lhs => rw [h]
    rw [pow_add, pow_add, pow_one]
  have hsum_exp : La + Lb + (i + j) * p ^ d + (ha + hb) * p * p ^ d =
      Lz + digz * p ^ d + hz * p * p ^ d + q * (p ^ (B - d) * p * p ^ d) := by
    linear_combination -(hx_eq + ht_eq - hz_eq) + hsum + q * hpow_exp
  have hdiv_eq : i + j + c₁ + (ha + hb) * p =
      digz + hz * p + q * (p ^ (B - d) * p) := by
    have hPmul : p ^ d * (i + j + c₁ + (ha + hb) * p) =
        p ^ d * (digz + hz * p + q * (p ^ (B - d) * p)) := by
      linear_combination hsum_exp - hc₁
    exact Nat.mul_left_cancel hP hPmul
  have hmod2 : (i + j + c₁) % p = digz := by
    have key : ((i + j + c₁ : ℕ) : ZMod p) = (digz : ZMod p) := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) hdiv_eq
      push_cast at h
      simpa [ZMod.natCast_self] using h
    have h := (ZMod.natCast_eq_natCast_iff (i + j + c₁) digz p).mp key
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hdigz_lt] at h
  obtain ⟨c₂, hc₂, hc₂le⟩ : ∃ c₂ : ℕ, i + j + c₁ = digz + p * c₂ ∧ c₂ ≤ 1 := by
    refine ⟨(i + j + c₁) / p, ?_, ?_⟩
    · have h := Nat.mod_add_div (i + j + c₁) p
      rw [hmod2] at h
      omega
    · by_contra hcon
      have hcon : 2 ≤ (i + j + c₁) / p := by omega
      have h2 : p * 2 ≤ p * ((i + j + c₁) / p) := Nat.mul_le_mul_left p hcon
      have h := Nat.mod_add_div (i + j + c₁) p
      rw [hmod2] at h
      omega
  -- Integer identity, proved after multiplying by `p` (the division by
  -- `p` is exactly where `c₂` enters), then cancelling `p`.
  have hx_i : (x.val : ℤ) = La + i * (p : ℤ) ^ d + ha * p * (p : ℤ) ^ d := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hx_eq
    push_cast at h; exact h
  have ht_i : (t.val : ℤ) = Lb + j * (p : ℤ) ^ d + hb * p * (p : ℤ) ^ d := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) ht_eq
    push_cast at h; exact h
  have hz_i : ((x + t).val : ℤ) = Lz + digz * (p : ℤ) ^ d + hz * p * (p : ℤ) ^ d := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hz_eq
    push_cast at h; exact h
  have hsum_i : (x.val : ℤ) + t.val = (x + t).val + q * (p : ℤ) ^ (B + 1) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hsum
    push_cast at h; exact h
  have hc₁_i : (La : ℤ) + Lb = Lz + c₁ * (p : ℤ) ^ d := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hc₁
    push_cast at h; exact h
  have hc₂_i : (i : ℤ) + j + c₁ = digz + p * c₂ := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hc₂
    push_cast at h; exact h
  have hpow_i : (p : ℤ) ^ (B + 1) = p * (p : ℤ) ^ B := by
    rw [pow_succ']
  have hint : (Lz : ℤ) + hz * (p : ℤ) ^ d + q * (p : ℤ) ^ B =
      ((La : ℤ) + ha * (p : ℤ) ^ d) + ((Lb : ℤ) + hb * (p : ℤ) ^ d) +
        ((c₂ : ℤ) - c₁) * (p : ℤ) ^ d := by
    have hpmul : (p : ℤ) * ((Lz : ℤ) + hz * (p : ℤ) ^ d + q * (p : ℤ) ^ B) =
        (p : ℤ) * (((La : ℤ) + ha * (p : ℤ) ^ d) + ((Lb : ℤ) + hb * (p : ℤ) ^ d) +
          ((c₂ : ℤ) - c₁) * (p : ℤ) ^ d) := by
      linear_combination -(hsum_i - hx_i - ht_i + hz_i) - ((p : ℤ) - 1) * hc₁_i +
        (p : ℤ) ^ d * hc₂_i - (q : ℤ) * hpow_i
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne') hpmul
  refine ⟨(c₂ : ℤ) - c₁, by omega, ?_⟩
  -- Cast the integer identity to `ZMod (p^B)`; the `q * p^B` term dies.
  have hzero : ((p : ZMod (p ^ B))) ^ B = 0 := by
    have h : ((p ^ B : ℕ) : ZMod (p ^ B)) = 0 := ZMod.natCast_self _
    push_cast at h
    exact h
  have hcast := congrArg (fun z : ℤ => (z : ZMod (p ^ B))) hint
  push_cast at hcast
  rw [hzero, mul_zero, add_zero] at hcast
  unfold deleteDigit deleteDigitNat
  rw [hLz, hhz, hLa, hha, hLb, hhb]
  push_cast
  exact hcast

omit [NeZero m] [NeZero k] in
/-- **Carry error of `deleteAxis`** (CRT product form): deleting digit `d`
of a sum differs from the sum of the deletions by `e • shiftAxis d` in
the third axis, `e = c₂ - c₁ ∈ {-1, 0, 1}` as in `deleteDigit_add_error`
(`c₁` low-prefix carry, `c₂` digit carry into the high part).  The
`H`-axes are exactly additive. -/
theorem deleteAxis_add_error (hd : d ≤ B)
    (x t : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    ∃ e : ℤ, (e = -1 ∨ e = 0 ∨ e = 1) ∧
      deleteAxis d (x + t) = deleteAxis d x + deleteAxis d t +
        (0, 0, (e : ZMod (p ^ B)) * (p ^ d : ZMod (p ^ B))) := by
  obtain ⟨e, he, h⟩ := deleteDigit_add_error (p := p) (B := B) hd x.2.2 t.2.2
  refine ⟨e, he, ?_⟩
  show (x.1 + t.1, x.2.1 + t.2.1, deleteDigit d (x.2.2 + t.2.2)) =
    (x.1, x.2.1, deleteDigit d x.2.2) + (t.1, t.2.1, deleteDigit d t.2.2) +
      (0, 0, (e : ZMod (p ^ B)) * (p ^ d : ZMod (p ^ B)))
  rw [h]
  ext <;> simp [add_assoc]

omit [NeZero p] [NeZero m] [NeZero k] in
/-- Shift-invariance of the canonical complement absorbs a carry error:
`t' + (0, 0, e * p^d) ∈ T'` for `e ∈ {-1, 0, 1}`. -/
theorem mem_add_error_of_invariant
    {T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (hinv : ∀ t' ∈ T', t' + shiftAxis (p := p) (B := B) d ∈ T' ∧
      t' - shiftAxis (p := p) (B := B) d ∈ T')
    {t' : ZMod m × ZMod k × ZMod (p ^ B)} (ht' : t' ∈ T')
    {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1) :
    t' + (0, 0, (e : ZMod (p ^ B)) * (p ^ d : ZMod (p ^ B))) ∈ T' := by
  rcases he with rfl | rfl | rfl
  · have h := (hinv t' ht').2
    convert h using 1
    ext <;> simp [shiftAxis, sub_eq_add_neg]
  · convert ht' using 1
    ext <;> simp
  · have h := (hinv t' ht').1
    convert h using 1
    ext <;> simp [shiftAxis]

/-! ### Fibres and cardinality of the lifted complement -/

/-- Every fibre of `deleteAxis d` has exactly `p` points (the `p` choices
of the deleted digit; `H`-coordinates are fixed by the fibre). -/
theorem card_fiber_deleteAxis (hd : d ≤ B)
    (y : ZMod m × ZMod k × ZMod (p ^ B)) :
    (Finset.univ.filter
      (fun x : ZMod m × ZMod k × ZMod (p ^ (B + 1)) => deleteAxis d x = y)).card = p := by
  classical
  let e : {x : ZMod m × ZMod k × ZMod (p ^ (B + 1)) // deleteAxis d x = y} ≃ Fin p :=
    { toFun := fun x => ⟨digitAt p d x.val.2.2.val, digitAt_lt⟩
      invFun := fun i => ⟨(y.1, y.2.1, insertDigit d i.val y.2.2), by
        show deleteAxis d (y.1, y.2.1, insertDigit d i.val y.2.2) = y
        unfold deleteAxis
        rw [deleteDigit_insertDigit hd i.isLt]⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hx := x.property
        have h1 : x.val.1 = y.1 := congrArg Prod.fst hx
        have h2 : x.val.2.1 = y.2.1 := congrArg (fun z => z.2.1) hx
        have h3 : deleteDigit d x.val.2.2 = y.2.2 := congrArg (fun z => z.2.2) hx
        show (y.1, y.2.1, insertDigit d (digitAt p d x.val.2.2.val) y.2.2) = x.val
        refine Prod.ext h1.symm (Prod.ext h2.symm ?_)
        rw [← h3]
        exact insertDigit_deleteDigit hd x.val.2.2
      right_inv := fun i => by
        apply Fin.ext
        show digitAt p d (insertDigit d i.val y.2.2).val = i.val
        exact digitAt_insertDigit_val hd i.isLt y.2.2 }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans (Fintype.card_fin p)

/-- The full-fibre preimage of `T'` has cardinality `p * |T'|`. -/
theorem card_preimage_deleteAxis (hd : d ≤ B)
    (T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))) :
    (Finset.univ.filter
      (fun t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) => deleteAxis d t ∈ T')).card =
      p * T'.card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ T' (deleteAxis d)
  rw [← h]
  rw [Finset.sum_congr rfl (fun y _ => card_fiber_deleteAxis (p := p) (m := m) (k := k) hd y)]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### The canonical complement lift -/

/-- Core of the lift: under (i) injectivity of deletion on `X`,
(ii) digit evidence, and (iii) a shift-invariant canonical complement
`T'` for the deleted image, the sum map
`X × {t | deleteAxis d t ∈ T'} → ZMod m × ZMod k × ZMod (p^(B+1))`
is bijective.  Injectivity: a collision upstairs deletes to a collision
downstairs after absorbing the carry errors `e₁, e₂ ∈ {-1, 0, 1}` into
`T'` by invariance, so uniqueness downstairs identifies the deleted
images; digit evidence (ii) then identifies the deleted digits, hence
the points of `X`, and cancelling identifies the complement points.
Surjectivity is cardinality: `|X| = |X'|` by (i), `|T| = p * |T'|` by
fibre uniformity, and `|X'| * |T'| = m * k * p^B` downstairs. -/
theorem bijective_sum_canonical_complement_lift
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (hd : d ≤ B)
    (hXinj : Set.InjOn (deleteAxis d) (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hdigit : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁.1 = x₂.1 → x₁.2.1 = x₂.2.1 →
      x₁.2.2.val % p ^ d = x₂.2.2.val % p ^ d →
      digitAt p d x₁.2.2.val = digitAt p d x₂.2.2.val)
    (htile' : ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : (X.image (deleteAxis d)) × T', a.1.val + a.2.val = z')
    (hinv : ∀ t' ∈ T',
      t' + (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T' ∧
        t' - (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T') :
    Function.Bijective
      (fun a : X × (Finset.univ.filter
          (fun t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) => deleteAxis d t ∈ T')) =>
        a.1.val + a.2.val) := by
  classical
  have hinv' : ∀ t' ∈ T', t' + shiftAxis (p := p) (B := B) d ∈ T' ∧
      t' - shiftAxis (p := p) (B := B) d ∈ T' := hinv
  -- Injectivity of the sum map.
  have hinj : Function.Injective
      (fun a : X × (Finset.univ.filter
          (fun t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) => deleteAxis d t ∈ T')) =>
        a.1.val + a.2.val) := by
    intro a b hab
    change a.1.val + a.2.val = b.1.val + b.2.val at hab
    have ht₁ : deleteAxis d a.2.val ∈ T' :=
      (Finset.mem_filter.mp a.2.property).2
    have ht₂ : deleteAxis d b.2.val ∈ T' :=
      (Finset.mem_filter.mp b.2.property).2
    obtain ⟨e₁, he₁, hcarry₁⟩ := deleteAxis_add_error (p := p) (m := m) (k := k) hd a.1.val a.2.val
    obtain ⟨e₂, he₂, hcarry₂⟩ := deleteAxis_add_error (p := p) (m := m) (k := k) hd b.1.val b.2.val
    have hdel : deleteAxis d (a.1.val + a.2.val) = deleteAxis d (b.1.val + b.2.val) :=
      congrArg (deleteAxis d) hab
    rw [hcarry₁, hcarry₂] at hdel
    set u₁ := deleteAxis d a.2.val +
      (0, 0, (e₁ : ZMod (p ^ B)) * (p ^ d : ZMod (p ^ B))) with hu₁
    set u₂ := deleteAxis d b.2.val +
      (0, 0, (e₂ : ZMod (p ^ B)) * (p ^ d : ZMod (p ^ B))) with hu₂
    have hu₁mem : u₁ ∈ T' := mem_add_error_of_invariant hinv' ht₁ he₁
    have hu₂mem : u₂ ∈ T' := mem_add_error_of_invariant hinv' ht₂ he₂
    have hdown : deleteAxis d a.1.val + u₁ = deleteAxis d b.1.val + u₂ := by
      rw [hu₁, hu₂, ← add_assoc, ← add_assoc]
      exact hdel
    obtain ⟨c, -, huniq⟩ := htile' (deleteAxis d a.1.val + u₁)
    have hpair :
        ((⟨deleteAxis d a.1.val,
            Finset.mem_image.mpr ⟨a.1.val, a.1.property, rfl⟩⟩,
          ⟨u₁, hu₁mem⟩) : (X.image (deleteAxis d)) × T') =
        ((⟨deleteAxis d b.1.val,
            Finset.mem_image.mpr ⟨b.1.val, b.1.property, rfl⟩⟩,
          ⟨u₂, hu₂mem⟩) : (X.image (deleteAxis d)) × T') :=
      (huniq _ rfl).trans (huniq _ hdown.symm).symm
    have hdx : deleteAxis d a.1.val = deleteAxis d b.1.val :=
      congrArg (fun z : (X.image (deleteAxis d)) × T' => z.1.val) hpair
    have hcomp₁ : a.1.val.1 = b.1.val.1 :=
      congrArg (fun z : ZMod m × ZMod k × ZMod (p ^ B) => z.1) hdx
    have hcomp₂ : a.1.val.2.1 = b.1.val.2.1 := congrArg (fun z => z.2.1) hdx
    have hcomp₃ : deleteDigit d a.1.val.2.2 = deleteDigit d b.1.val.2.2 :=
      congrArg (fun z => z.2.2) hdx
    -- Low prefixes agree (from equality of deletions), so by the digit
    -- evidence (ii) the deleted digits agree; hence the third axes agree.
    have hlow : a.1.val.2.2.val % p ^ d = b.1.val.2.2.val % p ^ d := by
      have hv := congrArg ZMod.val hcomp₃
      rw [deleteDigit_val hd, deleteDigit_val hd] at hv
      calc a.1.val.2.2.val % p ^ d
          = deleteDigitNat p d a.1.val.2.2.val % p ^ d :=
            (deleteDigitNat_mod _).symm
        _ = deleteDigitNat p d b.1.val.2.2.val % p ^ d := by rw [hv]
        _ = b.1.val.2.2.val % p ^ d := deleteDigitNat_mod _
    have hdig : digitAt p d a.1.val.2.2.val = digitAt p d b.1.val.2.2.val :=
      hdigit a.1.val a.1.property b.1.val b.1.property hcomp₁ hcomp₂ hlow
    have hthird : a.1.val.2.2 = b.1.val.2.2 := by
      calc a.1.val.2.2
          = insertDigit d (digitAt p d a.1.val.2.2.val)
              (deleteDigit d a.1.val.2.2) :=
            (insertDigit_deleteDigit hd a.1.val.2.2).symm
        _ = insertDigit d (digitAt p d b.1.val.2.2.val)
              (deleteDigit d b.1.val.2.2) := by rw [hdig, hcomp₃]
        _ = b.1.val.2.2 := insertDigit_deleteDigit hd b.1.val.2.2
    have hxeq : a.1.val = b.1.val := Prod.ext hcomp₁ (Prod.ext hcomp₂ hthird)
    have hteq : a.2.val = b.2.val := by
      rw [hxeq] at hab
      exact add_left_cancel hab
    exact Prod.ext (Subtype.ext hxeq) (Subtype.ext hteq)
  -- Cardinality.
  have hXcard : (X.image (deleteAxis d)).card = X.card :=
    Finset.card_image_of_injOn hXinj
  have hdown_card : X.card * T'.card = m * k * p ^ B := by
    have hbij' := bijective_sum_of_tiles htile'
    have hcard := Fintype.card_of_bijective hbij'
    simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hcard
    rw [hXcard] at hcard
    have hT'card : Fintype.card (↑T' : Set (ZMod m × ZMod k × ZMod (p ^ B))) =
        T'.card := by simp
    rw [hT'card] at hcard
    linear_combination hcard
  have hcard : Fintype.card
        (X × (Finset.univ.filter
          (fun t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) => deleteAxis d t ∈ T'))) =
      Fintype.card (ZMod m × ZMod k × ZMod (p ^ (B + 1))) := by
    simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card]
    rw [card_preimage_deleteAxis hd T']
    -- goal: `X.card * (p * T'.card) = m * (k * p ^ (B + 1))`
    have hpow : p ^ (B + 1) = p ^ B * p := pow_succ p B
    linear_combination p * hdown_card - (m * k) * hpow
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- **Canonical complement lift, one shore** (note-168 §5).  Let
`X ⊂ ZMod m × ZMod k × ZMod (p^(B+1))`, `d ≤ B`, `X'` its image under
`deleteAxis d`.  Assume

(i) deletion is injective on `X`;
(ii) digit evidence: the deleted digit on `X` is determined by the
     `H`-coordinates and the low prefix below digit `d` — the
     combinatorial shadow of the spectral carry data of note-168 §5;
(iii) `X'` tiles the small group with a canonical complement `T'`
     invariant under the high shift `(0, 0, p^d)` in both directions.

Then `X` tiles the big group (`ReflectDigit.Tiles`), with complement the
full-fibre preimage `{t | deleteAxis d t ∈ T'}` (see
`canonical_complement_lift_existsUnique` for the explicit complement). -/
theorem tiles_of_canonical_complement_lift
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (hd : d ≤ B)
    (hXinj : Set.InjOn (deleteAxis d) (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hdigit : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁.1 = x₂.1 → x₁.2.1 = x₂.2.1 →
      x₁.2.2.val % p ^ d = x₂.2.2.val % p ^ d →
      digitAt p d x₁.2.2.val = digitAt p d x₂.2.2.val)
    (htile' : ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : (X.image (deleteAxis d)) × T', a.1.val + a.2.val = z')
    (hinv : ∀ t' ∈ T',
      t' + (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T' ∧
        t' - (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T') :
    Tiles X :=
  tiles_of_bijective_sum
    (bijective_sum_canonical_complement_lift hd hXinj hdigit htile' hinv)

/-- The lift with the complement named explicitly: the full-fibre
preimage `T = {t | deleteAxis d t ∈ T'}` is a tiling complement of `X`. -/
theorem canonical_complement_lift_existsUnique
    {X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (hd : d ≤ B)
    (hXinj : Set.InjOn (deleteAxis d) (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hdigit : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁.1 = x₂.1 → x₁.2.1 = x₂.2.1 →
      x₁.2.2.val % p ^ d = x₂.2.2.val % p ^ d →
      digitAt p d x₁.2.2.val = digitAt p d x₂.2.2.val)
    (htile' : ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : (X.image (deleteAxis d)) × T', a.1.val + a.2.val = z')
    (hinv : ∀ t' ∈ T',
      t' + (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T' ∧
        t' - (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T') :
    ∀ z : ZMod m × ZMod k × ZMod (p ^ (B + 1)),
      ∃! a : X × {t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) | deleteAxis d t ∈ T'},
        a.1.val + a.2.val = z := by
  classical
  have hbij := bijective_sum_canonical_complement_lift hd hXinj hdigit htile' hinv
  intro z
  obtain ⟨a, ha, huniq⟩ := hbij.existsUnique z
  refine ⟨(a.1, ⟨a.2.val, (Finset.mem_filter.mp a.2.property).2⟩), ha, ?_⟩
  intro b hb
  have hb' : ((b.1, ⟨b.2.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact b.2.property⟩) :
      X × (Finset.univ.filter
        (fun t : ZMod m × ZMod k × ZMod (p ^ (B + 1)) => deleteAxis d t ∈ T'))) = a :=
    huniq _ hb
  exact Prod.ext (congrArg (fun w => w.1) hb')
    (Subtype.ext (congrArg (fun w => w.2.val) hb'))

/-- **Mirrored lift, other shore**: the same statement with the reflected
digit `B - d` deleted (the source side of note-168 §5). -/
theorem tiles_of_canonical_complement_lift_mirror
    {Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {T' : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (_hd : d ≤ B)
    (hYinj : Set.InjOn (deleteAxis (B - d))
      (↑Y : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hdigit : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁.1 = y₂.1 → y₁.2.1 = y₂.2.1 →
      y₁.2.2.val % p ^ (B - d) = y₂.2.2.val % p ^ (B - d) →
      digitAt p (B - d) y₁.2.2.val = digitAt p (B - d) y₂.2.2.val)
    (htile' : ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : (Y.image (deleteAxis (B - d))) × T', a.1.val + a.2.val = z')
    (hinv : ∀ t' ∈ T',
      t' + (0, 0, (p ^ (B - d) : ZMod (p ^ B))) ∈ T' ∧
        t' - (0, 0, (p ^ (B - d) : ZMod (p ^ B))) ∈ T') :
    Tiles Y :=
  tiles_of_canonical_complement_lift (d := B - d) (Nat.sub_le B d)
    hYinj hdigit htile' hinv

/-- **Both shores**: if the data side (digit `d`) and the source side
(reflected digit `B - d`) each satisfy injectivity, digit evidence, and
existence of a shift-invariant canonical complement for the deleted
image, then both `X` and `Y` tile the big group. -/
theorem both_shores_tiles_of_canonical_complements
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    {T'X T'Y : Finset (ZMod m × ZMod k × ZMod (p ^ B))}
    (hd : d ≤ B)
    (hXinj : Set.InjOn (deleteAxis d) (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hdigitX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁.1 = x₂.1 → x₁.2.1 = x₂.2.1 →
      x₁.2.2.val % p ^ d = x₂.2.2.val % p ^ d →
      digitAt p d x₁.2.2.val = digitAt p d x₂.2.2.val)
    (htileX' : ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : (X.image (deleteAxis d)) × T'X, a.1.val + a.2.val = z')
    (hinvX : ∀ t' ∈ T'X,
      t' + (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T'X ∧
        t' - (0, 0, (p ^ d : ZMod (p ^ B))) ∈ T'X)
    (hYinj : Set.InjOn (deleteAxis (B - d))
      (↑Y : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hdigitY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁.1 = y₂.1 → y₁.2.1 = y₂.2.1 →
      y₁.2.2.val % p ^ (B - d) = y₂.2.2.val % p ^ (B - d) →
      digitAt p (B - d) y₁.2.2.val = digitAt p (B - d) y₂.2.2.val)
    (htileY' : ∀ z' : ZMod m × ZMod k × ZMod (p ^ B),
      ∃! a : (Y.image (deleteAxis (B - d))) × T'Y, a.1.val + a.2.val = z')
    (hinvY : ∀ t' ∈ T'Y,
      t' + (0, 0, (p ^ (B - d) : ZMod (p ^ B))) ∈ T'Y ∧
        t' - (0, 0, (p ^ (B - d) : ZMod (p ^ B))) ∈ T'Y) :
    Tiles X ∧ Tiles Y :=
  ⟨tiles_of_canonical_complement_lift hd hXinj hdigitX htileX' hinvX,
    tiles_of_canonical_complement_lift_mirror hd hYinj hdigitY htileY' hinvY⟩

/-! ### Regression: the `{0, 3, 7}` counterexample lacks (ii) and (iii) -/

/-- The counterexample `{0, 3, 7} ⊂ ZMod 9` at `d = 0` does **not**
satisfy the digit-evidence hypothesis (ii) (single-axis form): the low
prefix below digit `0` is trivial, so (ii) would force all units digits
to agree, but `0` and `7` have units digits `0 ≠ 1`.  This is exactly
the spectral-side input whose absence makes the naive lift false
(`ReflectDigit.fiber_uniform_not_sufficient`). -/
theorem counterexample_digit_evidence_fails :
    ¬ ∀ x₁ ∈ ({0, 3, 7} : Finset (ZMod 9)), ∀ x₂ ∈ ({0, 3, 7} : Finset (ZMod 9)),
      x₁.val % 3 ^ 0 = x₂.val % 3 ^ 0 →
      digitAt 3 0 x₁.val = digitAt 3 0 x₂.val := by
  intro h
  have h07 := h 0 (by decide) 7 (by decide) (by decide)
  have hne : digitAt 3 0 (0 : ZMod 9).val ≠ digitAt 3 0 (7 : ZMod 9).val := by
    decide
  exact hne h07

/-- The counterexample also has no shift-invariant canonical complement
(iii) (single-axis form, `d = 0`, shift `3^0 = 1` in `ZMod 3`): any
tiling complement of the deleted image `univ ⊂ ZMod 3` is a singleton,
and a singleton is not invariant under `+1`. -/
theorem counterexample_no_invariant_complement :
    ¬ ∃ T' : Finset (ZMod 3),
      (∀ z' : ZMod 3,
        ∃! a : (({0, 3, 7} : Finset (ZMod 9)).image
            (deleteDigit (p := 3) (n := 1) 0)) × T', a.1.val + a.2.val = z') ∧
      ∀ t' ∈ T', t' + (3 ^ 0 : ZMod 3) ∈ T' ∧ t' - (3 ^ 0 : ZMod 3) ∈ T' := by
  rintro ⟨T', htile', hinv⟩
  rw [counterexample_image] at htile'
  have hcard : T'.card = 1 := by
    have hbij' := bijective_sum_of_tiles htile'
    have h := Fintype.card_of_bijective hbij'
    simpa [Fintype.card_prod] using h
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
  have ht1 : t + 1 ∈ T' := by
    have h := (hinv t ht).1
    simpa using h
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
  rw [hs] at ht ht1
  simp only [Finset.mem_singleton] at ht ht1
  have h10 : (1 : ZMod 3) = 0 := by
    have h : t + 1 = t := ht1.trans ht.symm
    linear_combination h
  exact (by decide : (1 : ZMod 3) ≠ 0) h10

/-- Regression summary: `{0, 3, 7}` has injective deletion, tiling deleted
image, and uniform fibres, yet does not tile — and it fails both extra
inputs (ii) digit evidence and (iii) invariant canonical complement that
`tiles_of_canonical_complement_lift` requires.  Hence the new theorem
genuinely uses the spectral-side evidence; without it the lift is false. -/
theorem counterexample_missing_inputs :
    ¬ Tiles ({0, 3, 7} : Finset (ZMod 9)) ∧
      Tiles (({0, 3, 7} : Finset (ZMod 9)).image (deleteDigit (p := 3) (n := 1) 0)) ∧
      Set.InjOn (deleteDigit (p := 3) (n := 1) 0) ↑({0, 3, 7} : Finset (ZMod 9)) ∧
      (¬ ∀ x₁ ∈ ({0, 3, 7} : Finset (ZMod 9)), ∀ x₂ ∈ ({0, 3, 7} : Finset (ZMod 9)),
        x₁.val % 3 ^ 0 = x₂.val % 3 ^ 0 →
        digitAt 3 0 x₁.val = digitAt 3 0 x₂.val) ∧
      ¬ ∃ T' : Finset (ZMod 3),
        (∀ z' : ZMod 3,
          ∃! a : (({0, 3, 7} : Finset (ZMod 9)).image
              (deleteDigit (p := 3) (n := 1) 0)) × T', a.1.val + a.2.val = z') ∧
        ∀ t' ∈ T', t' + (3 ^ 0 : ZMod 3) ∈ T' ∧ t' - (3 ^ 0 : ZMod 3) ∈ T' :=
  ⟨fiber_uniform_not_sufficient.1, fiber_uniform_not_sufficient.2.1,
    fiber_uniform_not_sufficient.2.2.1, counterexample_digit_evidence_fails,
    counterexample_no_invariant_complement⟩

#check @deleteDigit_add_error
#check @deleteAxis_add_error
#check @tiles_of_canonical_complement_lift
#check @canonical_complement_lift_existsUnique
#check @tiles_of_canonical_complement_lift_mirror
#check @both_shores_tiles_of_canonical_complements
#check @counterexample_missing_inputs
#print axioms deleteDigit_add_error
#print axioms deleteAxis_add_error
#print axioms card_fiber_deleteAxis
#print axioms card_preimage_deleteAxis
#print axioms bijective_sum_canonical_complement_lift
#print axioms tiles_of_canonical_complement_lift
#print axioms canonical_complement_lift_existsUnique
#print axioms tiles_of_canonical_complement_lift_mirror
#print axioms both_shores_tiles_of_canonical_complements
#print axioms counterexample_digit_evidence_fails
#print axioms counterexample_no_invariant_complement
#print axioms counterexample_missing_inputs

end PaqBRC.ComplementLift
