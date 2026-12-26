module

public import PaqBRC.InactiveCarry

@[expose] public section

/-!
# Inactive carry: end-to-end integration tests for `tiles_of_canonical_recursion`

Two concrete calls of the B3 entry point
`PaqBRC.InactiveCarry.tiles_of_canonical_recursion`, feeding the
lower-level canonical complement `F` and the pure-mark budget `f`
explicitly.  Neither proof decides `Tiles` directly; `decide` is used
only for finite-set / finite-type checks (cardinalities, membership,
the nine targets of the acceptance example).

* `example_tiles_via_recursion` (task 1): the regression pair
  `exampleX = {0, 3, 6}`, `exampleY = {0, 1, 2}` in
  `ZMod 1 × ZMod 1 × ZMod 9` at `p = 3`, `B = 1`, `d = 0`.
  Injectivity of every shifted variant comes from
  `injOn_shiftedPoint` (spectral pair + row zero family); each variant
  has `3` points in the `3`-point small group, hence is `univ`, so its
  pure list in `[1, 1]` is `{1}` (budget `f = 1`) and the constant
  lower complement `F _ = {(0, 0, 0)}` represents every target uniquely.

* `acceptance_tiles_via_recursion` (task 2): `p = 3`, `B = 2`,
  `d = 1`, `acceptanceX = {(0,0,0), (0,0,9), (0,0,18)}` in
  `ZMod 1 × ZMod 1 × ZMod 27`.  Every point has `(low₁, dig₁) = (0, 0)`,
  so the variant at shift `σ` is the translated triple
  `{(0,0,t), (0,0,3+t), (0,0,6+t)}` in the small group `ZMod 9` with
  `t = ((σ 0 0 * 3 : ℕ) : ZMod 9) ∈ {0, 3, 6}`.  Its pure list in
  `[1, 2]` is exactly `{2}` (level `2` vanishes by translation
  invariance of `1 + χ₉(3) + χ₉(6) = 0`; level `1` does not, each term
  being `1`), budget `f = 1`, and the constant lower complement
  `F _ = {(0,0,0), (0,0,1), (0,0,2)}` gives unique representation
  (mod `3` fixes the complement point, the quotient fixes the variant
  point; checked over the finitely many cases `t ∈ {0,3,6}` and the
  nine targets).
-/

namespace PaqBRC.InactiveCarryExample

open Finset PaqBRC.InactiveCarry PaqBRC.PrefixRankNorm

/-! ## Task 1: the `{0, 3, 6}` regression through the recursion entry -/

/-- `1 + ζ₃ + ζ₃² = 0`. -/
theorem one_add_zeta_three_add_sq : (1 : ℂ) + zeta 3 + zeta 3 ^ 2 = 0 := by
  have h3 : zeta 3 ^ 3 = 1 := (zeta_primitive (by norm_num)).pow_eq_one
  have hne : zeta 3 ≠ 1 := (zeta_primitive (by norm_num)).ne_one (by norm_num)
  have hfac : (1 + zeta 3 + zeta 3 ^ 2) * (zeta 3 - 1) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp hfac with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hne

/-- The whole small group `ZMod 1 × ZMod 1 × ZMod 3` is pure at level `1`. -/
theorem pureMark_univ_one :
    PureMark (m := 1) (n := 1) (r := 3) (B := 1)
      (Finset.univ : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))) 1 := by
  have huniv : (Finset.univ : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1)))
      = {(0, 0, 0), (0, 0, 1), (0, 0, 2)} := by decide
  rw [huniv]
  unfold PureMark
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hv0 : ((0 : ZMod (3 ^ 1))).val = 0 := by decide
  have hv1 : ((1 : ZMod (3 ^ 1))).val = 1 := by decide
  have hv2 : ((2 : ZMod (3 ^ 1))).val = 2 := by decide
  have e : ∀ c : ℕ, ZMod.stdAddChar ((c : ZMod (3 ^ 1))) = zeta 3 ^ c := by
    intro c
    have h := stdChar_natCast (t := 3 ^ 1) c
    simpa using h
  rw [hv0, hv1, hv2, e 0, e 1, e 2]
  linear_combination one_add_zeta_three_add_sq

/-- Pure list of the whole small group in `[1, 1]` is `{1}`. -/
theorem pureMarks_univ_one :
    pureMarks (m := 1) (n := 1) (r := 3) (B := 1)
      (Finset.univ : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 1))) 1 = {1} := by
  ext ℓ
  simp only [mem_pureMarks, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    omega
  · rintro rfl
    exact ⟨⟨le_refl 1, le_refl 1⟩, pureMark_univ_one⟩

/-- Every shifted variant of `exampleX` at `d = 0` is the whole small
group: injectivity (`injOn_shiftedPoint` from the spectral pair and the
row zero family) preserves the cardinality `3`, which is the size of
`ZMod 1 × ZMod 1 × ZMod 3`. -/
theorem example_variant_eq_univ (σ : ℕ → ℕ → ℕ) :
    shiftedVariant (p := 3) (m := 1) (k := 1) (B := 1) 0 σ exampleX
      = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [shiftedVariant, Finset.card_image_of_injOn
    (injOn_shiftedPoint (p := 3) (m := 1) (k := 1) (B := 1) (d := 0)
      (by norm_num) example_spectral_pair example_rowZeroFamily σ)]
  decide

/-- **Task 1 (integration test).** `exampleX = {0, 3, 6}` tiles, proved by
actually calling `tiles_of_canonical_recursion` at `p = 3`, `B = 1`,
`d = 0`, with budget `f = 1` and constant lower complement
`F _ = {(0, 0, 0)}`. -/
theorem example_tiles_via_recursion :
    PaqBRC.ReflectDigit.Tiles exampleX := by
  have hinj : ∀ τ : ℕ → ℕ → ℕ,
      Set.InjOn (shiftedPoint (p := 3) (m := 1) (k := 1) (B := 1) 0 τ)
        (↑exampleX : Set (ZMod 1 × ZMod 1 × ZMod (3 ^ (1 + 1)))) :=
    fun τ => injOn_shiftedPoint (p := 3) (m := 1) (k := 1) (B := 1) (d := 0)
      (by norm_num) example_spectral_pair example_rowZeroFamily τ
  refine (tiles_of_canonical_recursion (p := 3) (m := 1) (k := 1) (B := 1)
    (d := 0) (by norm_num) (by norm_num) hinj (f := 1) ?_
    (fun _ => {(0, 0, 0)}) ?_).1
  · -- budget: every variant is `univ`, pure list `{1}`, card `1`
    intro σ
    rw [example_variant_eq_univ σ, pureMarks_univ_one]
    rfl
  · -- canonical complement: variant `= univ` times `{(0,0,0)}`
    intro σ z'
    rw [example_variant_eq_univ σ]
    refine ⟨⟨⟨z', Finset.mem_univ z'⟩,
      ⟨(0, 0, 0), Finset.mem_singleton_self _⟩⟩, ?_, ?_⟩
    · show z' + (0, 0, 0) = z'
      ext <;> simp
    · intro b hb
      have hb2 : b.2.val = (0, 0, 0) := Finset.mem_singleton.mp b.2.property
      apply Prod.ext
      · apply Subtype.ext
        show b.1.val = z'
        rw [hb2] at hb
        calc b.1.val = b.1.val + (0, 0, 0) := by ext <;> simp
          _ = z' := hb
      · exact Subtype.ext hb2

/-! ## Task 2: acceptance example at `B = 2`, `d = 1` -/

/-- Acceptance shore `{(0,0,0), (0,0,9), (0,0,18)}` in
`ZMod 1 × ZMod 1 × ZMod 27` (`p = 3`, `B = 2`).  All three points have
`(low₁, dig₁) = (0, 0)`. -/
def acceptanceX : Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ (2 + 1))) :=
  {(0, 0, 0), (0, 0, 9), (0, 0, 18)}

/-- Shifted image of `(0,0,0)` at `d = 1`: deletion gives `0`, the shift
adds `σ 0 0 * 3` in `ZMod 9`. -/
theorem shiftedPoint_acceptance_zero (σ : ℕ → ℕ → ℕ) :
    shiftedPoint (p := 3) (m := 1) (k := 1) (B := 2) 1 σ
        ((0, 0, 0) : ZMod 1 × ZMod 1 × ZMod (3 ^ (2 + 1)))
      = (0, 0, ((σ 0 0 * 3 : ℕ) : ZMod (3 ^ 2))) := by
  simp [shiftedPoint, PaqBRC.ReflectDigit.deleteAxis,
    PaqBRC.ReflectDigit.deleteDigit, PaqBRC.ReflectDigit.deleteDigitNat,
    PaqBRC.ReflectTrue.low, PaqBRC.ReflectTrue.dig,
    PaqBRC.ReflectDigit.digitAt]

/-- Shifted image of `(0,0,9)` at `d = 1`: deletion gives `3`. -/
theorem shiftedPoint_acceptance_nine (σ : ℕ → ℕ → ℕ) :
    shiftedPoint (p := 3) (m := 1) (k := 1) (B := 2) 1 σ
        ((0, 0, 9) : ZMod 1 × ZMod 1 × ZMod (3 ^ (2 + 1)))
      = (0, 0, 3 + ((σ 0 0 * 3 : ℕ) : ZMod (3 ^ 2))) := by
  have hv : ((9 : ZMod (3 ^ (2 + 1)))).val = 9 := by decide
  simp [shiftedPoint, PaqBRC.ReflectDigit.deleteAxis,
    PaqBRC.ReflectDigit.deleteDigit, PaqBRC.ReflectDigit.deleteDigitNat,
    PaqBRC.ReflectTrue.low, PaqBRC.ReflectTrue.dig,
    PaqBRC.ReflectDigit.digitAt, hv]

/-- Shifted image of `(0,0,18)` at `d = 1`: deletion gives `6`. -/
theorem shiftedPoint_acceptance_eighteen (σ : ℕ → ℕ → ℕ) :
    shiftedPoint (p := 3) (m := 1) (k := 1) (B := 2) 1 σ
        ((0, 0, 18) : ZMod 1 × ZMod 1 × ZMod (3 ^ (2 + 1)))
      = (0, 0, 6 + ((σ 0 0 * 3 : ℕ) : ZMod (3 ^ 2))) := by
  have hv : ((18 : ZMod (3 ^ (2 + 1)))).val = 18 := by decide
  simp [shiftedPoint, PaqBRC.ReflectDigit.deleteAxis,
    PaqBRC.ReflectDigit.deleteDigit, PaqBRC.ReflectDigit.deleteDigitNat,
    PaqBRC.ReflectTrue.low, PaqBRC.ReflectTrue.dig,
    PaqBRC.ReflectDigit.digitAt, hv]

/-- The variant of `acceptanceX` at shift `σ` is the translated triple
`{(0,0,t), (0,0,3+t), (0,0,6+t)}` in the small group, `t = σ 0 0 * 3`. -/
theorem acceptance_variant_eq (σ : ℕ → ℕ → ℕ) :
    shiftedVariant (p := 3) (m := 1) (k := 1) (B := 2) 1 σ acceptanceX
      = {(0, 0, ((σ 0 0 * 3 : ℕ) : ZMod (3 ^ 2))),
         (0, 0, 3 + ((σ 0 0 * 3 : ℕ) : ZMod (3 ^ 2))),
         (0, 0, 6 + ((σ 0 0 * 3 : ℕ) : ZMod (3 ^ 2)))} := by
  unfold shiftedVariant acceptanceX
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    shiftedPoint_acceptance_zero, shiftedPoint_acceptance_nine,
    shiftedPoint_acceptance_eighteen]

/-- The three points of a translated triple `{t, 3+t, 6+t}` in `ZMod 9`
are pairwise distinct, for every `t`. -/
theorem translated_triple_ne (a : ZMod (3 ^ 2)) :
    a ≠ 3 + a ∧ a ≠ 6 + a ∧ 3 + a ≠ 6 + a := by
  revert a
  decide

/-- Direct injectivity of every shifted map on `acceptanceX`: the three
images are pairwise distinct by `translated_triple_ne`. -/
theorem acceptance_injOn (τ : ℕ → ℕ → ℕ) :
    Set.InjOn (shiftedPoint (p := 3) (m := 1) (k := 1) (B := 2) 1 τ)
      (↑acceptanceX : Set (ZMod 1 × ZMod 1 × ZMod (3 ^ (2 + 1)))) := by
  intro x hx y hy heq
  rw [Finset.mem_coe] at hx hy
  unfold acceptanceX at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso
       simp only [shiftedPoint_acceptance_zero, shiftedPoint_acceptance_nine,
         shiftedPoint_acceptance_eighteen, Prod.mk.injEq, true_and] at heq
       first
         | exact (translated_triple_ne _).1 heq
         | exact (translated_triple_ne _).2.1 heq
         | exact (translated_triple_ne _).2.2 heq
         | exact (translated_triple_ne _).1 heq.symm
         | exact (translated_triple_ne _).2.1 heq.symm
         | exact (translated_triple_ne _).2.2 heq.symm)

/-- The shift amount `s * 3` in `ZMod 9` is one of `0, 3, 6`. -/
theorem cast_mul_three_mem (s : ℕ) :
    ((s * 3 : ℕ) : ZMod (3 ^ 2)) = 0 ∨ ((s * 3 : ℕ) : ZMod (3 ^ 2)) = 3 ∨
      ((s * 3 : ℕ) : ZMod (3 ^ 2)) = 6 := by
  have h : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases h with h | h | h
  · left
    have he : ((s * 3 : ℕ) : ZMod (3 ^ 2)) = ((0 : ℕ) : ZMod (3 ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      omega
    simpa using he
  · right
    left
    have he : ((s * 3 : ℕ) : ZMod (3 ^ 2)) = ((3 : ℕ) : ZMod (3 ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      omega
    simpa using he
  · right
    right
    have he : ((s * 3 : ℕ) : ZMod (3 ^ 2)) = ((6 : ℕ) : ZMod (3 ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      omega
    simpa using he

/-- Level `2` is pure for every translated triple `{t, 3+t, 6+t}`:
the moment is `χ₉(t) * (1 + χ₉(3) + χ₉(6)) = 0`. -/
theorem pureMark_translated_triple_two (t : ZMod (3 ^ 2)) :
    PureMark (m := 1) (n := 1) (r := 3) (B := 2)
      ({(0, 0, t), (0, 0, 3 + t), (0, 0, 6 + t)} :
        Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 2))) 2 := by
  unfold PureMark
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [ZMod.natCast_zmod_val, AddChar.map_add_eq_mul]
    linear_combination (ZMod.stdAddChar t) * one_add_stdAddChar_three_add_six
  · simp only [Finset.mem_singleton, Prod.mk.injEq, true_and]
    exact (translated_triple_ne t).2.2
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and,
      not_or]
    exact ⟨(translated_triple_ne t).1, (translated_triple_ne t).2.1⟩

/-- For `a ∈ {0, 3, 6} ⊂ ZMod 9`, the level-`1` character term is `1`
(`a.val` is divisible by `3`). -/
theorem stdAddChar_val_cast_eq_one {a : ZMod (3 ^ 2)}
    (ha : a = 0 ∨ a = 3 ∨ a = 6) :
    ZMod.stdAddChar ((a.val : ZMod (3 ^ 1))) = 1 := by
  have h : ((a.val : ℕ) : ZMod (3 ^ 1)) = 0 := by
    rcases ha with rfl | rfl | rfl <;> decide
  rw [h]
  simp

/-- Level `1` is not pure for a translated triple with `t ∈ {0, 3, 6}`:
all three character terms equal `1`, so the moment is `3 ≠ 0`. -/
theorem not_pureMark_translated_triple_one {t : ZMod (3 ^ 2)}
    (ht : t = 0 ∨ t = 3 ∨ t = 6) :
    ¬ PureMark (m := 1) (n := 1) (r := 3) (B := 2)
      ({(0, 0, t), (0, 0, 3 + t), (0, 0, 6 + t)} :
        Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 2))) 1 := by
  have ht3 : (3 + t) = 0 ∨ (3 + t) = 3 ∨ (3 + t) = 6 := by
    rcases ht with rfl | rfl | rfl <;> decide
  have ht6 : (6 + t) = 0 ∨ (6 + t) = 3 ∨ (6 + t) = 6 := by
    rcases ht with rfl | rfl | rfl <;> decide
  intro hpm
  unfold PureMark at hpm
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hpm
  · rw [stdAddChar_val_cast_eq_one ht, stdAddChar_val_cast_eq_one ht3,
      stdAddChar_val_cast_eq_one ht6] at hpm
    exact absurd hpm (by norm_num)
  · simp only [Finset.mem_singleton, Prod.mk.injEq, true_and]
    exact (translated_triple_ne t).2.2
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and,
      not_or]
    exact ⟨(translated_triple_ne t).1, (translated_triple_ne t).2.1⟩

/-- Pure list in `[1, 2]` of a translated triple with `t ∈ {0, 3, 6}`
is exactly `{2}`. -/
theorem pureMarks_translated_triple {t : ZMod (3 ^ 2)}
    (ht : t = 0 ∨ t = 3 ∨ t = 6) :
    pureMarks (m := 1) (n := 1) (r := 3) (B := 2)
      ({(0, 0, t), (0, 0, 3 + t), (0, 0, 6 + t)} :
        Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 2))) 2 = {2} := by
  ext ℓ
  simp only [mem_pureMarks, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpm⟩
    interval_cases ℓ
    · exact absurd hpm (not_pureMark_translated_triple_one ht)
    · rfl
  · rintro rfl
    exact ⟨⟨by norm_num, by norm_num⟩, pureMark_translated_triple_two t⟩

/-- Unique representation of every small-group target by a translated
triple `{t, 3+t, 6+t}` (`t ∈ {0, 3, 6}`) times the lower complement
`{(0,0,0), (0,0,1), (0,0,2)}`: mod `3` fixes the complement point, the
quotient fixes the variant point.  Checked over the finitely many cases
(`t` three values, target nine values). -/
theorem existsUnique_translated_triple {t : ZMod (3 ^ 2)}
    (ht : t = 0 ∨ t = 3 ∨ t = 6)
    (z' : ZMod 1 × ZMod 1 × ZMod (3 ^ 2)) :
    ∃! a : ({(0, 0, t), (0, 0, 3 + t), (0, 0, 6 + t)} :
        Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 2))) ×
      ({(0, 0, 0), (0, 0, 1), (0, 0, 2)} :
        Finset (ZMod 1 × ZMod 1 × ZMod (3 ^ 2))),
      a.1.val + a.2.val = z' := by
  have hz' : z' = (0, 0, 0) ∨ z' = (0, 0, 1) ∨ z' = (0, 0, 2) ∨
      z' = (0, 0, 3) ∨ z' = (0, 0, 4) ∨ z' = (0, 0, 5) ∨
      z' = (0, 0, 6) ∨ z' = (0, 0, 7) ∨ z' = (0, 0, 8) :=
    (by decide : ∀ w : ZMod 1 × ZMod 1 × ZMod (3 ^ 2),
      w = (0, 0, 0) ∨ w = (0, 0, 1) ∨ w = (0, 0, 2) ∨
      w = (0, 0, 3) ∨ w = (0, 0, 4) ∨ w = (0, 0, 5) ∨
      w = (0, 0, 6) ∨ w = (0, 0, 7) ∨ w = (0, 0, 8)) z'
  rcases ht with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold ExistsUnique <;> decide

/-- **Task 2 (acceptance example).** `acceptanceX` tiles, proved by
actually calling `tiles_of_canonical_recursion` at `p = 3`, `B = 2`,
`d = 1`, with budget `f = 1` (every variant has pure list `{2}`) and
constant lower complement `F _ = {(0,0,0), (0,0,1), (0,0,2)}` fed
directly into the `B = 2` entry. -/
theorem acceptance_tiles_via_recursion :
    PaqBRC.ReflectDigit.Tiles acceptanceX := by
  refine (tiles_of_canonical_recursion (p := 3) (m := 1) (k := 1) (B := 2)
    (d := 1) (by norm_num) (by norm_num) (fun τ => acceptance_injOn τ)
    (f := 1) ?_ (fun _ => {(0, 0, 0), (0, 0, 1), (0, 0, 2)}) ?_).1
  · -- budget: every variant is a translated triple, pure list `{2}`
    intro σ
    rw [acceptance_variant_eq σ,
      pureMarks_translated_triple (cast_mul_three_mem (σ 0 0))]
    rfl
  · -- canonical complement: translated triple times `{(0,0,0),(0,0,1),(0,0,2)}`
    intro σ z'
    rw [acceptance_variant_eq σ]
    exact existsUnique_translated_triple (cast_mul_three_mem (σ 0 0)) z'

#check @example_tiles_via_recursion
#check @acceptance_tiles_via_recursion
#check @acceptanceX
#print axioms example_tiles_via_recursion
#print axioms acceptance_tiles_via_recursion

end PaqBRC.InactiveCarryExample
