module

public import PaqBRC.ResetLiftCols

@[expose] public section

/-!
# Square missing-lowest-label reduction (note-222 §0, branch B)

Ambient `C_{q²} × C_{r²} × C_{t²}` with `q, r, t` prime and `t` distinct
from `q, r` (the missing-low axis is written third; rename axes to apply).
The source shore `Y` misses one lowest `t`-label.  Writing the third
coordinate as `y₀ + t·y₁`, the reduced pair retains the data low digit
`x₀`, retains the source high digit `y₁` (plus a legal independent shift
`s(y₀)`), and preserves the other two coordinates exactly:
`Red q r t = C_{q²} × C_{r²} × C_t`.

Dependency audit (what is reused, and why it is legitimate here):

* `CoarseChar.restricted_gram` — relative-basis separation: if two columns
  differ in the lowest `t`-label, the old Gram vanishes on each exact
  data-low bin.  Used with the shores swapped for the `x₀ ≠ x₀'` bin case.
* `LowClassChar.restricted` — primitive-`t` independence using the missing
  label: if `x₀ = x₀'` but `x₁ ≠ x₁'`, the old Gram vanishes on each
  source-low bin.  This is the equal-`x₀`, different-`x₁` case.
* `MissingDigit.oldCharacter_split` — the exact character split relating a
  compressed summand to the old summand by a factor depending only on the
  source low label `y₀` (and the shift).  Hence every legal shift gives the
  same square Gram: bin-zero cases stay zero, and in the equal-third-
  coordinate case the factor is `1`.
* `IsSpectralTable.transpose` — finite square duality, turning the indexed
  row Gram into the indexed column Gram (hence source injectivity).
* `IsSpectralTable.image` — passage to the actual image finsets.

Not reused: `ReflectTrue`/`DeleteSupply` reflected deletion and
`CPOrthogonalityProof`.  Those delete a digit at reflected positions under
an odd-prime restriction (`p ≠ 2` in `DeleteSupply`); the present
missing-label reduction is a different compression (data low / source
high) and is valid also for `t = 2`, so importing the odd-only deletion
route would both misstate the geometry and lose the binary case.  The
existing `MissingDigit.reset_spectral_pair` proves the same compression
for general exponent `D+1 → D` by an exact-height argument; here the
square case is proved directly by the three-case bin check of note-222
§0, and the new content is the tiling-complement carry interface:
data-side full preimage under the quotient, source-side insertion of a
free low digit with the carry shift `c(y₀) = 1_{y₀ > w₀}` (odd `t`, via a
common complement for all shifts), and the genuine subgroup/quotient
lift for `t = 2`.

Endpoint inputs are registered as explicit hypotheses, not proved here:

* `OddSingletonCanonicalSupply` — the note-207 canonical content actually
  needed: a complement depending only on the fixed reduced data shore
  `X'` which tiles *every* reduced source shore spectral to `X'`.  This
  common-complement statement cannot be recovered from each shifted pair
  tiling separately.
* `BinarySingletonEndpointSupply` — the public all-placement
  `C₂ × C_{q²} × C_{r²}` endpoint (Hexagon 2612.00680v2 scope): both
  shores of every reduced pair tile.  No canonical reciprocity is needed
  in the binary case because the missing source low label is unary.
-/

namespace PaqBRC.SquareMissing

open Finset

variable {q r t : ℕ} [NeZero q] [NeZero r] [NeZero t]

/-- Three-square ambient, missing-low axis third. -/
abbrev Amb (q r t : ℕ) := ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod (t ^ 2)

/-- Reduced ambient: data low / source high digit on the third axis. -/
abbrev Red (q r t : ℕ) := ZMod (q ^ 2) × ZMod (r ^ 2) × ZMod t

/-- Lowest `t`-label of the third coordinate. -/
def low (y : Amb q r t) : ℕ := y.2.2.val % t

/-- High `t`-digit of the third coordinate, as an element of `ZMod t`. -/
def high (y : Amb q r t) : ZMod t := ((y.2.2.val / t : ℕ) : ZMod t)

/-- Data compression: retain `x₀`, preserve the other coordinates. -/
def dataMap (x : Amb q r t) : Red q r t :=
  (x.1, x.2.1, ((low x : ℕ) : ZMod t))

/-- Source compression with a legal independent shift `s(y₀)`:
retain `y₁ + s(y₀)`, preserve the other coordinates. -/
def sourceMap (s : ℕ → ZMod t) (y : Amb q r t) : Red q r t :=
  (y.1, y.2.1, high y + s (low y))

theorem low_lt (y : Amb q r t) : low y < t :=
  Nat.mod_lt _ (NeZero.pos t)

theorem highNat_lt (y : Amb q r t) : y.2.2.val / t < t := by
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos t)]
  simpa [pow_two] using ZMod.val_lt y.2.2

theorem high_val (y : Amb q r t) : (high y).val = y.2.2.val / t :=
  ZMod.val_natCast_of_lt (highNat_lt y)

/-- Digit split of the third coordinate: `y = y₀ + t·y₁` in `ZMod (t²)`. -/
theorem third_split (y : Amb q r t) :
    y.2.2 = ((low y + t * (y.2.2.val / t) : ℕ) : ZMod (t ^ 2)) := by
  rw [show low y + t * (y.2.2.val / t) = y.2.2.val from by
    unfold low; exact Nat.mod_add_div _ _]
  exact (ZMod.natCast_zmod_val y.2.2).symm

/-- Two third coordinates with the same low and high digits are equal. -/
theorem third_eq_of_low_highNat {a b : ZMod (t ^ 2)}
    (hlo : a.val % t = b.val % t) (hhi : a.val / t = b.val / t) : a = b := by
  apply ZMod.val_injective
  have ea : a.val = t * (a.val / t) + a.val % t := (Nat.div_add_mod a.val t).symm
  have eb : b.val = t * (b.val / t) + b.val % t := (Nat.div_add_mod b.val t).symm
  rw [ea, eb, hlo, hhi]

/-- The data compression is the quotient map on the third coordinate. -/
theorem dataMap_third_eq_castHom (x : Amb q r t) :
    (dataMap x).2.2 =
      ZMod.castHom (dvd_pow_self t (two_ne_zero)) (ZMod t) x.2.2 := by
  show ((low x : ℕ) : ZMod t) = _
  conv_rhs => rw [← ZMod.natCast_zmod_val x.2.2, map_natCast]
  exact ZMod.natCast_mod x.2.2.val t

/-- `dataMap` as an additive homomorphism (the quotient `Amb → Red`). -/
def dataHom : Amb q r t →+ Red q r t where
  toFun := dataMap
  map_zero' := by
    simp [dataMap, low]
  map_add' x z := by
    refine Prod.ext_iff.mpr ⟨rfl, Prod.ext_iff.mpr ⟨rfl, ?_⟩⟩
    rw [dataMap_third_eq_castHom (x + z)]
    show _ = (dataMap x).2.2 + (dataMap z).2.2
    rw [dataMap_third_eq_castHom x, dataMap_third_eq_castHom z,
      show (x + z).2.2 = x.2.2 + z.2.2 from rfl, map_add]

theorem dataMap_add (x z : Amb q r t) :
    dataMap (x + z) = dataMap x + dataMap z :=
  dataHom.map_add x z

theorem dataMap_sub (x z : Amb q r t) :
    dataMap (x - z) = dataMap x - dataMap z :=
  dataHom.map_sub x z

/-! ## Character phases and the compressed/old summand relation -/

theorem phase {m : ℕ} [NeZero m] (a b : ZMod m) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar b =
      ZMod.stdAddChar (b - a) := by
  have eq : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  calc
    _ = star (ZMod.stdAddChar a) * ZMod.stdAddChar (a + (b - a)) := by simp
    _ = _ := by rw [AddChar.map_add_eq_mul, ← mul_assoc, eq, one_mul]

theorem star_mul_self_stdAddChar {m : ℕ} [NeZero m] (a : ZMod m) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
  rw [phase, sub_self, AddChar.map_zero_eq_one]

theorem productChar_comm' (x y : Amb q r t) :
    productChar x y = productChar y x := by
  simp only [productChar, mul_comm]

/-- Natural-cast characters at exponent `t^1` and `t` agree. -/
theorem stdAddChar_natCast_pow_one (n : ℕ) :
    ZMod.stdAddChar ((n : ℕ) : ZMod (t ^ 1)) =
      ZMod.stdAddChar ((n : ℕ) : ZMod t) := by
  simp only [← Int.cast_natCast (R := ZMod _), ZMod.stdAddChar_coe,
    pow_one]

/-- The unshifted compressed character equals the `MissingDigit` reset
character at `D = 1` (third coordinate in `ZMod (t^1)` there, `ZMod t`
here). -/
theorem productChar_dataMap_sourceMap_zero (x y : Amb q r t) :
    productChar (dataMap x) (sourceMap (fun _ => 0) y) =
      productChar (MissingDigit.rowMap x) (MissingDigit.colMap (fun _ => 0) y) := by
  have hrow : (MissingDigit.rowMap x).2.2 = ((x.2.2.val : ℕ) : ZMod (t ^ 1)) := by
    show CyclicReduction.reduce (m := t ^ 1) (r := t) x.2.2 = _
    unfold CyclicReduction.reduce
    conv_lhs => rw [← ZMod.natCast_zmod_val x.2.2]
    exact map_natCast _ _
  have hcol : (MissingDigit.colMap (fun _ => 0) y).2.2 =
      ((y.2.2.val / t : ℕ) : ZMod (t ^ 1)) := by
    show MissingDigit.colBase y + 0 = _
    rw [add_zero]
    rfl
  have hthird : ZMod.stdAddChar ((dataMap x).2.2 *
        (sourceMap (fun _ => 0) y).2.2) =
      ZMod.stdAddChar ((MissingDigit.rowMap x).2.2 *
        (MissingDigit.colMap (fun _ => 0) y).2.2) := by
    rw [hrow, hcol]
    show ZMod.stdAddChar (((low x : ℕ) : ZMod t) * (high y + 0)) = _
    rw [add_zero]
    unfold high
    rw [← Nat.cast_mul, ← Nat.cast_mul, stdAddChar_natCast_pow_one]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul]
    unfold low
    rw [ZMod.natCast_mod]
  unfold productChar
  rw [hthird]
  rfl

/-- Compressed summand versus old summand: they differ by a factor
depending only on the source low label `y₀` and the shift value there.
This is the exact place where legal independent translations enter. -/
theorem compTerm_eq_factor_mul_oldTerm (s : ℕ → ZMod t)
    (x x' y : Amb q r t) :
    star (productChar (dataMap x) (sourceMap s y)) *
        productChar (dataMap x') (sourceMap s y) =
      (ZMod.stdAddChar (((low x' : ℕ) : ZMod t) * s (low y) -
          ((low x : ℕ) : ZMod t) * s (low y)) *
        star (ZMod.stdAddChar ((x'.2.2 - x.2.2) *
          ((low y : ℕ) : ZMod (t ^ 2))))) *
      (star (productChar x y) * productChar x' y) := by
  have hold : star (productChar x y) * productChar x' y =
      (star (productChar (dataMap x) (sourceMap (fun _ => 0) y)) *
        productChar (dataMap x') (sourceMap (fun _ => 0) y)) *
      ZMod.stdAddChar ((x'.2.2 - x.2.2) * ((low y : ℕ) : ZMod (t ^ 2))) := by
    rw [productChar_dataMap_sourceMap_zero x y,
      productChar_dataMap_sourceMap_zero x' y,
      MissingDigit.oldCharacter_split x y,
      MissingDigit.oldCharacter_split x' y]
    simp only [MissingDigit.lowDigit, low, star_mul]
    rw [show (x'.2.2 - x.2.2) * ((y.2.2.val % t : ℕ) : ZMod (t ^ 2)) =
        x'.2.2 * ((y.2.2.val % t : ℕ) : ZMod (t ^ 2)) -
          x.2.2 * ((y.2.2.val % t : ℕ) : ZMod (t ^ 2)) from by ring,
      ← phase]
    ring
  have hfac : ∀ u : Amb q r t,
      productChar (dataMap u) (sourceMap s y) =
        productChar (dataMap u) (sourceMap (fun _ => 0) y) *
          ZMod.stdAddChar (((low u : ℕ) : ZMod t) * s (low y)) := by
    intro u
    unfold productChar dataMap sourceMap
    rw [add_zero, mul_add, AddChar.map_add_eq_mul]
    ring
  have hcomp : star (productChar (dataMap x) (sourceMap s y)) *
        productChar (dataMap x') (sourceMap s y) =
      (star (productChar (dataMap x) (sourceMap (fun _ => 0) y)) *
        productChar (dataMap x') (sourceMap (fun _ => 0) y)) *
      ZMod.stdAddChar (((low x' : ℕ) : ZMod t) * s (low y) -
        ((low x : ℕ) : ZMod t) * s (low y)) := by
    rw [hfac x, hfac x', star_mul, ← phase]
    ring
  rw [hcomp, hold]
  have hunit := star_mul_self_stdAddChar
    ((x'.2.2 - x.2.2) * ((low y : ℕ) : ZMod (t ^ 2)))
  calc
    _ = (star (productChar (dataMap x) (sourceMap (fun _ => 0) y)) *
          productChar (dataMap x') (sourceMap (fun _ => 0) y)) *
        ZMod.stdAddChar (((low x' : ℕ) : ZMod t) * s (low y) -
          ((low x : ℕ) : ZMod t) * s (low y)) *
        (star (ZMod.stdAddChar ((x'.2.2 - x.2.2) *
            ((low y : ℕ) : ZMod (t ^ 2)))) *
          ZMod.stdAddChar ((x'.2.2 - x.2.2) *
            ((low y : ℕ) : ZMod (t ^ 2)))) := by
          rw [hunit, mul_one]
    _ = _ := by ring


theorem star_mul_self_of_norm_one {z : ℂ} (h : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, h]
  simp

theorem coprime_t_of_distinct (ht : t.Prime) (hq : q.Prime) (hr : r.Prime)
    (htq : t ≠ q) (htr : t ≠ r) : t.Coprime ((q ^ 2) * (r ^ 2)) :=
  (((Nat.coprime_primes ht hq).mpr htq).pow_right 2).mul_right
    (((Nat.coprime_primes ht hr).mpr htr).pow_right 2)

/-! ## The direct square check: three cases on the data comparison

For distinct data rows `x, x'`, the compressed row Gram over the source
shore is checked by binning the source shore by its low label `y₀`.
In each bin the compressed summand is a constant multiple (depending only
on the bin) of the old summand, by `compTerm_eq_factor_mul_oldTerm`. -/

/-- Case `x₀ ≠ x₀'`: relative-basis separation makes the old Gram vanish
on every source-low bin. -/
theorem oldBin_zero_of_low_ne (ht : t.Prime)
    (hc : t.Coprime ((q ^ 2) * (r ^ 2)))
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    {x x' : Amb q r t} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x')
    (hlow : low x ≠ low x') {b : ℕ} (hb : b < t) :
    (∑ y ∈ Y.filter (fun y => low y = b),
      star (productChar x y) * productChar x' y) = 0 := by
  have hgram : Selector.gram productChar Y x x' = 0 :=
    hs.symm.orthogonal x hx x' hx' hne
  have h := CoarseChar.restricted_gram (m := q ^ 2) (n := r ^ 2) (r := t)
    (D := 1) ht hc Y x x' hlow hgram b (by simpa using hb)
  have hfilter : Y.filter (fun y => y.2.2.val % t ^ 1 = b) =
      Y.filter (fun y => low y = b) := by
    ext y
    constructor
    · intro h
      obtain ⟨hy, hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hy, by simpa [low, pow_one] using hb⟩
    · intro h
      obtain ⟨hy, hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hy, by simpa [low, pow_one] using hb⟩
  rw [hfilter] at h
  unfold Selector.gram at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro y _
  rw [productChar_comm' x y, productChar_comm' x' y]

/-- Case `x₀ = x₀'`, `x₁ ≠ x₁'`: primitive-`t` independence, using the
missing source low label, makes the old Gram vanish on every source-low
bin. -/
theorem oldBin_zero_of_low_eq_highNat_ne (ht : t.Prime)
    (hc : t.Coprime ((q ^ 2) * (r ^ 2)))
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b)
    {x x' : Amb q r t} (hx : x ∈ X) (hx' : x' ∈ X)
    (hlow : low x = low x')
    (hhigh : x.2.2.val / t ≠ x'.2.2.val / t) (b : ℕ) :
    (∑ y ∈ Y.filter (fun y => low y = b),
      star (productChar x y) * productChar x' y) = 0 := by
  have hthird : x.2.2 ≠ x'.2.2 := fun e => hhigh (by rw [e])
  have lo : x.2.2.val ≡ x'.2.2.val [MOD t ^ 1] := by
    show x.2.2.val % t ^ 1 = x'.2.2.val % t ^ 1
    rw [pow_one]
    exact hlow
  obtain ⟨b₀, hb₀, hm⟩ := miss
  have h := LowClassChar.restricted (m := q ^ 2) (n := r ^ 2) (r := t)
    (D := 1) ht hc hs ⟨b₀, hb₀, hm⟩ hx hx' lo hthird b
  have hfilter : Y.filter (fun y => y.2.2.val % t = b) =
      Y.filter (fun y => low y = b) := by
    ext y
    constructor
    · intro h
      obtain ⟨hy, hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hy, hb⟩
    · intro h
      obtain ⟨hy, hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hy, hb⟩
  rw [hfilter] at h
  unfold Selector.gram at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro y _
  rw [productChar_comm' x y, productChar_comm' x' y]

/-- The compressed row Gram is the square identity Gram, for every legal
shift `s`.  Third case `x₀ = x₀'`, `x₁ = x₁'` (equal third coordinates):
the compressed comparison is already the old comparison, since the
bin factor is `1`. -/
theorem row_gram (ht : t.Prime) (hc : t.Coprime ((q ^ 2) * (r ^ 2)))
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b)
    (s : ℕ → ZMod t) {x x' : Amb q r t} (hx : x ∈ X) (hx' : x' ∈ X) :
    (∑ y ∈ Y, star (productChar (dataMap x) (sourceMap s y)) *
        productChar (dataMap x') (sourceMap s y)) =
      if x = x' then (Y.card : ℂ) else 0 := by
  classical
  by_cases he : x = x'
  · subst he
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun y _ => star_mul_self_of_norm_one (productChar_norm _ _))]
    simp
  · rw [if_neg he]
    by_cases hthird : x.2.2 = x'.2.2
    · -- equal third coordinates: compressed comparison = old comparison
      have hlow : low x = low x' := by unfold low; rw [hthird]
      have hterm : ∀ y ∈ Y,
          star (productChar (dataMap x) (sourceMap s y)) *
              productChar (dataMap x') (sourceMap s y) =
            star (productChar x y) * productChar x' y := by
        intro y _
        rw [compTerm_eq_factor_mul_oldTerm]
        have hΔ : x'.2.2 - x.2.2 = 0 := sub_eq_zero.mpr hthird.symm
        simp [hlow, hΔ]
      rw [Finset.sum_congr rfl hterm]
      have h := hs.symm.orthogonal x hx x' hx' he
      unfold Selector.gram at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro y _
      rw [productChar_comm' x y, productChar_comm' x' y]
    · -- bin by source low label; each bin is a constant multiple of a
      -- vanishing old bin sum
      have hbin : ∀ b < t,
          (∑ y ∈ Y.filter (fun y => low y = b),
            star (productChar (dataMap x) (sourceMap s y)) *
              productChar (dataMap x') (sourceMap s y)) = 0 := by
        intro b hb
        have hfactor : ∀ y ∈ Y.filter (fun y => low y = b),
            star (productChar (dataMap x) (sourceMap s y)) *
                productChar (dataMap x') (sourceMap s y) =
              (ZMod.stdAddChar (((low x' : ℕ) : ZMod t) * s b -
                  ((low x : ℕ) : ZMod t) * s b) *
                star (ZMod.stdAddChar ((x'.2.2 - x.2.2) *
                  ((b : ℕ) : ZMod (t ^ 2))))) *
              (star (productChar x y) * productChar x' y) := by
          intro y hy
          rw [compTerm_eq_factor_mul_oldTerm, (Finset.mem_filter.mp hy).2]
        rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
        by_cases hlow : low x ≠ low x'
        · rw [oldBin_zero_of_low_ne ht hc hs hx hx' he hlow hb, mul_zero]
        · push_neg at hlow
          have hhigh : x.2.2.val / t ≠ x'.2.2.val / t :=
            fun e => hthird (third_eq_of_low_highNat hlow e)
          rw [oldBin_zero_of_low_eq_highNat_ne ht hc hs miss hx hx' hlow
            hhigh b, mul_zero]
      calc
        _ = ∑ b ∈ Finset.range t,
            ∑ y ∈ Y.filter (fun y => low y = b),
              star (productChar (dataMap x) (sourceMap s y)) *
                productChar (dataMap x') (sourceMap s y) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun y _ => Finset.mem_range.mpr (low_lt y)) _).symm
        _ = 0 := Finset.sum_eq_zero
          (fun b hb => hbin b (Finset.mem_range.mp hb))

/-! ## The reduction package -/

/-- Output of the missing-label reduction: a genuine same-size spectral
pair in the reduced ambient for every legal shift, both compressions
injective, cardinalities preserved, and both indexed Grams equal to the
square identity (in particular independent of the shift). -/
structure Reduction (X Y : Finset (Amb q r t)) : Prop where
  spectral : ∀ s : ℕ → ZMod t,
    IsSpectralPair (X.image dataMap) (Y.image (sourceMap s))
  data_inj : Set.InjOn dataMap (↑X : Set (Amb q r t))
  source_inj : ∀ s : ℕ → ZMod t,
    Set.InjOn (sourceMap s) (↑Y : Set (Amb q r t))
  data_card : (X.image dataMap).card = X.card
  source_card : ∀ s : ℕ → ZMod t, (Y.image (sourceMap s)).card = Y.card
  row_gram : ∀ (s : ℕ → ZMod t) (x : Amb q r t), x ∈ X →
    ∀ (x' : Amb q r t), x' ∈ X →
    (∑ y ∈ Y, star (productChar (dataMap x) (sourceMap s y)) *
        productChar (dataMap x') (sourceMap s y)) =
      if x = x' then (Y.card : ℂ) else 0
  col_gram : ∀ (s : ℕ → ZMod t) (y : Amb q r t), y ∈ Y →
    ∀ (z : Amb q r t), z ∈ Y →
    (∑ x ∈ X, star (productChar (dataMap x) (sourceMap s y)) *
        productChar (dataMap x) (sourceMap s z)) =
      if y = z then (X.card : ℂ) else 0
  gram_independent : ∀ (s s' : ℕ → ZMod t) (x : Amb q r t), x ∈ X →
    ∀ (x' : Amb q r t), x' ∈ X →
    (∑ y ∈ Y, star (productChar (dataMap x) (sourceMap s y)) *
        productChar (dataMap x') (sourceMap s y)) =
      ∑ y ∈ Y, star (productChar (dataMap x) (sourceMap s' y)) *
        productChar (dataMap x') (sourceMap s' y)

/-- **Missing-lowest-label reduction (note-222 §0).**  If the source shore
`Y` misses a lowest `t`-label, then for every legal independent shift
`s(y₀)` the compressed pair (data low retained, source high retained and
shifted, other coordinates exact) is a genuine ordinary spectral pair of
the same cardinalities in `C_{q²} × C_{r²} × C_t`, both compressions are
injective on their shores, and the square Gram is independent of `s`.
Valid for `t = 2` as well. -/
theorem square_missing_reduction (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (htq : t ≠ q) (htr : t ≠ r)
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) : Reduction X Y := by
  classical
  have hc := coprime_t_of_distinct ht hq hr htq htr
  have hrow : ∀ (s : ℕ → ZMod t) (x : Amb q r t), x ∈ X →
      ∀ (x' : Amb q r t), x' ∈ X →
      (∑ y ∈ Y, star (productChar (dataMap x) (sourceMap s y)) *
          productChar (dataMap x') (sourceMap s y)) =
        if x = x' then (Y.card : ℂ) else 0 :=
    fun s x hx x' hx' => row_gram ht hc hs miss s hx hx'
  have hdata_inj : Set.InjOn dataMap (↑X : Set (Amb q r t)) := by
    intro x hx x' hx' heq
    by_contra hne
    have hg := hrow (fun _ => 0) x hx x' hx'
    rw [if_neg hne] at hg
    have hsum : (∑ y ∈ Y,
        star (productChar (dataMap x) (sourceMap (fun _ => 0) y)) *
          productChar (dataMap x') (sourceMap (fun _ => 0) y)) =
        (Y.card : ℂ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun y _ => by
        rw [← heq]
        exact star_mul_self_of_norm_one (productChar_norm _ _))]
      simp
    rw [hsum] at hg
    have hpos : 0 < Y.card := by
      rw [← hs.card_eq]
      exact Finset.card_pos.mpr ⟨x, hx⟩
    exact (Nat.cast_ne_zero.mpr hpos.ne') hg
  have hcol : ∀ (s : ℕ → ZMod t) (y : Amb q r t), y ∈ Y →
      ∀ (z : Amb q r t), z ∈ Y →
      (∑ x ∈ X, star (productChar (dataMap x) (sourceMap s y)) *
          productChar (dataMap x) (sourceMap s z)) =
        if y = z then (X.card : ℂ) else 0 := by
    intro s y hy z hz
    by_cases he : y = z
    · subst he
      rw [if_pos rfl]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun x _ => star_mul_self_of_norm_one (productChar_norm _ _))]
      simp
    · rw [if_neg he]
      have htable : IsSpectralTable
          (fun (u : Amb q r t) (x : Amb q r t) =>
            productChar (dataMap x) (sourceMap s u)) Y X :=
        ⟨hs.card_eq.symm, fun x hx x' hx' hne => by
          have h := hrow s x hx x' hx'
          rw [if_neg hne] at h
          exact h⟩
      have ht2 := htable.transpose (fun u _ x _ => productChar_norm _ _)
      exact ht2.orthogonal y hy z hz he
  have hsource_inj : ∀ s : ℕ → ZMod t,
      Set.InjOn (sourceMap s) (↑Y : Set (Amb q r t)) := by
    intro s y hy z hz heq
    by_contra hne
    have hg := hcol s y hy z hz
    rw [if_neg hne] at hg
    have hsum : (∑ x ∈ X,
        star (productChar (dataMap x) (sourceMap s y)) *
          productChar (dataMap x) (sourceMap s z)) = (X.card : ℂ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun x _ => by
        rw [← heq]
        exact star_mul_self_of_norm_one (productChar_norm _ _))]
      simp
    rw [hsum] at hg
    have hpos : 0 < X.card := by
      rw [hs.card_eq]
      exact Finset.card_pos.mpr ⟨y, hy⟩
    exact (Nat.cast_ne_zero.mpr hpos.ne') hg
  have hspectral : ∀ s : ℕ → ZMod t,
      IsSpectralPair (X.image dataMap) (Y.image (sourceMap s)) := by
    intro s
    have htable : IsSpectralTable
        (fun (x : Amb q r t) (y : Amb q r t) =>
          productChar (dataMap x) (sourceMap s y)) X Y :=
      ⟨hs.card_eq, fun y hy z hz hne => by
        have h := hcol s y hy z hz
        rw [if_neg hne] at h
        exact h⟩
    exact htable.image dataMap (sourceMap s) hdata_inj (hsource_inj s)
      (fun x _ y _ => rfl)
  exact
    { spectral := hspectral
      data_inj := hdata_inj
      source_inj := hsource_inj
      data_card := Finset.card_image_of_injOn hdata_inj
      source_card := fun s => Finset.card_image_of_injOn (hsource_inj s)
      row_gram := hrow
      col_gram := hcol
      gram_independent := fun s s' x hx x' hx' => by
        rw [hrow s x hx x' hx', hrow s' x hx x' hx'] }


/-! ## Tiling complements and the original carry interface -/

/-- `T` is an actual translational complement of `X`: every group element
is uniquely `x + c`.  Same shape as `CRTBox.Tiles`, for a general group. -/
def TilesWith {G : Type*} [AddCommGroup G] (X : Finset G) (T : Set G) : Prop :=
  ∀ z : G, ∃! a : X × T, a.1.val + a.2.val = z

/-- `X` tiles its ambient group. -/
def TilesG {G : Type*} [AddCommGroup G] (X : Finset G) : Prop :=
  ∃ T : Set G, TilesWith X T

/-- Quotient lift: if `X` injects under a homomorphism `π` and `C'`
tiles the image `π(X)`, then the full preimage `π⁻¹(C')` tiles `X`. -/
theorem tilesWith_preimage {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (π : G → H) [DecidableEq H]
    (hadd : ∀ a b : G, π (a + b) = π a + π b)
    (hsub : ∀ a b : G, π (a - b) = π a - π b)
    {X : Finset G} (hinj : Set.InjOn π (↑X : Set G))
    {C' : Set H} (hC : TilesWith (X.image π) C') :
    TilesWith X (π ⁻¹' C') := by
  intro z
  obtain ⟨⟨⟨x', hx'⟩, ⟨c', hc'⟩⟩, ha, hua⟩ := hC (π z)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
  have ha' : π x + c' = π z := ha
  have hc_eq : π (z - x) = c' := by
    rw [hsub, ← ha', add_sub_cancel_left]
  refine ⟨(⟨x, hx⟩, ⟨z - x, by rw [Set.mem_preimage, hc_eq]; exact hc'⟩),
    add_sub_cancel x z, ?_⟩
  intro a ha_eq
  obtain ⟨⟨u, hu⟩, ⟨c, hc⟩⟩ := a
  have ha_eq' : u + c = z := ha_eq
  have hred := hua (⟨π u, Finset.mem_image_of_mem π hu⟩, ⟨π c, hc⟩) (by
    show π u + π c = π z
    rw [← hadd, ha_eq'])
  have hπu : π u = π x := congrArg (fun a => a.1.val) hred
  have hu_eq : u = x := hinj hu hx hπu
  have hc_eq2 : c = z - x := by
    rw [← ha_eq', hu_eq]
    exact (add_sub_cancel_left x c).symm
  exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hc_eq2)

/-- Data-side lift: the full preimage of a reduced data complement under
the quotient `dataMap` tiles the original data shore. -/
theorem tilesWith_data_preimage {X : Finset (Amb q r t)}
    (hinj : Set.InjOn dataMap (↑X : Set (Amb q r t)))
    {C' : Set (Red q r t)} (hC : TilesWith (X.image dataMap) C') :
    TilesWith X (dataMap ⁻¹' C') :=
  tilesWith_preimage dataMap dataMap_add dataMap_sub hinj hC

/-- Source-side inserted complement: insert one free original lowest
`t`-digit `w` on top of `t` times the third coordinate of a reduced
complement element; other coordinates unchanged. -/
def insertSet (C' : Set (Red q r t)) : Set (Amb q r t) :=
  {z | ∃ c ∈ C', ∃ w < t,
    z = (c.1, c.2.1, ((w + t * c.2.2.val : ℕ) : ZMod (t ^ 2)))}

/-- The carry shift for a target with low digit `w₀`:
`s(y₀) = c(y₀) = 1_{y₀ > w₀}`. -/
def carryShift (w₀ : ℕ) : ℕ → ZMod t :=
  fun b => if w₀ < b then 1 else 0

theorem insert_third_modEq {y z : Amb q r t} {c : Red q r t} {w : ℕ}
    (h : y.2.2 + ((w + t * c.2.2.val : ℕ) : ZMod (t ^ 2)) = z.2.2) :
    low y + w + t * (y.2.2.val / t + c.2.2.val) ≡ z.2.2.val [MOD t ^ 2] := by
  rw [third_split y] at h
  have hcast : ((low y + w + t * (y.2.2.val / t + c.2.2.val) : ℕ) :
      ZMod (t ^ 2)) = ((z.2.2.val : ℕ) : ZMod (t ^ 2)) := by
    have hsum : ((low y + w + t * (y.2.2.val / t + c.2.2.val) : ℕ) :
        ZMod (t ^ 2)) =
        ((low y + t * (y.2.2.val / t) : ℕ) : ZMod (t ^ 2)) +
          ((w + t * c.2.2.val : ℕ) : ZMod (t ^ 2)) := by
      push_cast
      ring
    rw [hsum, h, ZMod.natCast_zmod_val]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

theorem high_modEq_of_insert {y z : Amb q r t} {c : Red q r t}
    {w κ : ℕ}
    (hmod : low y + w + t * (y.2.2.val / t + c.2.2.val) ≡
      z.2.2.val [MOD t ^ 2])
    (hlowEq : low y + w = low z + t * κ) :
    y.2.2.val / t + c.2.2.val + κ ≡ z.2.2.val / t [MOD t] := by
  have hS : low y + w + t * (y.2.2.val / t + c.2.2.val) =
      low z + t * (y.2.2.val / t + c.2.2.val + κ) := by
    rw [hlowEq]; ring
  have hzval : z.2.2.val = low z + t * (z.2.2.val / t) := by
    unfold low
    rw [Nat.mod_add_div]
  rw [hS, hzval] at hmod
  have hmul := Nat.ModEq.add_left_cancel' (low z) hmod
  have hcancel := hmul.cancel_left_div_gcd (pow_pos (NeZero.pos t) 2)
  have hgcd : Nat.gcd (t ^ 2) t = t := by
    rw [pow_two, Nat.gcd_mul_left_left]
  have ht2t : t ^ 2 / t = t := by
    rw [pow_two, Nat.mul_div_cancel_left _ (NeZero.pos t)]
  rwa [hgcd, ht2t] at hcancel

/-- **Source carry lift.**  If one reduced complement `C'` tiles the
shifted source shore `Y.image (sourceMap s)` for *every* legal shift `s`
(the common-complement interface), then inserting a free low digit
(`insertSet C'`) tiles the original source shore `Y`.  For a target with
low digit `w₀`, the correcting free digit is unique and the reduced
decomposition used is the one at the carry shift `c(y₀) = 1_{y₀ > w₀}`;
this is exactly where "for every shift" is consumed, and it cannot be
replaced by each shifted shore tiling with its own complement. -/
theorem tilesWith_source_insert {Y : Finset (Amb q r t)}
    (hinj : ∀ s : ℕ → ZMod t, Set.InjOn (sourceMap s) (↑Y : Set (Amb q r t)))
    {C' : Set (Red q r t)}
    (hC : ∀ s : ℕ → ZMod t, TilesWith (Y.image (sourceMap s)) C') :
    TilesWith Y (insertSet C') := by
  classical
  intro z
  set s := carryShift (low z) with hs_def
  obtain ⟨⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩, ha, hua⟩ :=
    hC s (z.1, z.2.1, high z)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  have h1 : y.1 + c'.1 = z.1 := congrArg Prod.fst ha
  have h2 : y.2.1 + c'.2.1 = z.2.1 := congrArg (fun a => a.2.1) ha
  have h3 : (high y + s (low y)) + c'.2.2 = high z :=
    congrArg (fun a => a.2.2) ha
  -- the unique correcting free digit and its carry
  set w := (low z + t - low y) % t with hw_def
  have hw : w < t := Nat.mod_lt _ (NeZero.pos t)
  set κ := if low z < low y then 1 else 0 with hκ_def
  have hyl : low y < t := low_lt y
  have hzl : low z < t := low_lt z
  have hw_eq : low y + w = low z + t * κ := by
    by_cases hle : low y ≤ low z
    · have hκ : κ = 0 := if_neg (by omega)
      have hw' : w = low z - low y := by
        rw [hw_def, show low z + t - low y = t + (low z - low y) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hw', hκ]
      omega
    · have hκ : κ = 1 := if_pos (by omega)
      have hw' : w = low z + t - low y := by
        rw [hw_def, Nat.mod_eq_of_lt (by omega)]
      rw [hw', hκ]
      omega
  have hs_y : s (low y) = (κ : ZMod t) := by
    rw [hs_def, hκ_def]
    unfold carryShift
    by_cases hlt : low z < low y <;> simp [hlt]
  -- existence: insert the free digit over the reduced complement element
  set u : Amb q r t :=
    (c'.1, c'.2.1, ((w + t * c'.2.2.val : ℕ) : ZMod (t ^ 2))) with hu_def
  have hu : u ∈ insertSet C' := ⟨c', hc', w, hw, rfl⟩
  have hthird : y.2.2 + u.2.2 = z.2.2 := by
    have hmod : low y + w + t * (y.2.2.val / t + c'.2.2.val) ≡
        z.2.2.val [MOD t ^ 2] := by
      have hhigh : y.2.2.val / t + c'.2.2.val + κ ≡
          z.2.2.val / t [MOD t] := by
        have hcast : ((y.2.2.val / t + c'.2.2.val + κ : ℕ) : ZMod t) =
            ((z.2.2.val / t : ℕ) : ZMod t) := by
          have h3' := h3
          rw [hs_y] at h3'
          unfold high at h3'
          rw [← ZMod.natCast_zmod_val c'.2.2] at h3'
          push_cast
          push_cast at h3'
          linear_combination h3'
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      have hS : low y + w + t * (y.2.2.val / t + c'.2.2.val) =
          low z + t * (y.2.2.val / t + c'.2.2.val + κ) := by
        rw [hw_eq]; ring
      have hzval : z.2.2.val = low z + t * (z.2.2.val / t) := by
        unfold low
        rw [Nat.mod_add_div]
      rw [hS, hzval]
      exact Nat.ModEq.add_left _ (by
        have h := hhigh.mul_left' t
        simpa [pow_two] using h)
    have hcast : ((low y + w + t * (y.2.2.val / t + c'.2.2.val) : ℕ) :
        ZMod (t ^ 2)) = z.2.2 := by
      rw [← ZMod.natCast_zmod_val z.2.2]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rw [third_split y]
    show ((low y + t * (y.2.2.val / t) : ℕ) : ZMod (t ^ 2)) +
        ((w + t * c'.2.2.val : ℕ) : ZMod (t ^ 2)) = z.2.2
    have hsum : ((low y + t * (y.2.2.val / t) : ℕ) : ZMod (t ^ 2)) +
          ((w + t * c'.2.2.val : ℕ) : ZMod (t ^ 2)) =
        ((low y + w + t * (y.2.2.val / t + c'.2.2.val) : ℕ) :
          ZMod (t ^ 2)) := by
      push_cast
      ring
    rw [hsum, hcast]
  refine ⟨(⟨y, hy⟩, ⟨u, hu⟩), ?_, ?_⟩
  · exact Prod.ext h1 (Prod.ext h2 hthird)
  · -- uniqueness
    intro a ha_eq
    obtain ⟨⟨y₁, hy₁⟩, ⟨u₁, hu₁⟩⟩ := a
    obtain ⟨c, hc, w₁, hw₁, rfl⟩ := hu₁
    have h1₁ : y₁.1 + c.1 = z.1 := congrArg Prod.fst ha_eq
    have h2₁ : y₁.2.1 + c.2.1 = z.2.1 := congrArg (fun a => a.2.1) ha_eq
    have h3₁ : y₁.2.2 + ((w₁ + t * c.2.2.val : ℕ) : ZMod (t ^ 2)) =
        z.2.2 := congrArg (fun a => a.2.2) ha_eq
    have hmod₁ := insert_third_modEq h3₁
    -- low-digit equation and carry of this decomposition
    have hlowmod : (low y₁ + w₁) % t = low z := by
      have h := hmod₁.of_dvd (dvd_pow_self t (two_ne_zero))
      have hS : (low y₁ + w₁ + t * (y₁.2.2.val / t + c.2.2.val)) % t =
          (low y₁ + w₁) % t := Nat.add_mul_mod_self_left _ _ _
      unfold Nat.ModEq at h
      rw [hS] at h
      exact h
    set κ₁ := (low y₁ + w₁) / t with hκ₁_def
    have hlowEq₁ : low y₁ + w₁ = low z + t * κ₁ := by
      have h := Nat.div_add_mod (low y₁ + w₁) t
      rw [hlowmod, ← hκ₁_def] at h
      omega
    have hκ₁_le : κ₁ ≤ 1 := by
      have h1lt : low y₁ < t := low_lt y₁
      rw [hκ₁_def, Nat.div_le_iff_le_mul_add_pred (NeZero.pos t)]
      omega
    have hs_y₁ : s (low y₁) = (κ₁ : ZMod t) := by
      have h1lt : low y₁ < t := low_lt y₁
      have hκ01 : κ₁ = 0 ∨ κ₁ = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp hκ₁_le
      by_cases hlt : low z < low y₁
      · have hκ₁ : κ₁ = 1 := by
          rcases hκ01 with h | h
          · exfalso
            have hcopy := hlowEq₁
            rw [h] at hcopy
            simp only [mul_zero, add_zero] at hcopy
            omega
          · exact h
        rw [hs_def, hκ₁]
        show carryShift (low z) (low y₁) = ((1 : ℕ) : ZMod t)
        unfold carryShift
        rw [if_pos hlt]
        simp
      · have hκ₁ : κ₁ = 0 := by
          rcases hκ01 with h | h
          · exact h
          · exfalso
            have hcopy := hlowEq₁
            rw [h] at hcopy
            simp only [mul_one] at hcopy
            omega
        rw [hs_def, hκ₁]
        show carryShift (low z) (low y₁) = ((0 : ℕ) : ZMod t)
        unfold carryShift
        rw [if_neg hlt]
        simp
    -- this decomposition induces a reduced decomposition at shift `s`
    have hred_eq : sourceMap s y₁ + c = (z.1, z.2.1, high z) := by
      refine Prod.ext h1₁ (Prod.ext h2₁ ?_)
      have hhigh := high_modEq_of_insert hmod₁ hlowEq₁
      show (high y₁ + s (low y₁)) + c.2.2 = high z
      rw [hs_y₁]
      unfold high
      rw [← ZMod.natCast_zmod_val c.2.2]
      push_cast
      rw [show ((y₁.2.2.val / t : ℕ) : ZMod t) + (κ₁ : ZMod t) +
          ((c.2.2.val : ℕ) : ZMod t) =
          ((y₁.2.2.val / t + c.2.2.val + κ₁ : ℕ) : ZMod t) by push_cast; ring]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hhigh
    have hred := hua (⟨sourceMap s y₁, Finset.mem_image_of_mem _ hy₁⟩,
      ⟨c, hc⟩) hred_eq
    have hsrc : sourceMap s y₁ = sourceMap s y :=
      congrArg (fun a => a.1.val) hred
    have hc_eq : c = c' := congrArg (fun a => a.2.val) hred
    have hy_eq : y₁ = y := hinj s hy₁ hy hsrc
    -- free digit uniqueness
    have hw_eq₁ : w₁ = w := by
      have hmodw : w₁ ≡ w [MOD t] := by
        have h₁ : low y₁ + w₁ ≡ low y + w [MOD t] := by
          unfold Nat.ModEq
          rw [hlowmod]
          have h := congrArg (· % t) hw_eq
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzl] at h
          exact h.symm
        rw [hy_eq] at h₁
        exact Nat.ModEq.add_left_cancel' _ h₁
      exact hmodw.eq_of_lt_of_lt hw₁ hw
    refine Prod.ext (Subtype.ext hy_eq) (Subtype.ext ?_)
    show (c.1, c.2.1, ((w₁ + t * c.2.2.val : ℕ) : ZMod (t ^ 2))) = u
    rw [hu_def, hc_eq, hw_eq₁]


/-! ## The binary case: genuine subgroup and quotient

For `t = 2` the missing source low label is unary: every source point has
the same low digit `a`.  Translating it to `0` puts the source shore in
the subgroup `2C₄ × H`, the image of the genuine subgroup embedding
`subgroupEmbed : Red q r 2 → Amb q r 2`.  A reduced source complement
lifts through this embedding and extends by the coset representatives
`{(0,0,0), (0,0,1)}`; the data side lifts by full preimage through the
quotient `dataMap` as before.  No common-complement/canonical input is
needed here. -/

/-- Subgroup embedding `C_{q²} × C_{r²} × C₂ → C_{q²} × C_{r²} × C₄`,
third coordinate `w ↦ 2w`. -/
def subgroupEmbed (c : Red q r 2) : Amb q r 2 :=
  (c.1, c.2.1, ((2 * c.2.2.val : ℕ) : ZMod (2 ^ 2)))

theorem subgroupEmbed_injective : Function.Injective (subgroupEmbed (q := q) (r := r)) := by
  intro a b h
  have h1 : a.1 = b.1 := congrArg (fun x : Amb q r 2 => x.1) h
  have h2 : a.2.1 = b.2.1 := congrArg (fun x : Amb q r 2 => x.2.1) h
  have h3 : ((2 * a.2.2.val : ℕ) : ZMod (2 ^ 2)) =
      ((2 * b.2.2.val : ℕ) : ZMod (2 ^ 2)) :=
    congrArg (fun x : Amb q r 2 => x.2.2) h
  have ha2 : a.2.2.val < 2 := ZMod.val_lt _
  have hb2 : b.2.2.val < 2 := ZMod.val_lt _
  have hval : a.2.2.val = b.2.2.val := by
    have h4 := congrArg ZMod.val h3
    rw [ZMod.val_natCast_of_lt (by omega : 2 * a.2.2.val < 2 ^ 2),
      ZMod.val_natCast_of_lt (by omega : 2 * b.2.2.val < 2 ^ 2)] at h4
    omega
  exact Prod.ext h1 (Prod.ext h2 (ZMod.val_injective _ hval))

theorem subgroupEmbed_add (a b : Red q r 2) :
    subgroupEmbed (a + b) = subgroupEmbed a + subgroupEmbed b := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show ((2 * (a.2.2 + b.2.2).val : ℕ) : ZMod (2 ^ 2)) =
    ((2 * a.2.2.val : ℕ) : ZMod (2 ^ 2)) +
      ((2 * b.2.2.val : ℕ) : ZMod (2 ^ 2))
  have ha2 : a.2.2.val < 2 := ZMod.val_lt _
  have hb2 : b.2.2.val < 2 := ZMod.val_lt _
  rw [ZMod.val_add]
  interval_cases h : a.2.2.val <;> interval_cases h' : b.2.2.val <;>
    decide

theorem castHom_eq_low_cast (a : ZMod (t ^ 2)) :
    ZMod.castHom (dvd_pow_self t (two_ne_zero)) (ZMod t) a =
      ((a.val % t : ℕ) : ZMod t) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
  exact (ZMod.natCast_mod a.val t).symm

/-- Coset representatives for the subgroup `subgroupEmbed`. -/
def cosetReps : Set (Amb q r 2) := {(0, 0, 0), (0, 0, 1)}

/-- Binary subgroup complement: lift a reduced complement through
`subgroupEmbed` and extend by coset representatives. -/
def subgroupInsertSet (C' : Set (Red q r 2)) : Set (Amb q r 2) :=
  {z | ∃ c ∈ C', ∃ ρ ∈ cosetReps, subgroupEmbed c + ρ = z}

theorem tilesWith_subgroup_insert {Y' : Finset (Red q r 2)}
    {C' : Set (Red q r 2)} (hC : TilesWith Y' C') :
    TilesWith (Y'.image subgroupEmbed) (subgroupInsertSet C') := by
  classical
  intro z
  set r₀ : Amb q r 2 := (0, 0, ((low z : ℕ) : ZMod (2 ^ 2))) with hr₀_def
  have hzl : low z < 2 := low_lt z
  have hr₀ : r₀ ∈ cosetReps := by
    have h01 : low z = 0 ∨ low z = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega)
    rcases h01 with h | h <;> simp [cosetReps, hr₀_def, h]
  set g : Red q r 2 := (z.1, z.2.1, high z) with hg_def
  have hgz : subgroupEmbed g + r₀ = z := by
    refine Prod.ext (by simp [subgroupEmbed, hr₀_def, hg_def])
      (Prod.ext (by simp [subgroupEmbed, hr₀_def, hg_def]) ?_)
    show ((2 * (high z).val : ℕ) : ZMod (2 ^ 2)) +
        ((low z : ℕ) : ZMod (2 ^ 2)) = z.2.2
    rw [high_val]
    conv_rhs => rw [third_split z]
    push_cast
    ring
  obtain ⟨⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩, ha, hua⟩ := hC g
  have ha' : y' + c' = g := ha
  refine ⟨(⟨subgroupEmbed y', Finset.mem_image_of_mem _ hy'⟩,
    ⟨subgroupEmbed c' + r₀, ⟨c', hc', r₀, hr₀, rfl⟩⟩), ?_, ?_⟩
  · show subgroupEmbed y' + (subgroupEmbed c' + r₀) = z
    rw [← add_assoc, ← subgroupEmbed_add, ha']
    exact hgz
  · intro a ha_eq
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := a
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨c, hc, ρ, hρ, rfl⟩ := hv
    have ha_eq' : subgroupEmbed y₁ + (subgroupEmbed c + ρ) = z := ha_eq
    -- the coset representative is forced by the low digit of `z`
    have hρ_eq : ρ = r₀ := by
      have hlow : ((low z : ℕ) : ZMod 2) =
          ZMod.castHom (dvd_pow_self 2 (two_ne_zero)) (ZMod 2) ρ.2.2 := by
        have hcast := congrArg
          (fun w : Amb q r 2 =>
            ZMod.castHom (dvd_pow_self 2 (two_ne_zero)) (ZMod 2) w.2.2)
          ha_eq'
        rw [castHom_eq_low_cast z.2.2] at hcast
        show ((z.2.2.val % 2 : ℕ) : ZMod 2) = _
        rw [← hcast]
        have hzero : ∀ d : Red q r 2,
            ZMod.castHom (dvd_pow_self 2 (two_ne_zero)) (ZMod 2)
              (subgroupEmbed d).2.2 = 0 := by
          intro d
          show ZMod.castHom _ _ ((2 * d.2.2.val : ℕ) : ZMod (2 ^ 2)) = 0
          rw [castHom_eq_low_cast,
            ZMod.val_natCast_of_lt (by
              have hlt := ZMod.val_lt d.2.2
              omega : 2 * d.2.2.val < 2 ^ 2),
            Nat.mul_mod_right]
          simp
        show ZMod.castHom _ _ ((subgroupEmbed y₁).2.2 +
          ((subgroupEmbed c).2.2 + ρ.2.2)) = _
        rw [map_add, map_add, hzero, hzero, zero_add, zero_add]
      have h01 : low z = 0 ∨ low z = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega)
      have hρ01 : ρ = (0, 0, 0) ∨ ρ = (0, 0, 1) := by
        simpa [cosetReps] using hρ
      rcases h01 with hz0 | hz1 <;> rcases hρ01 with hρ0 | hρ1
      · simp [hr₀_def, hz0, hρ0]
      · rw [hz0, hρ1] at hlow
        simp at hlow
      · rw [hz1, hρ0] at hlow
        simp at hlow
      · simp [hr₀_def, hz1, hρ1]
    -- hence a reduced decomposition of `g`
    have hred : y₁ + c = g := by
      apply subgroupEmbed_injective
      have hsum : subgroupEmbed y₁ + subgroupEmbed c =
          subgroupEmbed g := by
        have h := ha_eq'
        rw [hρ_eq, ← hgz] at h
        have h' : (subgroupEmbed y₁ + subgroupEmbed c) + r₀ =
            subgroupEmbed g + r₀ := by
          rw [add_assoc]
          exact h
        exact add_right_cancel h'
      rw [subgroupEmbed_add]
      exact hsum
    have huniq := hua (⟨y₁, hy₁⟩, ⟨c, hc⟩) hred
    have hy_eq : y₁ = y' := congrArg (fun a => a.1.val) huniq
    have hc_eq : c = c' := congrArg (fun a => a.2.val) huniq
    refine Prod.ext (Subtype.ext (by
      show subgroupEmbed y₁ = subgroupEmbed y'
      rw [hy_eq])) (Subtype.ext ?_)
    show subgroupEmbed c + ρ = subgroupEmbed c' + r₀
    rw [hc_eq, hρ_eq]

/-- Translating a shore does not change its complements. -/
theorem tilesWith_of_image_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Y : Finset G} {C : Set G} (d : G)
    (hC : TilesWith (Y.image (· + d)) C) : TilesWith Y C := by
  classical
  intro z
  obtain ⟨⟨⟨u, hu⟩, ⟨c, hc⟩⟩, ha, hua⟩ := hC (z + d)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
  have ha' : (y + d) + c = z + d := ha
  refine ⟨(⟨y, hy⟩, ⟨c, hc⟩), by
    have h : (y + c) + d = z + d := by
      rw [← ha']; abel
    exact add_right_cancel h, ?_⟩
  intro a ha_eq
  obtain ⟨⟨y₁, hy₁⟩, ⟨c₁, hc₁⟩⟩ := a
  have ha_eq' : y₁ + c₁ = z := ha_eq
  have huniq := hua (⟨y₁ + d, Finset.mem_image_of_mem _ hy₁⟩, ⟨c₁, hc₁⟩)
    (by show (y₁ + d) + c₁ = z + d; rw [← ha_eq']; abel)
  have hy_eq : y₁ = y := by
    have h := congrArg (fun a => a.1.val) huniq
    exact add_right_cancel h
  have hc_eq : c₁ = c := congrArg (fun a => a.2.val) huniq
  exact Prod.ext (Subtype.ext hy_eq) (Subtype.ext hc_eq)

theorem subgroupEmbed_sourceMap_zero_of_low_eq {y : Amb q r 2} {a : ℕ}
    (hy : low y = a) :
    subgroupEmbed (sourceMap (fun _ => 0) y) =
      y - (0, 0, ((a : ℕ) : ZMod (2 ^ 2))) := by
  refine Prod.ext (by simp [subgroupEmbed, sourceMap])
    (Prod.ext (by simp [subgroupEmbed, sourceMap]) ?_)
  show ((2 * (sourceMap (fun _ => 0) y).2.2.val : ℕ) : ZMod (2 ^ 2)) =
    y.2.2 - ((a : ℕ) : ZMod (2 ^ 2))
  have hval : (sourceMap (fun _ => 0) y).2.2.val = y.2.2.val / 2 := by
    show (high y + 0).val = _
    rw [add_zero, high_val]
  rw [hval]
  conv_rhs => rw [third_split y, hy]
  push_cast
  ring

/-- Binary source lift: from a complement of the unshifted reduced source
shore, an original source complement, via translation into the subgroup
and the subgroup/coset lift. -/
theorem tilesWith_binary_source {Y : Finset (Amb q r 2)}
    (miss : ∃ b < 2, ∀ y ∈ Y, low y ≠ b)
    {C' : Set (Red q r 2)}
    (hC : TilesWith (Y.image (sourceMap (fun _ => 0))) C') :
    ∃ C₀ : Set (Amb q r 2), TilesWith Y C₀ := by
  classical
  obtain ⟨b, hb, hm⟩ := miss
  set a := 1 - b with ha_def
  have hlow : ∀ y ∈ Y, low y = a := by
    intro y hy
    have h1 : low y < 2 := low_lt y
    have h2 := hm y hy
    omega
  set d : Amb q r 2 := -(0, 0, ((a : ℕ) : ZMod (2 ^ 2))) with hd_def
  have himage : Y.image (· + d) =
      (Y.image (sourceMap (fun _ => 0))).image subgroupEmbed := by
    ext u
    constructor
    · intro hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_image.mpr
        ⟨sourceMap (fun _ => 0) y, Finset.mem_image_of_mem _ hy, ?_⟩
      rw [subgroupEmbed_sourceMap_zero_of_low_eq (hlow y hy), hd_def,
        sub_eq_add_neg]
    · intro hu
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      rw [subgroupEmbed_sourceMap_zero_of_low_eq (hlow y hy), hd_def,
        sub_eq_add_neg]
  refine ⟨subgroupInsertSet C', ?_⟩
  apply tilesWith_of_image_add d
  rw [himage]
  exact tilesWith_subgroup_insert hC

/-! ## Endpoint supplies (explicit inputs, not proved here) and assembly -/

/-- **Note-207 canonical supply, exact signature needed.**  For odd
singleton `t`, every reduced data shore `X'` in
`C_{q²} × C_{r²} × C_t` has a canonical complement `C'` (depending only
on `X'`) tiling *every* source shore `Y'` spectral to `X'`.  This is
the common-complement content of note-207 (both shores tile canonically,
reciprocal pure lists); it is registered here as an explicit hypothesis.
It does **not** follow from each shifted reduced pair tiling separately,
and no proof of it is claimed in this file. -/
def OddSingletonCanonicalSupply (q r t : ℕ) [NeZero q] [NeZero r]
    [NeZero t] : Prop :=
  ∀ X' : Finset (Red q r t), ∃ C' : Set (Red q r t),
    ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' → TilesWith Y' C'

/-- **Binary singleton endpoint, exact signature needed.**  Every genuine
spectral pair in `C_{q²} × C_{r²} × C₂` has both shores tiling
(public all-placement scope, Hexagon 2612.00680v2).  Registered as an
explicit hypothesis; no proof is claimed in this file, and no canonical
reciprocity is required in the binary case. -/
def BinarySingletonEndpointSupply (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  ∀ X' Y' : Finset (Red q r 2), IsSpectralPair X' Y' →
    (∃ C' : Set (Red q r 2), TilesWith X' C') ∧
      (∃ D' : Set (Red q r 2), TilesWith Y' D')

/-- Odd missing-label branch, assembled: reduction + note-207 canonical
common complement + carry lift (source) and quotient preimage (data)
give tilings of both original shores. -/
theorem tiles_of_odd_canonical (ht : t.Prime) (hq : q.Prime)
    (hr : r.Prime) (htq : t ≠ q) (htr : t ≠ r) (_ht2 : t ≠ 2)
    (hsupply : OddSingletonCanonicalSupply q r t)
    {X Y : Finset (Amb q r t)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < t, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  classical
  have red := square_missing_reduction ht hq hr htq htr hs miss
  obtain ⟨C', hC'⟩ := hsupply (X.image dataMap)
  have hCcommon : ∀ s : ℕ → ZMod t,
      TilesWith (Y.image (sourceMap s)) C' :=
    fun s => hC' _ (red.spectral s)
  obtain ⟨D', hD'⟩ := hsupply (Y.image (sourceMap (fun _ => 0)))
  have hDtiles : TilesWith (X.image dataMap) D' :=
    hD' _ (red.spectral (fun _ => 0)).symm
  exact ⟨⟨dataMap ⁻¹' D', tilesWith_data_preimage red.data_inj hDtiles⟩,
    ⟨insertSet C', tilesWith_source_insert red.source_inj hCcommon⟩⟩

/-- Binary missing-label branch, assembled: reduction + binary singleton
endpoint + subgroup/coset lift (source) and quotient preimage (data)
give tilings of both original shores. -/
theorem tiles_of_binary_endpoint (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hsupply : BinarySingletonEndpointSupply q r)
    {X Y : Finset (Amb q r 2)} (hs : IsSpectralPair X Y)
    (miss : ∃ b < 2, ∀ y ∈ Y, low y ≠ b) :
    TilesG X ∧ TilesG Y := by
  classical
  have red := square_missing_reduction (t := 2) Nat.prime_two hq hr
    (fun h => hq2 h.symm) (fun h => hr2 h.symm) hs miss
  obtain ⟨⟨D', hD'⟩, ⟨C', hC'⟩⟩ :=
    hsupply _ _ (red.spectral (fun _ => 0))
  obtain ⟨C₀, hC₀⟩ := tilesWith_binary_source miss hC'
  exact ⟨⟨dataMap ⁻¹' D', tilesWith_data_preimage red.data_inj hD'⟩,
    ⟨C₀, hC₀⟩⟩


/-! ## Two call examples through the new entries

The subgroup/quotient pair on the third axis: data points
`(0,0,i)`, `i ∈ Fin t`, source points `(0,0,t·j)`, `j ∈ Fin t`.  The
source shore misses every nonzero low label.  Both examples below go
through `square_missing_reduction` and the actual lift entries
(carry insertion for odd `t = 3`, subgroup/coset for `t = 2`), with the
explicit reduced complement `{c | c.2.2 = 0}`; no endpoint supply is
assumed in the examples. -/

def exampleData : Finset (Amb q r t) :=
  Finset.univ.image (fun i : Fin t => (0, 0, ((i.val : ℕ) : ZMod (t ^ 2))))

def exampleSource : Finset (Amb q r t) :=
  Finset.univ.image
    (fun j : Fin t => (0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))))

theorem stdAddChar_sq_t_mul_nat (a : ℕ) :
    ZMod.stdAddChar ((t * a : ℕ) : ZMod (t ^ 2)) =
      ZMod.stdAddChar ((a : ℕ) : ZMod t) := by
  simp only [← Int.cast_natCast (R := ZMod _), ZMod.stdAddChar_coe,
    Nat.cast_mul, Nat.cast_pow]
  congr 1
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  field_simp
  push_cast
  ring

theorem exampleData_injective :
    Function.Injective
      (fun i : Fin t => (0, 0, ((i.val : ℕ) : ZMod (t ^ 2))) :
        Fin t → Amb q r t) := by
  intro i i' h
  have h3 := congrArg (fun x : Amb q r t => x.2.2) h
  have hi : i.val < t ^ 2 :=
    lt_of_lt_of_le i.isLt (Nat.le_self_pow (two_ne_zero) t)
  have hi' : i'.val < t ^ 2 :=
    lt_of_lt_of_le i'.isLt (Nat.le_self_pow (two_ne_zero) t)
  have hval := congrArg ZMod.val h3
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hi'] at hval
  exact Fin.ext hval

theorem exampleSource_injective :
    Function.Injective
      (fun j : Fin t => (0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))) :
        Fin t → Amb q r t) := by
  intro j j' h
  have h3 := congrArg (fun x : Amb q r t => x.2.2) h
  have hj : t * j.val < t ^ 2 := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_left (NeZero.pos t)).mpr j.isLt
  have hj' : t * j'.val < t ^ 2 := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_left (NeZero.pos t)).mpr j'.isLt
  have hval := congrArg ZMod.val h3
  rw [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hj'] at hval
  exact Fin.ext (Nat.mul_left_cancel (NeZero.pos t) hval)

theorem example_spectral (ht : t.Prime) :
    IsSpectralPair (exampleData (q := q) (r := r) (t := t))
      (exampleSource (q := q) (r := r) (t := t)) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold exampleData exampleSource
    rw [Finset.card_image_of_injective _ exampleData_injective,
      Finset.card_image_of_injective _ exampleSource_injective]
  · intro y hy z hz hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz
    have hjl : j ≠ l := fun e => hne (by rw [e])
    unfold Selector.gram exampleData
    rw [Finset.sum_image (fun i _ i' _ h => exampleData_injective h)]
    -- each summand is a power of the primitive `t`-th root `ω`
    set ω : ℂ := ZMod.stdAddChar
      (((l.val : ℕ) : ZMod t) - ((j.val : ℕ) : ZMod t)) with hω_def
    have hterm : ∀ i : Fin t,
        star (productChar ((0, 0, ((i.val : ℕ) : ZMod (t ^ 2))) :
              Amb q r t)
            ((0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))) : Amb q r t)) *
          productChar ((0, 0, ((i.val : ℕ) : ZMod (t ^ 2))) : Amb q r t)
            ((0, 0, ((t * l.val : ℕ) : ZMod (t ^ 2))) : Amb q r t) =
          ω ^ i.val := by
      intro i
      unfold productChar
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, one_mul,
        ← Nat.cast_mul]
      rw [show i.val * (t * j.val) = t * (i.val * j.val) by ring,
        show i.val * (t * l.val) = t * (i.val * l.val) by ring,
        stdAddChar_sq_t_mul_nat, stdAddChar_sq_t_mul_nat, phase]
      rw [hω_def, ← AddChar.map_nsmul_eq_pow]
      congr 1
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Fin.sum_univ_eq_sum_range (fun i => ω ^ i) t]
    -- `ω` is a primitive `t`-th root of unity
    have hd_ne : ((l.val : ℕ) : ZMod t) - ((j.val : ℕ) : ZMod t) ≠ 0 := by
      rw [sub_ne_zero]
      intro hcast
      have hmod : l.val ≡ j.val [MOD t] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      exact hjl (Fin.ext (hmod.eq_of_lt_of_lt l.isLt j.isLt).symm)
    set d : ZMod t := ((l.val : ℕ) : ZMod t) - ((j.val : ℕ) : ZMod t)
      with hd_def
    have hdval_pos : 0 < d.val := ZMod.val_pos.mpr hd_ne
    have hdval_lt : d.val < t := ZMod.val_lt d
    have hω_eq : ω = (ZMod.stdAddChar (1 : ZMod t)) ^ d.val := by
      rw [hω_def, ← ZMod.natCast_zmod_val d,
        ← AddChar.map_nsmul_eq_pow]
      congr 1
      simp [nsmul_eq_mul]
    have hprim : IsPrimitiveRoot ω t := by
      rw [hω_eq]
      exact (CoarseChar.prim t).pow_of_coprime d.val
        (Nat.Coprime.symm
          ((Nat.Prime.coprime_iff_not_dvd ht).mpr
            (Nat.not_dvd_of_pos_of_lt hdval_pos hdval_lt)))
    exact hprim.geom_sum_eq_zero ht.one_lt

theorem example_miss (ht : t.Prime) :
    ∃ b < t, ∀ y ∈ exampleSource (q := q) (r := r) (t := t), low y ≠ b := by
  refine ⟨1, ht.one_lt, ?_⟩
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  show low (0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))) ≠ 1
  unfold low
  have hj : t * j.val < t ^ 2 := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_left (NeZero.pos t)).mpr j.isLt
  rw [ZMod.val_natCast_of_lt hj, Nat.mul_mod_right]
  exact zero_ne_one

/-- Explicit reduced complement `{c | c.2.2 = 0}` for a reduced shore
covering the third axis at first coordinates `0`. -/
theorem tilesWith_of_third_cover {Y' : Finset (Red q r t)}
    (hcover : ∀ w : ZMod t, (0, 0, w) ∈ Y')
    (hfirst : ∀ y ∈ Y', y.1 = 0 ∧ y.2.1 = 0) :
    TilesWith Y' {c : Red q r t | c.2.2 = 0} := by
  intro z
  refine ⟨(⟨(0, 0, z.2.2), hcover _⟩, ⟨(z.1, z.2.1, 0), rfl⟩), ?_, ?_⟩
  · exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  · intro a ha_eq
    obtain ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ := a
    have ha' : y + c = z := ha_eq
    have hc0 : c.2.2 = 0 := hc
    obtain ⟨hy1, hy2⟩ := hfirst y hy
    have h1 : y.1 + c.1 = z.1 := congrArg (fun x : Red q r t => x.1) ha'
    have h2 : y.2.1 + c.2.1 = z.2.1 :=
      congrArg (fun x : Red q r t => x.2.1) ha'
    have h3 : y.2.2 + c.2.2 = z.2.2 :=
      congrArg (fun x : Red q r t => x.2.2) ha'
    rw [hy1, zero_add] at h1
    rw [hy2, zero_add] at h2
    rw [hc0, add_zero] at h3
    exact Prod.ext
      (Subtype.ext (Prod.ext hy1 (Prod.ext hy2 h3)))
      (Subtype.ext (Prod.ext h1 (Prod.ext h2 hc0)))

theorem exampleSource_image_sourceMap_cover (s : ℕ → ZMod t)
    (w : ZMod t) :
    (0, 0, w) ∈ (exampleSource (q := q) (r := r) (t := t)).image
      (sourceMap s) := by
  classical
  set j : Fin t := ⟨(w - s 0).val, ZMod.val_lt _⟩ with hj_def
  refine Finset.mem_image.mpr
    ⟨(0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))),
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
  have hj : t * j.val < t ^ 2 := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_left (NeZero.pos t)).mpr j.isLt
  have hlow : low ((0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))) : Amb q r t) = 0 := by
    unfold low
    rw [ZMod.val_natCast_of_lt hj, Nat.mul_mod_right]
  have hhigh : high ((0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))) : Amb q r t) =
      w - s 0 := by
    unfold high
    rw [ZMod.val_natCast_of_lt hj,
      Nat.mul_div_cancel_left _ (NeZero.pos t)]
    show ((j.val : ℕ) : ZMod t) = w - s 0
    rw [hj_def]
    exact ZMod.natCast_zmod_val _
  show sourceMap s ((0, 0, ((t * j.val : ℕ) : ZMod (t ^ 2))) : Amb q r t) =
    (0, 0, w)
  unfold sourceMap
  rw [hlow, hhigh, sub_add_cancel]

theorem exampleData_image_dataMap_cover (w : ZMod t) :
    (0, 0, w) ∈ (exampleData (q := q) (r := r) (t := t)).image dataMap := by
  classical
  set i : Fin t := ⟨w.val, ZMod.val_lt _⟩ with hi_def
  refine Finset.mem_image.mpr
    ⟨(0, 0, ((i.val : ℕ) : ZMod (t ^ 2))),
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
  have hi : i.val < t ^ 2 :=
    lt_of_lt_of_le i.isLt (Nat.le_self_pow (two_ne_zero) t)
  show dataMap (0, 0, ((i.val : ℕ) : ZMod (t ^ 2))) = (0, 0, w)
  unfold dataMap low
  rw [ZMod.val_natCast_of_lt hi, hi_def]
  simp only [Prod.mk.injEq, true_and]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt w)]
  exact ZMod.natCast_zmod_val w

theorem example_image_first_coords_source (s : ℕ → ZMod t) :
    ∀ y ∈ (exampleSource (q := q) (r := r) (t := t)).image (sourceMap s),
      y.1 = 0 ∧ y.2.1 = 0 := by
  intro y hy
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy₀
  exact ⟨rfl, rfl⟩

theorem example_image_first_coords_data :
    ∀ y ∈ (exampleData (q := q) (r := r) (t := t)).image dataMap,
      y.1 = 0 ∧ y.2.1 = 0 := by
  intro y hy
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₀
  exact ⟨rfl, rfl⟩

/-- Odd call example (`q=2, r=5, t=3`): reduction, then data quotient
preimage and source carry insertion with the common explicit complement
`{c | c.2.2 = 0}` (valid for every shift). -/
theorem example_odd :
    TilesG (exampleData (q := 2) (r := 5) (t := 3)) ∧
      TilesG (exampleSource (q := 2) (r := 5) (t := 3)) ∧
      Reduction (exampleData (q := 2) (r := 5) (t := 3))
        (exampleSource (q := 2) (r := 5) (t := 3)) := by
  classical
  have ht : Nat.Prime 3 := Nat.prime_three
  have hs := example_spectral (q := 2) (r := 5) (t := 3) ht
  have miss := example_miss (q := 2) (r := 5) (t := 3) ht
  have red := square_missing_reduction ht Nat.prime_two (by decide)
    (by decide) (by decide) hs miss
  have hCcommon : ∀ s : ℕ → ZMod 3,
      TilesWith ((exampleSource (q := 2) (r := 5) (t := 3)).image
        (sourceMap s)) {c : Red 2 5 3 | c.2.2 = 0} :=
    fun s => tilesWith_of_third_cover
      (exampleSource_image_sourceMap_cover s)
      (example_image_first_coords_source s)
  have hD : TilesWith ((exampleData (q := 2) (r := 5) (t := 3)).image
      dataMap) {c : Red 2 5 3 | c.2.2 = 0} :=
    tilesWith_of_third_cover exampleData_image_dataMap_cover
      example_image_first_coords_data
  exact ⟨⟨dataMap ⁻¹' {c : Red 2 5 3 | c.2.2 = 0},
      tilesWith_data_preimage red.data_inj hD⟩,
    ⟨insertSet {c : Red 2 5 3 | c.2.2 = 0},
      tilesWith_source_insert red.source_inj hCcommon⟩, red⟩

/-- Binary call example (`q=3, r=5, t=2`): reduction, then data quotient
preimage and source subgroup/coset lift with the explicit reduced
complement `{c | c.2.2 = 0}`. -/
theorem example_binary :
    TilesG (exampleData (q := 3) (r := 5) (t := 2)) ∧
      TilesG (exampleSource (q := 3) (r := 5) (t := 2)) ∧
      Reduction (exampleData (q := 3) (r := 5) (t := 2))
        (exampleSource (q := 3) (r := 5) (t := 2)) := by
  classical
  have ht : Nat.Prime 2 := Nat.prime_two
  have hs := example_spectral (q := 3) (r := 5) (t := 2) ht
  have miss := example_miss (q := 3) (r := 5) (t := 2) ht
  have red := square_missing_reduction ht Nat.prime_three (by decide)
    (by decide) (by decide) hs miss
  have hC0 : TilesWith ((exampleSource (q := 3) (r := 5) (t := 2)).image
      (sourceMap (fun _ => 0))) {c : Red 3 5 2 | c.2.2 = 0} :=
    tilesWith_of_third_cover
      (exampleSource_image_sourceMap_cover (fun _ => 0))
      (example_image_first_coords_source (fun _ => 0))
  have hD : TilesWith ((exampleData (q := 3) (r := 5) (t := 2)).image
      dataMap) {c : Red 3 5 2 | c.2.2 = 0} :=
    tilesWith_of_third_cover exampleData_image_dataMap_cover
      example_image_first_coords_data
  obtain ⟨C₀, hC₀⟩ := tilesWith_binary_source miss hC0
  exact ⟨⟨dataMap ⁻¹' {c : Red 3 5 2 | c.2.2 = 0},
      tilesWith_data_preimage red.data_inj hD⟩, ⟨C₀, hC₀⟩, red⟩

#check @square_missing_reduction
#check @row_gram
#check @oldBin_zero_of_low_ne
#check @oldBin_zero_of_low_eq_highNat_ne
#check @tilesWith_data_preimage
#check @tilesWith_source_insert
#check @tilesWith_binary_source
#check @tilesWith_subgroup_insert
#check @OddSingletonCanonicalSupply
#check @BinarySingletonEndpointSupply
#check @tiles_of_odd_canonical
#check @tiles_of_binary_endpoint
#check @example_odd
#check @example_binary
#print axioms square_missing_reduction
#print axioms row_gram
#print axioms tilesWith_data_preimage
#print axioms tilesWith_source_insert
#print axioms tilesWith_binary_source
#print axioms tiles_of_odd_canonical
#print axioms tiles_of_binary_endpoint
#print axioms example_odd
#print axioms example_binary

end PaqBRC.SquareMissing
