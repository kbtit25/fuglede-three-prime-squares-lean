module

public import PaqBRC.FourierDuality
public import PaqBRC.ReflectDigit

@[expose] public section

/-!
# True reflected digit deletion (note-168 §§3–5): the Gram three-way split

Ambient third axis `ZMod (p ^ (B + 1))`; the data side deletes digit `d`
(`d ≤ B`), the source side deletes the reflected digit `B - d`.  Starting
from an ordinary spectral pair `IsSpectralPair X Y` together with the two
Fourier-zero families below, this file proves that deletion is injective
on both shores, both cardinalities are preserved, and the deleted images
form an ordinary spectral pair in `ZMod m × ZMod k × ZMod (p ^ B)`.

**No kernel invariance is assumed.**  There is no hypothesis of the form
`productChar (deleteAxis d x) (deleteAxis (B - d) y) = productChar x y`
(the `hkernel` of the conditional `ReflectDigit.delete_spectral_pair`).
Instead the deleted character differs from the original one by an explicit
phase depending only on the low parts and deleted digits
`(low_d x, dig_d x, low_{B-d} y, dig_{B-d} y)`
(`deleted_productChar_eq`), and the Gram sums are handled by a three-way
split:

* if the two rows agree in `(low_d, dig_d)`, the phases agree and cancel
  termwise, so the deleted row Gram equals the original row Gram, which
  vanishes by `IsSpectralPair.symm`;
* if they differ, grouping the source sum by the child
  `(low_{B-d} y, dig_{B-d} y) = (v, t)` makes the phase constant on each
  child, and the child subtotal vanishes by the row zero family `A`
  (`RowZeroFamily`);
* the column side is the mirror image, using the column zero family `B`
  (`ColZeroFamily`) and the original column orthogonality.

Injectivity on each shore then follows from the deleted Gram: a collision
`deleteAxis d x₁ = deleteAxis d x₂` with `x₁ ≠ x₂` would make the deleted
row Gram equal `|Y| = |X| > 0`, contradicting its vanishing (and dually
for `Y`).  No nonemptiness hypothesis is needed: a collision itself
supplies a point of the shore.

## What the zero families package, and what is *not* proved here

In note-168 the row family `A` is supplied in two pieces (see
`PrefixZero`, `ChildSubtotalZero`, and
`rowZeroFamily_of_prefixZero_childSubtotalZero`):

* the part where `low_d x₁ ≠ low_d x₂` (`PrefixZero`) corresponds to the
  complementary-prefix projection reduction of note-168 §3/§5;
* the part where `low_d x₁ = low_d x₂` but `dig_d x₁ ≠ dig_d x₂`
  (`ChildSubtotalZero`) corresponds to the vanishing of the off-block
  part `B = 0` there: each child subtotal equals a common value
  independent of the child digit `t`, and that common value is `0`
  (packaged here as `CommonOffBlock`, with
  `childSubtotalZero_of_commonOffBlock`).

The column family `B` is the mirror image of `A`.

**Unconnected parts (explicitly not formalised in this file):**

1. Deriving `PrefixZero` (and its mirror) from the original spectral pair
   via the complementary-prefix projection reduction / relative
   cyclotomic isolation of note-168 §3/§5.
2. Deriving `CommonOffBlock` from the original spectral pair: constructing
   the chart projections `K_t = A_t + B`, proving the commonality of the
   off-block part across `t` and the `p`-integrality of the entries of
   `B`, and then concluding `B = 0` from
   `ReflectAlgebra.offBlock_eq_zero_padicInt`
   (the already-proved scalar identity `p (B²)_off = (p - 2) B ⇒ B = 0`
   over `ℤ_[p]`).  That chain is not formalised here; only its endpoint
   shape (`CommonOffBlock → ChildSubtotalZero`) is.
3. Likewise the mirror supply of `ColZeroFamily` from the original pair.

So the main theorem `delete_spectral_pair_of_zero_families` takes the two
zero families as hypotheses — genuine Fourier-zero conditions on the
original pair — and proves everything downstream of them.
-/

namespace PaqBRC.ReflectTrue

open Finset

variable {p m k B d : ℕ} [NeZero p] [NeZero m] [NeZero k]

/-- Low part below digit `e` on the third axis: `x.2.2.val % p ^ e`. -/
def low (e : ℕ) (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) : ℕ :=
  x.2.2.val % p ^ e

/-- The digit at position `e` on the third axis. -/
def dig (e : ℕ) (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) : ℕ :=
  ReflectDigit.digitAt p e x.2.2.val

/-- Source child: the points of `Y` with given low part `v` below the
reflected digit `B - d` and given reflected digit `t`. -/
def child (d : ℕ) (Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (v t : ℕ) : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))) :=
  Y.filter (fun y => low (B - d) y = v ∧ dig (B - d) y = t)

/-- Data fibre: the points of `X` with given low part `L` below digit `d`
and given digit `i` at position `d`. -/
def dataFiber (d : ℕ) (X : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
    (L i : ℕ) : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1))) :=
  X.filter (fun x => low d x = L ∧ dig d x = i)

/-- Row zero family `A` (note-168 §§3–5): for two distinct rows whose
`(low_d, dig_d)` pairs differ, every source-child subtotal of the row Gram
summand vanishes.  The `low_d`-differing part is the complementary-prefix
projection reduction; the `low_d`-equal, `dig_d`-differing part is the
`B = 0` child-subtotal vanishing (see `PrefixZero` / `ChildSubtotalZero`
below). -/
def RowZeroFamily (d : ℕ)
    (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ →
    (low d x₁, dig d x₁) ≠ (low d x₂, dig d x₂) →
    ∀ v t : ℕ,
      ∑ y ∈ child d Y v t, star (productChar x₁ y) * productChar x₂ y = 0

/-- Column zero family `B`: the mirror of `RowZeroFamily`.  For two
distinct columns whose `(low_{B-d}, dig_{B-d})` pairs differ, every
data-fibre subtotal of the column Gram summand vanishes. -/
def ColZeroFamily (d : ℕ)
    (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) : Prop :=
  ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ →
    (low (B - d) y₁, dig (B - d) y₁) ≠ (low (B - d) y₂, dig (B - d) y₂) →
    ∀ L i : ℕ,
      ∑ x ∈ dataFiber d X L i, star (productChar x y₁) * productChar x y₂ = 0

/-! ### The phase ratio -/

/-- The explicit phase by which reflected deletion multiplies the
character: with `s = L + i p^d + h p^(d+1)` and
`u = v + t p^(B-d) + z p^(B-d+1)`, one has
`s * u - p * (del s) * (del u) ≡ (1 - p) L v + L t p^(B-d) + i v p^d + i t p^B`
modulo `p ^ (B + 1)` (the remaining cross terms are multiples of
`p ^ (B + 1)`), so `star (χ s u) * χ (del s) (del u)` is the standard
character of the negative of the right-hand side. -/
noncomputable def phase (p B d L i v t : ℕ) [NeZero p] : ℂ :=
  ZMod.stdAddChar (N := p ^ (B + 1))
    ((-( (1 - (p : ℤ)) * (L : ℤ) * (v : ℤ)
        + (L : ℤ) * (t : ℤ) * (p : ℤ) ^ (B - d)
        + (i : ℤ) * (v : ℤ) * (p : ℤ) ^ d
        + (i : ℤ) * (t : ℤ) * (p : ℤ) ^ B) : ℤ) : ZMod (p ^ (B + 1)))

theorem phase_norm (p B d L i v t : ℕ) [NeZero p] : ‖phase p B d L i v t‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem phase_ne_zero (p B d L i v t : ℕ) [NeZero p] : phase p B d L i v t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)

theorem star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hz]
  simp

/-- The standard character at level `p ^ B` is the standard character at
level `p ^ (B + 1)` precomposed with multiplication by `p`. -/
theorem stdAddChar_pow_cast (p B a : ℕ) [NeZero p] :
    ZMod.stdAddChar (N := p ^ B) ((a : ℕ) : ZMod (p ^ B)) =
      ZMod.stdAddChar (N := p ^ (B + 1)) (((p * a : ℕ)) : ZMod (p ^ (B + 1))) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hpB : (p : ℂ) ^ B ≠ 0 := pow_ne_zero B hp
  have e₁ : ((a : ℕ) : ZMod (p ^ B)) = ((a : ℤ) : ZMod (p ^ B)) := by simp
  have e₂ : (((p * a : ℕ)) : ZMod (p ^ (B + 1))) =
      (((p : ℤ) * (a : ℤ) : ℤ) : ZMod (p ^ (B + 1))) := by push_cast; ring_nf
  rw [e₁, e₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- Base-`p` decomposition around digit `e`:
`s = low + digit * p ^ e + high * p ^ (e + 1)`. -/
theorem nat_decomp (p e s : ℕ) :
    s = s % p ^ e + ReflectDigit.digitAt p e s * p ^ e
      + (s / p ^ (e + 1)) * p ^ (e + 1) := by
  have h₁ : s / p ^ e = ReflectDigit.digitAt p e s + p * (s / p ^ (e + 1)) := by
    have hdiv : (s / p ^ e) / p = s / p ^ (e + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have h₂ := Nat.mod_add_div (s / p ^ e) p
    rw [hdiv] at h₂
    exact h₂.symm
  have h₂ := Nat.mod_add_div s (p ^ e)
  rw [h₁] at h₂
  rw [pow_succ]
  have h₃ : s % p ^ e + p ^ e * (ReflectDigit.digitAt p e s + p * (s / p ^ (e + 1)))
      = s % p ^ e + ReflectDigit.digitAt p e s * p ^ e
        + s / p ^ (e + 1) * (p ^ e * p) := by ring
  rw [h₃] at h₂
  exact h₂.symm

/-- **Phase ratio lemma.**  Reflected deletion multiplies the character by
`phase`, which depends only on `(low_d x, dig_d x, low_{B-d} y, dig_{B-d} y)`.
The two horizontal coordinates are untouched by deletion, so their
characters cancel in the ratio; the third-axis computation is the
congruence recorded at `phase`. -/
theorem deleted_productChar_eq (hd : d ≤ B)
    (x y : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    productChar (ReflectDigit.deleteAxis d x)
        (ReflectDigit.deleteAxis (B - d) y)
      = productChar x y
        * phase p B d (low d x) (dig d x) (low (B - d) y) (dig (B - d) y) := by
  classical
  set s := x.2.2.val with hs_def
  set u := y.2.2.val with hu_def
  set L := low d x with hL_def
  set i := dig d x with hi_def
  set v := low (B - d) y with hv_def
  set t := dig (B - d) y with ht_def
  set h := s / p ^ (d + 1) with hh_def
  set z := u / p ^ (B - d + 1) with hz_def
  have hs : s = L + i * p ^ d + h * p ^ (d + 1) := nat_decomp p d s
  have hu : u = v + t * p ^ (B - d) + z * p ^ (B - d + 1) := nat_decomp p (B - d) u
  have hL : L = s % p ^ d := rfl
  have hv' : v = u % p ^ (B - d) := rfl
  have hdelS : ReflectDigit.deleteDigitNat p d s = L + h * p ^ d := by
    unfold ReflectDigit.deleteDigitNat
    rw [← hL, ← hh_def]
  have hdelU : ReflectDigit.deleteDigitNat p (B - d) u = v + z * p ^ (B - d) := by
    unfold ReflectDigit.deleteDigitNat
    rw [← hv', ← hz_def]
  -- The axis congruence, as an integer identity with the explicit
  -- multiple of `p ^ (B + 1)` that vanishes in `ZMod (p ^ (B + 1))`.
  have hA : (p : ℤ) ^ d * (p : ℤ) ^ (B - d) = (p : ℤ) ^ B := by
    rw [← pow_add]
    congr 1
    omega
  have hInt : (p : ℤ) * ((L + h * p ^ d : ℕ) : ℤ) * ((v + z * p ^ (B - d) : ℕ) : ℤ)
      = (s : ℤ) * (u : ℤ)
        - ((1 - (p : ℤ)) * (L : ℤ) * (v : ℤ)
            + (L : ℤ) * (t : ℤ) * (p : ℤ) ^ (B - d)
            + (i : ℤ) * (v : ℤ) * (p : ℤ) ^ d
            + (i : ℤ) * (t : ℤ) * (p : ℤ) ^ B)
        - (p : ℤ) ^ (B + 1)
            * ((i : ℤ) * (z : ℤ) + (h : ℤ) * (t : ℤ)
              + (h : ℤ) * (z : ℤ) * ((p : ℤ) - 1)) := by
    have hs' : (s : ℤ) = (L : ℤ) + (i : ℤ) * (p : ℤ) ^ d
        + (h : ℤ) * (p : ℤ) ^ (d + 1) := by exact_mod_cast hs
    have hu' : (u : ℤ) = (v : ℤ) + (t : ℤ) * (p : ℤ) ^ (B - d)
        + (z : ℤ) * (p : ℤ) ^ (B - d + 1) := by exact_mod_cast hu
    rw [hs', hu']
    push_cast
    simp only [pow_succ]
    rw [← hA]
    ring
  -- Third-axis characters.
  have haxis_del : ZMod.stdAddChar (N := p ^ B)
        (ReflectDigit.deleteDigit d x.2.2
          * ReflectDigit.deleteDigit (B - d) y.2.2)
      = ZMod.stdAddChar (N := p ^ (B + 1))
          (((p * (ReflectDigit.deleteDigitNat p d s
              * ReflectDigit.deleteDigitNat p (B - d) u) : ℕ))
            : ZMod (p ^ (B + 1))) := by
    unfold ReflectDigit.deleteDigit
    rw [← Nat.cast_mul, stdAddChar_pow_cast]
  have haxis_orig : ZMod.stdAddChar (N := p ^ (B + 1)) (x.2.2 * y.2.2)
      = ZMod.stdAddChar (N := p ^ (B + 1))
          (((s * u : ℕ)) : ZMod (p ^ (B + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x.2.2, ← ZMod.natCast_zmod_val y.2.2]
    rw [← Nat.cast_mul]
  have haxis : ZMod.stdAddChar (N := p ^ B)
        (ReflectDigit.deleteDigit d x.2.2
          * ReflectDigit.deleteDigit (B - d) y.2.2)
      = ZMod.stdAddChar (N := p ^ (B + 1)) (x.2.2 * y.2.2)
        * phase p B d L i v t := by
    rw [haxis_del, haxis_orig]
    unfold phase
    rw [← AddChar.map_add_eq_mul]
    congr 1
    -- Cast the integer identity into `ZMod (p ^ (B + 1))`.
    have hcast : (((p * (ReflectDigit.deleteDigitNat p d s
          * ReflectDigit.deleteDigitNat p (B - d) u) : ℕ))
        : ZMod (p ^ (B + 1)))
        = (((p : ℤ) * ((L + h * p ^ d : ℕ) : ℤ)
            * ((v + z * p ^ (B - d) : ℕ) : ℤ) : ℤ)
          : ZMod (p ^ (B + 1))) := by
      rw [hdelS, hdelU]
      push_cast
      ring_nf
    rw [hcast, hInt]
    push_cast
    have hzero : ((p : ZMod (p ^ (B + 1)))) ^ (B + 1) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hzero]
    simp
    ring
  -- Assemble the three coordinates; the horizontal ones are unchanged.
  unfold productChar ReflectDigit.deleteAxis
  simp only []
  rw [haxis]
  ring

/-- Ratio form of the phase lemma:
`star (χ x y) * χ (del x) (del y) = phase …`. -/
theorem star_productChar_mul_deleted (hd : d ≤ B)
    (x y : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    star (productChar x y)
        * productChar (ReflectDigit.deleteAxis d x)
            (ReflectDigit.deleteAxis (B - d) y)
      = phase p B d (low d x) (dig d x) (low (B - d) y) (dig (B - d) y) := by
  rw [deleted_productChar_eq hd x y]
  have h₁ : star (productChar x y) * productChar x y = 1 :=
    star_mul_self_of_norm_eq_one (productChar_norm x y)
  calc star (productChar x y)
        * (productChar x y
          * phase p B d (low d x) (dig d x) (low (B - d) y) (dig (B - d) y))
      = (star (productChar x y) * productChar x y)
          * phase p B d (low d x) (dig d x) (low (B - d) y) (dig (B - d) y) := by
        ring
    _ = phase p B d (low d x) (dig d x) (low (B - d) y) (dig (B - d) y) := by
        rw [h₁, one_mul]


theorem productChar_comm (x y : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    productChar x y = productChar y x := by
  unfold productChar
  rw [mul_comm x.1 y.1, mul_comm x.2.1 y.2.1, mul_comm x.2.2 y.2.2]

/-- Deleted Gram summand, factored through the phases. -/
theorem deleted_term_eq (hd : d ≤ B)
    (x₁ x₂ y₁ y₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    star (productChar (ReflectDigit.deleteAxis d x₁)
        (ReflectDigit.deleteAxis (B - d) y₁))
      * productChar (ReflectDigit.deleteAxis d x₂)
          (ReflectDigit.deleteAxis (B - d) y₂)
    = star (phase p B d (low d x₁) (dig d x₁) (low (B - d) y₁) (dig (B - d) y₁))
        * phase p B d (low d x₂) (dig d x₂) (low (B - d) y₂) (dig (B - d) y₂)
        * (star (productChar x₁ y₁) * productChar x₂ y₂) := by
  rw [deleted_productChar_eq hd x₁ y₁, deleted_productChar_eq hd x₂ y₂, star_mul]
  ring

/-! ### Deleted Gram vanishing: the three-way split -/

/-- Deleted row Gram vanishes for distinct rows.  If `(low_d, dig_d)`
agrees, phases cancel and this is the original row Gram
(`IsSpectralPair.symm`); if it differs, group by source child and apply
the row zero family `A`. -/
theorem deleted_row_gram_eq_zero {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y) (hA : RowZeroFamily d X Y)
    {x₁ x₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hne : x₁ ≠ x₂) :
    ∑ y ∈ Y, star (productChar (ReflectDigit.deleteAxis d x₁)
          (ReflectDigit.deleteAxis (B - d) y))
        * productChar (ReflectDigit.deleteAxis d x₂)
            (ReflectDigit.deleteAxis (B - d) y) = 0 := by
  classical
  by_cases hpair : (low d x₁, dig d x₁) = (low d x₂, dig d x₂)
  · -- Same `(low_d, dig_d)`: phases cancel termwise.
    obtain ⟨hL, hi⟩ : low d x₁ = low d x₂ ∧ dig d x₁ = dig d x₂ := by
      simpa using hpair
    have hterm : ∀ y ∈ Y,
        star (productChar (ReflectDigit.deleteAxis d x₁)
            (ReflectDigit.deleteAxis (B - d) y))
          * productChar (ReflectDigit.deleteAxis d x₂)
              (ReflectDigit.deleteAxis (B - d) y)
        = star (productChar x₁ y) * productChar x₂ y := by
      intro y _
      rw [deleted_term_eq hd x₁ x₂ y y]
      have hph : phase p B d (low d x₂) (dig d x₂) (low (B - d) y) (dig (B - d) y)
          = phase p B d (low d x₁) (dig d x₁) (low (B - d) y) (dig (B - d) y) := by
        rw [hL, hi]
      rw [hph, star_mul_self_of_norm_eq_one (phase_norm p B d _ _ _ _), one_mul]
    rw [Finset.sum_congr rfl hterm]
    have horth := hs.symm.orthogonal x₁ hx₁ x₂ hx₂ hne
    unfold Selector.gram at horth
    have hsymm : (∑ y ∈ Y, star (productChar x₁ y) * productChar x₂ y)
        = ∑ y ∈ Y, star (productChar y x₁) * productChar y x₂ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [productChar_comm x₁ y, productChar_comm x₂ y]
    rw [hsymm]
    exact horth
  · -- Different `(low_d, dig_d)`: group by source child, apply family `A`.
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun y => (low (B - d) y, dig (B - d) y))
      (t := Y.image (fun y => (low (B - d) y, dig (B - d) y)))
      (fun y hy => Finset.mem_image_of_mem _ hy)]
    apply Finset.sum_eq_zero
    intro q _
    have hchild : Y.filter (fun y => (low (B - d) y, dig (B - d) y) = q)
        = child d Y q.1 q.2 := by
      ext y
      simp [child, Prod.ext_iff]
    rw [hchild]
    have hfactor :
        (∑ y ∈ child d Y q.1 q.2,
          star (productChar (ReflectDigit.deleteAxis d x₁)
              (ReflectDigit.deleteAxis (B - d) y))
            * productChar (ReflectDigit.deleteAxis d x₂)
                (ReflectDigit.deleteAxis (B - d) y))
        = (star (phase p B d (low d x₁) (dig d x₁) q.1 q.2)
            * phase p B d (low d x₂) (dig d x₂) q.1 q.2)
          * ∑ y ∈ child d Y q.1 q.2,
              star (productChar x₁ y) * productChar x₂ y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [child, Finset.mem_filter] at hy
      obtain ⟨-, hlow, hdig⟩ := hy
      rw [deleted_term_eq hd x₁ x₂ y y, hlow, hdig]
    rw [hfactor, hA x₁ hx₁ x₂ hx₂ hne hpair q.1 q.2, mul_zero]

/-- Deleted column Gram vanishes for distinct columns: the mirror of
`deleted_row_gram_eq_zero`, using the column zero family `B` and the
original column orthogonality. -/
theorem deleted_col_gram_eq_zero {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y) (hB : ColZeroFamily d X Y)
    {y₁ y₂ : ZMod m × ZMod k × ZMod (p ^ (B + 1))}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hne : y₁ ≠ y₂) :
    ∑ x ∈ X, star (productChar (ReflectDigit.deleteAxis d x)
          (ReflectDigit.deleteAxis (B - d) y₁))
        * productChar (ReflectDigit.deleteAxis d x)
            (ReflectDigit.deleteAxis (B - d) y₂) = 0 := by
  classical
  by_cases hpair : (low (B - d) y₁, dig (B - d) y₁)
      = (low (B - d) y₂, dig (B - d) y₂)
  · -- Same `(low_{B-d}, dig_{B-d})`: phases cancel termwise.
    obtain ⟨hv, ht⟩ : low (B - d) y₁ = low (B - d) y₂
        ∧ dig (B - d) y₁ = dig (B - d) y₂ := by
      simpa using hpair
    have hterm : ∀ x ∈ X,
        star (productChar (ReflectDigit.deleteAxis d x)
            (ReflectDigit.deleteAxis (B - d) y₁))
          * productChar (ReflectDigit.deleteAxis d x)
              (ReflectDigit.deleteAxis (B - d) y₂)
        = star (productChar x y₁) * productChar x y₂ := by
      intro x _
      rw [deleted_term_eq hd x x y₁ y₂]
      have hph : phase p B d (low d x) (dig d x)
            (low (B - d) y₂) (dig (B - d) y₂)
          = phase p B d (low d x) (dig d x)
              (low (B - d) y₁) (dig (B - d) y₁) := by
        rw [hv, ht]
      rw [hph, star_mul_self_of_norm_eq_one (phase_norm p B d _ _ _ _), one_mul]
    rw [Finset.sum_congr rfl hterm]
    have horth := hs.orthogonal y₁ hy₁ y₂ hy₂ hne
    unfold Selector.gram at horth
    exact horth
  · -- Different `(low_{B-d}, dig_{B-d})`: group by data fibre, apply `B`.
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x => (low d x, dig d x))
      (t := X.image (fun x => (low d x, dig d x)))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    apply Finset.sum_eq_zero
    intro q _
    have hfiber : X.filter (fun x => (low d x, dig d x) = q)
        = dataFiber d X q.1 q.2 := by
      ext x
      simp [dataFiber, Prod.ext_iff]
    rw [hfiber]
    have hfactor :
        (∑ x ∈ dataFiber d X q.1 q.2,
          star (productChar (ReflectDigit.deleteAxis d x)
              (ReflectDigit.deleteAxis (B - d) y₁))
            * productChar (ReflectDigit.deleteAxis d x)
                (ReflectDigit.deleteAxis (B - d) y₂))
        = (star (phase p B d q.1 q.2 (low (B - d) y₁) (dig (B - d) y₁))
            * phase p B d q.1 q.2 (low (B - d) y₂) (dig (B - d) y₂))
          * ∑ x ∈ dataFiber d X q.1 q.2,
              star (productChar x y₁) * productChar x y₂ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [dataFiber, Finset.mem_filter] at hx
      obtain ⟨-, hlow, hdig⟩ := hx
      rw [deleted_term_eq hd x x y₁ y₂, hlow, hdig]
    rw [hfactor, hB y₁ hy₁ y₂ hy₂ hne hpair q.1 q.2, mul_zero]

/-! ### Injectivity on both shores -/

/-- Deletion of digit `d` is injective on `X`: a collision would make the
deleted row Gram equal `|Y| = |X| > 0`.  No nonemptiness hypothesis is
needed, since a collision supplies a point of `X`. -/
theorem injOn_deleteAxis_left {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y) (hA : RowZeroFamily d X Y) :
    Set.InjOn (ReflectDigit.deleteAxis d)
      (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe] at hx₁ hx₂
  by_contra hne
  have hgram := deleted_row_gram_eq_zero hd hs hA hx₁ hx₂ hne
  have hdiag : (∑ y ∈ Y, star (productChar (ReflectDigit.deleteAxis d x₁)
        (ReflectDigit.deleteAxis (B - d) y))
      * productChar (ReflectDigit.deleteAxis d x₂)
          (ReflectDigit.deleteAxis (B - d) y)) = (Y.card : ℂ) := by
    calc (∑ y ∈ Y, star (productChar (ReflectDigit.deleteAxis d x₁)
            (ReflectDigit.deleteAxis (B - d) y))
          * productChar (ReflectDigit.deleteAxis d x₂)
              (ReflectDigit.deleteAxis (B - d) y))
        = ∑ _y ∈ Y, (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [← heq]
          exact star_mul_self_of_norm_eq_one (productChar_norm _ _)
      _ = (Y.card : ℂ) := by simp
  rw [hdiag] at hgram
  have hY0 : Y.card = 0 := by exact_mod_cast hgram
  have hXpos : 0 < X.card := Finset.card_pos.mpr ⟨x₁, hx₁⟩
  have hcard := hs.card_eq
  omega

/-- Deletion of the reflected digit `B - d` is injective on `Y`, dually. -/
theorem injOn_deleteAxis_right {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y) (hB : ColZeroFamily d X Y) :
    Set.InjOn (ReflectDigit.deleteAxis (B - d))
      (↑Y : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) := by
  intro y₁ hy₁ y₂ hy₂ heq
  rw [Finset.mem_coe] at hy₁ hy₂
  by_contra hne
  have hgram := deleted_col_gram_eq_zero hd hs hB hy₁ hy₂ hne
  have hdiag : (∑ x ∈ X, star (productChar (ReflectDigit.deleteAxis d x)
        (ReflectDigit.deleteAxis (B - d) y₁))
      * productChar (ReflectDigit.deleteAxis d x)
          (ReflectDigit.deleteAxis (B - d) y₂)) = (X.card : ℂ) := by
    calc (∑ x ∈ X, star (productChar (ReflectDigit.deleteAxis d x)
            (ReflectDigit.deleteAxis (B - d) y₁))
          * productChar (ReflectDigit.deleteAxis d x)
              (ReflectDigit.deleteAxis (B - d) y₂))
        = ∑ _x ∈ X, (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← heq]
          exact star_mul_self_of_norm_eq_one (productChar_norm _ _)
      _ = (X.card : ℂ) := by simp
  rw [hdiag] at hgram
  have hX0 : X.card = 0 := by exact_mod_cast hgram
  have hYpos : 0 < Y.card := Finset.card_pos.mpr ⟨y₁, hy₁⟩
  have hcard := hs.card_eq
  omega

/-! ### Main theorem -/

/-- **True reflected digit deletion** (note-168 §§3–5).  From an ordinary
spectral pair and the two Fourier-zero families `A`/`B` — with *no*
kernel-invariance (`hkernel`) hypothesis — deletion of digit `d` on the
data side and of the reflected digit `B - d` on the source side is
injective on both shores, preserves both cardinalities, and the deleted
images form an ordinary spectral pair in the smaller group. -/
theorem delete_spectral_pair_of_zero_families
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y)
    (hA : RowZeroFamily d X Y) (hB : ColZeroFamily d X Y) :
    IsSpectralPair (X.image (ReflectDigit.deleteAxis d))
        (Y.image (ReflectDigit.deleteAxis (B - d)))
      ∧ (X.image (ReflectDigit.deleteAxis d)).card = X.card
      ∧ (Y.image (ReflectDigit.deleteAxis (B - d))).card = Y.card
      ∧ Set.InjOn (ReflectDigit.deleteAxis d)
          (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1))))
      ∧ Set.InjOn (ReflectDigit.deleteAxis (B - d))
          (↑Y : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) := by
  classical
  have hinjX := injOn_deleteAxis_left hd hs hA
  have hinjY := injOn_deleteAxis_right hd hs hB
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn hinjX,
    Finset.card_image_of_injOn hinjY, hinjX, hinjY⟩
  · rw [Finset.card_image_of_injOn hinjX, Finset.card_image_of_injOn hinjY,
      hs.card_eq]
  · intro y' hy' z' hz' hne'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hyz : y ≠ z := fun e => hne' (congrArg _ e)
    unfold Selector.gram
    rw [Finset.sum_image (fun x hx x' hx' he =>
      hinjX (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') he)]
    exact deleted_col_gram_eq_zero hd hs hB hy hz hyz

/-! ### Supplying the row family: prefix part and `B = 0` part

The two pieces of family `A` in note-168, and the endpoint shape of the
`B = 0` argument.  As recorded in the module docstring, deriving
`PrefixZero` from the original pair (complementary-prefix projection
reduction / relative cyclotomic isolation) and deriving `CommonOffBlock`
from the original pair (chart projections `K_t = A_t + B`, commonality,
`p`-integrality, then `ReflectAlgebra.offBlock_eq_zero_padicInt`) are
**not** formalised here. -/

/-- Prefix part of family `A`: child subtotals vanish when the low parts
below digit `d` already differ.  In note-168 §3/§5 this is the
complementary-prefix projection reduction. -/
def PrefixZero (d : ℕ)
    (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → low d x₁ ≠ low d x₂ →
    ∀ v t : ℕ,
      ∑ y ∈ child d Y v t, star (productChar x₁ y) * productChar x₂ y = 0

/-- `B = 0` part of family `A`: child subtotals vanish when the low parts
agree but the deleted digits differ.  In note-168 this is the vanishing
of the off-block part `B`. -/
def ChildSubtotalZero (d : ℕ)
    (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → low d x₁ = low d x₂ → dig d x₁ ≠ dig d x₂ →
    ∀ v t : ℕ,
      ∑ y ∈ child d Y v t, star (productChar x₁ y) * productChar x₂ y = 0

/-- Family `A` is exactly the conjunction of its prefix part and its
`B = 0` part: `(low_d, dig_d)` differing means the low parts differ, or
they agree and the digits differ. -/
theorem rowZeroFamily_of_prefixZero_childSubtotalZero
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hpre : PrefixZero d X Y) (hchild : ChildSubtotalZero d X Y) :
    RowZeroFamily d X Y := by
  intro x₁ hx₁ x₂ hx₂ hne hpair v t
  by_cases hlow : low d x₁ = low d x₂
  · refine hchild x₁ hx₁ x₂ hx₂ hne hlow ?_ v t
    intro hdig
    exact hpair (by rw [hlow, hdig])
  · exact hpre x₁ hx₁ x₂ hx₂ hne hlow v t

/-- Endpoint shape of the `B = 0` argument of note-168 §3: there is a
common value `Bfun x₁ x₂ v`, independent of the child digit `t`, equal to
every child subtotal (for rows agreeing below digit `d` and differing in
digit `d`), and that common value is `0`.  Constructing `Bfun` from the
original spectral pair — chart projections `K_t = A_t + B`, commonality
across `t`, `p`-integrality of the entries of `B`, and the conclusion
`B = 0` via `ReflectAlgebra.offBlock_eq_zero_padicInt`
(`p (B²)_off = (p - 2) B ⇒ B = 0` over `ℤ_[p]`, already proved there) —
is **not** formalised here. -/
def CommonOffBlock (d : ℕ)
    (X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))) : Prop :=
  ∃ Bfun : (ZMod m × ZMod k × ZMod (p ^ (B + 1)))
      → (ZMod m × ZMod k × ZMod (p ^ (B + 1))) → ℕ → ℂ,
    ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → low d x₁ = low d x₂ → dig d x₁ ≠ dig d x₂ →
      ∀ v t : ℕ,
        (∑ y ∈ child d Y v t, star (productChar x₁ y) * productChar x₂ y
          = Bfun x₁ x₂ v)
        ∧ Bfun x₁ x₂ v = 0

/-- A common off-block value that vanishes gives the `B = 0` part of
family `A`. -/
theorem childSubtotalZero_of_commonOffBlock
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (h : CommonOffBlock d X Y) : ChildSubtotalZero d X Y := by
  obtain ⟨Bfun, hB⟩ := h
  intro x₁ hx₁ x₂ hx₂ hne hlow hdig v t
  obtain ⟨h₁, h₂⟩ := hB x₁ hx₁ x₂ hx₂ hne hlow hdig v t
  rw [h₁, h₂]

#check @delete_spectral_pair_of_zero_families
#print axioms delete_spectral_pair_of_zero_families

end PaqBRC.ReflectTrue
