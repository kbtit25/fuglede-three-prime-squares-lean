module

public import PaqBRC.CRTTiling
public import Mathlib.Data.Set.Prod

@[expose] public section

/-!
# Graph tiling: a projection-bijective set tiles by the complementary factor

Combinatorial skeleton of the binary `a = 1`, `v = b` branch (note-172 §4).

If `X ⊆ A × B` meets every `A`-fibre exactly once — i.e. the first
projection restricted to `X` is bijective, so `X` is the graph of a function
`A → B` — then `X` tiles `A × B` by translation with complement `{0} × B`:
for `z = (z₁, z₂)` the unique `x ∈ X` with `x₁ = z₁` must be used, and the
second coordinate is then forced to be `z₂ - x₂`.  Dually, if the second
projection restricted to `X` is bijective, `X` tiles with complement
`A × {0}`.

The tiling statements are phrased exactly as in `CRTBox.Tiles`
(`∃ T, ∀ z, ∃! a : X × T, a.1.val + a.2.val = z`), with the complement
named explicitly, so the three-axis CRT specialization at the end is a
direct application: for
`X ⊆ ZMod (2^a) × ZMod (q^b) × ZMod (r^c)`, bijectivity of the odd-coordinate
projection `Prod.snd : X → ZMod (q^b) × ZMod (r^c)` gives `CRTBox.Tiles X`
with complement the whole binary factor `Set.univ ×ˢ {0}`.

Finiteness of `A` and `B` is not assumed: `X` is a `Finset` and bijectivity
of a projection out of `X` already forces the corresponding factor to be
finite, while the complementary factor needs no finiteness at all.  In the
intended application both factors are finite anyway.
-/

namespace PaqBRC.GraphTiling

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Unique translational tiling of `A × B` by `X` with a named complement
`T`, in the same form as the body of `CRTBox.Tiles`. -/
def TilesWith (X : Finset (A × B)) (T : Set (A × B)) : Prop :=
  ∀ z : A × B, ∃! a : X × T, a.1.val + a.2.val = z

/-- Graph form, first projection: if `Prod.fst` is bijective on `X`, every
`z` is uniquely `x + (0, b)` with `x ∈ X` and `b ∈ B`. -/
theorem existsUnique_add_zero_snd_of_bijective_fst {X : Finset (A × B)}
    (h : Function.Bijective (fun x : X => x.val.1)) (z : A × B) :
    ∃! pair : X × B, pair.1.val + (0, pair.2) = z := by
  obtain ⟨x, hx⟩ := h.surjective z.1
  refine ⟨(x, z.2 - x.val.2), ?_, ?_⟩
  · apply Prod.ext <;> simp [hx]
  · rintro ⟨y, b⟩ hy
    have hy1 : y.val.1 = z.1 := by
      have h1 := congrArg Prod.fst hy
      simpa using h1
    have hyx : y = x := h.injective (by simp [hy1, hx])
    have hb : b = z.2 - x.val.2 := by
      have h2 : y.val.2 + b = z.2 := by
        have h2' := congrArg Prod.snd hy
        simpa using h2'
      rw [hyx] at h2
      rw [eq_sub_iff_add_eq, add_comm]
      exact h2
    exact Prod.ext hyx hb

/-- Graph form, second projection (dual): if `Prod.snd` is bijective on
`X`, every `z` is uniquely `x + (a, 0)` with `x ∈ X` and `a ∈ A`. -/
theorem existsUnique_add_fst_zero_of_bijective_snd {X : Finset (A × B)}
    (h : Function.Bijective (fun x : X => x.val.2)) (z : A × B) :
    ∃! pair : X × A, pair.1.val + (pair.2, 0) = z := by
  obtain ⟨x, hx⟩ := h.surjective z.2
  refine ⟨(x, z.1 - x.val.1), ?_, ?_⟩
  · apply Prod.ext <;> simp [hx]
  · rintro ⟨y, a⟩ hy
    have hy2 : y.val.2 = z.2 := by
      have h2 := congrArg Prod.snd hy
      simpa using h2
    have hyx : y = x := h.injective (by simp [hy2, hx])
    have ha : a = z.1 - x.val.1 := by
      have h1 : y.val.1 + a = z.1 := by
        have h1' := congrArg Prod.fst hy
        simpa using h1'
      rw [hyx] at h1
      rw [eq_sub_iff_add_eq, add_comm]
      exact h1
    exact Prod.ext hyx ha

/-- Tiling form, first projection: `X` tiles `A × B` with complement
`{0} × B`. -/
theorem tilesWith_zero_prod_univ_of_bijective_fst {X : Finset (A × B)}
    (h : Function.Bijective (fun x : X => x.val.1)) :
    TilesWith X ({0} ×ˢ Set.univ) := by
  intro z
  obtain ⟨pair, hpair, huniq⟩ := existsUnique_add_zero_snd_of_bijective_fst h z
  refine ⟨(pair.1, ⟨(0, pair.2), by simp⟩), hpair, ?_⟩
  rintro ⟨y, t⟩ ht
  have ht1 : t.val.1 = 0 := Set.mem_singleton_iff.mp t.property.1
  have ht_eq : t.val = (0, t.val.2) := Prod.ext ht1 rfl
  have hpair' : (y, t.val.2) = pair :=
    huniq (y, t.val.2) (by
      show y.val + (0, t.val.2) = z
      rw [← ht_eq]
      exact ht)
  have hy_eq : y = pair.1 := congrArg Prod.fst hpair'
  have ht_eq2 : t.val.2 = pair.2 := congrArg Prod.snd hpair'
  exact Prod.ext hy_eq (Subtype.ext (Prod.ext ht1 ht_eq2))

/-- Tiling form, second projection (dual): `X` tiles `A × B` with
complement `A × {0}`. -/
theorem tilesWith_univ_prod_zero_of_bijective_snd {X : Finset (A × B)}
    (h : Function.Bijective (fun x : X => x.val.2)) :
    TilesWith X (Set.univ ×ˢ {0}) := by
  intro z
  obtain ⟨pair, hpair, huniq⟩ := existsUnique_add_fst_zero_of_bijective_snd h z
  refine ⟨(pair.1, ⟨(pair.2, 0), by simp⟩), hpair, ?_⟩
  rintro ⟨y, t⟩ ht
  have ht2 : t.val.2 = 0 := Set.mem_singleton_iff.mp t.property.2
  have ht_eq : t.val = (t.val.1, 0) := Prod.ext rfl ht2
  have hpair' : (y, t.val.1) = pair :=
    huniq (y, t.val.1) (by
      show y.val + (t.val.1, 0) = z
      rw [← ht_eq]
      exact ht)
  have hy_eq : y = pair.1 := congrArg Prod.fst hpair'
  have ht_eq1 : t.val.1 = pair.2 := congrArg Prod.snd hpair'
  exact Prod.ext hy_eq (Subtype.ext (Prod.ext ht_eq1 ht2))

/-! ## Three-axis CRT specialization: binary axis against the odd axes

`CRTBox.Crt 2 q r a b c` is
`ZMod (2^a) × (ZMod (q^b) × ZMod (r^c))`, so the odd-coordinate projection
is `Prod.snd` and the dual abstract theorem applies verbatim, with
complement `Set.univ ×ˢ {0}`: the whole binary factor `ZMod (2^a)` sitting
over `0` in both odd coordinates.  No primality of `q` or `r` is needed,
only `NeZero`, as required by `CRTBox.Tiles` itself. -/

section CrtBinary

variable {q r a b c : ℕ}

/-- Explicit-complement form: odd-coordinate projection bijective on `X`
implies `X` tiles the three-axis CRT group with complement the whole
binary factor. -/
theorem crt_tilesWith_binary_factor_of_bijective_odd
    {X : Finset (CRTBox.Crt 2 q r a b c)}
    (h : Function.Bijective (fun x : X => x.val.2)) :
    TilesWith X (Set.univ ×ˢ {0}) :=
  tilesWith_univ_prod_zero_of_bijective_snd h

/-- `CRTBox.Tiles` form: odd-coordinate projection bijective on `X`
implies `X` tiles `ZMod (2^a) × ZMod (q^b) × ZMod (r^c)`. -/
theorem crt_tiles_of_bijective_odd [NeZero q] [NeZero r]
    {X : Finset (CRTBox.Crt 2 q r a b c)}
    (h : Function.Bijective (fun x : X => x.val.2)) :
    CRTBox.Tiles X :=
  ⟨Set.univ ×ˢ {0}, crt_tilesWith_binary_factor_of_bijective_odd h⟩

/-- The `a = 1` case of the binary branch: `X ⊆ ZMod 2 × ZMod (q^b) ×
ZMod (r^c)` with bijective odd-coordinate projection tiles, with complement
the whole `ZMod 2` factor over `(0, 0)`. -/
theorem crt_tiles_binary_a_one_of_bijective_odd [NeZero q] [NeZero r]
    {X : Finset (CRTBox.Crt 2 q r 1 b c)}
    (h : Function.Bijective (fun x : X => x.val.2)) :
    CRTBox.Tiles X :=
  crt_tiles_of_bijective_odd h

end CrtBinary

#print axioms existsUnique_add_zero_snd_of_bijective_fst
#print axioms existsUnique_add_fst_zero_of_bijective_snd
#print axioms tilesWith_zero_prod_univ_of_bijective_fst
#print axioms tilesWith_univ_prod_zero_of_bijective_snd
#print axioms crt_tilesWith_binary_factor_of_bijective_odd
#print axioms crt_tiles_of_bijective_odd
#print axioms crt_tiles_binary_a_one_of_bijective_odd

end PaqBRC.GraphTiling
