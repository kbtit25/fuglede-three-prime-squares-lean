module

public import PaqBRC.SpectralPair
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Literal reflected digit deletion: the combinatorial layer

This file formalises only the *combinatorial* part of the reflected digit
deletion of note-168 §5: deleting the physical data digit `d` from
`ZMod (p^(B+1))` (and, on the source side, the reflected digit `B - d`),
the fibre structure of that literal map, and the conditional spectral-pair
statement obtained by feeding injectivity on both shores plus kernel
invariance into `IsSpectralTable.image`.

What is **not** proved here, and is taken as an explicit hypothesis
(`hkernel`, and likewise the two injectivity hypotheses) in
`delete_spectral_pair`: that after deletion the character kernel agrees on
the retained entries.  In note-168 that is exactly what criteria (i)/(ii)
of §3 together with the conclusion `B = 0` supply (via §§3 and 5); the
injectivity on the two shores is there deduced from `B = 0` plus the
Parseval/Bessel bound.  Nothing in this file proves (i), (ii), or `B = 0`.

For complement lifting, §3 below records the exact situation:
uniform fibres (every fibre of digit deletion has exactly `p` points,
proved here) plus injectivity on `X` plus "`deleteDigit d '' X` tiles"
do **not** imply that `X` tiles when `d` is not the top digit
(`fiber_uniform_not_sufficient` is a concrete counterexample).  The
missing ingredient is additivity/carry compatibility: deletion is an
additive homomorphism only for the top digit `d = B`, and in that case
the lift is proved (`tiles_of_tiles_image_deleteDigit_top`, via the
general homomorphism lift `tiles_of_tiles_image_addMonoidHom`).  For a
genuine middle digit, note-168 §5 lifts complements using spectral
support data (relative high orders and T1), which is not combinatorial
tiling data and is not formalised here.
-/

namespace PaqBRC.ReflectDigit

variable {p d n : ℕ} [NeZero p]

/-- Delete the `d`-th base-`p` digit of a natural number:
`x = L + p^d * i + p^(d+1) * h ↦ L + p^d * h` (note-168 §5, data side). -/
def deleteDigitNat (p d x : ℕ) : ℕ :=
  x % p ^ d + (x / p ^ (d + 1)) * p ^ d

/-- The `d`-th base-`p` digit of a natural number. -/
def digitAt (p d x : ℕ) : ℕ :=
  x / p ^ d % p

/-- Insert digit `i` at position `d`: `y = L + p^d * h ↦ L + p^d * i + p^(d+1) * h`. -/
def insertDigitNat (p d i y : ℕ) : ℕ :=
  y % p ^ d + i * p ^ d + (y / p ^ d) * p ^ (d + 1)

/-- Literal digit deletion `ZMod (p^(n+1)) → ZMod (p^n)`, deleting digit `d`.
Meaningful for `d ≤ n`; see `deleteDigit_val`. -/
def deleteDigit {p n : ℕ} (d : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod (p ^ n) :=
  (deleteDigitNat p d x.val : ZMod (p ^ n))

/-- Literal digit insertion `ZMod (p^n) → ZMod (p^(n+1))` at position `d`. -/
def insertDigit {p n : ℕ} (d i : ℕ) (y : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (insertDigitNat p d i y.val : ZMod (p ^ (n + 1)))

/-! ### Natural-number digit arithmetic -/

theorem digitAt_lt {x : ℕ} : digitAt p d x < p :=
  Nat.mod_lt _ (NeZero.pos p)

omit [NeZero p] in
theorem deleteDigitNat_mod (x : ℕ) : deleteDigitNat p d x % p ^ d = x % p ^ d := by
  unfold deleteDigitNat
  rw [Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem deleteDigitNat_div (x : ℕ) : deleteDigitNat p d x / p ^ d = x / p ^ (d + 1) := by
  unfold deleteDigitNat
  rw [Nat.add_mul_div_right _ _ (pow_pos (NeZero.pos p) d),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos (NeZero.pos p) d)), zero_add]

/-- Two numbers have the same digit deletion iff they agree below digit `d`
and above digit `d`, i.e. they can differ only in digit `d` itself. -/
theorem deleteDigitNat_eq_iff {x z : ℕ} :
    deleteDigitNat p d x = deleteDigitNat p d z ↔
      x % p ^ d = z % p ^ d ∧ x / p ^ (d + 1) = z / p ^ (d + 1) := by
  constructor
  · intro h
    exact ⟨by rw [← deleteDigitNat_mod x, ← deleteDigitNat_mod z, h],
      by rw [← deleteDigitNat_div x, ← deleteDigitNat_div z, h]⟩
  · rintro ⟨h₁, h₂⟩
    unfold deleteDigitNat
    rw [h₁, h₂]

omit [NeZero p] in
theorem insertDigitNat_eq (i y : ℕ) :
    insertDigitNat p d i y = y % p ^ d + (i + (y / p ^ d) * p) * p ^ d := by
  unfold insertDigitNat
  rw [pow_succ]
  ring

theorem digitAt_insertDigitNat {i y : ℕ} (hi : i < p) :
    digitAt p d (insertDigitNat p d i y) = i := by
  unfold digitAt
  rw [insertDigitNat_eq, Nat.add_mul_div_right _ _ (pow_pos (NeZero.pos p) d),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos (NeZero.pos p) d)), zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem deleteDigitNat_insertDigitNat {i y : ℕ} (hi : i < p) :
    deleteDigitNat p d (insertDigitNat p d i y) = y := by
  have hp : 0 < p := NeZero.pos p
  have hmod : insertDigitNat p d i y % p ^ d = y % p ^ d := by
    rw [insertDigitNat_eq, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hdiv : insertDigitNat p d i y / p ^ (d + 1) = y / p ^ d := by
    show ((y % p ^ d + i * p ^ d) + (y / p ^ d) * p ^ (d + 1)) / p ^ (d + 1) = y / p ^ d
    rw [Nat.add_mul_div_right _ _ (pow_pos hp (d + 1)), Nat.div_eq_of_lt ?_, zero_add]
    have h₁ : y % p ^ d < p ^ d := Nat.mod_lt _ (pow_pos hp d)
    have h₂ : i * p ^ d + p ^ d ≤ p * p ^ d := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    rw [pow_succ']
    omega
  unfold deleteDigitNat
  rw [hmod, hdiv, mul_comm (y / p ^ d) (p ^ d)]
  exact Nat.mod_add_div y (p ^ d)

theorem insertDigitNat_deleteDigitNat_digitAt (x : ℕ) :
    insertDigitNat p d (digitAt p d x) (deleteDigitNat p d x) = x := by
  have hdiv : x / p ^ d = digitAt p d x + p * (x / p ^ (d + 1)) := by
    have h₁ : (x / p ^ d) / p = x / p ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have h₂ := Nat.mod_add_div (x / p ^ d) p
    rw [h₁] at h₂
    exact h₂.symm
  unfold insertDigitNat
  rw [deleteDigitNat_mod, deleteDigitNat_div]
  calc x % p ^ d + digitAt p d x * p ^ d + (x / p ^ (d + 1)) * p ^ (d + 1)
      = x % p ^ d + (x / p ^ d) * p ^ d := by rw [hdiv, pow_succ]; ring
    _ = x := by rw [mul_comm (x / p ^ d) (p ^ d)]; exact Nat.mod_add_div x (p ^ d)

theorem deleteDigitNat_lt {x : ℕ} (hd : d ≤ n) (hx : x < p ^ (n + 1)) :
    deleteDigitNat p d x < p ^ n := by
  have hp : 0 < p := NeZero.pos p
  have hlow : x % p ^ d < p ^ d := Nat.mod_lt _ (pow_pos hp d)
  have hhigh : x / p ^ (d + 1) < p ^ (n - d) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp (d + 1))]
    calc x < p ^ (n + 1) := hx
      _ = p ^ (n - d) * p ^ (d + 1) := by rw [← pow_add]; congr 1; omega
  calc deleteDigitNat p d x < (x / p ^ (d + 1) + 1) * p ^ d := by
        unfold deleteDigitNat
        have e : (x / p ^ (d + 1) + 1) * p ^ d = (x / p ^ (d + 1)) * p ^ d + p ^ d := by ring
        omega
    _ ≤ p ^ (n - d) * p ^ d := Nat.mul_le_mul_right _ hhigh
    _ = p ^ n := by rw [← pow_add]; congr 1; omega

theorem insertDigitNat_lt {i y : ℕ} (hd : d ≤ n) (hi : i < p) (hy : y < p ^ n) :
    insertDigitNat p d i y < p ^ (n + 1) := by
  have hp : 0 < p := NeZero.pos p
  have hlow : y % p ^ d < p ^ d := Nat.mod_lt _ (pow_pos hp d)
  have hhigh : y / p ^ d < p ^ (n - d) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp d)]
    calc y < p ^ n := hy
      _ = p ^ (n - d) * p ^ d := by rw [← pow_add]; congr 1; omega
  calc insertDigitNat p d i y < (i + 1) * p ^ d + (y / p ^ d) * p ^ (d + 1) := by
        unfold insertDigitNat
        have e : (i + 1) * p ^ d = i * p ^ d + p ^ d := by ring
        omega
    _ ≤ p * p ^ d + (y / p ^ d) * p ^ (d + 1) := by
        have h : (i + 1) * p ^ d ≤ p * p ^ d := Nat.mul_le_mul_right _ hi
        omega
    _ = ((y / p ^ d) + 1) * p ^ (d + 1) := by rw [pow_succ']; ring
    _ ≤ p ^ (n - d) * p ^ (d + 1) := Nat.mul_le_mul_right _ hhigh
    _ = p ^ (n + 1) := by rw [← pow_add]; congr 1; omega

/-! ### Digit deletion on `ZMod (p^(n+1))`: fibres, injectivity, cardinality -/

theorem deleteDigit_val (hd : d ≤ n) (x : ZMod (p ^ (n + 1))) :
    (deleteDigit d x).val = deleteDigitNat p d x.val :=
  ZMod.val_natCast_of_lt (deleteDigitNat_lt hd x.val_lt)

theorem insertDigit_val (hd : d ≤ n) {i : ℕ} (hi : i < p) (y : ZMod (p ^ n)) :
    (insertDigit d i y).val = insertDigitNat p d i y.val :=
  ZMod.val_natCast_of_lt (insertDigitNat_lt hd hi y.val_lt)

theorem deleteDigit_insertDigit (hd : d ≤ n) {i : ℕ} (hi : i < p) (y : ZMod (p ^ n)) :
    deleteDigit d (insertDigit d i y) = y := by
  apply ZMod.val_injective
  rw [deleteDigit_val hd, insertDigit_val hd hi, deleteDigitNat_insertDigitNat hi]

theorem insertDigit_deleteDigit (hd : d ≤ n) (x : ZMod (p ^ (n + 1))) :
    insertDigit d (digitAt p d x.val) (deleteDigit d x) = x := by
  apply ZMod.val_injective
  rw [insertDigit_val hd digitAt_lt, deleteDigit_val hd,
    insertDigitNat_deleteDigitNat_digitAt]

theorem digitAt_insertDigit_val (hd : d ≤ n) {i : ℕ} (hi : i < p) (y : ZMod (p ^ n)) :
    digitAt p d (insertDigit d i y).val = i := by
  rw [insertDigit_val hd hi, digitAt_insertDigitNat hi]

/-- Fibre description: the fibre over `y` is exactly the `p` digit insertions. -/
theorem deleteDigit_eq_iff_exists_insert (hd : d ≤ n)
    (x : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) :
    deleteDigit d x = y ↔ ∃ i < p, x = insertDigit d i y := by
  constructor
  · intro h
    exact ⟨digitAt p d x.val, digitAt_lt, by rw [← h]; exact (insertDigit_deleteDigit hd x).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact deleteDigit_insertDigit hd hi y

/-- Every fibre of digit deletion has exactly `p` points: the map is
fibre-uniform on the whole group.  (This alone does not lift tilings;
see `fiber_uniform_not_sufficient`.) -/
theorem card_fiber_deleteDigit (hd : d ≤ n) (y : ZMod (p ^ n)) :
    (Finset.univ.filter (fun x : ZMod (p ^ (n + 1)) => deleteDigit d x = y)).card = p := by
  classical
  let e : {x : ZMod (p ^ (n + 1)) // deleteDigit d x = y} ≃ Fin p :=
    { toFun := fun x => ⟨digitAt p d x.val.val, digitAt_lt⟩
      invFun := fun i => ⟨insertDigit d i.val y, deleteDigit_insertDigit hd i.isLt y⟩
      left_inv := fun x => by
        apply Subtype.ext
        show insertDigit d (digitAt p d x.val.val) y = x.val
        calc insertDigit d (digitAt p d x.val.val) y
            = insertDigit d (digitAt p d x.val.val) (deleteDigit d x.val) := by
              rw [x.property]
          _ = x.val := insertDigit_deleteDigit hd x.val
      right_inv := fun i => by
        apply Fin.ext
        show digitAt p d (insertDigit d i.val y).val = i.val
        exact digitAt_insertDigit_val hd i.isLt y }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans (Fintype.card_fin p)

theorem surjective_deleteDigit (hd : d ≤ n) :
    Function.Surjective (deleteDigit (p := p) (n := n) d) :=
  fun y => ⟨insertDigit d 0 y, deleteDigit_insertDigit hd (NeZero.pos p) y⟩

/-- Injectivity on a set, in fibre terms: deletion is injective on `X` iff
`X` contains at most one point from each fibre, i.e. no two points of `X`
agree below and above digit `d` while differing in digit `d`.  This is the
form in which injectivity feeds `IsSpectralTable.image`. -/
theorem injOn_deleteDigit_iff (hd : d ≤ n) {X : Finset (ZMod (p ^ (n + 1)))} :
    Set.InjOn (deleteDigit d) (↑X : Set (ZMod (p ^ (n + 1)))) ↔
      ∀ x ∈ X, ∀ z ∈ X, x.val % p ^ d = z.val % p ^ d →
        x.val / p ^ (d + 1) = z.val / p ^ (d + 1) → x = z := by
  constructor
  · intro h x hx z hz hlow hhigh
    apply h (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hz)
    apply ZMod.val_injective
    rw [deleteDigit_val hd, deleteDigit_val hd]
    exact deleteDigitNat_eq_iff.mpr ⟨hlow, hhigh⟩
  · intro h x hx z hz he
    rw [Finset.mem_coe] at hx hz
    have hv := congrArg ZMod.val he
    rw [deleteDigit_val hd, deleteDigit_val hd] at hv
    exact h x hx z hz (deleteDigitNat_eq_iff.mp hv).1 (deleteDigitNat_eq_iff.mp hv).2

omit [NeZero p] in
/-- On a set meeting each fibre at most once, deletion preserves cardinality. -/
theorem card_image_deleteDigit {X : Finset (ZMod (p ^ (n + 1)))}
    (h : Set.InjOn (deleteDigit d) (↑X : Set (ZMod (p ^ (n + 1))))) :
    (X.image (deleteDigit d)).card = X.card :=
  Finset.card_image_of_injOn h

/-! ### The conditional reflected-deletion spectral pair

Data digit `d`, source digit `B - d` (note-168 §3: `s = B - d`, source
digit index `s - 1` in the paper's `p^B` ambient; here the ambient exponent
is `B + 1`, so the reflected source digit is `B - d`). -/

variable {m k B : ℕ} [NeZero m] [NeZero k]

/-- Delete digit `d` in the third (prime-power) axis of the CRT product. -/
def deleteAxis (d : ℕ) (x : ZMod m × ZMod k × ZMod (p ^ (B + 1))) :
    ZMod m × ZMod k × ZMod (p ^ B) :=
  (x.1, x.2.1, deleteDigit d x.2.2)

/-- Conditional reflected deletion of an ordinary spectral pair.

The hypotheses `hX`, `hY` (deletion injective on each shore) and
`hkernel` (the character kernel is unchanged on the retained entries)
are the interface that note-168 criteria (i)/(ii) plus the conclusion
`B = 0` are meant to supply (§§3, 5 there); they are **assumed**, not
proved, here.  Given them, the deleted images form an ordinary spectral
pair in the smaller CRT group, with both cardinalities unchanged, by
`IsSpectralTable.image`. -/
theorem delete_spectral_pair {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (_hd : d ≤ B) (hs : IsSpectralPair X Y)
    (hX : Set.InjOn (deleteAxis d) (↑X : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hY : Set.InjOn (deleteAxis (B - d)) (↑Y : Set (ZMod m × ZMod k × ZMod (p ^ (B + 1)))))
    (hkernel : ∀ x ∈ X, ∀ y ∈ Y,
      productChar (deleteAxis d x) (deleteAxis (B - d) y) = productChar x y) :
    IsSpectralPair (X.image (deleteAxis d)) (Y.image (deleteAxis (B - d))) ∧
      (X.image (deleteAxis d)).card = X.card ∧
      (Y.image (deleteAxis (B - d))).card = Y.card :=
  ⟨hs.image _ _ hX hY hkernel, Finset.card_image_of_injOn hX,
    Finset.card_image_of_injOn hY⟩

/-- Same conditional statement with the injectivity hypotheses spelled out
in fibre terms (at most one point per deletion fibre on each shore). -/
theorem delete_spectral_pair_of_fiber_unique
    {X Y : Finset (ZMod m × ZMod k × ZMod (p ^ (B + 1)))}
    (hd : d ≤ B) (hs : IsSpectralPair X Y)
    (hX : ∀ x ∈ X, ∀ z ∈ X, x.1 = z.1 → x.2.1 = z.2.1 →
      x.2.2.val % p ^ d = z.2.2.val % p ^ d →
      x.2.2.val / p ^ (d + 1) = z.2.2.val / p ^ (d + 1) → x = z)
    (hY : ∀ y ∈ Y, ∀ z ∈ Y, y.1 = z.1 → y.2.1 = z.2.1 →
      y.2.2.val % p ^ (B - d) = z.2.2.val % p ^ (B - d) →
      y.2.2.val / p ^ (B - d + 1) = z.2.2.val / p ^ (B - d + 1) → y = z)
    (hkernel : ∀ x ∈ X, ∀ y ∈ Y,
      productChar (deleteAxis d x) (deleteAxis (B - d) y) = productChar x y) :
    IsSpectralPair (X.image (deleteAxis d)) (Y.image (deleteAxis (B - d))) ∧
      (X.image (deleteAxis d)).card = X.card ∧
      (Y.image (deleteAxis (B - d))).card = Y.card := by
  refine delete_spectral_pair hd hs ?_ ?_ hkernel
  · intro x hx z hz he
    rw [Finset.mem_coe] at hx hz
    simp only [deleteAxis, Prod.mk.injEq] at he
    obtain ⟨h₁, h₂, h₃⟩ := he
    have hv := congrArg ZMod.val h₃
    rw [deleteDigit_val hd, deleteDigit_val hd] at hv
    exact hX x hx z hz h₁ h₂ (deleteDigitNat_eq_iff.mp hv).1
      (deleteDigitNat_eq_iff.mp hv).2
  · intro y hy z hz he
    rw [Finset.mem_coe] at hy hz
    simp only [deleteAxis, Prod.mk.injEq] at he
    obtain ⟨h₁, h₂, h₃⟩ := he
    have hv := congrArg ZMod.val h₃
    rw [deleteDigit_val (Nat.sub_le B d), deleteDigit_val (Nat.sub_le B d)] at hv
    exact hY y hy z hz h₁ h₂ (deleteDigitNat_eq_iff.mp hv).1
      (deleteDigitNat_eq_iff.mp hv).2

/-! ### Complement lifting: what combinatorics does and does not give -/

/-- Translational tiling, in the same shape as `CRTBox.Tiles`. -/
def Tiles {G : Type*} [AddCommGroup G] (X : Finset G) : Prop :=
  ∃ T : Set G, ∀ z : G, ∃! a : X × T, a.1.val + a.2.val = z

theorem tiles_of_bijective_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X T : Finset G}
    (h : Function.Bijective (fun a : X × T => a.1.val + a.2.val)) : Tiles X := by
  refine ⟨↑T, fun z => ?_⟩
  obtain ⟨a, ha⟩ := h.surjective z
  refine ⟨a, ha, fun b hb => h.injective ?_⟩
  change b.1.val + b.2.val = z at hb
  change a.1.val + a.2.val = z at ha
  exact hb.trans ha.symm

theorem bijective_sum_of_tiles {G : Type*} [AddCommGroup G] {X : Finset G} {T : Set G}
    (h : ∀ z : G, ∃! a : X × T, a.1.val + a.2.val = z) :
    Function.Bijective (fun a : X × T => a.1.val + a.2.val) := by
  constructor
  · intro a b hab
    obtain ⟨c, -, huniq⟩ := h (a.1.val + a.2.val)
    exact (huniq a rfl).trans (huniq b hab.symm).symm
  · intro z
    obtain ⟨a, ha, -⟩ := h z
    exact ⟨a, ha⟩

theorem tiles_univ {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] :
    Tiles (Finset.univ : Finset G) := by
  apply tiles_of_bijective_sum (T := {0})
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun z => (⟨z, Finset.mem_univ z⟩, ⟨0, Finset.mem_singleton_self 0⟩), ?_, ?_⟩
  · intro a
    have h₂ : a.2.val = 0 := Finset.mem_singleton.mp a.2.property
    exact Prod.ext (Subtype.ext (by simp [h₂])) (Subtype.ext h₂.symm)
  · intro z
    simp

/-- Complement lift along an additive homomorphism: if `φ` is additive,
injective on `X`, and `φ '' X` tiles, then `X` tiles, with complement the
full preimage of a complement downstairs.  Note that fibre uniformity of
`φ` is automatic for a homomorphism and is not what makes this work;
additivity is.  Surjectivity is not needed. -/
theorem tiles_of_tiles_image_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (φ : G →+ H) {X : Finset G}
    (hXinj : Set.InjOn φ ↑X) (ht : Tiles (X.image φ)) : Tiles X := by
  obtain ⟨T', hT'⟩ := ht
  refine ⟨φ ⁻¹' T', fun z => ?_⟩
  obtain ⟨a, ha, huniq⟩ := hT' (φ z)
  obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp a.1.property
  have hφt : φ (z - x) = a.2.val := by
    rw [map_sub, ← ha, ← hax]
    abel
  refine ⟨(⟨x, hx⟩, ⟨z - x, by rw [Set.mem_preimage, hφt]; exact a.2.property⟩),
    by show x + (z - x) = z; rw [add_comm]; exact sub_add_cancel z x, ?_⟩
  intro b hb
  have hpair := huniq
    (⟨φ b.1.val, Finset.mem_image.mpr ⟨b.1.val, b.1.property, rfl⟩⟩,
      ⟨φ b.2.val, b.2.property⟩)
    (by show φ b.1.val + φ b.2.val = φ z; rw [← map_add, hb])
  have hφx : φ b.1.val = φ x := by
    have h := congrArg (fun a : (X.image φ) × T' => a.1.val) hpair
    simpa [hax] using h
  have hxeq : b.1.val = x :=
    hXinj (Finset.mem_coe.mpr b.1.property) (Finset.mem_coe.mpr hx) hφx
  refine Prod.ext (Subtype.ext hxeq) (Subtype.ext ?_)
  rw [hxeq] at hb
  exact eq_sub_of_add_eq' hb

/-- Deleting the top digit is the quotient homomorphism `ZMod (p^(B+1)) → ZMod (p^B)`.
This is the only digit position where deletion is additive. -/
def topCastHom (p B : ℕ) [NeZero p] : ZMod (p ^ (B + 1)) →+* ZMod (p ^ B) :=
  ZMod.castHom ⟨p, pow_succ p B⟩ (ZMod (p ^ B))

theorem deleteDigit_top (x : ZMod (p ^ (B + 1))) :
    deleteDigit B x = topCastHom p B x := by
  apply ZMod.val_injective
  rw [deleteDigit_val le_rfl]
  have hcast : topCastHom p B x = (x.val : ZMod (p ^ B)) := by
    unfold topCastHom
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast, ZMod.val_natCast]
  unfold deleteDigitNat
  rw [Nat.div_eq_of_lt x.val_lt]
  simp

/-- Complement lift for top-digit deletion, the additive case. -/
theorem tiles_of_tiles_image_deleteDigit_top {X : Finset (ZMod (p ^ (B + 1)))}
    (hX : Set.InjOn (deleteDigit B) (↑X : Set (ZMod (p ^ (B + 1)))))
    (ht : Tiles (X.image (deleteDigit B))) : Tiles X := by
  classical
  refine tiles_of_tiles_image_addMonoidHom (topCastHom p B).toAddMonoidHom ?_ ?_
  · intro a ha z hz he
    apply hX ha hz
    rw [deleteDigit_top, deleteDigit_top]
    exact he
  · have himg : X.image (topCastHom p B).toAddMonoidHom = X.image (deleteDigit B) :=
      Finset.image_congr (fun x _ => (deleteDigit_top x).symm)
    rw [himg]
    exact ht

theorem not_tiles_of_forall_finset {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {X : Finset G}
    (h : ∀ T : Finset G, T.card * X.card = Fintype.card G →
      ¬ Function.Bijective (fun a : X × T => a.1.val + a.2.val)) :
    ¬ Tiles X := by
  classical
  rintro ⟨T, hT⟩
  have hbij := bijective_sum_of_tiles hT
  have hcard : Fintype.card (X × T) = Fintype.card G :=
    Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_coe] at hcard
  let e : X × T ≃ X × T.toFinset :=
    Equiv.prodCongr (Equiv.refl X)
      { toFun := fun t => ⟨t.val, Set.mem_toFinset.mpr t.property⟩
        invFun := fun t => ⟨t.val, Set.mem_toFinset.mp t.property⟩
        left_inv := fun t => Subtype.ext rfl
        right_inv := fun t => Subtype.ext rfl }
  have hbij' : Function.Bijective (fun a : X × T.toFinset => a.1.val + a.2.val) := by
    apply (Function.Bijective.of_comp_iff _ e.bijective).mp
    exact hbij
  exact h T.toFinset (by rw [Set.toFinset_card, mul_comm]; exact hcard) hbij'

/-- Digit deletion at a non-top position is not additive (carry from the
deleted digit): in `ZMod 9`, deleting digit `0` sends `2 + 2` to `1`
but `2` to `0`. -/
theorem deleteDigit_not_additive_example :
    deleteDigit (p := 3) (n := 1) 0 (2 + 2 : ZMod 9) ≠
      deleteDigit (p := 3) (n := 1) 0 2 + deleteDigit (p := 3) (n := 1) 0 2 := by
  decide

theorem counterexample_image :
    (({0, 3, 7} : Finset (ZMod 9)).image (deleteDigit (p := 3) (n := 1) 0)) =
      Finset.univ := by
  decide

set_option maxRecDepth 16384 in
theorem counterexample_not_tiles : ¬ Tiles ({0, 3, 7} : Finset (ZMod 9)) := by
  apply not_tiles_of_forall_finset
  intro T hcard
  have hdec : ∀ T : Finset (ZMod 9), T.card = 3 →
      ¬ Function.Bijective
        (fun a : ({0, 3, 7} : Finset (ZMod 9)) × T => a.1.val + a.2.val) := by
    decide
  apply hdec
  have hXcard : ({0, 3, 7} : Finset (ZMod 9)).card = 3 := by decide
  rw [hXcard, ZMod.card] at hcard
  omega

/-- The naive complement lift is false for a non-top digit: in `ZMod 9`,
`X = {0, 3, 7}` meets every fibre of deleting digit `0` at most once
(so deletion is injective on `X` and `|X|` is preserved), every fibre
of the deletion map on the whole group has exactly `3` points, and the
deleted image is all of `ZMod 3`, which tiles — yet `X` does not tile
`ZMod 9`.  Hence fibre uniformity plus injectivity plus image tiling is
not a sufficient hypothesis; the extra input must be additivity/carry
compatibility (available only at the top digit, see
`tiles_of_tiles_image_deleteDigit_top`) or, in the spectral setting,
the support/carry data of note-168 §5. -/
theorem fiber_uniform_not_sufficient :
    ¬ Tiles ({0, 3, 7} : Finset (ZMod 9)) ∧
      Tiles (({0, 3, 7} : Finset (ZMod 9)).image (deleteDigit (p := 3) (n := 1) 0)) ∧
      Set.InjOn (deleteDigit (p := 3) (n := 1) 0) ↑({0, 3, 7} : Finset (ZMod 9)) ∧
      ∀ y : ZMod 3,
        (Finset.univ.filter
          (fun x : ZMod 9 => deleteDigit (p := 3) (n := 1) 0 x = y)).card = 3 := by
  refine ⟨counterexample_not_tiles, ?_, ?_, fun y => card_fiber_deleteDigit (p := 3) (d := 0) (n := 1) (by norm_num) y⟩
  · rw [counterexample_image]
    exact tiles_univ
  · apply Finset.card_image_iff.mp
    rw [counterexample_image]
    decide

#print axioms digitAt_lt
#print axioms deleteDigitNat_mod
#print axioms deleteDigitNat_div
#print axioms deleteDigitNat_eq_iff
#print axioms insertDigitNat_eq
#print axioms digitAt_insertDigitNat
#print axioms deleteDigitNat_insertDigitNat
#print axioms insertDigitNat_deleteDigitNat_digitAt
#print axioms deleteDigitNat_lt
#print axioms insertDigitNat_lt
#print axioms deleteDigit_val
#print axioms insertDigit_val
#print axioms deleteDigit_insertDigit
#print axioms insertDigit_deleteDigit
#print axioms digitAt_insertDigit_val
#print axioms deleteDigit_eq_iff_exists_insert
#print axioms card_fiber_deleteDigit
#print axioms surjective_deleteDigit
#print axioms injOn_deleteDigit_iff
#print axioms card_image_deleteDigit
#print axioms delete_spectral_pair
#print axioms delete_spectral_pair_of_fiber_unique
#print axioms tiles_of_bijective_sum
#print axioms bijective_sum_of_tiles
#print axioms tiles_univ
#print axioms tiles_of_tiles_image_addMonoidHom
#print axioms deleteDigit_top
#print axioms tiles_of_tiles_image_deleteDigit_top
#print axioms not_tiles_of_forall_finset
#print axioms deleteDigit_not_additive_example
#print axioms counterexample_image
#print axioms counterexample_not_tiles
#print axioms fiber_uniform_not_sufficient

end PaqBRC.ReflectDigit
