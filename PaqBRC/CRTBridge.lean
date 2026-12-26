module

public import PaqBRC.ReflectDigit
public import PaqBRC.CRTTiling
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# CRT bridge: cyclic group versus CRT product

This file transports spectral pairs and unique-representation tilings between
the literal cyclic group `ZMod (m * n)` (resp. `ZMod (p^a * q^b * r^c)`) and
the CRT product `ZMod m × ZMod n` (resp. `CRTBox.Crt p q r a b c`).

The point side uses the plain CRT map
`Φ x = (x mod m, x mod n)`.  The frequency side does **not**: taking plain
residues on both sides does not preserve the character kernel.  The correct
frequency map scales each axis by the inverse of the complementary modulus,
`Ψ y = ((n : ZMod m)⁻¹ * (y mod m), (m : ZMod n)⁻¹ * (y mod n))`.
The reason is the partial-fraction identity: if `a * n + b * m = 1`
(Bézout, so `a ≡ n⁻¹ (mod m)` and `b ≡ m⁻¹ (mod n)`), then

  `1 / (m * n) = a / m + b / n`,

hence `exp(2πi·xy/(mn)) = exp(2πi·x·(a y)/m) · exp(2πi·x·(b y)/n)`.
This is `productChar₂_crtPhi_crtPsi` below, and its three-axis analogue
`productChar_crtPhi₃_crtPsi₃`, where each frequency axis is scaled by the
inverse of the product of the other two moduli.

The `Z/6 = ZMod (2 * 3)` test at the end checks the phase concretely:
`Φ 1 = (1, 1)` but `Ψ 1 = (1, 2)`, and the naive frequency `(1, 1)` gives
the wrong character value.
-/

namespace PaqBRC.CRTBridge

open Complex

/-! ### Two-axis core -/

/-- Two-axis analogue of `PaqBRC.productChar`. -/
noncomputable def productChar₂ {m n : ℕ} [NeZero m] [NeZero n]
    (x y : ZMod m × ZMod n) : ℂ :=
  ZMod.stdAddChar (x.1 * y.1) * ZMod.stdAddChar (x.2 * y.2)

/-- Point-side CRT map `Φ : ZMod (m * n) ≃+* ZMod m × ZMod n`
(Mathlib's `ZMod.chineseRemainder`). -/
def crtPhi {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- Frequency-side axis scaling: multiply the `m`-axis by `(n : ZMod m)⁻¹`
and the `n`-axis by `(m : ZMod n)⁻¹`.  The inverse map multiplies by `n`
resp. `m`, since `n` is a unit modulo `m` and vice versa. -/
def crtScale {m n : ℕ} (h : m.Coprime n) :
    (ZMod m × ZMod n) ≃+ (ZMod m × ZMod n) where
  toFun p := ((n : ZMod m)⁻¹ * p.1, (m : ZMod n)⁻¹ * p.2)
  invFun p := ((n : ZMod m) * p.1, (m : ZMod n) * p.2)
  left_inv := by
    rintro ⟨a, b⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, ZMod.coe_mul_inv_eq_one n h.symm, one_mul]
    · rw [← mul_assoc, ZMod.coe_mul_inv_eq_one m h, one_mul]
  right_inv := by
    rintro ⟨a, b⟩
    have h1 : (n : ZMod m)⁻¹ * (n : ZMod m) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one n h.symm
    have h2 : (m : ZMod n)⁻¹ * (m : ZMod n) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one m h
    simp only [Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, h1, one_mul]
    · rw [← mul_assoc, h2, one_mul]
  map_add' := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    exact Prod.ext (mul_add _ _ _) (mul_add _ _ _)

/-- Frequency-side CRT map `Ψ = crtScale ∘ Φ`: plain residues, then unit
scaling on each axis.  This, not `Φ`, is the correct frequency transport. -/
def crtPsi {m n : ℕ} (h : m.Coprime n) :
    ZMod (m * n) ≃+ (ZMod m × ZMod n) :=
  (crtPhi h).toAddEquiv.trans (crtScale h)

theorem crtPhi_apply {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (x : ZMod (m * n)) :
    crtPhi h x = ((x.val : ZMod m), (x.val : ZMod n)) := by
  have key : ∀ k : ℕ, crtPhi h (k : ZMod (m * n)) =
      ((k : ZMod m), (k : ZMod n)) := by
    intro k
    rw [map_natCast]
    rfl
  calc crtPhi h x = crtPhi h (x.val : ZMod (m * n)) := by
        rw [ZMod.natCast_zmod_val]
    _ = _ := key x.val

theorem castHom_apply_val {m N : ℕ} [NeZero N] (h : m ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod m) x = (x.val : ZMod m) := by
  calc ZMod.castHom h (ZMod m) x
      = ZMod.castHom h (ZMod m) (x.val : ZMod N) := by
        rw [ZMod.natCast_zmod_val]
    _ = (x.val : ZMod m) := map_natCast _ _

theorem crtPhi_apply_castHom {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (x : ZMod (m * n)) :
    crtPhi h x = (ZMod.castHom (dvd_mul_right m n) (ZMod m) x,
      ZMod.castHom (dvd_mul_left n m) (ZMod n) x) := by
  rw [crtPhi_apply, castHom_apply_val, castHom_apply_val]

theorem crtPsi_apply {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (y : ZMod (m * n)) :
    crtPsi h y = ((n : ZMod m)⁻¹ * (y.val : ZMod m),
      (m : ZMod n)⁻¹ * (y.val : ZMod n)) := by
  show crtScale h (crtPhi h y) = _
  rw [crtPhi_apply]
  rfl

theorem crtPsi_apply_castHom {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (y : ZMod (m * n)) :
    crtPsi h y = ((n : ZMod m)⁻¹ * ZMod.castHom (dvd_mul_right m n) (ZMod m) y,
      (m : ZMod n)⁻¹ * ZMod.castHom (dvd_mul_left n m) (ZMod n) y) := by
  rw [crtPsi_apply, castHom_apply_val, castHom_apply_val]

/-- Bézout coefficients: `n * gcdA n m + m * gcdB n m = 1`. -/
theorem bezout {m n : ℕ} (h : m.Coprime n) :
    (n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m = 1 := by
  have hg := Nat.gcd_eq_gcd_ab n m
  rw [h.symm] at hg
  simpa using hg.symm

/-- The scaling unit `(n : ZMod m)⁻¹` is the Bézout coefficient `gcdA n m`. -/
theorem inv_natCast_eq_gcdA {m n : ℕ} (h : m.Coprime n) :
    (n : ZMod m)⁻¹ = (Nat.gcdA n m : ZMod m) := by
  apply ZMod.inv_eq_of_mul_eq_one
  have hb := congrArg (fun z : ℤ => (z : ZMod m)) (bezout h)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hb
  rw [ZMod.natCast_self, zero_mul, add_zero] at hb
  simpa using hb

/-- The scaling unit `(m : ZMod n)⁻¹` is the other Bézout coefficient. -/
theorem inv_natCast_eq_gcdB {m n : ℕ} (h : m.Coprime n) :
    (m : ZMod n)⁻¹ = (Nat.gcdB n m : ZMod n) := by
  apply ZMod.inv_eq_of_mul_eq_one
  have hb := congrArg (fun z : ℤ => (z : ZMod n)) (bezout h)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hb
  rw [ZMod.natCast_self, zero_mul, zero_add] at hb
  simpa using hb

/-- **Character identity, two axes.**  With points transported by `Φ` and
frequencies by the unit-scaled `Ψ`, the product character equals the cyclic
character.  This is `1/(mn) = a/m + b/n` at the level of phases. -/
theorem productChar₂_crtPhi_crtPsi {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (x y : ZMod (m * n)) :
    productChar₂ (crtPhi h x) (crtPsi h y) = ZMod.stdAddChar (x * y) := by
  have hbez := bezout h
  have e1 : (x.val : ZMod m) * ((Nat.gcdA n m : ZMod m) * (y.val : ZMod m))
      = (((x.val * y.val : ℕ) * Nat.gcdA n m : ℤ) : ZMod m) := by
    push_cast
    ring
  have e2 : (x.val : ZMod n) * ((Nat.gcdB n m : ZMod n) * (y.val : ZMod n))
      = (((x.val * y.val : ℕ) * Nat.gcdB n m : ℤ) : ZMod n) := by
    push_cast
    ring
  have e3 : x * y = (((x.val * y.val : ℕ) : ℤ) : ZMod (m * n)) := by
    simp
  rw [productChar₂, crtPhi_apply, crtPsi_apply, inv_natCast_eq_gcdA h,
    inv_natCast_eq_gcdB h]
  rw [e1, e2, e3, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    ← Complex.exp_add]
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hbezC : (n : ℂ) * (Nat.gcdA n m : ℂ) + (m : ℂ) * (Nat.gcdB n m : ℂ) = 1 := by
    exact_mod_cast hbez
  push_cast
  rw [div_add_div _ _ hm hn]
  congr 1
  linear_combination
    (2 * Real.pi * Complex.I * (x.val : ℂ) * (y.val : ℂ)) * hbezC

/-! ### Generic transport along equivalences -/

/-- Spectral tables transport along bijections on both shores whenever the
kernels agree on transported entries. -/
theorem isSpectralTable_image_equiv_iff {R C R' C' : Type*}
    [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    {χ : R → C → ℂ} {χ' : R' → C' → ℂ}
    (eR : R ≃ R') (eC : C ≃ C')
    (he : ∀ x y, χ' (eR x) (eC y) = χ x y)
    {X : Finset R} {Y : Finset C} :
    IsSpectralTable χ X Y ↔
      IsSpectralTable χ' (X.image eR) (Y.image eC) := by
  constructor
  · intro h
    exact h.image eR eC eR.injective.injOn eC.injective.injOn
      (fun x _ y _ => he x y)
  · intro h
    have h' : IsSpectralTable χ ((X.image eR).image eR.symm)
        ((Y.image eC).image eC.symm) :=
      h.image eR.symm eC.symm eR.symm.injective.injOn
        eC.symm.injective.injOn (fun x _ y _ => by
          rw [← he (eR.symm x) (eC.symm y), eR.apply_symm_apply,
            eC.apply_symm_apply])
    simp only [Finset.image_image, Equiv.symm_comp_self, Finset.image_id] at h'
    exact h'

/-- Unique-representation tilings transport along an additive equivalence. -/
theorem tiles_image_addEquiv_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (e : G ≃+ H) {X : Finset G} :
    ReflectDigit.Tiles X ↔ ReflectDigit.Tiles (X.image e) := by
  constructor
  · intro h
    have h' := ReflectDigit.tiles_of_tiles_image_addMonoidHom
      e.symm.toAddMonoidHom (X := X.image e) e.symm.injective.injOn (by
        have himg : (X.image e).image e.symm.toAddMonoidHom = X := by
          simp [Finset.image_image]
        rw [himg]
        exact h)
    exact h'
  · intro h
    exact ReflectDigit.tiles_of_tiles_image_addMonoidHom
      e.toAddMonoidHom e.injective.injOn h

/-! ### Two-axis spectral pairs and tilings -/

/-- Spectral pair in the literal cyclic group `ZMod N`, with kernel
`stdAddChar (x * y)`. -/
def IsCyclicSpectralPair {N : ℕ} [NeZero N] (X Y : Finset (ZMod N)) : Prop :=
  IsSpectralTable (fun x y => ZMod.stdAddChar (x * y)) X Y

/-- Two-axis spectral transport.  Note the frequency side uses `Ψ`
(unit-scaled), **not** `Φ`. -/
theorem isCyclicSpectralPair_crt_iff {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) {X Y : Finset (ZMod (m * n))} :
    IsCyclicSpectralPair X Y ↔
      IsSpectralTable productChar₂ (X.image (crtPhi h)) (Y.image (crtPsi h)) :=
  isSpectralTable_image_equiv_iff (crtPhi h).toEquiv (crtPsi h).toEquiv
    (fun x y => productChar₂_crtPhi_crtPsi h x y)

/-- Two-axis tiling transport along the point-side CRT equivalence `Φ`. -/
theorem tiles_crt_iff {m n : ℕ} (h : m.Coprime n)
    {X : Finset (ZMod (m * n))} :
    ReflectDigit.Tiles X ↔ ReflectDigit.Tiles (X.image (crtPhi h)) :=
  tiles_image_addEquiv_iff (crtPhi h).toAddEquiv

/-! ### Three axes

Moduli `p^a`, `q^b`, `r^c` assumed pairwise coprime (this holds when
`p q r` are pairwise distinct primes).  The construction iterates the
two-axis bridge: first split `(p^a * q^b) | r^c`, then split `p^a | q^b`
inside the first factor; `p^a * q^b * r^c` parses as `(p^a * q^b) * r^c`,
so no associativity cast is needed on the cyclic side. -/

variable {p q r a b c : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-- Point-side three-axis CRT map `Φ₃ : ZMod (p^a * q^b * r^c) ≃+ Crt …`. -/
def crtPhi₃ (hpq : (p ^ a).Coprime (q ^ b)) (hpr : (p ^ a).Coprime (r ^ c))
    (hqr : (q ^ b).Coprime (r ^ c)) :
    ZMod (p ^ a * q ^ b * r ^ c) ≃+ CRTBox.Crt p q r a b c :=
  ((crtPhi (Nat.coprime_mul_iff_left.mpr ⟨hpr, hqr⟩)).toAddEquiv.trans
    ((crtPhi hpq).toAddEquiv.prodCongr (AddEquiv.refl _))).trans
    AddEquiv.prodAssoc

/-- Frequency-side three-axis map `Ψ₃`, iterating the unit-scaled `Ψ`:
each axis ends up scaled by the inverse of the product of the other two
moduli (see `crtPsi₃_apply`). -/
def crtPsi₃ (hpq : (p ^ a).Coprime (q ^ b)) (hpr : (p ^ a).Coprime (r ^ c))
    (hqr : (q ^ b).Coprime (r ^ c)) :
    ZMod (p ^ a * q ^ b * r ^ c) ≃+ CRTBox.Crt p q r a b c :=
  ((crtPsi (Nat.coprime_mul_iff_left.mpr ⟨hpr, hqr⟩)).trans
    ((crtPsi hpq).prodCongr (AddEquiv.refl _))).trans
    AddEquiv.prodAssoc

theorem castHom_castHom {l m N : ℕ} (h1 : l ∣ m) (h2 : m ∣ N) (x : ZMod N) :
    ZMod.castHom h1 (ZMod l) (ZMod.castHom h2 (ZMod m) x)
      = ZMod.castHom (dvd_trans h1 h2) (ZMod l) x := by
  rw [← RingHom.comp_apply, ZMod.castHom_comp h1 h2]

theorem castHom_inv_of_isUnit {m N : ℕ} (h : m ∣ N) (u : ZMod N)
    (hu : IsUnit u) :
    ZMod.castHom h (ZMod m) u⁻¹ = (ZMod.castHom h (ZMod m) u)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit u hu, map_one]

theorem inv_mul_of_isUnit {N : ℕ} {u v : ZMod N} (hu : IsUnit u)
    (hv : IsUnit v) : u⁻¹ * v⁻¹ = (u * v)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  calc (u * v) * (u⁻¹ * v⁻¹) = (u * u⁻¹) * (v * v⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit u hu, ZMod.mul_inv_of_unit v hv,
        mul_one]

theorem prodAssoc_pair {α β γ : Type*} [AddZeroClass α] [AddZeroClass β]
    [AddZeroClass γ] (x : α × β) (z : γ) :
    AddEquiv.prodAssoc (x, z) = (x.1, x.2, z) := by
  cases x
  rfl

theorem prodCongr_pair {α β γ δ : Type*} [AddZeroClass α] [AddZeroClass β]
    [AddZeroClass γ] [AddZeroClass δ] (e : α ≃+ β) (e' : γ ≃+ δ)
    (u : α) (v : γ) : (e.prodCongr e') (u, v) = (e u, e' v) :=
  rfl

theorem crtPhi₃_apply (hpq : (p ^ a).Coprime (q ^ b))
    (hpr : (p ^ a).Coprime (r ^ c)) (hqr : (q ^ b).Coprime (r ^ c))
    (x : ZMod (p ^ a * q ^ b * r ^ c)) :
    crtPhi₃ hpq hpr hqr x =
      (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (ZMod (p ^ a)) x,
       ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (ZMod (q ^ b)) x,
       ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) x) := by
  show AddEquiv.prodAssoc
      ((crtPhi hpq).toAddEquiv.prodCongr (AddEquiv.refl _)
        (crtPhi (Nat.coprime_mul_iff_left.mpr ⟨hpr, hqr⟩) x)) = _
  rw [crtPhi_apply_castHom, prodCongr_pair, prodAssoc_pair]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (crtPhi hpq (ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) x)).1 = _
    rw [crtPhi_apply_castHom]
    simp only [castHom_castHom]
  · show (crtPhi hpq (ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) x)).2 = _
    rw [crtPhi_apply_castHom]
    simp only [castHom_castHom]
  · rfl

/-- Explicit frequency scaling in three axes: the `p^a`-axis is scaled by
`((q^b * r^c : ℕ) : ZMod (p^a))⁻¹`, and cyclically. -/
theorem crtPsi₃_apply (hpq : (p ^ a).Coprime (q ^ b))
    (hpr : (p ^ a).Coprime (r ^ c)) (hqr : (q ^ b).Coprime (r ^ c))
    (y : ZMod (p ^ a * q ^ b * r ^ c)) :
    crtPsi₃ hpq hpr hqr y =
      (((q ^ b * r ^ c : ℕ) : ZMod (p ^ a))⁻¹ *
          ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (ZMod (p ^ a)) y,
       ((p ^ a * r ^ c : ℕ) : ZMod (q ^ b))⁻¹ *
          ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (ZMod (q ^ b)) y,
       ((p ^ a * q ^ b : ℕ) : ZMod (r ^ c))⁻¹ *
          ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) y) := by
  have hout : (p ^ a * q ^ b).Coprime (r ^ c) :=
    Nat.coprime_mul_iff_left.mpr ⟨hpr, hqr⟩
  have hunitR : IsUnit ((r ^ c : ℕ) : ZMod (p ^ a * q ^ b)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_mul_iff_right.mpr ⟨hpr.symm, hqr.symm⟩
  have hunitQ : IsUnit ((q ^ b : ℕ) : ZMod (p ^ a)) := by
    rw [ZMod.isUnit_iff_coprime]; exact hpq.symm
  have hunitP : IsUnit ((p ^ a : ℕ) : ZMod (q ^ b)) := by
    rw [ZMod.isUnit_iff_coprime]; exact hpq
  have hunitR₁ : IsUnit ((r ^ c : ℕ) : ZMod (p ^ a)) := by
    rw [ZMod.isUnit_iff_coprime]; exact hpr.symm
  have hunitR₂ : IsUnit ((r ^ c : ℕ) : ZMod (q ^ b)) := by
    rw [ZMod.isUnit_iff_coprime]; exact hqr.symm
  show AddEquiv.prodAssoc
      ((crtPsi hpq).prodCongr (AddEquiv.refl _)
        (crtPsi hout y)) = _
  rw [crtPsi_apply_castHom, prodCongr_pair, prodAssoc_pair]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (crtPsi hpq (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
        ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y)).1 = _
    rw [crtPsi_apply_castHom]
    show ((q ^ b : ℕ) : ZMod (p ^ a))⁻¹ * _ =
      ((q ^ b * r ^ c : ℕ) : ZMod (p ^ a))⁻¹ *
        ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (ZMod (p ^ a)) y
    rw [map_mul, castHom_inv_of_isUnit _ _ hunitR, map_natCast,
      castHom_castHom, ← mul_assoc, inv_mul_of_isUnit hunitQ hunitR₁]
    push_cast
    ring
  · show (crtPsi hpq (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
        ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y)).2 = _
    rw [crtPsi_apply_castHom]
    show ((p ^ a : ℕ) : ZMod (q ^ b))⁻¹ * _ =
      ((p ^ a * r ^ c : ℕ) : ZMod (q ^ b))⁻¹ *
        ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (ZMod (q ^ b)) y
    rw [map_mul, castHom_inv_of_isUnit _ _ hunitR, map_natCast,
      castHom_castHom, ← mul_assoc, inv_mul_of_isUnit hunitP hunitR₂]
    push_cast
    ring
  · rfl

/-- **Character identity, three axes**, by iterating the two-axis identity:
group the first two axes, then recognise the result as the outer two-axis
identity at `(x * y, 1)`. -/
theorem productChar_crtPhi₃_crtPsi₃ (hpq : (p ^ a).Coprime (q ^ b))
    (hpr : (p ^ a).Coprime (r ^ c)) (hqr : (q ^ b).Coprime (r ^ c))
    (x y : ZMod (p ^ a * q ^ b * r ^ c)) :
    productChar (crtPhi₃ hpq hpr hqr x) (crtPsi₃ hpq hpr hqr y)
      = ZMod.stdAddChar (x * y) := by
  have hout : (p ^ a * q ^ b).Coprime (r ^ c) :=
    Nat.coprime_mul_iff_left.mpr ⟨hpr, hqr⟩
  have hdecomp : productChar (crtPhi₃ hpq hpr hqr x) (crtPsi₃ hpq hpr hqr y)
      = productChar₂
          (crtPhi hpq (ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) x))
          (crtPsi hpq (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
            ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y))
        * ZMod.stdAddChar
            (ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) x *
              (((p ^ a * q ^ b : ℕ) : ZMod (r ^ c))⁻¹ *
                ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) y)) := by
    have hPhi : crtPhi₃ hpq hpr hqr x =
        (ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a)) (ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) x),
         ZMod.castHom (dvd_mul_left _ _) (ZMod (q ^ b)) (ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) x),
         ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) x) := by
      rw [crtPhi₃_apply]
      simp only [castHom_castHom]
    have hPsi : crtPsi₃ hpq hpr hqr y =
        (((q ^ b : ℕ) : ZMod (p ^ a))⁻¹ * ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a))
            (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
              ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y),
         ((p ^ a : ℕ) : ZMod (q ^ b))⁻¹ * ZMod.castHom (dvd_mul_left _ _) (ZMod (q ^ b))
            (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
              ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y),
         ((p ^ a * q ^ b : ℕ) : ZMod (r ^ c))⁻¹ *
            ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) y) := by
      show AddEquiv.prodAssoc
          ((crtPsi hpq).prodCongr (AddEquiv.refl _)
            (crtPsi hout y)) = _
      rw [crtPsi_apply_castHom, prodCongr_pair, prodAssoc_pair]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (crtPsi hpq (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
            ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y)).1 = _
        rw [crtPsi_apply_castHom]
      · show (crtPsi hpq (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
            ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y)).2 = _
        rw [crtPsi_apply_castHom]
      · rfl
    rw [hPhi, hPsi, crtPhi_apply_castHom, crtPsi_apply_castHom]
    rfl
  rw [hdecomp, productChar₂_crtPhi_crtPsi hpq]
  have eP : ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) x *
        (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
          ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) y)
      = ((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
          ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) (x * y) := by
    rw [map_mul]; ring
  have eR : ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) x *
        (((p ^ a * q ^ b : ℕ) : ZMod (r ^ c))⁻¹ *
          ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) y)
      = ((p ^ a * q ^ b : ℕ) : ZMod (r ^ c))⁻¹ *
          ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) (x * y) := by
    rw [map_mul]; ring
  rw [eP, eR]
  calc ZMod.stdAddChar (((r ^ c : ℕ) : ZMod (p ^ a * q ^ b))⁻¹ *
          ZMod.castHom (dvd_mul_right _ _) (ZMod (p ^ a * q ^ b)) (x * y)) *
        ZMod.stdAddChar (((p ^ a * q ^ b : ℕ) : ZMod (r ^ c))⁻¹ *
          ZMod.castHom (dvd_mul_left _ _) (ZMod (r ^ c)) (x * y))
      = productChar₂ (crtPhi hout (x * y)) (crtPsi hout 1) := by
        rw [productChar₂, crtPhi_apply_castHom, crtPsi_apply_castHom]
        congr 1 <;> congr 1 <;> simp [mul_comm]
    _ = ZMod.stdAddChar ((x * y) * 1) :=
        productChar₂_crtPhi_crtPsi hout (x * y) 1
    _ = ZMod.stdAddChar (x * y) := by rw [mul_one]

/-- Three-axis spectral transport: cyclic spectral pair iff CRT-product
spectral pair, points via `Φ₃`, frequencies via the unit-scaled `Ψ₃`. -/
theorem isCyclicSpectralPair_crt₃_iff (hpq : (p ^ a).Coprime (q ^ b))
    (hpr : (p ^ a).Coprime (r ^ c)) (hqr : (q ^ b).Coprime (r ^ c))
    {X Y : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
    IsCyclicSpectralPair X Y ↔
      IsSpectralPair (X.image (crtPhi₃ hpq hpr hqr))
        (Y.image (crtPsi₃ hpq hpr hqr)) :=
  isSpectralTable_image_equiv_iff (crtPhi₃ hpq hpr hqr).toEquiv
    (crtPsi₃ hpq hpr hqr).toEquiv
    (fun x y => productChar_crtPhi₃_crtPsi₃ hpq hpr hqr x y)

omit [NeZero p] [NeZero q] [NeZero r] in
/-- Three-axis tiling transport along `Φ₃`. -/
theorem tiles_crt₃_iff (hpq : (p ^ a).Coprime (q ^ b))
    (hpr : (p ^ a).Coprime (r ^ c)) (hqr : (q ^ b).Coprime (r ^ c))
    {X : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
    ReflectDigit.Tiles X ↔ CRTBox.Tiles (X.image (crtPhi₃ hpq hpr hqr)) :=
  tiles_image_addEquiv_iff (crtPhi₃ hpq hpr hqr)

/-- **Main CRT bridge.**  For pairwise coprime prime-power moduli, spectral
pairs and unique-representation tilings in the literal cyclic group
`ZMod (p^a * q^b * r^c)` correspond exactly to those in the CRT product,
with points transported by `Φ₃` and frequencies by the unit-scaled `Ψ₃`
(each frequency axis scaled by the inverse of the product of the other two
moduli; plain residues on the frequency side would be wrong). -/
theorem crt_bridge (hpq : (p ^ a).Coprime (q ^ b))
    (hpr : (p ^ a).Coprime (r ^ c)) (hqr : (q ^ b).Coprime (r ^ c))
    {X Y : Finset (ZMod (p ^ a * q ^ b * r ^ c))} :
    (IsCyclicSpectralPair X Y ↔
      IsSpectralPair (X.image (crtPhi₃ hpq hpr hqr))
        (Y.image (crtPsi₃ hpq hpr hqr))) ∧
    (ReflectDigit.Tiles X ↔ CRTBox.Tiles (X.image (crtPhi₃ hpq hpr hqr))) :=
  ⟨isCyclicSpectralPair_crt₃_iff hpq hpr hqr, tiles_crt₃_iff hpq hpr hqr⟩

/-! ### Small-group phase test: `Z/6 = ZMod (2 * 3)`

`Φ 1 = (1, 1)` but `Ψ 1 = (1, 2)` since `3⁻¹ ≡ 1 (mod 2)` and
`2⁻¹ ≡ 2 (mod 3)`.  The scaled frequency gives
`stdAddChar (1 : ZMod 2) * stdAddChar (2 : ZMod 3) = (-1) * exp(4πi/3)
= exp(πi/3) = stdAddChar (1 : ZMod 6)`, while the naive frequency `(1, 1)`
gives `exp(5πi/3) ≠ exp(πi/3)`. -/

theorem crtPhi_one_six :
    crtPhi (show Nat.Coprime 2 3 by decide) (1 : ZMod (2 * 3)) = (1, 1) := by
  rw [crtPhi_apply]
  decide

theorem crtPsi_one_six :
    crtPsi (show Nat.Coprime 2 3 by decide) (1 : ZMod (2 * 3)) = (1, 2) := by
  have h1 : ((3 : ℕ) : ZMod 2)⁻¹ = 1 :=
    ZMod.inv_eq_of_mul_eq_one 2 3 1 (by decide)
  have h2 : ((2 : ℕ) : ZMod 3)⁻¹ = 2 :=
    ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)
  rw [crtPsi_apply]
  simp only [h1, h2]
  decide

theorem char_one_six :
    productChar₂ (crtPhi (show Nat.Coprime 2 3 by decide) (1 : ZMod (2 * 3)))
        (crtPsi (show Nat.Coprime 2 3 by decide) (1 : ZMod (2 * 3)))
      = ZMod.stdAddChar (1 : ZMod (2 * 3)) := by
  simpa using productChar₂_crtPhi_crtPsi (show Nat.Coprime 2 3 by decide)
    (1 : ZMod (2 * 3)) 1

/-- The naive frequency transport (plain residues on both sides) gives the
wrong phase already at `x = y = 1` in `Z/6`: squaring distinguishes
`exp(5πi/3)` (square `stdAddChar (2 : ZMod 3)`) from `exp(πi/3)`
(square `stdAddChar (1 : ZMod 3)`), and `stdAddChar` is injective. -/
theorem naive_char_one_six_ne :
    productChar₂ (crtPhi (show Nat.Coprime 2 3 by decide) (1 : ZMod (2 * 3)))
        (crtPhi (show Nat.Coprime 2 3 by decide) (1 : ZMod (2 * 3)))
      ≠ ZMod.stdAddChar (1 : ZMod (2 * 3)) := by
  rw [crtPhi_one_six]
  have hsq_naive : (productChar₂ ((1, 1) : ZMod 2 × ZMod 3) (1, 1)) ^ 2
      = ZMod.stdAddChar (2 : ZMod 3) := by
    have e2 : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp [show (2 • (1 : ZMod 2)) = 0 by decide]
    have e3 : (ZMod.stdAddChar (1 : ZMod 3)) ^ 2
        = ZMod.stdAddChar (2 : ZMod 3) := by
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
    simp only [productChar₂, mul_one, mul_pow, e2, e3, one_mul]
  have hsq_rhs : (ZMod.stdAddChar (1 : ZMod (2 * 3))) ^ 2
      = ZMod.stdAddChar (1 : ZMod 3) := by
    rw [← AddChar.map_nsmul_eq_pow,
      show (2 • (1 : ZMod (2 * 3))) = ((2 : ℤ) : ZMod (2 * 3)) by decide,
      show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by simp,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    norm_num
    ring
  intro hEq
  have hsq := congrArg (· ^ 2) hEq
  rw [hsq_naive, hsq_rhs] at hsq
  have h23 := ZMod.injective_stdAddChar hsq
  exact absurd h23 (by decide)

#check @crt_bridge
#print axioms crt_bridge
#print axioms productChar₂_crtPhi_crtPsi
#print axioms productChar_crtPhi₃_crtPsi₃
#print axioms naive_char_one_six_ne

end PaqBRC.CRTBridge
