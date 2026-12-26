module

public import PaqBRC.PrefixRankNorm
public import PaqBRC.HorizontalNormArith

@[expose] public section

/-!
# Pure-list bound `S(d) ≤ f` and reflection under `r * M > K` (note-172 §1)

From an ordinary spectral pair alone (no equal-division / valuation /
reflection hypotheses), this file proves:

* **Equal division at a pure mark.**  If `PureMark Z (t+1)` then, for every
  low prefix `L < r^t`, the `r` child bins at depth `t+1` with residues
  `L + i * r^t` all have the same cardinality.  The counting polynomial
  `∑ z ∈ Z, X ^ (z.2.2.val % r^(t+1))` vanishes at `ζ_{r^(t+1)}`, hence is
  divisible by `Φ_{r^(t+1)} = ∑ i < r, X ^ (i * r^t)`; the degree bound
  forces the quotient to have degree `< r^t`, so each child count equals
  the same quotient coefficient.
* **Valuation selection.**  Starting from the full set `Z` (nonempty), one
  can descend to a nonempty depth-`d` bin whose `r`-adic valuation drops
  by at least one at each pure-marked level and does not rise at unmarked
  levels: `padicValNat r (bin).card + pureCount Z d ≤ padicValNat r Z.card`.
* **`S(d) ≤ f`.**  Selecting such bins on both shores at complementary
  depths `d` and `B - d` and using complementary-prefix divisibility
  (`PrefixRankNorm.card_dvd_card_mul_card`) gives
  `pureCount X d + pureCount Y (B - d) ≤ padicValNat r X.card`.
  Nonemptiness of `X` is essential: for `X = Y = ∅` every `PureMark` holds
  vacuously (empty sum) while `padicValNat r 0 = 0`.
* **Reflection branch.**  If moreover `X.card = r^f * M` with `¬ r ∣ M` and
  `m * n < r * M`, the horizontal norm bound
  (`PrefixRankNorm.card_le`) plus `S(d) ≤ f` force `S(d) = f` at every
  depth `d ≤ B` (via `HorizontalNormArith.S_eq_f`), hence both pure lists
  have size `f` and are exactly reflected:
  `PureMark X (d+1) ↔ PureMark Y (B - d)` for `d < B`.
-/

namespace PaqBRC.PureListReflection

open Finset Polynomial PrefixRankNorm

attribute [local instance] Classical.propDecidable

variable {m n r B : ℕ} [NeZero m] [NeZero n] [NeZero r] [NeZero (r ^ B)]

/-! ## Counting-function basics -/

omit [NeZero m] [NeZero n] [NeZero (r ^ B)] in
theorem pureCount_zero (Z : Finset (G m n r B)) : pureCount Z 0 = 0 := by
  simp [pureCount, pureMarks]

/-- `pureCount` steps by the indicator of the pure mark. -/
theorem pureCount_succ (Z : Finset (G m n r B)) (t : ℕ) :
    pureCount Z (t + 1)
      = pureCount Z t + if PureMark Z (t + 1) then 1 else 0 := by
  unfold pureCount pureMarks
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert]
  by_cases h : PureMark Z (t + 1) <;> simp [h]

/-! ## Child bins of a low prefix -/

/-- Residue arithmetic: `a % r^(t+1) = L + i * r^t` (with `L < r^t`,
`i < r`) iff `a % r^t = L` and the next digit `(a / r^t) % r` equals `i`. -/
theorem child_residue_iff {a L i t : ℕ} (hr0 : 0 < r) (hL : L < r ^ t)
    (hi : i < r) :
    a % r ^ (t + 1) = L + i * r ^ t ↔ a % r ^ t = L ∧ (a / r ^ t) % r = i := by
  have hd : 0 < r ^ t := pow_pos hr0 t
  have hpow : r ^ (t + 1) = r ^ t * r := pow_succ r t
  constructor
  · intro h
    constructor
    · have h1 : a % r ^ (t + 1) % r ^ t = a % r ^ t :=
        Nat.mod_mod_of_dvd a ⟨r, hpow⟩
      rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL] at h1
      exact h1.symm
    · have hdiv := Nat.div_add_mod a (r ^ (t + 1))
      rw [h, hpow] at hdiv
      have ha : a = L + r ^ t * (i + r * (a / (r ^ t * r))) := by
        have := hdiv.symm
        calc a = r ^ t * r * (a / (r ^ t * r)) + (L + i * r ^ t) := this
          _ = L + r ^ t * (i + r * (a / (r ^ t * r))) := by ring
      rw [ha, Nat.add_mul_div_left L _ hd, Nat.div_eq_of_lt hL, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · rintro ⟨h1, h2⟩
    have ha : a = (L + i * r ^ t) + (r ^ t * r) * ((a / r ^ t) / r) := by
      have e1 := Nat.div_add_mod a (r ^ t)
      have e2 := Nat.div_add_mod (a / r ^ t) r
      rw [h1] at e1
      rw [h2] at e2
      calc a = r ^ t * (a / r ^ t) + L := e1.symm
        _ = r ^ t * (r * ((a / r ^ t) / r) + i) + L :=
            congrArg (fun s => r ^ t * s + L) e2.symm
        _ = (L + i * r ^ t) + (r ^ t * r) * ((a / r ^ t) / r) := by ring
    have hlt : L + i * r ^ t < r ^ t * r := by
      calc L + i * r ^ t < r ^ t + i * r ^ t := by omega
        _ = (i + 1) * r ^ t := by ring
        _ ≤ r * r ^ t := Nat.mul_le_mul_right _ hi
        _ = r ^ t * r := by ring
    rw [hpow, ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- A depth-`t` bin is the disjoint union of its `r` depth-`t+1` children. -/
theorem card_lowBin_eq_sum_child (hr0 : 0 < r) (Z : Finset (G m n r B))
    {t L : ℕ} (hL : L < r ^ t) :
    (lowBin Z t L).card
      = ∑ i ∈ Finset.range r, (lowBin Z (t + 1) (L + i * r ^ t)).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := lowBin Z t L) (t := Finset.range r)
    (f := fun z => (z.2.2.val / r ^ t) % r)
    (fun z _ => Finset.mem_range.mpr (Nat.mod_lt _ hr0))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  ext z
  simp only [mem_lowBin, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hz, hmod⟩, hdiv⟩
    exact ⟨hz, (child_residue_iff hr0 hL hi).mpr ⟨hmod, hdiv⟩⟩
  · rintro ⟨hz, hchild⟩
    obtain ⟨hmod, hdiv⟩ := (child_residue_iff hr0 hL hi).mp hchild
    exact ⟨⟨hz, hmod⟩, hdiv⟩

/-! ## Equal division at a pure mark -/

/-- Coefficients of the geometric factor `∑ u < r, X ^ (u * r^t)` at the
child positions are `1`. -/
theorem coeff_geom_self (hr : r.Prime) {t u : ℕ} (hu : u < r) :
    (∑ v ∈ Finset.range r, (X ^ r ^ t : ℚ[X]) ^ v).coeff (u * r ^ t) = 1 := by
  have hd : 0 < r ^ t := pow_pos hr.pos t
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single u]
  · rw [← pow_mul, mul_comm (r ^ t) u, Polynomial.coeff_X_pow_self]
  · intro v hv hvu
    rw [← pow_mul, Polynomial.coeff_X_pow]
    apply ite_eq_right
    intro he
    have : u * r ^ t = v * r ^ t := by rw [he, mul_comm]
    exact hvu (Nat.mul_right_cancel hd this).symm
  · intro h
    exact absurd (Finset.mem_range.mpr hu) h

/-- A nonzero coefficient of `∑ u < r, X ^ (u * r^t)` sits at a child
position `u * r^t`, `u < r`. -/
theorem coeff_geom_ne_zero (_hr : r.Prime) {t a : ℕ}
    (h : (∑ v ∈ Finset.range r, (X ^ r ^ t : ℚ[X]) ^ v).coeff a ≠ 0) :
    ∃ u < r, a = u * r ^ t := by
  rw [Polynomial.finsetSum_coeff] at h
  obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨u, Finset.mem_range.mp hu, ?_⟩
  by_contra he
  apply hterm
  rw [← pow_mul, Polynomial.coeff_X_pow, ite_eq_right]
  intro hcon
  apply he
  rw [hcon, mul_comm]

/-- **Equal division.**  A pure mark at level `t + 1` forces all `r` child
bins of every low prefix `L < r^t` to have equal cardinality. -/
theorem child_card_eq_of_pureMark (hr : r.Prime) {Z : Finset (G m n r B)}
    {t : ℕ} (hmark : PureMark Z (t + 1)) {L : ℕ} (hL : L < r ^ t)
    {i j : ℕ} (hi : i < r) (hj : j < r) :
    (lowBin Z (t + 1) (L + i * r ^ t)).card
      = (lowBin Z (t + 1) (L + j * r ^ t)).card := by
  have hd : 0 < r ^ t := pow_pos hr.pos t
  letI : NeZero (r ^ (t + 1)) := ⟨pow_ne_zero _ hr.ne_zero⟩
  -- The counting polynomial.
  set P : ℚ[X] := ∑ z ∈ Z, X ^ (z.2.2.val % r ^ (t + 1)) with hPdef
  have hcoeff : ∀ s : ℕ, P.coeff s = ((lowBin Z (t + 1) s).card : ℚ) := by
    intro s
    rw [hPdef, Polynomial.finsetSum_coeff, lowBin, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    rw [Polynomial.coeff_X_pow]
    by_cases h : s = z.2.2.val % r ^ (t + 1)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm)]
  have hPdeg : P.natDegree ≤ r ^ (t + 1) - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro z _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    have := Nat.mod_lt z.2.2.val (pow_pos hr.pos (t + 1))
    omega
  -- `P` vanishes at `ζ_{r^(t+1)}` by the pure mark.
  have hP0 : aeval (zeta (r ^ (t + 1))) P = 0 := by
    have hsum : aeval (zeta (r ^ (t + 1))) P
        = ∑ z ∈ Z, ZMod.stdAddChar ((z.2.2.val : ZMod (r ^ (t + 1)))) := by
      rw [hPdef, map_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [map_pow, aeval_X, stdChar_natCast,
        zeta_pow_modEq (pow_ne_zero _ hr.ne_zero)
          (Nat.mod_modEq z.2.2.val (r ^ (t + 1)))]
    rw [hsum]
    exact hmark
  -- Hence `Φ_{r^(t+1)} ∣ P`, in geometric-sum form.
  have hζ : IsPrimitiveRoot (zeta (r ^ (t + 1))) (r ^ (t + 1)) :=
    zeta_primitive (pow_ne_zero _ hr.ne_zero)
  have hdvd : minpoly ℚ (zeta (r ^ (t + 1))) ∣ P := minpoly.dvd_iff.mpr hP0
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (pow_pos hr.pos (t + 1)),
    Polynomial.cyclotomic_prime_pow_eq_geom_sum hr] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  -- Both child counts equal `Q.coeff L` (or `0` if `Q = 0`).
  have hchild : ∀ s < r, P.coeff (L + s * r ^ t) = Q.coeff L := by
    intro s hs
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp [hQ]
    · -- Degree bound: `natDegree Q < r^t`.
      have hΦdeg : (∑ v ∈ Finset.range r, (X ^ r ^ t : ℚ[X]) ^ v).natDegree
          = r ^ t * (r - 1) := by
        rw [← Polynomial.cyclotomic_prime_pow_eq_geom_sum hr,
          Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hr (by omega)]
        congr 2
      have hΦ0 : (∑ v ∈ Finset.range r, (X ^ r ^ t : ℚ[X]) ^ v) ≠ 0 := by
        rw [← Polynomial.cyclotomic_prime_pow_eq_geom_sum hr]
        exact (Polynomial.cyclotomic.monic _ ℚ).ne_zero
      have hdeg : Q.natDegree < r ^ t := by
        have hmul := Polynomial.natDegree_mul hΦ0 hQ0
        rw [← hQ, hΦdeg] at hmul
        have hpow : r ^ (t + 1) = r * r ^ t := by rw [pow_succ]; ring
        have hsplit : r ^ t * (r - 1) + r ^ t = r * r ^ t := by
          calc r ^ t * (r - 1) + r ^ t = r ^ t * ((r - 1) + 1) := by ring
            _ = r ^ t * r := by rw [Nat.sub_add_cancel hr.one_le]
            _ = r * r ^ t := by ring
        omega
      -- Coefficient extraction at `L + s * r^t`.
      rw [hQ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single (s * r ^ t)]
      · rw [coeff_geom_self hr hs, one_mul]
        congr 1
        omega
      · intro a ha hane
        rw [Finset.mem_range] at ha
        by_cases hΦa :
            (∑ v ∈ Finset.range r, (X ^ r ^ t : ℚ[X]) ^ v).coeff a = 0
        · rw [hΦa, zero_mul]
        · obtain ⟨u, hu, rfl⟩ := coeff_geom_ne_zero hr hΦa
          have hus : u ≠ s := by
            intro he
            apply hane
            rw [he]
          rcases lt_or_gt_of_ne hus with hlt | hgt
          · -- `u < s`: the quotient index is `≥ r^t`, so its coeff vanishes.
            have hidx : r ^ t ≤ L + s * r ^ t - u * r ^ t := by
              have hle : (u + 1) * r ^ t ≤ s * r ^ t :=
                Nat.mul_le_mul_right _ hlt
              have hexp : (u + 1) * r ^ t = u * r ^ t + r ^ t := by ring
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le hdeg hidx), mul_zero]
          · -- `u > s`: `a = u * r^t` is past the antidiagonal range.
            exfalso
            have hle : (s + 1) * r ^ t ≤ u * r ^ t :=
              Nat.mul_le_mul_right _ hgt
            have hexp : (s + 1) * r ^ t = s * r ^ t + r ^ t := by ring
            omega
      · intro hmem
        rw [Finset.mem_range] at hmem
        omega
  have e1 := hcoeff (L + i * r ^ t)
  have e2 := hcoeff (L + j * r ^ t)
  rw [hchild i hi] at e1
  rw [hchild j hj] at e2
  have : ((lowBin Z (t + 1) (L + i * r ^ t)).card : ℚ)
      = ((lowBin Z (t + 1) (L + j * r ^ t)).card : ℚ) := by rw [← e1, ← e2]
  exact_mod_cast this

/-- At a pure-marked level, the parent bin has `r` times any child bin. -/
theorem card_lowBin_eq_mul_child_of_pureMark (hr : r.Prime)
    {Z : Finset (G m n r B)} {t : ℕ} (hmark : PureMark Z (t + 1))
    {L : ℕ} (hL : L < r ^ t) {i : ℕ} (hi : i < r) :
    (lowBin Z t L).card
      = r * (lowBin Z (t + 1) (L + i * r ^ t)).card := by
  rw [card_lowBin_eq_sum_child hr.pos Z hL]
  rw [Finset.sum_congr rfl (g := fun _ =>
    (lowBin Z (t + 1) (L + i * r ^ t)).card)
    (fun u hu => child_card_eq_of_pureMark hr hmark hL
      (Finset.mem_range.mp hu) hi)]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## Valuation selection down the prefix trie -/

/-- **Bin selection.**  From a nonempty `Z`, some nonempty depth-`d` bin
has `r`-adic valuation at most `padicValNat r Z.card - pureCount Z d`
(stated additively): at pure-marked levels every child has exactly
`1/r` of the parent count (equal division), so the valuation drops by
one; at unmarked levels some nonempty child has valuation at most the
parent's, since otherwise `r^(v+1)` would divide every child count and
hence the parent count, contradicting `v = padicValNat r parent`. -/
theorem exists_lowBin_padicVal_add_pureCount_le (hr : r.Prime)
    {Z : Finset (G m n r B)} (hZ : Z.Nonempty) (d : ℕ) :
    ∃ L, L < r ^ d ∧ (lowBin Z d L).Nonempty
      ∧ padicValNat r (lowBin Z d L).card + pureCount Z d
        ≤ padicValNat r Z.card := by
  induction d with
  | zero =>
    have hbin : lowBin Z 0 0 = Z := by
      ext z
      simp only [mem_lowBin, pow_zero, Nat.mod_one, and_true]
    refine ⟨0, by simp, by rw [hbin]; exact hZ, ?_⟩
    rw [hbin, pureCount_zero, add_zero]
  | succ t ih =>
    obtain ⟨L, hL, hne, hval⟩ := ih
    have hparent_pos : 0 < (lowBin Z t L).card := Finset.card_pos.mpr hne
    by_cases hmark : PureMark Z (t + 1)
    · -- Marked level: take child `0`; equal division drops valuation by 1.
      have hmul := card_lowBin_eq_mul_child_of_pureMark hr hmark hL
        (i := 0) hr.pos
      have hchild_pos : 0 < (lowBin Z (t + 1) (L + 0 * r ^ t)).card := by
        rcases Nat.eq_zero_or_pos (lowBin Z (t + 1) (L + 0 * r ^ t)).card
          with h0 | hpos
        · rw [h0, mul_zero] at hmul
          omega
        · exact hpos
      refine ⟨L + 0 * r ^ t, ?_, Finset.card_pos.mp hchild_pos, ?_⟩
      · simp only [zero_mul, add_zero]
        exact lt_of_lt_of_le hL
          (Nat.pow_le_pow_right hr.pos (Nat.le_succ t))
      · letI : Fact r.Prime := ⟨hr⟩
        have hval_parent : padicValNat r (lowBin Z t L).card
            = 1 + padicValNat r (lowBin Z (t + 1) (L + 0 * r ^ t)).card := by
          rw [hmul, padicValNat.mul hr.ne_zero hchild_pos.ne',
            padicValNat_self]
        rw [pureCount_succ, ite_eq_left hmark]
        omega
    · -- Unmarked level: some nonempty child does not raise the valuation.
      have hex : ∃ i < r, (lowBin Z (t + 1) (L + i * r ^ t)).Nonempty
          ∧ padicValNat r (lowBin Z (t + 1) (L + i * r ^ t)).card
            ≤ padicValNat r (lowBin Z t L).card := by
        by_contra hcon
        push Not at hcon
        letI : Fact r.Prime := ⟨hr⟩
        have hdvd : r ^ (padicValNat r (lowBin Z t L).card + 1)
            ∣ (lowBin Z t L).card := by
          conv_rhs => rw [card_lowBin_eq_sum_child hr.pos Z hL]
          apply Finset.dvd_sum
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hne_i : (lowBin Z (t + 1) (L + i * r ^ t)).Nonempty
          · exact (padicValNat_dvd_iff_le
              (Finset.card_pos.mpr hne_i).ne').mpr (hcon i hi hne_i)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne_i]
            simp
        exact pow_succ_padicValNat_not_dvd hparent_pos.ne' hdvd
      obtain ⟨i, hi, hne_i, hval_i⟩ := hex
      refine ⟨L + i * r ^ t, ?_, hne_i, ?_⟩
      · calc L + i * r ^ t < r ^ t + i * r ^ t := by omega
          _ = (i + 1) * r ^ t := by ring
          _ ≤ r * r ^ t := Nat.mul_le_mul_right _ hi
          _ = r ^ (t + 1) := by rw [pow_succ]; ring
      · rw [pureCount_succ, ite_eq_right hmark, add_zero]
        omega

/-! ## The pure-list bound `S(d) ≤ f` -/

/-- **`S(d) ≤ f` from the spectral pair alone.**  For a nonempty spectral
pair `X Y` and every depth `d ≤ B`,
`pureCount X d + pureCount Y (B - d) ≤ padicValNat r X.card`.
Nonemptiness is necessary: if `X = Y = ∅` all pure marks hold vacuously
but `padicValNat r 0 = 0`. -/
theorem pureCount_add_le_padicValNat (hr : r.Prime)
    (hcop : Nat.Coprime r (m * n)) {X Y : Finset (G m n r B)}
    (h : IsSpectralPair X Y) (hX : X.Nonempty) {d : ℕ} (hd : d ≤ B) :
    pureCount X d + pureCount Y (B - d) ≤ padicValNat r X.card := by
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← h.card_eq]
    exact Finset.card_pos.mpr hX
  obtain ⟨L, -, hXL, hvalX⟩ :=
    exists_lowBin_padicVal_add_pureCount_le hr hX d
  obtain ⟨v, -, hYv, hvalY⟩ :=
    exists_lowBin_padicVal_add_pureCount_le hr hY (B - d)
  rw [← h.card_eq] at hvalY
  have hdvd := card_dvd_card_mul_card hr hcop h hd L v hXL hYv
  letI : Fact r.Prime := ⟨hr⟩
  have hprod_ne :
      ((lowBin X d L).card * (lowBin Y (B - d) v).card) ≠ 0 :=
    mul_ne_zero (Finset.card_pos.mpr hXL).ne' (Finset.card_pos.mpr hYv).ne'
  have hle : padicValNat r X.card
      ≤ padicValNat r ((lowBin X d L).card * (lowBin Y (B - d) v).card) :=
    (padicValNat_dvd_iff_le hprod_ne).mp
      (dvd_trans pow_padicValNat_dvd hdvd)
  rw [padicValNat.mul (Finset.card_pos.mpr hXL).ne'
    (Finset.card_pos.mpr hYv).ne'] at hle
  omega

/-! ## Reflection in the branch `r * M > K` -/

/-- **Integrated reflection theorem.**  Let `X Y` be a nonempty spectral
pair with `X.card = r^f * M`, `¬ r ∣ M`, and `m * n < r * M` (the branch
condition).  Then `S(d) = f` at every depth `d ≤ B`, both pure lists have
size `f`, and the lists are exactly reflected:
`PureMark X (d+1) ↔ PureMark Y (B - d)` for `d < B`. -/
theorem reflected_of_mul_gt (hr : r.Prime) (hcop : Nat.Coprime r (m * n))
    {X Y : Finset (G m n r B)} (h : IsSpectralPair X Y) (hX : X.Nonempty)
    {f M : ℕ} (hN : X.card = r ^ f * M) (hM : ¬ r ∣ M)
    (hK : m * n < r * M) :
    (∀ d ≤ B, pureCount X d + pureCount Y (B - d) = f)
      ∧ pureCount X B = f
      ∧ pureCount Y B = f
      ∧ ∀ d < B, PureMark X (d + 1) ↔ PureMark Y (B - d) := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · rw [mul_zero] at hN
      exact absurd hN (Finset.card_pos.mpr hX).ne'
    · exact hpos
  have hf : padicValNat r X.card = f := by
    letI : Fact r.Prime := ⟨hr⟩
    rw [hN, padicValNat.mul (pow_ne_zero f hr.ne_zero) hMpos.ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hM, add_zero]
  have hSeq : ∀ d ≤ B, pureCount X d + pureCount Y (B - d) = f := by
    intro d hd
    have hSle := pureCount_add_le_padicValNat hr hcop h hX hd
    rw [hf] at hSle
    have hnorm := card_le hr hcop h hd
    rw [hN] at hnorm
    exact HorizontalNormArith.S_eq_f hr.pos hMpos hnorm hSle hK
  refine ⟨hSeq, ?_, ?_, ?_⟩
  · have hB := hSeq B le_rfl
    rwa [Nat.sub_self, pureCount_zero, add_zero] at hB
  · have h0 := hSeq 0 (Nat.zero_le B)
    rwa [pureCount_zero, Nat.sub_zero, zero_add] at h0
  · intro d hd
    exact @HorizontalNormArith.reflected_of_S_const _ _ _ _ _ _
      (fun _ => Classical.propDecidable _)
      (fun _ => Classical.propDecidable _) hSeq
      (fun t => pureCount_succ X t) (fun t => pureCount_succ Y t) d hd

#check @child_card_eq_of_pureMark
#check @exists_lowBin_padicVal_add_pureCount_le
#check @pureCount_add_le_padicValNat
#check @reflected_of_mul_gt
#print axioms child_card_eq_of_pureMark
#print axioms exists_lowBin_padicVal_add_pureCount_le
#print axioms pureCount_add_le_padicValNat
#print axioms reflected_of_mul_gt

end PaqBRC.PureListReflection
