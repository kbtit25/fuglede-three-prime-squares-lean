module

public import PaqBRC.ActiveRecursion
public import PaqBRC.DeleteSupplyF1

@[expose] public section

/-!
# F2 interfaces: deletion supply, active Gram, canonical family

Paper sources: note-172 §2 (inactive digit, CP norm bound, iterated
trim to exponent `f = v_r(N)`), note-168 §8 (exact paired local
rectangles, common/private decomposition, genuine active selection)
and note-169 §3 (active middle selection), note-172 §§3–4
(common canonical complement, strict bound eliminating the private
block).

Original inputs: an ordinary spectral pair in
`ZMod m × ZMod n × ZMod (r ^ (E + 1))`, `r` an odd prime coprime to
`m * n`, in the threshold branch `m * n < r * M`,
`|X| = r ^ f * M`, `r ∤ M`.

Proof products, by interface:

1. **`DeleteCriterionSupply` — closed.**  `DeleteSupplyF1` route (b)
   already contains the actual complementary-prefix rectangle
   construction and norm bound (`rectangle_norm_upper`, eigenvalue
   gap `λ ≥ (r - 1) / r`, `bmat_eq_zero_of_threshold_inactive`);
   its output `childSubtotalZero_of_threshold_inactive` is stronger
   than criterion (ii) (subtotals are `0`, hence divisible, with
   `α = 0`: `childDivisible_of_childSubtotalZero`).  Feeding both
   shores gives `deleteCriterionSupply_of_threshold_inactive`, and
   composing with `ActiveRecursion.trim_to_f` gives the
   unconditional iteration `trim_to_f_of_threshold` (trim to
   exponent `f`, uniform marginals, both pure lists full).  Note:
   this closes the interface without constructing an abstract
   `CPDecomp` from the rectangle; the eigenvalue-gap route is the
   formalised form of note-172 §2's `‖K_local‖² ≤ K / M < r`.
2. **Active `hgram` — local⇒global closed, local step is the gap.**
   `ActiveRectangleGram` is the per-parent-`L` selector Gram
   vanishing that note-168 §8's shared-sector digit-block structure
   (`(1/√r)`-unitary digit blocks when the private part vanishes,
   orthogonal `P` ranges across source parents `v`) must supply;
   `hgram_of_activeRectangleGram` assembles it into
   `ActiveRecursion.active_selector_pair`'s `hgram`, and
   `active_selector_pair_of_rectangleGram` is the composed
   selector theorem.  The unproved step is labelled
   `ActiveRectangleSupply`: deriving `ActiveRectangleGram` from
   the actual rectangles.  Precisely missing: (a) constructing
   `E, F_t` of a `CPDecomp r (lowBin X d L)` from the actual
   `CommonBlock.Kmat/Amat/Bmat` with `gram = r • E + ∑ t, F t`
   identified with the dephased rectangle Gram (the abstract
   structure alone is vacuous — `E = 0, F = 0` inhabits it);
   (b) deriving the confinement inputs `u, v` of
   `ActiveRecursion.no_private_of_K_lt` from actual rectangle
   counts, so the private rank, hence each `F t`, vanishes
   (`CPDecomp.F_eq_zero_of_trace_zero` is ready); (c) the
   digit-block restriction identity: with `F t = 0`, restricting
   the rectangle inner product to the selected child scales it by
   `1 / r`, plus orthogonality across source parents `v`.
   `cpGram_eq_smul_E_of_F_eq_zero` records the algebra that (b)
   would feed.
3. **`CanonicalFamilySupply` — special cases + compositions; the
   general supply remains the induction hypothesis.**
   Proved: size `1` (complement = whole group) and full size
   (complement = `{0}`), with `F` constant, hence mate-independent.
   Compositions: `tiles_of_inactive_and_canonical` (one inactive
   step at threshold + supply at exponent `B` ⇒ original shore
   tiles, via `tiles_of_lower_canonical_supply` with both zero
   families supplied by F1(b), no hand-filled zero family), and
   `exists_complement_tiles_of_trim` (trim to `f` + supply at `f`
   ⇒ trimmed shore has a canonical complement).  Still missing in
   general: the supply itself at intermediate exponents — i.e.
   the `(N, E)` lexicographic induction step producing one `F`
   depending only on the pure list, uniformly over mates, from
   the active/inactive alternatives and the terminal two-primary
   rigidity (note-172 §3).  Trimming alone does not lift a
   complement back to the original exponent; that needs the
   per-step carry (`tiles_of_inactive_and_canonical` at each
   deletion, supply at each intermediate exponent).

Next station: the `ActiveRectangleSupply` local CP construction
(note-168 §8) and the canonical-family induction; neither is
claimed here, and the top-level threshold theorem is not proved.
-/

namespace PaqBRC.ActiveSupply

open Finset PaqBRC.ActiveRecursion PaqBRC.ReflectTrue
  PaqBRC.ZeroFamilySupply PaqBRC.PrefixRankNorm

variable {r m n B d f M E : ℕ} [NeZero r] [NeZero m] [NeZero n]

/-! ## 1. `DeleteCriterionSupply` from F1(b) (note-172 §2) -/

/-- Vanishing child subtotals imply criterion (ii), with `α = 0`:
the `ChildDivisible` subtotal is the conjugate ordering of the
`ChildSubtotalZero` subtotal. -/
theorem childDivisible_of_childSubtotalZero
    {X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (h : ChildSubtotalZero d X Y) : ChildDivisible d X Y := by
  intro x₁ hx₁ x₂ hx₂ hlow hdig v _
  refine ⟨0, isIntegral_zero, ?_⟩
  have hne : x₂ ≠ x₁ := fun e =>
    hdig (congrArg (dig d) e).symm
  have h0 := h x₂ hx₂ x₁ hx₁ hne hlow.symm (fun e => hdig e.symm) v 0
  calc (∑ y ∈ child d Y v 0, productChar x₁ y * star (productChar x₂ y))
      = ∑ y ∈ child d Y v 0, star (productChar x₂ y) * productChar x₁ y :=
        Finset.sum_congr rfl fun y _ => mul_comm _ _
    _ = 0 := h0
    _ = (r ^ (padicValNat r X.card) : ℂ) * 0 := (mul_zero _).symm

/-- **`DeleteCriterionSupply` supplied** (note-172 §2): at every
genuine pair in the threshold branch and every digit whose reflected
orders are both missing, criterion (ii) holds on both shores.
The actual rectangle CP norm bound is F1(b)'s
`childSubtotalZero_of_threshold_inactive` (shared block killed by
the eigenvalue gap versus `rectangle_norm_upper`); inactivity on
each shore is exactly the missing-order hypothesis of the supply
(`E + 1 - d = E - d + 1` on the data shore, `E - (E - d) + 1 = d + 1`
on the mirror shore, `d ≤ E` first used there).  Oddness of `r`
and coprimality to `m * n` are the hypotheses F1(b) needs; they
are not part of the supply's statement. -/
theorem deleteCriterionSupply_of_threshold_inactive (hr : r.Prime)
    (hr2 : r ≠ 2) (hcop : Nat.Coprime r (m * n)) :
    DeleteCriterionSupply r m n f M := by
  intro E _ X Y d hd hs hX hN hM hK hnotY hnotX
  constructor
  · apply childDivisible_of_childSubtotalZero
    apply DeleteSupplyF1.childSubtotalZero_of_threshold_inactive
      hr hr2 hcop hd hs hX hN hM hK
    rwa [show E - d + 1 = E + 1 - d by omega]
  · apply childDivisible_of_childSubtotalZero
    have hY : Y.Nonempty := by
      rw [← Finset.card_pos, ← hs.card_eq]
      exact Finset.card_pos.mpr hX
    have hNY : Y.card = r ^ f * M := by rw [← hs.card_eq, hN]
    apply DeleteSupplyF1.childSubtotalZero_of_threshold_inactive
      (d := E - d) hr hr2 hcop (by omega) hs.symm hY hNY hM hK
    rwa [show E - (E - d) + 1 = d + 1 by omega]

/-- **Inactive trim to exponent `f`, unconditional in the threshold
branch** (note-172 §2): `ActiveRecursion.trim_to_f` with its
conditional input discharged by
`deleteCriterionSupply_of_threshold_inactive`.  Each round deletes
a genuinely missing reflected digit by the F1(b) single-step
theorem; cardinality, `f`, `M` and the branch inequality persist,
the exponent drops to `f`, both pure lists are full and exact
marginals are uniform of mass `M`. -/
theorem trim_to_f_of_threshold [NeZero (r ^ E)]
    (hr : r.Prime) (hr2 : r ≠ 2) (hcop : Nat.Coprime r (m * n))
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
      (∀ L < r ^ f, (PrefixRankNorm.lowBin Y' f L).card = M) :=
  trim_to_f hr hr2 hcop
    (deleteCriterionSupply_of_threshold_inactive hr hr2 hcop)
    hs hX hN hM hK hfE

/-! ## 2. Active selector Gram: local vanishing ⇒ `hgram`

The algebra a vanishing private part feeds, then the per-parent
local interface and its assembly. -/

/-- With every private block zero, the CP Gram is purely shared:
`G = r • E` (shared singular value squared `r`, no private
singular value `1`). -/
theorem cpGram_eq_smul_E_of_F_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : CPDecomp r ι) (hF : ∀ t, C.F t = 0) :
    C.gram = (r : ℂ) • C.E := by
  unfold CPDecomp.gram
  simp [hF]

/-- Hence `G² = r² • E` and `tr G = r * tr E`: the rank bookkeeping
of a purely shared rectangle. -/
theorem cpGram_mul_self_of_F_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : CPDecomp r ι) (hF : ∀ t, C.F t = 0) :
    C.gram * C.gram = ((r : ℂ) ^ 2) • C.E ∧
      C.gram.trace = (r : ℂ) * C.E.trace := by
  constructor
  · rw [cpGram_eq_smul_E_of_F_eq_zero C hF]
    rw [smul_mul_assoc, mul_smul_comm, C.hE, smul_smul]
    congr 1
    ring
  · rw [cpGram_eq_smul_E_of_F_eq_zero C hF, Matrix.trace_smul]
    simp [smul_eq_mul]

/-- **Per-parent selector Gram vanishing** (the local content of
note-168 §8 / note-169 §3): for distinct selected source points,
the deleted Gram contribution of each actual data parent `L`
separately vanishes.  In the paper this is: same source parent
`v` — the selected child block of the purely shared rectangle is
a scaled partial isometry, so distinct selected columns are
orthogonal already inside the rectangle; different source parents
— the paired row projections for different `v` at fixed `L` have
orthogonal ranges, and the shared digit-block structure preserves
this under restriction to the selected child.  Deriving this from
the actual rectangles is `ActiveRectangleSupply` below, not
proved here. -/
def ActiveRectangleGram (d : ℕ)
    (X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1))))
    (pickX pickY : ℕ → Fin r) : Prop :=
  ∀ y₁ ∈ activeSelect (B - d) pickY Y,
    ∀ y₂ ∈ activeSelect (B - d) pickY Y, y₁ ≠ y₂ → ∀ L : ℕ,
      ∑ x ∈ (activeSelect d pickX X).filter (fun x => low d x = L),
        star (productChar (ReflectDigit.deleteAxis d x)
            (ReflectDigit.deleteAxis (B - d) y₁))
          * productChar (ReflectDigit.deleteAxis d x)
              (ReflectDigit.deleteAxis (B - d) y₂) = 0

/-- Local⇒global assembly: per-parent vanishing sums over the
actual parents to `ActiveRecursion.active_selector_pair`'s
`hgram` interface. -/
theorem hgram_of_activeRectangleGram
    {X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    {pickX pickY : ℕ → Fin r}
    (h : ActiveRectangleGram d X Y pickX pickY) :
    ∀ y₁ ∈ activeSelect (B - d) pickY Y,
      ∀ y₂ ∈ activeSelect (B - d) pickY Y, y₁ ≠ y₂ →
        ∑ x ∈ activeSelect d pickX X,
          star (productChar (ReflectDigit.deleteAxis d x)
              (ReflectDigit.deleteAxis (B - d) y₁))
            * productChar (ReflectDigit.deleteAxis d x)
                (ReflectDigit.deleteAxis (B - d) y₂) = 0 := by
  intro y₁ hy₁ y₂ hy₂ hne
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x => low d x)
    (t := (activeSelect d pickX X).image (low d))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  exact Finset.sum_eq_zero fun L _ => h y₁ hy₁ y₂ hy₂ hne L

/-- **Active selection step from the local interface**: whole-child
selectors at aligned marked orders form a genuine ordinary
spectral pair of size `N / r`, assuming per-parent Gram vanishing.
This is `ActiveRecursion.active_selector_pair` with `hgram`
discharged by `hgram_of_activeRectangleGram`; the remaining input
is exactly `ActiveRectangleGram`. -/
theorem active_selector_pair_of_rectangleGram (hr : r.Prime)
    (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hmarkX : PrefixRankNorm.PureMark X (d + 1))
    (hmarkY : PrefixRankNorm.PureMark Y (B - d + 1))
    (pickX pickY : ℕ → Fin r)
    (hrect : ActiveRectangleGram d X Y pickX pickY) :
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
  exact active_selector_pair hr hd hs hX hmarkX hmarkY pickX pickY
    (hgram_of_activeRectangleGram hrect)

/-- **Labelled gap: the local active supply** (note-168 §8,
note-169 §3).  At aligned marked orders, per-parent selector Gram
vanishing holds for every choice of whole actual children.  Not
proved here.  What a proof must supply, none of which exists in
the codebase yet: (a) for each rectangle `(L, v)`, a
`CPDecomp r (lowBin X d L)` built from the actual dephased
rectangle matrices (`CommonBlock.Kmat/Amat/Bmat`) with its `gram`
identified with the actual dephased Gram — an abstract
`CPDecomp` with `F t = 0` is vacuous without this identification;
(b) the confinement counts `u, v` for
`ActiveRecursion.no_private_of_K_lt` from the actual rectangle
marginals, forcing private rank `0`, hence `F t = 0` by
`CPDecomp.F_eq_zero_of_trace_zero`; (c) the shared-sector
digit-block restriction identity (selected-child inner product
`= (1 / r)` of the full rectangle inner product) and orthogonality
of the paired projections across source parents `v`, yielding
`ActiveRectangleGram`. -/
def ActiveRectangleSupply (r m n B d : ℕ)
    [NeZero r] [NeZero m] [NeZero n] : Prop :=
  ∀ (X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1))))
    (pickX pickY : ℕ → Fin r),
    IsSpectralPair X Y → d ≤ B →
    PrefixRankNorm.PureMark X (d + 1) →
    PrefixRankNorm.PureMark Y (B - d + 1) →
    ActiveRectangleGram d X Y pickX pickY

/-- The selector theorem conditional on the labelled local supply,
with the supply as the only unproved input. -/
theorem active_selector_pair_of_rectangleSupply (hr : r.Prime)
    (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hmarkX : PrefixRankNorm.PureMark X (d + 1))
    (hmarkY : PrefixRankNorm.PureMark Y (B - d + 1))
    (pickX pickY : ℕ → Fin r)
    (hsupply : ActiveRectangleSupply r m n B d) :
    IsSpectralPair
        ((activeSelect d pickX X).image (ReflectDigit.deleteAxis d))
        ((activeSelect (B - d) pickY Y).image
          (ReflectDigit.deleteAxis (B - d)))
      ∧ r * ((activeSelect d pickX X).image
          (ReflectDigit.deleteAxis d)).card = X.card
      ∧ LexLt ((activeSelect d pickX X).image
          (ReflectDigit.deleteAxis d)).card B X.card (B + 1) := by
  obtain ⟨hpair, hcardX, -, hlex⟩ :=
    active_selector_pair_of_rectangleGram hr hd hs hX hmarkX hmarkY
      pickX pickY (hsupply X Y pickX pickY hs hd hmarkX hmarkY)
  exact ⟨hpair, hcardX, hlex⟩

/-! ## 3. `CanonicalFamilySupply`: special cases and compositions -/

/-- Canonical supply at size `1`: the constant complement is the
whole group, independent of the pure list and of the mate. -/
theorem canonicalFamilySupply_of_card_eq_one [NeZero (r ^ B)] :
    CanonicalFamilySupply r m n B 1 := by
  refine ⟨fun _ => Finset.univ, ?_⟩
  intro Z _ _ _ hcard z'
  obtain ⟨z0, hZeq⟩ := Finset.card_eq_one.mp hcard
  refine ⟨(⟨z0, by rw [hZeq]; simp⟩, ⟨z' - z0, Finset.mem_univ _⟩),
    by simp, ?_⟩
  intro a ha
  have hz1 : a.1.val = z0 := by
    have hmem : a.1.val ∈ ({z0} : Finset (PrefixRankNorm.G m n r B)) :=
      hZeq ▸ a.1.2
    exact Finset.mem_singleton.mp hmem
  refine Prod.ext (Subtype.ext hz1) (Subtype.ext ?_)
  have h2 := congrArg (· - z0) ha
  simpa [hz1] using h2

/-- Canonical supply at full size: the constant complement is
`{0}`; a set of group cardinality is the whole group. -/
theorem canonicalFamilySupply_of_card_eq_group [NeZero (r ^ B)] :
    CanonicalFamilySupply r m n B (m * n * r ^ B) := by
  refine ⟨fun _ => {0}, ?_⟩
  intro Z _ _ _ hcard z'
  have hZeq : Z = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard]
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  refine ⟨(⟨z', by rw [hZeq]; simp⟩, ⟨0, by simp⟩), by simp, ?_⟩
  intro a ha
  have ht : a.2.val = 0 := Finset.mem_singleton.mp a.2.2
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ht)
  simpa [ht] using ha

/-- **One inactive step + lower canonical supply ⇒ original shore
tiles** (note-172 §§2–3): the zero families are supplied by F1(b)
at the inactive digit (mirror inactivity by pure-list reflection),
not hand-filled; the complement is the common
`F (forcedMarks d X B)`, mate-independent by
`ActiveRecursion.common_complement_independent_of_mate`.  The
remaining input is exactly the supply at exponent `B`. -/
theorem tiles_of_inactive_and_canonical [NeZero (r ^ (B + 1))]
    [NeZero (r ^ B)]
    (hr : r.Prime) (hr2 : r ≠ 2) (hcop : Nat.Coprime r (m * n))
    (hd : d ≤ B)
    {X Y : Finset (ZMod m × ZMod n × ZMod (r ^ (B + 1)))}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hN : X.card = r ^ f * M) (hM : ¬ r ∣ M) (hK : m * n < r * M)
    (hinactive : ¬ PrefixRankNorm.PureMark Y (B - d + 1))
    (hsupply : CanonicalFamilySupply r m n B X.card) :
    ReflectDigit.Tiles X := by
  have hA : RowZeroFamily d X Y :=
    rowZeroFamily_of_prefixZero_childSubtotalZero
      (prefixZero_of_spectralPair hr hcop hd hs)
      (DeleteSupplyF1.childSubtotalZero_of_threshold_inactive
        hr hr2 hcop hd hs hX hN hM hK hinactive)
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX
  have hNY : Y.card = r ^ f * M := by rw [← hs.card_eq, hN]
  have hinactive' : ¬ PrefixRankNorm.PureMark X (d + 1) := by
    have hrefl := PureListReflection.reflected_of_mul_gt (m := m)
      (n := n) (r := r) (B := B + 1) hr hcop hs hX hN hM hK
    have hiff := hrefl.2.2.2 d (by omega)
    rw [show B + 1 - d = B - d + 1 by omega] at hiff
    exact fun h => hinactive (hiff.mp h)
  have hA' : RowZeroFamily (B - d) Y X :=
    rowZeroFamily_of_prefixZero_childSubtotalZero
      (prefixZero_of_spectralPair hr hcop (by omega) hs.symm)
      (DeleteSupplyF1.childSubtotalZero_of_threshold_inactive
        (d := B - d) hr hr2 hcop (by omega) hs.symm hY hNY hM hK (by
          rwa [show B - (B - d) + 1 = d + 1 by omega]))
  obtain ⟨-, hTiles, -⟩ := tiles_of_lower_canonical_supply hr hcop hd
    hs hA (DeleteSupply.colZeroFamily_of_rowZeroFamily_mirror hd hA')
    hX hN hM hK hsupply
  exact hTiles

/-- **Trim + terminal canonical supply**: trimming to exponent `f`
(unconditional, §1) and applying the supply at `f` gives a trimmed
genuine pair whose data shore tiles by the canonical complement
`F (pureMarks X' f)`.  This does **not** by itself tile the
original shore at exponent `E`: lifting back needs the per-step
carry with supply at each intermediate exponent
(`tiles_of_inactive_and_canonical`), which is the remaining
canonical-family induction. -/
theorem exists_complement_tiles_of_trim [NeZero (r ^ E)]
    [NeZero (r ^ f)]
    (hr : r.Prime) (hr2 : r ≠ 2) (hcop : Nat.Coprime r (m * n))
    {X Y : Finset (PrefixRankNorm.G m n r E)}
    (hs : IsSpectralPair X Y) (hX : X.Nonempty)
    (hN : X.card = r ^ f * M) (hM : ¬ r ∣ M) (hK : m * n < r * M)
    (hfE : f ≤ E)
    (hsupply : CanonicalFamilySupply r m n f X.card) :
    ∃ X' Y' : Finset (PrefixRankNorm.G m n r f),
      ∃ T : Finset (PrefixRankNorm.G m n r f),
        IsSpectralPair X' Y' ∧ X'.card = X.card ∧ X'.Nonempty ∧
        (∀ z : PrefixRankNorm.G m n r f, ∃! a : X' × T,
          a.1.val + a.2.val = z) := by
  obtain ⟨X', Y', hpair, hcard, hne, -⟩ :=
    trim_to_f_of_threshold hr hr2 hcop hs hX hN hM hK hfE
  obtain ⟨F, hF⟩ := hsupply
  exact ⟨X', Y', F (PrefixRankNorm.pureMarks X' f), hpair, hcard, hne,
    fun z => hF X' Y' hpair hne hcard z⟩

#check @childDivisible_of_childSubtotalZero
#check @deleteCriterionSupply_of_threshold_inactive
#check @trim_to_f_of_threshold
#check @hgram_of_activeRectangleGram
#check @active_selector_pair_of_rectangleGram
#check @canonicalFamilySupply_of_card_eq_one
#check @canonicalFamilySupply_of_card_eq_group
#check @tiles_of_inactive_and_canonical
#check @exists_complement_tiles_of_trim
#print axioms childDivisible_of_childSubtotalZero
#print axioms deleteCriterionSupply_of_threshold_inactive
#print axioms trim_to_f_of_threshold
#print axioms cpGram_eq_smul_E_of_F_eq_zero
#print axioms hgram_of_activeRectangleGram
#print axioms active_selector_pair_of_rectangleGram
#print axioms canonicalFamilySupply_of_card_eq_one
#print axioms canonicalFamilySupply_of_card_eq_group
#print axioms tiles_of_inactive_and_canonical
#print axioms exists_complement_tiles_of_trim

end PaqBRC.ActiveSupply
