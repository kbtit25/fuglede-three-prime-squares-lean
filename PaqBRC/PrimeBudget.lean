module

public import PaqBRC.SupportTiling
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section
namespace PaqBRC.SupportTiling
open Polynomial
theorem stdAddChar_isPrimitiveRoot_addOrder {n : ℕ} [NeZero n] (b : ZMod n) :
    IsPrimitiveRoot (ZMod.stdAddChar b) (addOrderOf b) := by
  constructor
  · have hz : addOrderOf b • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [← AddChar.map_nsmul_eq_pow, hz, AddChar.map_zero_eq_one]
  · intro m hm
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one]
    exact hm
/-- Distinct positive cyclotomic factors are relatively prime in the domain
of integral polynomials (no assertion of an integral Bézout identity). -/
theorem cyclotomic_isRelPrime_int {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    IsRelPrime (cyclotomic i ℤ) (cyclotomic j ℤ) := by
  rw [(cyclotomic.irreducible hi).isRelPrime_iff_not_dvd]
  intro h
  exact hij (cyclotomic_injective (eq_of_monic_of_associated
    (cyclotomic.monic i ℤ) (cyclotomic.monic j ℤ)
    (Irreducible.associated_of_dvd (cyclotomic.irreducible hi) (cyclotomic.irreducible hj) h)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (r L : ι → ℕ) [∀ i, NeZero (r i)] (Y : Finset (Box r L))

omit [Fintype ι] [DecidableEq ι] in
/-- Sum over the full points, not the image: multiplicities are retained. -/
theorem marks_dvd (i : ι) (hp : Nat.Prime (r i)) :
    r i ^ (marks r L Y i).card ∣ Y.card := by
  classical
  have : Fact (Nat.Prime (r i)) := ⟨hp⟩
  let M : ℤ[X] := ∑ y ∈ Y, X ^ (y i).val
  let S : Fin (L i) → ℤ[X] := fun j => cyclotomic (r i ^ (L i - j.val - 1 + 1)) ℤ
  have hprod : (∏ j ∈ marks r L Y i, S j) ∣ M := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro a _ b _ hab
      apply cyclotomic_isRelPrime_int (pow_pos hp.pos _) (pow_pos hp.pos _)
      intro he
      have := Nat.pow_right_injective hp.two_le he
      apply hab
      exact Fin.ext (by omega)
    · intro j hj
      have hz : PureZero r L Y i (L i - j.val) := (Finset.mem_filter.mp hj).2
      dsimp [S]
      rw [show L i - j.val - 1 + 1 = L i - j.val by omega]
      let n := r i ^ (L i - j.val)
      have hn : 0 < n := pow_pos hp.pos _
      have hζ := stdAddChar_isPrimitiveRoot_addOrder (1 : ZMod n)
      rw [ZMod.addOrderOf_one] at hζ
      rw [cyclotomic_eq_minpoly hζ hn, ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hn)]
      simpa [M, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, PureZero, n] using hz
  obtain ⟨F, hF⟩ := hprod
  have hF' := congrArg (fun f : ℤ[X] => f.eval 1) hF
  apply Int.natCast_dvd_natCast.mp
  refine ⟨F.eval 1, ?_⟩
  simpa [S, M, eval_finsetSum, eval_mul, eval_prod, Finset.prod_const, Int.natCast_pow] using hF'

theorem marks_budget (hr : ∀ i, Nat.Prime (r i)) (hinj : Function.Injective r)
    (e : ι → ℕ) (hn : Y.card = ∏ i, r i ^ e i) :
    ∀ i, (marks r L Y i).card ≤ e i := by
  intro i
  have hd := marks_dvd r L Y i (hr i)
  rw [hn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hd
  apply (Nat.pow_dvd_pow_iff_le_right (hr i).one_lt).mp
  refine Nat.Coprime.dvd_of_dvd_mul_right ?_ hd
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  exact ((Nat.coprime_primes (hr i) (hr j)).mpr
    (hinj.ne (Finset.mem_erase.mp hj).1.symm)).pow _ _

theorem tiling_of_support_auto (X : Finset (Box r L))
    (hr : ∀ i, Nat.Prime (r i)) (hinj : Function.Injective r)
    (hs : Support r L X Y) (e : ι → ℕ) (hn : X.card = ∏ i, r i ^ e i)
    (heq : X.card = Y.card) :
    ∀ z : Box r L, ∃! a : X × Complement r L (marks r L Y), a.1.val + a.2.val = z :=
  tiling_of_support r L X Y hr hs e hn (marks_budget r L Y hr hinj e (heq.symm.trans hn))

#print axioms tiling_of_support_auto
end PaqBRC.SupportTiling
