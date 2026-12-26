module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace PaqBRC.SupportTiling

variable {p D : ℕ} [NeZero p]

def digit (x : ZMod (p ^ D)) (j : Fin D) : Fin p :=
  ⟨x.val / p ^ j.val % p, Nat.mod_lt _ (NeZero.pos p)⟩

theorem digit_injective : Function.Injective (digit (p := p) (D := D)) := by
  intro x y h
  have he : ∀ n ≤ D, x.val % p ^ n = y.val % p ^ n := by
    intro n hn
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      have hd := congrArg Fin.val (congrFun h ⟨n, hn⟩)
      change x.val / p ^ n % p = y.val / p ^ n % p at hd
      rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x := y.val), hd, ih (by omega)]
  have hm := he D le_rfl
  rw [Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt] at hm
  exact ZMod.val_injective _ hm

theorem order_mod (x y : ZMod (p ^ D)) {n : ℕ} (hn : n ≤ D) :
    addOrderOf (x-y) ∣ p ^ (D-n) ↔ x.val % p ^ n = y.val % p ^ n := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, sub_eq_zero, nsmul_eq_mul, nsmul_eq_mul]
  have hc (a : ZMod (p ^ D)) : (↑(p ^ (D-n) * a.val) : ZMod (p ^ D)) =
      ↑(p ^ (D-n)) * a := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← hc x, ← hc y, ZMod.natCast_eq_natCast_iff]
  change _ % p ^ D = _ % p ^ D ↔ _
  have hh : p ^ D = p ^ (D-n) * p ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
  conv_lhs =>
    lhs; rhs; rw [hh]
  conv_lhs =>
    rhs; rhs; rw [hh]
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact Nat.mul_right_inj (NeZero.ne _)

theorem digit_ne_of_order (hp : 1 < p) (x y : ZMod (p ^ D)) (j : Fin D)
    (h : addOrderOf (x-y) = p ^ (D - j.val)) : digit x j ≠ digit y j := by
  intro he
  have hs := (order_mod x y j.isLt.le).mp (by rw [h])
  have hd := congrArg Fin.val he
  change x.val / p ^ j.val % p = y.val / p ^ j.val % p at hd
  have ht : addOrderOf (x-y) ∣ p ^ (D - (j.val+1)) := by
    apply (order_mod x y j.isLt).mpr
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x := y.val), hs, hd]
  rw [h, Nat.pow_dvd_pow_iff_le_right hp] at ht
  omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (r L : ι → ℕ) [∀ i, NeZero (r i)]

abbrev Box := (i : ι) → ZMod (r i ^ L i)
abbrev Words (S : (i : ι) → Finset (Fin (L i))) :=
  (i : ι) → (S i) → Fin (r i)

variable (S : (i : ι) → Finset (Fin (L i)))

def readDigits (x : Box r L) : Words r L S := fun i j => digit (x i) j.val

def splitDigits (x : Box r L) : Words r L S × Words r L (fun i => (S i)ᶜ) :=
  (readDigits r L S x, readDigits r L (fun i => (S i)ᶜ) x)

omit [∀ i, NeZero (r i)] in
theorem word_count : Fintype.card (Words r L S) = ∏ i, r i ^ (S i).card := by
  rw [Fintype.card_pi]
  simp

theorem split_bijective : Function.Bijective (splitDigits r L S) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    funext i
    apply digit_injective
    funext j
    by_cases hj : j ∈ S i
    · exact congrFun (congrFun (congrArg Prod.fst h) i) ⟨j,hj⟩
    · exact congrFun (congrFun (congrArg Prod.snd h) i) ⟨j,Finset.mem_compl.mpr hj⟩
  · rw [Fintype.card_prod, word_count, word_count, ← Finset.prod_mul_distrib, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [ZMod.card, ← pow_add, Finset.card_add_card_compl, Fintype.card_fin]

abbrev Complement := {x : Box r L // readDigits r L S x = 0}

theorem complement_card :
    Fintype.card (Complement r L S) = Fintype.card (Words r L (fun i => (S i)ᶜ)) := by
  let f : Complement r L S → Words r L (fun i => (S i)ᶜ) :=
    fun x => (splitDigits r L S x.val).2
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply (split_bijective r L S).1
      exact Prod.ext (x.property.trans y.property.symm) h
    · intro w
      obtain ⟨x, hx⟩ := (split_bijective r L S).2 (0,w)
      exact ⟨⟨x,congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
  exact Fintype.card_congr (Equiv.ofBijective f hf)

variable (X : Finset (Box r L))

def Covers : Prop := ∀ x y : X, x ≠ y → ∃ i, ∃ j : S i,
  addOrderOf (x.val i - y.val i) = r i ^ (L i - j.val.val)

omit [DecidableEq ι] in
theorem marked_injective (hr : ∀ i, 1 < r i) (hs : Covers r L S X) :
    Function.Injective (fun x : X => readDigits r L S x.val) := by
  intro x y h
  by_contra hne
  obtain ⟨i,j,hj⟩ := hs x y hne
  exact digit_ne_of_order (hr i) _ _ _ hj (congrFun (congrFun h i) j)

theorem unique_add (hr : ∀ i, 1 < r i) (hs : Covers r L S X)
    (e : ι → ℕ) (hn : X.card = ∏ i, r i ^ e i) (budget : ∀ i, (S i).card ≤ e i) :
    ∀ z : Box r L, ∃! a : X × Complement r L S, a.1.val + a.2.val = z := by
  have hw : Fintype.card X = Fintype.card (Words r L S) := by
    apply Nat.le_antisymm (Fintype.card_le_of_injective _ (marked_injective r L S X hr hs))
    rw [word_count, Fintype.card_coe, hn]
    exact Finset.prod_le_prod fun i _ => Nat.pow_le_pow_right (NeZero.pos _) (budget i)
  let f : X × Complement r L S → Box r L := fun a => a.1.val + a.2.val
  have hb : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · rintro ⟨x,u⟩ ⟨y,v⟩ h
      change x.val + u.val = y.val + v.val at h
      have hxy : x = y := by
        by_contra hne
        obtain ⟨i,j,hj⟩ := hs x y hne
        have hd : x.val - y.val = v.val - u.val :=
          sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
        have hh : x.val i - y.val i = v.val i - u.val i := congrFun hd i
        rw [hh] at hj
        exact digit_ne_of_order (hr i) _ _ _ hj
          (congrFun (congrFun (v.property.trans u.property.symm) i) j)
      subst y
      exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
    · rw [Fintype.card_prod, hw, complement_card, ← Fintype.card_prod]
      exact (Fintype.card_congr (Equiv.ofBijective _ (split_bijective r L S))).symm
  intro z
  obtain ⟨a,ha⟩ := hb.2 z
  exact ⟨a,ha,fun b h => hb.1 (h.trans ha.symm)⟩

variable (Y : Finset (Box r L))

/-- Vanishing at the pure primitive character of order rᵏ on axis i
(used below only for k between 1 and L i). -/
def PureZero (i : ι) (k : ℕ) : Prop :=
  (∑ y ∈ Y, ZMod.stdAddChar ((y i).val : ZMod (r i ^ k))) = 0

noncomputable def marks (i : ι) : Finset (Fin (L i)) := by
  classical
  exact Finset.univ.filter (fun j => PureZero r L Y i (L i - j.val))

def Support : Prop := ∀ x y : X, x ≠ y → ∃ i, ∃ k : ℕ, 0 < k ∧ k ≤ L i ∧
    addOrderOf (x.val i - y.val i) = r i ^ k ∧ PureZero r L Y i k

theorem tiling_of_support (hr : ∀ i, Nat.Prime (r i)) (hs : Support r L X Y)
    (e : ι → ℕ) (hn : X.card = ∏ i, r i ^ e i)
    (budget : ∀ i, (marks r L Y i).card ≤ e i) :
    ∀ z : Box r L, ∃! a : X × Complement r L (marks r L Y), a.1.val + a.2.val = z := by
  apply unique_add r L _ X (fun i => (hr i).one_lt) _ e hn budget
  intro x y hxy
  obtain ⟨i,k,hpos,hle,hord,hzero⟩ := hs x y hxy
  let j : Fin (L i) := ⟨L i-k, by omega⟩
  have hj : L i-j.val = k := by dsimp [j]; omega
  have hm : j ∈ marks r L Y i := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj]; exact hzero⟩
  refine ⟨i,⟨j,hm⟩,?_⟩
  change _ = r i ^ (L i - j.val)
  rw [hj,hord]

#check tiling_of_support
#print axioms tiling_of_support
#print axioms marked_injective
#print axioms digit_ne_of_order

end PaqBRC.SupportTiling
