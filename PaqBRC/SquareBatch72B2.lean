module

public import PaqBRC.SquareBatch71A2
public import PaqBRC.SquareBatch66A2
public import PaqBRC.SquareBatch72A1

@[expose] public section

/-!
# 三平方 batch72 项 B2：h45 直接证明 §1 整数线引理

纸面增补 `batch72_h45_bdb66d1.md` §1（origin saturation +
qr integer-line lemma），square scope：`H = ZMod(q²)×ZMod(r²)`、
`WeightedFamily45 m (q*r) Fam`、`Fam` 非空、`q r` 不同素数含 2。

* §1 径向化：`WeightedFamily45` ⇒ `WeightedFamily71 (radial71 m)
  (q*r) Fam`（71A2 `weightedFamily45_iff71` +
  `radial71_weightedFamily`，互素自证）；shell 质量
  `μ i j := mu71 (radial71 m) i j` 非负、`μ 0 0 = 1`、总和
  `q*r`、cap `μ i j ≤ φ(q^i)φ(r^j)`（`i,j ≤ 2`）。
* §2 Bessel shell 零点：`μ i j > 0`、`(i,j) ≠ (0,0)` ⇒ 每
  member 在一切阶 `(q^i, r^j)` 频率处 `fourierH70` 消失
  （径向 atom 在 shell 上常值 + 71A2 Bessel）。
* §3 整数线核心：`|A| = q*r`、`i,j ∈ {1,2}`、一切阶
  `(q^i,r^j)` 频率消失 ⇒ `i ∈ sel65 (A.image embedH70) 0 ∨
  j ∈ sel65 (A.image embedH70) 1`。路线：native prefix 表
  `cnt72` 的每盒 double contrast 为零（66A2
  `contrast_of_prim_vanish66`，相对分圆分离）⇒ 每盒非负整数
  additive 表分解为 q-lines + r-lines ⇒ 求和 `r*U + q*V = q*r`
  ⇒ 全同向 ⇒ 一侧纯零（fiber 平衡 ⇒ `PureZero`）。
* §4 纯 mark 唯一性：`|A| = q*r` ⇒ 每轴至多一纯 mark
  （`pow_pureLevels_card_dvd_card` 给 `q^(sel card) ∣ q*r`，
  两 mark ⇒ `q ∣ r` 矛盾）。
* §5 推论：`μ i j > 0` 非 origin ⇒ 每 member 至少一侧纯 mark
  对应 `i` 或 `j`。

无 sorry / admit / custom axiom / unsafe，不新造 supply Prop。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch72B2

open Finset
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch71A2
open PaqBRC.SquareBatch66A2
open PaqBRC.SquareBatch72A1

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §1 径向化与 shell 质量 -/

/-- 互素：不同素数的平方互素。 -/
theorem coprime_sq72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) : Nat.Coprime (q ^ 2) (r ^ 2) := by
  exact (((Nat.Prime.coprime_iff_not_dvd hq).mpr
    (fun h => hqr (Nat.prime_dvd_prime_iff_eq hq hr |>.mp h))).pow 2 2)

/-- **径向化**：`WeightedFamily45 m (q*r) Fam` ⇒
`WeightedFamily71 (radial71 m) (q*r) Fam`（`p:=q, q:=r, a=c=2`）。 -/
theorem radial_family72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m (q * r) Fam) :
    WeightedFamily71 (radial71 m) (q * r) Fam :=
  radial71_weightedFamily (coprime_sq72B2 hq hr hqr)
    (weightedFamily45_iff71.mpr h)

/-- shell 质量非负。 -/
theorem mu_nonneg72B2
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    (hm : ∀ ξ, 0 ≤ m ξ) (i j : ℕ) :
    0 ≤ mu71 (radial71 m) i j := by
  unfold mu71
  exact Finset.sum_nonneg fun ξ _ => radial71_nonneg hm ξ

/-- `μ 0 0 = 1`。 -/
theorem mu_zero_zero72B2
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ} (hm0 : m 0 = 1) :
    mu71 (radial71 m) 0 0 = 1 := by
  rw [mu71_zero_zero, radial71_zero hm0]

/-- shell 质量总和 `= q*r`。 -/
theorem mu_total72B2 (hq : q.Prime) (hr : r.Prime)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    (htot : (∑ ξ, m ξ) = ((q * r : ℕ) : ℚ)) :
    (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      mu71 (radial71 m) i j) = ((q * r : ℕ) : ℚ) :=
  mu71_total (a := 2) (c := 2) hq hr (radial71_total htot)

/-- shell cap：`μ i j ≤ φ(q^i)φ(r^j)`（`i,j ≤ 2`，member 存在）。 -/
theorem mu_le72B2 (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m (q * r) Fam)
    {Y : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hY : Y ∈ Fam)
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) :
    mu71 (radial71 m) i j
      ≤ Nat.totient (q ^ i) * Nat.totient (r ^ j) :=
  mu71_le hq hr (weightedFamily45_iff71.mpr h) hY hi hj

/-! ## §2 Bessel shell 零点 -/

/-- **Bessel shell 零点**：`μ i j > 0`、`(i,j) ≠ (0,0)` ⇒ 每
member 在一切阶 `(q^i, r^j)` 频率 `ξ` 处 `fourierH70 A ξ = 0`。
径向 atom 在 shell 上常值（`radial71_eq_of_shell`），`μ > 0`
给出 shell 中正 atom，故一切 shell atom 正；Bessel
（`fourier71_eq_zero_of_atom`，`fourier71 = fourierH70` defeq）。 -/
theorem fourierH70_eq_zero_of_mu_pos72B2
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam)
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2)
    (hmu : 0 < mu71 (radial71 m) i j)
    (hne : ¬ (i = 0 ∧ j = 0))
    {ξ : ZMod (q ^ 2) × ZMod (r ^ 2)}
    (hξ1 : addOrderOf ξ.1 = q ^ i)
    (hξ2 : addOrderOf ξ.2 = r ^ j) :
    fourierH70 A ξ = 0 := by
  have hrad := radial_family72B2 hq hr hqr h
  -- μ > 0 ⇒ shell 中有正 atom
  have hex : ∃ η ∈ shellFilter71 (p := q) (q := r) (a := 2) (c := 2) i j,
      0 < radial71 m η := by
    by_contra hcon
    push_neg at hcon
    have hnn : ∀ η, 0 ≤ radial71 m η :=
      radial71_nonneg h.1
    have : mu71 (radial71 m) i j = 0 := by
      unfold mu71
      exact Finset.sum_eq_zero fun η hη =>
        le_antisymm (hcon η hη) (hnn η)
    linarith
  obtain ⟨η, hηmem, hηpos⟩ := hex
  have hη : addOrderOf η.1 = q ^ i ∧ addOrderOf η.2 = r ^ j := by
    simpa [shellFilter71] using hηmem
  have hξpos : 0 < radial71 m ξ := by
    have heq := radial71_eq_of_shell m hq hr hi hj hη ⟨hξ1, hξ2⟩
    rw [← heq]; exact hηpos
  have hξne : ξ ≠ 0 := by
    intro h0
    apply hne
    have h1 : q ^ i = 1 := by
      rw [← hξ1, h0]; simp
    have h2 : r ^ j = 1 := by
      rw [← hξ2, h0]; simp
    constructor
    · rcases Nat.eq_zero_or_pos i with hi0 | hi1
      · exact hi0
      · exfalso
        have : 1 < q ^ i := Nat.one_lt_pow hi1.ne' hq.one_lt
        omega
    · rcases Nat.eq_zero_or_pos j with hj0 | hj1
      · exact hj0
      · exfalso
        have : 1 < r ^ j := Nat.one_lt_pow hj1.ne' hr.one_lt
        omega
  exact fourier71_eq_zero_of_atom hrad hA hξne hξpos

/-! ## §4 纯 mark 唯一性 -/

/-- **纯 mark 唯一性（q 轴）**：`|A| = q*r` ⇒
`(sel65 (A.image embedH70) 0).card ≤ 1`。 -/
theorem sel_card_le_one_fst72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card = q * r) :
    (sel65 (A.image embedH70) 0).card ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have hdvd := PaqBRC.ReverseT1.pow_pureLevels_card_dvd_card
    (X := A.image embedH70) (i := 0)
    (by simpa [CRTBox.axes] using hq)
  simp only [CRTBox.axes, Matrix.cons_val_zero] at hdvd
  rw [Finset.card_image_of_injective _ embedH70_injective,
    hcard] at hdvd
  -- q^2 ∣ q^(sel card) ∣ q*r ⇒ q ∣ r
  have hdvd2 : q ^ 2 ∣ q * r :=
    dvd_trans (pow_dvd_pow q hcon) hdvd
  have hqdvd : q ∣ r := by
    obtain ⟨t, ht⟩ := hdvd2
    have : q * r = q * (q * t) := by rw [ht]; ring
    exact ⟨t, Nat.eq_of_mul_eq_mul_left hq.pos this⟩
  exact hqr (Nat.prime_dvd_prime_iff_eq hq hr |>.mp hqdvd)

/-- **纯 mark 唯一性（r 轴）**：`|A| = q*r` ⇒
`(sel65 (A.image embedH70) 1).card ≤ 1`。 -/
theorem sel_card_le_one_snd72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card = q * r) :
    (sel65 (A.image embedH70) 1).card ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have hdvd := PaqBRC.ReverseT1.pow_pureLevels_card_dvd_card
    (X := A.image embedH70) (i := 1)
    (by simpa [CRTBox.axes] using hr)
  simp only [CRTBox.axes, Matrix.cons_val_one, Matrix.cons_val_zero]
    at hdvd
  rw [Finset.card_image_of_injective _ embedH70_injective,
    hcard] at hdvd
  have hdvd2 : r ^ 2 ∣ q * r :=
    dvd_trans (pow_dvd_pow r hcon) hdvd
  have hrdvd : r ∣ q := by
    obtain ⟨t, ht⟩ := hdvd2
    have : r * q = r * (r * t) := by rw [mul_comm r q, ht]; ring
    exact ⟨t, Nat.eq_of_mul_eq_mul_left hr.pos this⟩
  exact hqr (Nat.prime_dvd_prime_iff_eq hr hq |>.mp hrdvd).symm

/-! ## §3 整数线核心：native prefix 表与 contrast -/

/-- native prefix 表：`A` 中一轴 prefix（mod `q^i`）为 `a`、
二轴 prefix（mod `r^j`）为 `b` 的点数。 -/
def cnt72B2 (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (i j : ℕ) (a : Fin (q ^ i)) (b : Fin (r ^ j)) : ℕ :=
  (A.filter (fun z => z.1.val % q ^ i = a.val
    ∧ z.2.val % r ^ j = b.val)).card

/-- 按 key 分组求和（ℂ 值）。 -/
theorem sum_group72B2 {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset α) (g : α → ι) (f : ι → ℂ) :
    ∑ z ∈ A, f (g z)
      = ∑ a, ((A.filter (fun z => g z = a)).card : ℂ) * f a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun z _ => Finset.mem_univ (g z)) (s := A) (t := Finset.univ)
    (f := fun z => f (g z))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_congr rfl (g := fun _ => f a)
    (fun z hz => by rw [(Finset.mem_filter.mp hz).2])]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- `cnt72B2` 全表总和 `= |A|`。 -/
theorem cnt_sum72B2 (hq : q.Prime) (hr : r.Prime)
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (i j : ℕ) :
    ∑ a, ∑ b, cnt72B2 A i j a b = A.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := A) (t := Finset.univ)
    (f := fun z : ZMod (q ^ 2) × ZMod (r ^ 2) =>
      ((⟨z.1.val % q ^ i, Nat.mod_lt _ (pow_pos hq.pos i)⟩ :
        Fin (q ^ i)),
      (⟨z.2.val % r ^ j, Nat.mod_lt _ (pow_pos hr.pos j)⟩ :
        Fin (r ^ j))))
    (fun z _ => Finset.mem_univ _)
  rw [h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rfl

/-- 行和：`∑ b, cnt a b` = 一轴 prefix 为 `a` 的点数。 -/
theorem cnt_sum_snd72B2 (hr : r.Prime)
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (i j : ℕ)
    (a : Fin (q ^ i)) :
    ∑ b, cnt72B2 A i j a b
      = (A.filter (fun z => z.1.val % q ^ i = a.val)).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := A.filter (fun z => z.1.val % q ^ i = a.val))
    (t := Finset.univ)
    (f := fun z : ZMod (q ^ 2) × ZMod (r ^ 2) =>
      (⟨z.2.val % r ^ j, Nat.mod_lt _ (pow_pos hr.pos j)⟩ :
        Fin (r ^ j)))
    (fun z _ => Finset.mem_univ _)
  rw [h]
  apply Finset.sum_congr rfl
  intro b _
  unfold cnt72B2
  congr 1
  ext z
  simp only [Finset.mem_filter, Fin.ext_iff]
  tauto

/-- 列和：`∑ a, cnt a b` = 二轴 prefix 为 `b` 的点数。 -/
theorem cnt_sum_fst72B2 (hq : q.Prime)
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (i j : ℕ)
    (b : Fin (r ^ j)) :
    ∑ a, cnt72B2 A i j a b
      = (A.filter (fun z => z.2.val % r ^ j = b.val)).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := A.filter (fun z => z.2.val % r ^ j = b.val))
    (t := Finset.univ)
    (f := fun z : ZMod (q ^ 2) × ZMod (r ^ 2) =>
      (⟨z.1.val % q ^ i, Nat.mod_lt _ (pow_pos hq.pos i)⟩ :
        Fin (q ^ i)))
    (fun z _ => Finset.mem_univ _)
  rw [h]
  apply Finset.sum_congr rfl
  intro a _
  unfold cnt72B2
  congr 1
  ext z
  simp only [Finset.mem_filter, Fin.ext_iff]
  tauto

/-- 一轴字符识别：阶 `s^e` 频率 `s^(2-e)·u` 在 `x` 处的
`stdAddChar` 值 `= ζ_e^(u·(x.val mod s^e))`，
`ζ_e = stdAddChar (1 : ZMod (s^e))`。 -/
theorem stdAddChar_mul_pow72B2 {s e : ℕ} [NeZero s] (hs : 0 < s)
    (he : e ≤ 2) (x : ZMod (s ^ 2)) (u : ℕ) :
    ZMod.stdAddChar (x * ((s ^ (2 - e) * u : ℕ) : ZMod (s ^ 2)))
      = (ZMod.stdAddChar (1 : ZMod (s ^ e)))
          ^ (u * (x.val % s ^ e)) := by
  haveI : NeZero s := ⟨hs.ne'⟩
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne'⟩
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne'⟩
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (s ^ e)) with hζdef
  have hζpow : ζ ^ (s ^ e) = 1 := by
    rw [hζdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _), zero_mul,
      AddChar.map_zero_eq_one]
  rw [pow_mod66 hζpow u x.val]
  have h1 : ζ ^ (u * x.val)
      = ZMod.stdAddChar (((u * x.val : ℕ)) : ZMod (s ^ e)) := by
    rw [hζdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp
  rw [h1]
  have hn : s ^ 2 = s ^ e * s ^ (2 - e) := by
    rw [← pow_add]
    congr 1
    omega
  rw [stdAddChar_lift71''' hn]
  congr 1
  have hmod : s ^ (2 - e) * (((u * x.val : ℕ) : ZMod (s ^ e))).val
      ≡ x.val * (s ^ (2 - e) * u) [MOD s ^ 2] := by
    have hval : (((u * x.val : ℕ) : ZMod (s ^ e))).val
        = (u * x.val) % s ^ e := by
      rw [ZMod.val_natCast]
    rw [hval]
    have hdecomp : s ^ (2 - e) * (u * x.val)
        = s ^ (2 - e) * ((u * x.val) % s ^ e)
          + s ^ 2 * ((u * x.val) / s ^ e) := by
      conv_lhs => rw [← Nat.mod_add_div (u * x.val) (s ^ e)]
      rw [mul_add]
      congr 1
      rw [← mul_assoc, ← pow_add,
        show 2 - e + e = 2 by omega]
    have hle : s ^ (2 - e) * ((u * x.val) % s ^ e)
        ≤ s ^ (2 - e) * (u * x.val) :=
      Nat.mul_le_mul_left _ (Nat.mod_le _ _)
    have hmul : s ^ (2 - e) * ((u * x.val) % s ^ e)
        ≡ s ^ (2 - e) * (u * x.val) [MOD s ^ 2] :=
      (Nat.modEq_iff_dvd' hle).mpr
        ⟨(u * x.val) / s ^ e, by rw [hdecomp]; omega⟩
    refine hmul.trans ?_
    have heq : s ^ (2 - e) * (u * x.val)
        = x.val * (s ^ (2 - e) * u) := by ring
    rw [heq]
  have hcast : ((s ^ (2 - e)
        * (((u * x.val : ℕ) : ZMod (s ^ e))).val : ℕ)
        : ZMod (s ^ 2))
      = ((x.val * (s ^ (2 - e) * u) : ℕ) : ZMod (s ^ 2)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [hcast]
  congr 1
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  push_cast
  ring

/-- `stdAddChar 1` 是本原 `s^e` 次根。 -/
theorem stdAddChar_one_primitive72B2 {s e : ℕ} [NeZero s] (hs : 0 < s) :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod (s ^ e)))
      (s ^ e) := by
  haveI : NeZero (s ^ e) := ⟨pow_ne_zero e hs.ne'⟩
  simpa only [ZMod.addOrderOf_one] using
    PaqBRC.SupportTiling.stdAddChar_isPrimitiveRoot_addOrder (1 : ZMod (s ^ e))

/-- 阶 `(q^(i+1), r^(j+1))` 频率全消失 ⇒ `cnt72B2` 表的
primitive mixed Fourier 和为零（66A2 contrast 的输入形）。 -/
theorem cnt_fourier_eq_zero72B2 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {i j : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1)
    (hvan : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ (i + 1) →
      addOrderOf ξ.2 = r ^ (j + 1) → fourierH70 A ξ = 0)
    (u : Fin (q ^ (i + 1))) (hu : ¬ q ∣ u.val)
    (v : Fin (r ^ (j + 1))) (hv : ¬ r ∣ v.val) :
    ∑ a, ∑ b, (cnt72B2 A (i + 1) (j + 1) a b : ℂ)
        * (ZMod.stdAddChar (1 : ZMod (q ^ (i + 1))))
            ^ (u.val * a.val)
        * (ZMod.stdAddChar (1 : ZMod (r ^ (j + 1))))
            ^ (v.val * b.val) = 0 := by
  classical
  have hord : ∀ {s : ℕ} (hs : s.Prime) {k : ℕ} (hk : k ≤ 1)
      {w : ℕ} (hw : w < s ^ (k + 1)) (hsw : ¬ s ∣ w),
      addOrderOf (((s ^ (2 - (k + 1)) * w : ℕ)) : ZMod (s ^ 2))
        = s ^ (k + 1) := by
    intro s hs k hk w hw hsw
    haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.pos.ne'⟩
    have hlt : s ^ (2 - (k + 1)) * w < s ^ 2 := by
      calc s ^ (2 - (k + 1)) * w < s ^ (2 - (k + 1)) * s ^ (k + 1) :=
            mul_lt_mul_of_pos_left hw (pow_pos hs.pos _)
        _ = s ^ 2 := by
            rw [← pow_add]
            congr 1
            omega
    have hval : (((s ^ (2 - (k + 1)) * w : ℕ)) : ZMod (s ^ 2)).val
        = s ^ (2 - (k + 1)) * w := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [mem_shell71_iff hs (by omega : 1 ≤ k + 1)
      (by omega : k + 1 ≤ 2)]
    constructor
    · rw [hval]
      exact dvd_mul_right _ _
    · rw [hval]
      intro hdvd
      apply hsw
      have hexp : s ^ (2 - (k + 1) + 1) = s ^ (2 - (k + 1)) * s := by
        rw [pow_succ]
      rw [hexp] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, Nat.eq_of_mul_eq_mul_left (pow_pos hs.pos (2 - (k + 1))) ?_⟩
      rw [ht]
      ring
  set ξ : ZMod (q ^ 2) × ZMod (r ^ 2) :=
    (((q ^ (2 - (i + 1)) * u.val : ℕ) : ZMod (q ^ 2)),
     ((r ^ (2 - (j + 1)) * v.val : ℕ) : ZMod (r ^ 2))) with hξdef
  have h0 := hvan ξ (hord hq hi u.isLt hu) (hord hr hj v.isLt hv)
  unfold fourierH70 at h0
  have hterm : ∀ z ∈ A, CRTBridge.productChar₂ z ξ
      = (ZMod.stdAddChar (1 : ZMod (q ^ (i + 1))))
            ^ (u.val * (z.1.val % q ^ (i + 1)))
        * (ZMod.stdAddChar (1 : ZMod (r ^ (j + 1))))
            ^ (v.val * (z.2.val % r ^ (j + 1))) := by
    intro z _
    rw [hξdef]
    unfold CRTBridge.productChar₂
    rw [stdAddChar_mul_pow72B2 hq.pos (by omega : i + 1 ≤ 2)
      z.1 u.val,
      stdAddChar_mul_pow72B2 hr.pos (by omega : j + 1 ≤ 2)
      z.2 v.val]
  rw [Finset.sum_congr rfl hterm] at h0
  rw [sum_group72B2 A
    (fun z => ((⟨z.1.val % q ^ (i + 1),
        Nat.mod_lt _ (pow_pos hq.pos _)⟩ : Fin (q ^ (i + 1))),
      (⟨z.2.val % r ^ (j + 1),
        Nat.mod_lt _ (pow_pos hr.pos _)⟩ : Fin (r ^ (j + 1)))))
    (fun p => (ZMod.stdAddChar (1 : ZMod (q ^ (i + 1))))
            ^ (u.val * p.1.val)
        * (ZMod.stdAddChar (1 : ZMod (r ^ (j + 1))))
            ^ (v.val * p.2.val))] at h0
  rw [Fintype.sum_prod_type] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hfilter : (A.filter (fun z =>
        ((⟨z.1.val % q ^ (i + 1),
          Nat.mod_lt _ (pow_pos hq.pos _)⟩ : Fin (q ^ (i + 1))),
        (⟨z.2.val % r ^ (j + 1),
          Nat.mod_lt _ (pow_pos hr.pos _)⟩ : Fin (r ^ (j + 1))))
        = (a, b)))
      = A.filter (fun z => z.1.val % q ^ (i + 1) = a.val
          ∧ z.2.val % r ^ (j + 1) = b.val) := by
    ext z
    simp only [Finset.mem_filter, Prod.mk.injEq, Fin.ext_iff]
  unfold cnt72B2
  rw [← hfilter]
  ring

/-- **每盒 double contrast 为零**（ℕ 形）：同 lower prefix
（mod `q^i` / `r^j`）两行两列 `cnt + cnt = cnt + cnt`。
66A2 `contrast_of_prim_vanish66` 真消费。 -/
theorem cnt_contrast72B2 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {i j : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1)
    (hvan : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ (i + 1) →
      addOrderOf ξ.2 = r ^ (j + 1) → fourierH70 A ξ = 0)
    {a a' : Fin (q ^ (i + 1))} (ha : a.val % q ^ i = a'.val % q ^ i)
    {b b' : Fin (r ^ (j + 1))} (hb : b.val % r ^ j = b'.val % r ^ j) :
    cnt72B2 A (i + 1) (j + 1) a b
        + cnt72B2 A (i + 1) (j + 1) a' b'
      = cnt72B2 A (i + 1) (j + 1) a' b
        + cnt72B2 A (i + 1) (j + 1) a b' := by
  have h := contrast_of_prim_vanish66 hq hr
    (stdAddChar_one_primitive72B2 hq.pos)
    (stdAddChar_one_primitive72B2 hr.pos)
    (fun a b => (cnt72B2 A (i + 1) (j + 1) a b : ℂ))
    (fun u v hu hv => cnt_fourier_eq_zero72B2 hq hr hi hj hvan
      u hu v hv)
    ha hb
  have hcast : ((cnt72B2 A (i + 1) (j + 1) a b
        + cnt72B2 A (i + 1) (j + 1) a' b' : ℕ) : ℂ)
      = ((cnt72B2 A (i + 1) (j + 1) a' b
        + cnt72B2 A (i + 1) (j + 1) a b' : ℕ) : ℂ) := by
    push_cast
    linear_combination h
  exact_mod_cast hcast


/-! ## §3 続き：box 座標、additive 表分解、fiber 平衡 ⇒ 純零 -/

/-- box 座標：lower prefix `α : Fin (s^i)` と digit `t : Fin s`
拼成 `Fin (s^(i+1))` 的 `α + s^i·t`。 -/
def boxCoord72B2 {s i : ℕ} (hs : 0 < s) (α : Fin (s ^ i))
    (t : Fin s) : Fin (s ^ (i + 1)) :=
  ⟨α.val + s ^ i * t.val, by
    calc α.val + s ^ i * t.val < s ^ i + s ^ i * t.val :=
          Nat.add_lt_add_right α.isLt _
      _ = s ^ i * (t.val + 1) := by ring
      _ ≤ s ^ i * s := Nat.mul_le_mul_left _ t.isLt
      _ = s ^ (i + 1) := (pow_succ s i).symm⟩

theorem boxCoord_val72B2 {s i : ℕ} (hs : 0 < s) (α : Fin (s ^ i))
    (t : Fin s) :
    (boxCoord72B2 hs α t).val = α.val + s ^ i * t.val := rfl

theorem boxCoord_mod72B2 {s i : ℕ} (hs : 0 < s) (α : Fin (s ^ i))
    (t : Fin s) :
    (boxCoord72B2 hs α t).val % s ^ i = α.val := by
  rw [boxCoord_val72B2, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt α.isLt]

/-- `Fin (s^(i+1)) ≃ Fin (s^i) × Fin s`（lower prefix × digit）。 -/
def boxEquiv72B2 {s i : ℕ} (hs : 0 < s) :
    Fin (s ^ (i + 1)) ≃ Fin (s ^ i) × Fin s where
  toFun a := (⟨a.val % s ^ i, Nat.mod_lt _ (pow_pos hs i)⟩,
    ⟨a.val / s ^ i, by
      apply Nat.div_lt_of_lt_mul
      calc a.val < s ^ (i + 1) := a.isLt
        _ = s ^ i * s := pow_succ s i⟩)
  invFun p := boxCoord72B2 hs p.1 p.2
  left_inv a := by
    apply Fin.ext
    show a.val % s ^ i + s ^ i * (a.val / s ^ i) = a.val
    exact Nat.mod_add_div a.val (s ^ i)
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext
      show (boxCoord72B2 hs p.1 p.2).val % s ^ i = p.1.val
      exact boxCoord_mod72B2 hs p.1 p.2
    · apply Fin.ext
      show (boxCoord72B2 hs p.1 p.2).val / s ^ i = p.2.val
      rw [boxCoord_val72B2,
        Nat.add_mul_div_left _ _ (pow_pos hs i),
        Nat.div_eq_of_lt p.1.isLt, zero_add]

/-- **非负整数 additive 表分解**：`q×r` ℕ 表 double contrast
处处零 ⇒ `T s t = f s + g t`，`f g` 非负整数（取 `T · t₀`
最小行作势的平移归一）。 -/
theorem additive_nat_table72B2 {q r : ℕ} [NeZero q] [NeZero r]
    (T : Fin q → Fin r → ℕ)
    (h : ∀ s s' t t', T s t + T s' t' = T s' t + T s t') :
    ∃ f : Fin q → ℕ, ∃ g : Fin r → ℕ,
      ∀ s t, T s t = f s + g t := by
  classical
  obtain ⟨s0, -, hs0⟩ := Finset.exists_min_image Finset.univ
    (fun s => T s 0)
    (Finset.univ_nonempty_iff.mpr ⟨0⟩)
  refine ⟨fun s => T s 0 - T s0 0, fun t => T s0 t, fun s t => ?_⟩
  have hle : T s0 0 ≤ T s 0 := hs0 s (Finset.mem_univ s)
  have hcon := h s s0 t 0
  show T s t = (T s 0 - T s0 0) + T s0 t
  omega

/-- **fiber 平衡 ⇒ q 轴纯零**：每 lower prefix `α` 处行和
`∑ b, cnt (α,s) b` 与 digit `s` 无关 ⇒
`PureZero (A.image embedH70) 0 (i+1)`。 -/
theorem pureZero_fst_of_balance72B2 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {i j : ℕ}
    (hbal : ∀ (α : Fin (q ^ i)) (s s' : Fin q),
      ∑ b, cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s) b
        = ∑ b, cnt72B2 A (i + 1) (j + 1)
            (boxCoord72B2 hq.pos α s') b) :
    CRTBox.PureZero (A.image embedH70) 0 (i + 1) := by
  classical
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (q ^ (i + 1))) with hζdef
  have hζprim : IsPrimitiveRoot ζ (q ^ (i + 1)) :=
    stdAddChar_one_primitive72B2 hq.pos
  rw [CRTBox.pureZero_iff]
  show ∑ y ∈ A.image embedH70, ZMod.stdAddChar
      (((CRTBox.equiv q r 2 2 2 0 y 0).val : ℕ) :
        ZMod (q ^ (i + 1))) = 0
  rw [Finset.sum_image (fun x _ y _ h => embedH70_injective h)]
  have hterm : ∀ x ∈ A,
      ZMod.stdAddChar
          (((CRTBox.equiv q r 2 2 2 0 (embedH70 x) 0).val : ℕ) :
            ZMod (q ^ (i + 1)))
        = ζ ^ (x.1.val % q ^ (i + 1)) := by
    intro x _
    show ZMod.stdAddChar ((x.1.val : ℕ) : ZMod (q ^ (i + 1)))
      = ζ ^ (x.1.val % q ^ (i + 1))
    have h1 : ZMod.stdAddChar ((x.1.val : ℕ) : ZMod (q ^ (i + 1)))
        = ζ ^ x.1.val := by
      rw [hζdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      simp
    rw [h1]
    have := pow_mod66 hζprim.pow_eq_one 1 x.1.val
    simpa using this.symm
  rw [Finset.sum_congr rfl hterm]
  rw [sum_group72B2 A
    (fun x => (⟨x.1.val % q ^ (i + 1),
      Nat.mod_lt _ (pow_pos hq.pos _)⟩ : Fin (q ^ (i + 1))))
    (fun a => ζ ^ a.val)]
  have hcoeff : ∀ a : Fin (q ^ (i + 1)),
      ((A.filter (fun x =>
        (⟨x.1.val % q ^ (i + 1),
          Nat.mod_lt _ (pow_pos hq.pos _)⟩ : Fin (q ^ (i + 1)))
        = a)).card : ℂ)
        = ((∑ b, cnt72B2 A (i + 1) (j + 1) a b : ℕ) : ℂ) := by
    intro a
    congr 1
    rw [cnt_sum_snd72B2 hr]
    congr 1
  rw [Finset.sum_congr rfl (fun a _ => by rw [hcoeff a])]
  rw [← Equiv.sum_comp (boxEquiv72B2 hq.pos).symm
    (fun a => ((∑ b, cnt72B2 A (i + 1) (j + 1) a b : ℕ) : ℂ)
      * ζ ^ a.val)]
  rw [Fintype.sum_prod_type]
  show ∑ α, ∑ s, ((∑ b, cnt72B2 A (i + 1) (j + 1)
        (boxCoord72B2 hq.pos α s) b : ℕ) : ℂ)
      * ζ ^ (boxCoord72B2 hq.pos α s).val = 0
  apply Finset.sum_eq_zero
  intro α _
  have hωprim : IsPrimitiveRoot (ζ ^ (q ^ i)) q := by
    have h := hζprim.pow_of_dvd (pow_pos hq.pos i).ne'
      (show q ^ i ∣ q ^ (i + 1) by
        rw [pow_succ]; exact dvd_mul_right _ _)
    rwa [Nat.pow_div (by omega) hq.pos,
      show i + 1 - i = 1 by omega, pow_one] at h
  have hgeom : ∑ s : Fin q, (ζ ^ (q ^ i)) ^ s.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun s => (ζ ^ (q ^ i)) ^ s) q]
    exact hωprim.geom_sum_eq_zero hq.one_lt
  have hC : ∀ s : Fin q,
      ((∑ b, cnt72B2 A (i + 1) (j + 1)
          (boxCoord72B2 hq.pos α s) b : ℕ) : ℂ)
        = ((∑ b, cnt72B2 A (i + 1) (j + 1)
          (boxCoord72B2 hq.pos α 0) b : ℕ) : ℂ) :=
    fun s => by rw [hbal α s 0]
  have hterm2 : ∀ s : Fin q,
      ((∑ b, cnt72B2 A (i + 1) (j + 1)
          (boxCoord72B2 hq.pos α s) b : ℕ) : ℂ)
        * ζ ^ (boxCoord72B2 hq.pos α s).val
        = (((∑ b, cnt72B2 A (i + 1) (j + 1)
            (boxCoord72B2 hq.pos α 0) b : ℕ) : ℂ)
          * ζ ^ α.val) * (ζ ^ (q ^ i)) ^ s.val := by
    intro s
    rw [hC s, boxCoord_val72B2, pow_add ζ α.val (q ^ i * s.val),
      pow_mul ζ (q ^ i) s.val]
    ring
  rw [Finset.sum_congr rfl (fun s _ => hterm2 s),
    ← Finset.mul_sum, hgeom, mul_zero]

/-- **fiber 平衡 ⇒ r 轴纯零**：每 lower prefix `β` 处列和
`∑ a, cnt a (β,t)` 与 digit `t` 无关 ⇒
`PureZero (A.image embedH70) 1 (j+1)`。 -/
theorem pureZero_snd_of_balance72B2 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {i j : ℕ}
    (hbal : ∀ (β : Fin (r ^ j)) (t t' : Fin r),
      ∑ a, cnt72B2 A (i + 1) (j + 1) a (boxCoord72B2 hr.pos β t)
        = ∑ a, cnt72B2 A (i + 1) (j + 1) a
            (boxCoord72B2 hr.pos β t')) :
    CRTBox.PureZero (A.image embedH70) 1 (j + 1) := by
  classical
  set η : ℂ := ZMod.stdAddChar (1 : ZMod (r ^ (j + 1))) with hηdef
  have hηprim : IsPrimitiveRoot η (r ^ (j + 1)) :=
    stdAddChar_one_primitive72B2 hr.pos
  rw [CRTBox.pureZero_iff]
  show ∑ y ∈ A.image embedH70, ZMod.stdAddChar
      (((CRTBox.equiv q r 2 2 2 0 y 1).val : ℕ) :
        ZMod (r ^ (j + 1))) = 0
  rw [Finset.sum_image (fun x _ y _ h => embedH70_injective h)]
  have hterm : ∀ x ∈ A,
      ZMod.stdAddChar
          (((CRTBox.equiv q r 2 2 2 0 (embedH70 x) 1).val : ℕ) :
            ZMod (r ^ (j + 1)))
        = η ^ (x.2.val % r ^ (j + 1)) := by
    intro x _
    show ZMod.stdAddChar ((x.2.val : ℕ) : ZMod (r ^ (j + 1)))
      = η ^ (x.2.val % r ^ (j + 1))
    have h1 : ZMod.stdAddChar ((x.2.val : ℕ) : ZMod (r ^ (j + 1)))
        = η ^ x.2.val := by
      rw [hηdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      simp
    rw [h1]
    have := pow_mod66 hηprim.pow_eq_one 1 x.2.val
    simpa using this.symm
  rw [Finset.sum_congr rfl hterm]
  rw [sum_group72B2 A
    (fun x => (⟨x.2.val % r ^ (j + 1),
      Nat.mod_lt _ (pow_pos hr.pos _)⟩ : Fin (r ^ (j + 1))))
    (fun b => η ^ b.val)]
  have hcoeff : ∀ b : Fin (r ^ (j + 1)),
      ((A.filter (fun x =>
        (⟨x.2.val % r ^ (j + 1),
          Nat.mod_lt _ (pow_pos hr.pos _)⟩ : Fin (r ^ (j + 1)))
        = b)).card : ℂ)
        = ((∑ a, cnt72B2 A (i + 1) (j + 1) a b : ℕ) : ℂ) := by
    intro b
    congr 1
    rw [cnt_sum_fst72B2 hq]
    congr 1
  rw [Finset.sum_congr rfl (fun b _ => by rw [hcoeff b])]
  rw [← Equiv.sum_comp (boxEquiv72B2 hr.pos).symm
    (fun b => ((∑ a, cnt72B2 A (i + 1) (j + 1) a b : ℕ) : ℂ)
      * η ^ b.val)]
  rw [Fintype.sum_prod_type]
  show ∑ β, ∑ t, ((∑ a, cnt72B2 A (i + 1) (j + 1) a
        (boxCoord72B2 hr.pos β t) : ℕ) : ℂ)
      * η ^ (boxCoord72B2 hr.pos β t).val = 0
  apply Finset.sum_eq_zero
  intro β _
  have hωprim : IsPrimitiveRoot (η ^ (r ^ j)) r := by
    have h := hηprim.pow_of_dvd (pow_pos hr.pos j).ne'
      (show r ^ j ∣ r ^ (j + 1) by
        rw [pow_succ]; exact dvd_mul_right _ _)
    rwa [Nat.pow_div (by omega) hr.pos,
      show j + 1 - j = 1 by omega, pow_one] at h
  have hgeom : ∑ t : Fin r, (η ^ (r ^ j)) ^ t.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun t => (η ^ (r ^ j)) ^ t) r]
    exact hωprim.geom_sum_eq_zero hr.one_lt
  have hC : ∀ t : Fin r,
      ((∑ a, cnt72B2 A (i + 1) (j + 1) a
          (boxCoord72B2 hr.pos β t) : ℕ) : ℂ)
        = ((∑ a, cnt72B2 A (i + 1) (j + 1) a
          (boxCoord72B2 hr.pos β 0) : ℕ) : ℂ) :=
    fun t => by rw [hbal β t 0]
  have hterm2 : ∀ t : Fin r,
      ((∑ a, cnt72B2 A (i + 1) (j + 1) a
          (boxCoord72B2 hr.pos β t) : ℕ) : ℂ)
        * η ^ (boxCoord72B2 hr.pos β t).val
        = (((∑ a, cnt72B2 A (i + 1) (j + 1) a
            (boxCoord72B2 hr.pos β 0) : ℕ) : ℂ)
          * η ^ β.val) * (η ^ (r ^ j)) ^ t.val := by
    intro t
    rw [hC t, boxCoord_val72B2, pow_add η β.val (r ^ j * t.val),
      pow_mul η (r ^ j) t.val]
    ring
  rw [Finset.sum_congr rfl (fun t _ => hterm2 t),
    ← Finset.mul_sum, hgeom, mul_zero]


/-! ## §3 整数线核心组装 -/

/-- 行和按 box 坐标重排。 -/
theorem sum_cnt_snd_box72B2 (hr : r.Prime)
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (i j : ℕ)
    (a : Fin (q ^ (i + 1))) :
    ∑ b, cnt72B2 A (i + 1) (j + 1) a b
      = ∑ β, ∑ t, cnt72B2 A (i + 1) (j + 1) a
          (boxCoord72B2 hr.pos β t) := by
  rw [← Equiv.sum_comp (boxEquiv72B2 hr.pos).symm
    (fun b => cnt72B2 A (i + 1) (j + 1) a b),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun t _ => rfl

/-- 列和按 box 坐标重排。 -/
theorem sum_cnt_fst_box72B2 (hq : q.Prime)
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) (i j : ℕ)
    (b : Fin (r ^ (j + 1))) :
    ∑ a, cnt72B2 A (i + 1) (j + 1) a b
      = ∑ α, ∑ s, cnt72B2 A (i + 1) (j + 1)
          (boxCoord72B2 hq.pos α s) b := by
  rw [← Equiv.sum_comp (boxEquiv72B2 hq.pos).symm
    (fun a => cnt72B2 A (i + 1) (j + 1) a b),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun s _ => rfl

/-- **orientation 算术**：`r*U + q*V = q*r`（`q r` 不同素数）
⇒ `U = 0 ∨ V = 0`（全同向）。 -/
theorem orientation72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) {U V : ℕ} (h : r * U + q * V = q * r) :
    U = 0 ∨ V = 0 := by
  have hdvd : q ∣ r * U := by
    have h1 : q ∣ r * U + q * V := by
      rw [h]; exact dvd_mul_right q r
    rw [add_comm (r * U) (q * V)] at h1
    exact (Nat.dvd_add_iff_right (dvd_mul_right q V)).mpr h1
  have hqU : q ∣ U := by
    rcases (hq.dvd_mul.mp hdvd) with hqr' | hqU
    · exact absurd (Nat.prime_dvd_prime_iff_eq hq hr |>.mp hqr')
        hqr
    · exact hqU
  obtain ⟨U', rfl⟩ := hqU
  have heq : r * U' + V = r := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc q * (r * U' + V) = r * (q * U') + q * V := by ring
      _ = q * r := h
  rcases Nat.eq_zero_or_pos U' with hU' | hU'
  · left; rw [hU', mul_zero]
  · right
    have hr2 : 2 ≤ r := hr.two_le
    have hle : U' ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h2 : r * 2 ≤ r * U' :=
        Nat.mul_le_mul_left r hcon
      have h3 : r * U' ≤ r := by omega
      omega
    have hU'1 : U' = 1 := by omega
    rw [hU'1, mul_one] at heq
    omega

/-- **整数线核心**（digit 指标形）：`|A| = q*r`、一切阶
`(q^(i+1), r^(j+1))` 频率消失（`i,j ≤ 1`）⇒
`i+1 ∈ sel65 (A.image embedH70) 0 ∨
 j+1 ∈ sel65 (A.image embedH70) 1`。
每盒 additive 表分解求和得 `r*U + q*V = q*r`，orientation
迫全同向，一侧 fiber 平衡 ⇒ 纯零。 -/
theorem integer_line72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card = q * r) {i j : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1)
    (hvan : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ (i + 1) →
      addOrderOf ξ.2 = r ^ (j + 1) → fourierH70 A ξ = 0) :
    (i + 1) ∈ sel65 (A.image embedH70) 0
      ∨ (j + 1) ∈ sel65 (A.image embedH70) 1 := by
  classical
  -- 每盒 additive 分解
  have hex : ∀ (α : Fin (q ^ i)) (β : Fin (r ^ j)),
      ∃ f : Fin q → ℕ, ∃ g : Fin r → ℕ, ∀ s t,
        cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t) = f s + g t := by
    intro α β
    apply additive_nat_table72B2
    intro s s' t t'
    exact cnt_contrast72B2 hq hr hi hj hvan
      (by rw [boxCoord_mod72B2, boxCoord_mod72B2])
      (by rw [boxCoord_mod72B2, boxCoord_mod72B2])
  choose F G hFG using hex
  -- 总质量
  have htotal : q * r
      = ∑ α, ∑ s, ∑ β, ∑ t,
          cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t) := by
    rw [← hcard, ← cnt_sum72B2 hq hr A (i + 1) (j + 1)]
    rw [← Equiv.sum_comp (boxEquiv72B2 hq.pos).symm
      (fun a => ∑ b, cnt72B2 A (i + 1) (j + 1) a b),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro s _
    exact sum_cnt_snd_box72B2 hr A i j _
  have hsum : (∑ α, ∑ s, ∑ β, ∑ t,
        cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
          (boxCoord72B2 hr.pos β t))
      = r * (∑ α, ∑ s, ∑ β, F α β s)
        + q * (∑ α, ∑ β, ∑ t, G α β t) := by
    calc (∑ α, ∑ s, ∑ β, ∑ t,
          cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t))
        = ∑ α, ∑ s, ∑ β, ∑ t, (F α β s + G α β t) :=
        Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl
          (fun s _ => Finset.sum_congr rfl (fun β _ =>
            Finset.sum_congr rfl (fun t _ => hFG α β s t))))
      _ = r * (∑ α, ∑ s, ∑ β, F α β s)
          + q * (∑ α, ∑ β, ∑ t, G α β t) := by
        rw [show (∑ α, ∑ s, ∑ β, ∑ t, (F α β s + G α β t))
            = (∑ α, ∑ s, ∑ β, ∑ t : Fin r, F α β s)
              + ∑ α, ∑ s : Fin q, ∑ β, ∑ t, G α β t from by
          simp only [Finset.sum_add_distrib]]
        have h1 : (∑ α, ∑ s, ∑ β, ∑ t : Fin r, F α β s)
            = r * (∑ α, ∑ s, ∑ β, F α β s) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro β _
          simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        have h2 : (∑ α, ∑ s : Fin q, ∑ β, ∑ t, G α β t)
            = q * (∑ α, ∑ β, ∑ t, G α β t) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro β _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        rw [h1, h2]
  have horient : r * (∑ α, ∑ s, ∑ β, F α β s)
      + q * (∑ α, ∑ β, ∑ t, G α β t) = q * r := by
    rw [← hsum, ← htotal]
  rcases orientation72B2 hq hr hqr horient with hU | hV
  · -- U = 0：F 全零，cnt 与 s 无关，q 轴平衡
    have hF : ∀ α s β, F α β s = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun α _ => Nat.zero_le _)).mp hU
      intro α s β
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun s _ => Nat.zero_le _)).mp (h1 α (Finset.mem_univ α))
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun β _ => Nat.zero_le _)).mp (h2 s (Finset.mem_univ s))
      exact h3 β (Finset.mem_univ β)
    left
    apply (pureZero_fst_iff72 (by omega) (by omega)).mp
    apply pureZero_fst_of_balance72B2 hq hr
    intro α s s'
    rw [sum_cnt_snd_box72B2 hr, sum_cnt_snd_box72B2 hr]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro t _
    rw [hFG α β s t, hFG α β s' t, hF α s β, hF α s' β]
  · -- V = 0：G 全零，cnt 与 t 无关，r 轴平衡
    have hG : ∀ α β t, G α β t = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun α _ => Nat.zero_le _)).mp hV
      intro α β t
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun β _ => Nat.zero_le _)).mp (h1 α (Finset.mem_univ α))
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ => Nat.zero_le _)).mp (h2 β (Finset.mem_univ β))
      exact h3 t (Finset.mem_univ t)
    right
    apply (pureZero_snd_iff72 (by omega) (by omega)).mp
    apply pureZero_snd_of_balance72B2 hq hr
    intro β t t'
    rw [sum_cnt_fst_box72B2 hq, sum_cnt_fst_box72B2 hq]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro s _
    rw [hFG α β s t, hFG α β s t', hG α β t, hG α β t']

/-- **整数线引理**（层级形）：`|A| = q*r`、`i,j ∈ {1,2}`、
`A` 在一切阶 `(q^i, r^j)` 频率消失 ⇒
`i ∈ sel65 (A.image embedH70) 0 ∨ j ∈ sel65 (A.image embedH70) 1`
（纯 mark 至少一侧）。 -/
theorem pure_mark_of_mixed_zero72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card = q * r) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hvan : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ i →
      addOrderOf ξ.2 = r ^ j → fourierH70 A ξ = 0) :
    i ∈ sel65 (A.image embedH70) 0
      ∨ j ∈ sel65 (A.image embedH70) 1 := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact integer_line72B2 hq hr hqr hcard (by omega) (by omega)
    hvan

/-! ## §5 推论：正 shell 质量 ⇒ 纯 mark -/

/-- 纯 q 频率消失 ⇒ q 轴纯零。 -/
theorem pureZero_fst_of_fourier72B2 (hq : q.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {i : ℕ}
    (hi2 : i ≤ 2)
    (h : fourierH70 A
      (((q ^ (2 - i) : ℕ) : ZMod (q ^ 2)), 0) = 0) :
    CRTBox.PureZero (A.image embedH70) 0 i := by
  classical
  rw [CRTBox.pureZero_iff]
  show ∑ y ∈ A.image embedH70, ZMod.stdAddChar
      (((CRTBox.equiv q r 2 2 2 0 y 0).val : ℕ) :
        ZMod (q ^ i)) = 0
  rw [Finset.sum_image (fun x _ y _ hxy => embedH70_injective hxy)]
  rw [← h]
  unfold fourierH70
  apply Finset.sum_congr rfl
  intro x _
  show ZMod.stdAddChar ((x.1.val : ℕ) : ZMod (q ^ i))
    = CRTBridge.productChar₂ x
        (((q ^ (2 - i) : ℕ) : ZMod (q ^ 2)), 0)
  unfold CRTBridge.productChar₂
  simp only [Prod.fst, Prod.snd, mul_zero,
    AddChar.map_zero_eq_one, mul_one]
  have h1 : ZMod.stdAddChar ((x.1.val : ℕ) : ZMod (q ^ i))
      = (ZMod.stdAddChar (1 : ZMod (q ^ i))) ^ x.1.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp
  have h2 := stdAddChar_mul_pow72B2 hq.pos hi2 x.1 1
  simp only [mul_one, one_mul] at h2
  rw [h1, h2]
  have hζpow : (ZMod.stdAddChar (1 : ZMod (q ^ i))) ^ (q ^ i)
      = 1 := (stdAddChar_one_primitive72B2 hq.pos).pow_eq_one
  have := pow_mod66 hζpow 1 x.1.val
  simpa using this.symm

/-- 纯 r 频率消失 ⇒ r 轴纯零。 -/
theorem pureZero_snd_of_fourier72B2 (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {j : ℕ}
    (hj2 : j ≤ 2)
    (h : fourierH70 A
      (0, ((r ^ (2 - j) : ℕ) : ZMod (r ^ 2))) = 0) :
    CRTBox.PureZero (A.image embedH70) 1 j := by
  classical
  rw [CRTBox.pureZero_iff]
  show ∑ y ∈ A.image embedH70, ZMod.stdAddChar
      (((CRTBox.equiv q r 2 2 2 0 y 1).val : ℕ) :
        ZMod (r ^ j)) = 0
  rw [Finset.sum_image (fun x _ y _ hxy => embedH70_injective hxy)]
  rw [← h]
  unfold fourierH70
  apply Finset.sum_congr rfl
  intro x _
  show ZMod.stdAddChar ((x.2.val : ℕ) : ZMod (r ^ j))
    = CRTBridge.productChar₂ x
        (0, ((r ^ (2 - j) : ℕ) : ZMod (r ^ 2)))
  unfold CRTBridge.productChar₂
  simp only [Prod.fst, Prod.snd, mul_zero,
    AddChar.map_zero_eq_one, one_mul]
  have h1 : ZMod.stdAddChar ((x.2.val : ℕ) : ZMod (r ^ j))
      = (ZMod.stdAddChar (1 : ZMod (r ^ j))) ^ x.2.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp
  have h2 := stdAddChar_mul_pow72B2 hr.pos hj2 x.2 1
  simp only [mul_one, one_mul] at h2
  rw [h1, h2]
  have hηpow : (ZMod.stdAddChar (1 : ZMod (r ^ j))) ^ (r ^ j)
      = 1 := (stdAddChar_one_primitive72B2 hr.pos).pow_eq_one
  have := pow_mod66 hηpow 1 x.2.val
  simpa using this.symm

/-- **推论**：`μ i j > 0`、`(i,j) ≠ (0,0)` ⇒ 每 member
至少一侧纯 mark 对应 `i` 或 `j`（`i=0` 时 `j` 侧、
`j=0` 时 `i` 侧、混合用整数线引理）。 -/
theorem pure_mark_of_mu_pos72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam)
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2)
    (hmu : 0 < mu71 (radial71 m) i j)
    (hne : ¬ (i = 0 ∧ j = 0)) :
    (i ≠ 0 ∧ i ∈ sel65 (A.image embedH70) 0)
      ∨ (j ≠ 0 ∧ j ∈ sel65 (A.image embedH70) 1) := by
  have hcard : A.card = q * r := (h.2.2.2 A hA).1
  have hvan : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ i →
      addOrderOf ξ.2 = r ^ j → fourierH70 A ξ = 0 :=
    fun ξ h1 h2 => fourierH70_eq_zero_of_mu_pos72B2 hq hr hqr
      h hA hi hj hmu hne h1 h2
  rcases Nat.eq_zero_or_pos i with hi0 | hi1
  · -- i = 0：j 侧纯频率
    right
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj1
      · exact absurd ⟨hi0, hj0⟩ hne
      · exact hj1
    refine ⟨by omega, ?_⟩
    apply (pureZero_snd_iff72 hj1 hj).mp
    apply pureZero_snd_of_fourier72B2 hr hj
    apply hvan
    · rw [hi0]
      simp
    · exact addOrderOf_pow_cast71 hr hj
  · rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · left
      refine ⟨by omega, ?_⟩
      apply (pureZero_fst_iff72 hi1 hi).mp
      apply pureZero_fst_of_fourier72B2 hq hi
      apply hvan
      · exact addOrderOf_pow_cast71 hq hi
      · rw [hj0]
        simp
    · rcases pure_mark_of_mixed_zero72B2 hq hr hqr hcard
          hi1 hi hj1 hj hvan with hmark | hmark
      · exact Or.inl ⟨by omega, hmark⟩
      · exact Or.inr ⟨by omega, hmark⟩



/-! ## §6 orientation dichotomy（batch73 B 线续接） -/

/-- **orientation dichotomy**（整数线引理的计数形）：
`|A| = q*r`、一切阶 `(q^(i+1), r^(j+1))` 频率消失
（`i,j ≤ 1`）⇒ 全 q-lines（每盒内 cnt 与 q tag 无关、
条件于 q lower prefix 与 r prefix through `j+1`）或
全 r-lines（对称）。与 `integer_line72B2` 同一 additive
表 + `r*U+q*V=q*r` 论证，结论保留计数等式供 T1/T2
消费（纸面 §1 orientation）。 -/
theorem orientation_dichotomy72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card = q * r) {i j : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1)
    (hvan : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
      addOrderOf ξ.1 = q ^ (i + 1) →
      addOrderOf ξ.2 = r ^ (j + 1) → fourierH70 A ξ = 0) :
    (∀ (α : Fin (q ^ i)) (s s' : Fin q) (β : Fin (r ^ j))
        (t : Fin r),
      cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
          (boxCoord72B2 hr.pos β t)
        = cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s')
            (boxCoord72B2 hr.pos β t))
    ∨ (∀ (α : Fin (q ^ i)) (s : Fin q) (β : Fin (r ^ j))
        (t t' : Fin r),
      cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
          (boxCoord72B2 hr.pos β t)
        = cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t')) := by
  classical
  have hex : ∀ (α : Fin (q ^ i)) (β : Fin (r ^ j)),
      ∃ f : Fin q → ℕ, ∃ g : Fin r → ℕ, ∀ s t,
        cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t) = f s + g t := by
    intro α β
    apply additive_nat_table72B2
    intro s s' t t'
    exact cnt_contrast72B2 hq hr hi hj hvan
      (by rw [boxCoord_mod72B2, boxCoord_mod72B2])
      (by rw [boxCoord_mod72B2, boxCoord_mod72B2])
  choose F G hFG using hex
  have htotal : q * r
      = ∑ α, ∑ s, ∑ β, ∑ t,
          cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t) := by
    rw [← hcard, ← cnt_sum72B2 hq hr A (i + 1) (j + 1)]
    rw [← Equiv.sum_comp (boxEquiv72B2 hq.pos).symm
      (fun a => ∑ b, cnt72B2 A (i + 1) (j + 1) a b),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro s _
    exact sum_cnt_snd_box72B2 hr A i j _
  have hsum : (∑ α, ∑ s, ∑ β, ∑ t,
        cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
          (boxCoord72B2 hr.pos β t))
      = r * (∑ α, ∑ s, ∑ β, F α β s)
        + q * (∑ α, ∑ β, ∑ t, G α β t) := by
    calc (∑ α, ∑ s, ∑ β, ∑ t,
          cnt72B2 A (i + 1) (j + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t))
        = ∑ α, ∑ s, ∑ β, ∑ t, (F α β s + G α β t) :=
        Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl
          (fun s _ => Finset.sum_congr rfl (fun β _ =>
            Finset.sum_congr rfl (fun t _ => hFG α β s t))))
      _ = r * (∑ α, ∑ s, ∑ β, F α β s)
          + q * (∑ α, ∑ β, ∑ t, G α β t) := by
        rw [show (∑ α, ∑ s, ∑ β, ∑ t, (F α β s + G α β t))
            = (∑ α, ∑ s, ∑ β, ∑ t : Fin r, F α β s)
              + ∑ α, ∑ s : Fin q, ∑ β, ∑ t, G α β t from by
          simp only [Finset.sum_add_distrib]]
        have h1 : (∑ α, ∑ s, ∑ β, ∑ t : Fin r, F α β s)
            = r * (∑ α, ∑ s, ∑ β, F α β s) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro β _
          simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        have h2 : (∑ α, ∑ s : Fin q, ∑ β, ∑ t, G α β t)
            = q * (∑ α, ∑ β, ∑ t, G α β t) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro β _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        rw [h1, h2]
  have horient : r * (∑ α, ∑ s, ∑ β, F α β s)
      + q * (∑ α, ∑ β, ∑ t, G α β t) = q * r := by
    rw [← hsum, ← htotal]
  rcases orientation72B2 hq hr hqr horient with hU | hV
  · left
    have hF : ∀ α s β, F α β s = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun α _ => Nat.zero_le _)).mp hU
      intro α s β
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun s _ => Nat.zero_le _)).mp (h1 α (Finset.mem_univ α))
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun β _ => Nat.zero_le _)).mp (h2 s (Finset.mem_univ s))
      exact h3 β (Finset.mem_univ β)
    intro α s s' β t
    rw [hFG α β s t, hFG α β s' t, hF α s β, hF α s' β]
  · right
    have hG : ∀ α β t, G α β t = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun α _ => Nat.zero_le _)).mp hV
      intro α β t
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun β _ => Nat.zero_le _)).mp (h1 α (Finset.mem_univ α))
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ => Nat.zero_le _)).mp (h2 β (Finset.mem_univ β))
      exact h3 t (Finset.mem_univ t)
    intro α s β t t'
    rw [hFG α β s t, hFG α β s t', hG α β t, hG α β t']

/-- **orientation（层级 + μ>0 形）**：`μ i j > 0`、
`i,j ∈ {1,2}` ⇒ 全 q-lines 或全 r-lines 计数等式
（Bessel shell 零点 + dichotomy）。 -/
theorem orientation_of_mu_pos72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hmu : 0 < mu71 (radial71 m) i j) :
    (∀ (α : Fin (q ^ (i - 1))) (s s' : Fin q)
        (β : Fin (r ^ (j - 1))) (t : Fin r),
      cnt72B2 A (i - 1 + 1) (j - 1 + 1) (boxCoord72B2 hq.pos α s)
          (boxCoord72B2 hr.pos β t)
        = cnt72B2 A (i - 1 + 1) (j - 1 + 1) (boxCoord72B2 hq.pos α s')
            (boxCoord72B2 hr.pos β t))
    ∨ (∀ (α : Fin (q ^ (i - 1))) (s : Fin q)
        (β : Fin (r ^ (j - 1))) (t t' : Fin r),
      cnt72B2 A (i - 1 + 1) (j - 1 + 1) (boxCoord72B2 hq.pos α s)
          (boxCoord72B2 hr.pos β t)
        = cnt72B2 A (i - 1 + 1) (j - 1 + 1) (boxCoord72B2 hq.pos α s)
            (boxCoord72B2 hr.pos β t')) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact orientation_dichotomy72B2 hq hr hqr (h.2.2.2 A hA).1
    (by omega) (by omega)
    (fun ξ h1 h2 => fourierH70_eq_zero_of_mu_pos72B2 hq hr hqr
      h hA (by omega) (by omega) hmu (by omega) h1 h2)


/-! ## 回归例（真调用主定理） -/

/-- 回归：`q=2, r=3`，`A = {0,1}×{0,1,2} ⊆ ZMod 4 × ZMod 9`
（`|A| = 6 = q*r`），阶 `(2,3)` 混合频率消失假设下真调用
`pure_mark_of_mixed_zero72B2` 得纯 mark 至少一侧；并真调用
`sel_card_le_one_fst72B2/snd72B2` 得每轴至多一 mark。 -/
theorem example72B2
    (hvan : ∀ ξ : ZMod (2 ^ 2) × ZMod (3 ^ 2),
      addOrderOf ξ.1 = 2 ^ 1 → addOrderOf ξ.2 = 3 ^ 1 →
      fourierH70 (({0, 1} : Finset (ZMod (2 ^ 2)))
        ×ˢ ({0, 1, 2} : Finset (ZMod (3 ^ 2)))) ξ = 0) :
    (1 ∈ sel65 ((({0, 1} : Finset (ZMod (2 ^ 2)))
        ×ˢ ({0, 1, 2} : Finset (ZMod (3 ^ 2)))).image
        embedH70) 0
      ∨ 1 ∈ sel65 ((({0, 1} : Finset (ZMod (2 ^ 2)))
        ×ˢ ({0, 1, 2} : Finset (ZMod (3 ^ 2)))).image
        embedH70) 1)
    ∧ (sel65 ((({0, 1} : Finset (ZMod (2 ^ 2)))
        ×ˢ ({0, 1, 2} : Finset (ZMod (3 ^ 2)))).image
        embedH70) 0).card ≤ 1
    ∧ (sel65 ((({0, 1} : Finset (ZMod (2 ^ 2)))
        ×ˢ ({0, 1, 2} : Finset (ZMod (3 ^ 2)))).image
        embedH70) 1).card ≤ 1 := by
  have hcard : (({0, 1} : Finset (ZMod (2 ^ 2)))
      ×ˢ ({0, 1, 2} : Finset (ZMod (3 ^ 2)))).card = 2 * 3 := by
    decide
  exact ⟨pure_mark_of_mixed_zero72B2 (by norm_num) (by norm_num)
      (by norm_num) hcard (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hvan,
    sel_card_le_one_fst72B2 (by norm_num) (by norm_num)
      (by norm_num) hcard,
    sel_card_le_one_snd72B2 (by norm_num) (by norm_num)
      (by norm_num) hcard⟩

/-- 回归：径向化 + shell 质量 + Bessel + 推论真调用
（任意 `q r m Fam A i j`，假设显式）。 -/
theorem example_radial72B2 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (h : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam)
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2)
    (hmu : 0 < mu71 (radial71 m) i j)
    (hne : ¬ (i = 0 ∧ j = 0)) :
    WeightedFamily71 (radial71 m) (q * r) Fam
      ∧ mu71 (radial71 m) 0 0 = 1
      ∧ (∑ i' ∈ Finset.range 3, ∑ j' ∈ Finset.range 3,
          mu71 (radial71 m) i' j') = ((q * r : ℕ) : ℚ)
      ∧ mu71 (radial71 m) i j
          ≤ Nat.totient (q ^ i) * Nat.totient (r ^ j)
      ∧ ((i ≠ 0 ∧ i ∈ sel65 (A.image embedH70) 0)
          ∨ (j ≠ 0 ∧ j ∈ sel65 (A.image embedH70) 1)) :=
  ⟨radial_family72B2 hq hr hqr h,
    mu_zero_zero72B2 h.2.1,
    mu_total72B2 hq hr h.2.2.1,
    mu_le72B2 hq hr hqr h hA hi hj,
    pure_mark_of_mu_pos72B2 hq hr hqr h hA hi hj hmu hne⟩

end PaqBRC.SquareBatch72B2

#check @PaqBRC.SquareBatch72B2.radial_family72B2
#check @PaqBRC.SquareBatch72B2.mu_nonneg72B2
#check @PaqBRC.SquareBatch72B2.mu_zero_zero72B2
#check @PaqBRC.SquareBatch72B2.mu_total72B2
#check @PaqBRC.SquareBatch72B2.mu_le72B2
#check @PaqBRC.SquareBatch72B2.fourierH70_eq_zero_of_mu_pos72B2
#check @PaqBRC.SquareBatch72B2.integer_line72B2
#check @PaqBRC.SquareBatch72B2.pure_mark_of_mixed_zero72B2
#check @PaqBRC.SquareBatch72B2.sel_card_le_one_fst72B2
#check @PaqBRC.SquareBatch72B2.sel_card_le_one_snd72B2
#check @PaqBRC.SquareBatch72B2.pure_mark_of_mu_pos72B2
#check @PaqBRC.SquareBatch72B2.example72B2
#check @PaqBRC.SquareBatch72B2.example_radial72B2
#check @PaqBRC.SquareBatch72B2.orientation_dichotomy72B2
#check @PaqBRC.SquareBatch72B2.orientation_of_mu_pos72B2

#print axioms PaqBRC.SquareBatch72B2.radial_family72B2
#print axioms PaqBRC.SquareBatch72B2.mu_total72B2
#print axioms PaqBRC.SquareBatch72B2.mu_le72B2
#print axioms PaqBRC.SquareBatch72B2.fourierH70_eq_zero_of_mu_pos72B2
#print axioms PaqBRC.SquareBatch72B2.integer_line72B2
#print axioms PaqBRC.SquareBatch72B2.pure_mark_of_mixed_zero72B2
#print axioms PaqBRC.SquareBatch72B2.sel_card_le_one_fst72B2
#print axioms PaqBRC.SquareBatch72B2.sel_card_le_one_snd72B2
#print axioms PaqBRC.SquareBatch72B2.pure_mark_of_mu_pos72B2
#print axioms PaqBRC.SquareBatch72B2.example72B2
#print axioms PaqBRC.SquareBatch72B2.example_radial72B2
#print axioms PaqBRC.SquareBatch72B2.orientation_dichotomy72B2
#print axioms PaqBRC.SquareBatch72B2.orientation_of_mu_pos72B2
