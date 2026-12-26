module

public import PaqBRC.SquareBatch78B1
public import PaqBRC.SquareBatch5A

@[expose] public section

/-!
# 三平方 batch79 线 B2：full `L = p*q` 的 Y 补集 Fourier 非零

root paper `coordination/papers/batch79-root-hpq-final-packing.md`
§1+§4 本体（`E = p < F = q`，`D = r` 任意序含 2，不假设
`p < r`、不用 norm 机器、不用不同 `r` 根）：

* full + `L = p*q` 的实际输入形：每个低位立方
  `cube X a b c`（`a < p, b < q, c < r`）非空——即低支撑
  `S × C_r` 且 `S` 全低位 `H`。78B1
  `oneTypePQ_cubes_full78` 给每立方恰 `p` 点、顶 P/Q 单射、
  顶 R 常数（`z(a,b,c) < r`，即 `z ∈ ZMod r` 的代表元）。
* Y 补集候选 `C = {(0, f, d) : f < q, d < r}`（字面低位）。
  碰撞 `y + c = y' + c'`（`c ≠ c'`）给 `X` 上 Gram 为零，
  相对提取（`gram_filter_lowQ/lowR`）到固定低位片：
  - 只 `f` 变：片内 `p²r` 项 `ζ_q` 幂和为零 ⇒ `q ∣ p²r`，矛盾；
  - 只 `d` 变：片内 `p²q` 项 ⇒ `r ∣ p²q`，矛盾；
  - 两者都变：固定 `(f₀,d₀)` 片的整数表
    `M(j,k) = #{x : topQ = j, topR = k}` 混合矩为零 ⇒
    字面表 additive（§1，缩放单位指数版）；列总和
    `= p * c_k`（`c_k = #{u < p : z(u,f₀,d₀) = k}`，
    `∑ c_k = p`），行差常数整数 ⇒ `q ∣ p*(c_k - c_k')`
    ⇒ `q ∣ c_k - c_k'`（`q ∤ p`）；`|c_k - c_k'| ≤ p < q`
    ⇒ 全 `c_k` 相等 ⇒ `r ∣ p`，矛盾。
  故 `Y + C` 单射，基数 `|Y| * q * r = p²q²r²` 填满，
  `TilesG Y`。
* X 侧同批接上：补集 `{(0, q*j, r*k)}` 碰撞直接定同立方
  + 顶 P 单射，`TilesG X`。

无 sorry/自定义公理/新 supply Prop；不改旧签名、不改根、
不改仓库。边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch79B2

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 字面表 additive（缩放单位指数版） -/

/-- **整数/有理表 additive**（root §1，`6A`
`additive_of_mixed_moment_eq_zero` 的缩放版）：有理表
`W` 在单位指数 `(s,t)`（`q ∤ s`、`r ∤ t`）的混合矩
为零 ⇒ `W j k = A j + B k`。两次相对系数相等：
先 `q` 方向（系数在 `ℚ(ζ_r)`），再 `r` 方向差函数
恒定（系数有理）。 -/
theorem additive_of_scaled_mixed_moment79 (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) {W : ℕ → ℕ → ℚ}
    {s t : ℕ} (hs : ¬ q ∣ s) (ht : ¬ r ∣ t)
    (hW : ∑ j ∈ range q, ∑ k ∈ range r, (W j k : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ j *
        (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ k = 0) :
    ∃ A : ℕ → ℚ, ∃ B : ℕ → ℚ,
      ∀ j < q, ∀ k < r, W j k = A j + B k := by
  classical
  set C : ℕ → ℂ := fun j => ∑ k ∈ range r, (W j k : ℂ) *
    (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ k with hCdef
  have hCmem : ∀ j < q, C j ∈ IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
    intro j _
    apply sum_mem
    intro k _
    apply mul_mem
    · have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ)) (W j k)
      simpa using h
    · rw [← pow_mul]
      exact zeta_pow_mem_adjoin (dvd_refl r) _
  have hCsum : ∑ j ∈ range q,
      (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ j * C j = 0 := by
    rw [← hW]
    apply Finset.sum_congr rfl
    intro j _
    rw [hCdef]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hCeq : ∀ j < q, C j = C 0 := by
    intro j hj
    exact coeff_eq_of_prime_sum hq
      ((Nat.coprime_primes hq hr).mpr hqr) C hCmem s hs
      hCsum hj hq.pos
  refine ⟨fun j => W j 0, fun k => W 0 k - W 0 0,
    fun j hj k hk => ?_⟩
  have hDsum : ∑ k' ∈ range r,
      (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ k' *
        ((W j k' - W 0 k' : ℚ) : ℂ) = 0 := by
    have h1 : C j = C 0 := hCeq j hj
    rw [hCdef] at h1
    simp only [] at h1
    have h2 : (∑ k' ∈ range r, (W j k' : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ k') -
        (∑ k' ∈ range r, (W 0 k' : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ k') = 0 :=
      sub_eq_zero.mpr h1
    rw [← Finset.sum_sub_distrib] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro k' _
    push_cast
    ring
  have hDmem : ∀ k' < r, ((W j k' - W 0 k' : ℚ) : ℂ) ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod 1)} : Set ℂ) := by
    intro k' _
    have h := IntermediateField.algebraMap_mem
      (IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod 1)} : Set ℂ))
      (W j k' - W 0 k')
    simpa using h
  have hDeq := coeff_eq_of_prime_sum hr
    (Nat.coprime_one_right r)
    (fun k' => ((W j k' - W 0 k' : ℚ) : ℂ)) hDmem t ht
    hDsum hk hr.pos
  have hDeqQ : W j k - W 0 k = W j 0 - W 0 0 := by
    exact_mod_cast hDeq
  linarith

/-! ## §2 Gram 相位分解与素数根计数 -/

theorem productChar_comm79 (x y : Sq p q r) :
    productChar x y = productChar y x := by
  simp only [productChar, mul_comm]

/-- Gram = 差的 Fourier 和：`∑_{x∈S} χ(y'-y, x)`。 -/
theorem gram_eq_sum_sub79 (S : Finset (Sq p q r))
    (y y' : Sq p q r) :
    Selector.gram productChar S y y' =
      ∑ x ∈ S, productChar (y' - y) x := by
  unfold Selector.gram
  apply Finset.sum_congr rfl
  intro x _
  rw [productChar_comm79 x y, productChar_comm79 x y']
  exact star_productChar_mul y y' x

/-- `ℓ * w` 的低位为零（`w : ZMod (ℓ^2)`）。 -/
theorem val_mul_mod_eq_zero79 {ℓ : ℕ} [NeZero ℓ]
    (w : ZMod (ℓ ^ 2)) :
    ((ℓ : ZMod (ℓ ^ 2)) * w).val % ℓ = 0 := by
  have h : (ℓ : ZMod (ℓ ^ 2)) * w =
      ((ℓ * w.val : ℕ) : ZMod (ℓ ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w]
    rw [← Nat.cast_mul]
  rw [h, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (dvd_pow_self ℓ (by norm_num : (2:ℕ) ≠ 0))]
  exact Nat.mul_mod_right ℓ w.val

/-- 低位相同 ⇒ 差的低位为零。 -/
theorem sub_val_mod_eq_zero_of_low_eq79 {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)} (h : u.val % ℓ = v.val % ℓ) :
    (v - u).val % ℓ = 0 := by
  have hu : u = ((u.val % ℓ : ℕ) : ZMod (ℓ ^ 2)) +
      (ℓ : ZMod (ℓ ^ 2)) * ((u.val / ℓ : ℕ) : ZMod (ℓ ^ 2)) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    exact (ZMod.natCast_zmod_val u).symm
  have hv : v = ((v.val % ℓ : ℕ) : ZMod (ℓ ^ 2)) +
      (ℓ : ZMod (ℓ ^ 2)) * ((v.val / ℓ : ℕ) : ZMod (ℓ ^ 2)) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    exact (ZMod.natCast_zmod_val v).symm
  have hdiff : v - u = (ℓ : ZMod (ℓ ^ 2)) *
      (((v.val / ℓ : ℕ) : ZMod (ℓ ^ 2)) -
        ((u.val / ℓ : ℕ) : ZMod (ℓ ^ 2))) := by
    conv_lhs => rw [hu, hv, ← h]
    ring
  rw [hdiff]
  exact val_mul_mod_eq_zero79 _

/-- 字面低位差 `↑f - ↑f'`（`f, f' < ℓ`，`f ≠ f'`）的
低位非零。 -/
theorem sub_cast_val_mod_ne_zero79 {ℓ f f' : ℕ} [NeZero ℓ]
    (hf : f < ℓ) (hf' : f' < ℓ) (hne : f ≠ f') :
    (((f : ℕ) : ZMod (ℓ ^ 2)) -
      ((f' : ℕ) : ZMod (ℓ ^ 2))).val % ℓ ≠ 0 := by
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  rcases lt_or_gt_of_ne hne with h | h
  · -- f < f'：差 = -(↑(f' - f))，val = ℓ^2 - (f' - f)
    have h1 : ((f : ℕ) : ZMod (ℓ ^ 2)) -
        ((f' : ℕ) : ZMod (ℓ ^ 2)) =
        -(((f' - f : ℕ) : ZMod (ℓ ^ 2))) := by
      have hcast : ((f' : ℕ) : ZMod (ℓ ^ 2)) =
          ((f : ℕ) : ZMod (ℓ ^ 2)) +
            ((f' - f : ℕ) : ZMod (ℓ ^ 2)) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' h.le]
      rw [hcast]
      ring
    have hlt : f' - f < ℓ ^ 2 := by
      have : f' - f < ℓ := by omega
      nlinarith [this, hℓ]
    have hpos : 0 < f' - f := by omega
    have hneg : -(((f' - f : ℕ) : ZMod (ℓ ^ 2))) =
        ((ℓ ^ 2 - (f' - f) : ℕ) : ZMod (ℓ ^ 2)) := by
      have hcast : ((ℓ ^ 2 : ℕ) : ZMod (ℓ ^ 2)) =
          ((f' - f : ℕ) : ZMod (ℓ ^ 2)) +
            ((ℓ ^ 2 - (f' - f) : ℕ) : ZMod (ℓ ^ 2)) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hlt.le]
      have hzero : ((ℓ ^ 2 : ℕ) : ZMod (ℓ ^ 2)) = 0 := by
        simp
      rw [hzero] at hcast
      exact (eq_neg_of_add_eq_zero_right hcast.symm).symm
    rw [h1, hneg,
      ZMod.val_natCast_of_lt (by omega : ℓ ^ 2 - (f' - f) < ℓ ^ 2)]
    intro hmod
    have hdvd : ℓ ∣ ℓ ^ 2 - (f' - f) :=
      Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : ℓ ∣ ℓ ^ 2 := by
      rw [pow_two]; exact Dvd.intro ℓ rfl
    have hdvd3 : ℓ ∣ f' - f := by
      have h := Nat.dvd_sub hdvd2 hdvd
      rwa [Nat.sub_sub_self hlt.le] at h
    have hle := Nat.le_of_dvd hpos hdvd3
    omega
  · -- f' < f：差 = ↑(f - f')
    have h1 : ((f : ℕ) : ZMod (ℓ ^ 2)) -
        ((f' : ℕ) : ZMod (ℓ ^ 2)) =
        ((f - f' : ℕ) : ZMod (ℓ ^ 2)) := by
      have hcast : ((f : ℕ) : ZMod (ℓ ^ 2)) =
          ((f' : ℕ) : ZMod (ℓ ^ 2)) +
            ((f - f' : ℕ) : ZMod (ℓ ^ 2)) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' h.le]
      rw [hcast]
      ring
    have hlt : f - f' < ℓ ^ 2 := by
      have : f - f' < ℓ := by omega
      nlinarith [this, hℓ]
    rw [h1, ZMod.val_natCast_of_lt hlt,
      Nat.mod_eq_of_lt (by omega : f - f' < ℓ)]
    omega

/-- **素数根计数整除**：`∑_{x∈S} (ζ_ℓ^s)^{f x} = 0`
（`ℓ ∤ s`，`f x < ℓ`）⇒ `ℓ ∣ |S|`。系数全等
（`coeff_eq_of_prime_sum`，`H = 1`）。 -/
theorem prime_dvd_card_of_sum_pow_eq_zero79 {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ S, f x < ℓ) {s : ℕ} (hs : ¬ ℓ ∣ s)
    (hz : ∑ x ∈ S, (ZMod.stdAddChar (1 : ZMod ℓ) ^ s) ^ f x =
      0) :
    ℓ ∣ S.card := by
  classical
  set C : ℕ → ℂ := fun j =>
    ((S.filter fun x => f x = j).card : ℂ) with hCdef
  have hgroup : ∑ x ∈ S,
        (ZMod.stdAddChar (1 : ZMod ℓ) ^ s) ^ f x =
      ∑ j ∈ range ℓ,
        (ZMod.stdAddChar (1 : ZMod ℓ) ^ s) ^ j * C j := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range ℓ)
      (g := f)
      (f := fun x => (ZMod.stdAddChar (1 : ZMod ℓ) ^ s) ^ f x)
      (fun x hx => mem_range.mpr (hf x hx))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hCdef]
    simp only []
    rw [Finset.sum_congr rfl (g := fun _ =>
      (ZMod.stdAddChar (1 : ZMod ℓ) ^ s) ^ j)
      (fun x hx => by rw [(mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hCeq : ∀ j < ℓ, C j = C 0 := by
    intro j hj
    apply coeff_eq_of_prime_sum hℓ (Nat.coprime_one_right ℓ)
      C _ s hs _ hj hℓ.pos
    · intro i _
      rw [hCdef]
      exact natCast_mem_adjoin _
    · rw [← hgroup]; exact hz
  have hcard : S.card =
      ∑ j ∈ range ℓ, (S.filter fun x => f x = j).card := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := range ℓ)
      (f := f) (fun x hx => mem_range.mpr (hf x hx))]
  refine ⟨(S.filter fun x => f x = 0).card, ?_⟩
  rw [hcard]
  have hconst : ∀ j ∈ range ℓ,
      (S.filter fun x => f x = j).card =
        (S.filter fun x => f x = 0).card := by
    intro j hj
    have h := hCeq j (mem_range.mp hj)
    rw [hCdef] at h
    simp only [] at h
    exact_mod_cast h
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    card_range, smul_eq_mul]


/-! ## §3 补集候选与基数 -/

/-- Y 补集候选（root §4 字面低位）：
`C = {(0, f, d) : f < q, d < r}`。 -/
def compY79 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Finset (Sq p q r) :=
  (range q ×ˢ range r).image fun fd =>
    (0, ((fd.1 : ℕ) : ZMod (q ^ 2)),
      ((fd.2 : ℕ) : ZMod (r ^ 2)))

/-- X 补集候选（root §3，`L = p*q` 时 `C_S` 单点）：
`{(0, q*j, r*k) : j < q, k < r}`（自由 F/D 顶位）。 -/
def compX79 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Finset (Sq p q r) :=
  (range q ×ˢ range r).image fun jk =>
    (0, ((q * jk.1 : ℕ) : ZMod (q ^ 2)),
      ((r * jk.2 : ℕ) : ZMod (r ^ 2)))

theorem card_compY79 (hq : 0 < q) (hr : 0 < r) :
    (compY79 p q r).card = q * r := by
  classical
  unfold compY79
  rw [card_image_of_injOn, card_product, card_range, card_range]
  intro fd hfd fd' hfd' h
  simp only [Finset.mem_coe, mem_product, mem_range] at hfd hfd'
  have hQ : ((fd.1 : ℕ) : ZMod (q ^ 2)) =
      ((fd'.1 : ℕ) : ZMod (q ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.1) h
  have hR : ((fd.2 : ℕ) : ZMod (r ^ 2)) =
      ((fd'.2 : ℕ) : ZMod (r ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.2) h
  have h1 : fd.1 = fd'.1 := by
    have hv := congrArg ZMod.val hQ
    rw [ZMod.val_natCast_of_lt (by nlinarith [hfd.1, hq]),
      ZMod.val_natCast_of_lt (by nlinarith [hfd'.1, hq])] at hv
    exact hv
  have h2 : fd.2 = fd'.2 := by
    have hv := congrArg ZMod.val hR
    rw [ZMod.val_natCast_of_lt (by nlinarith [hfd.2, hr]),
      ZMod.val_natCast_of_lt (by nlinarith [hfd'.2, hr])] at hv
    exact hv
  exact Prod.ext h1 h2

theorem card_compX79 (hq : 0 < q) (hr : 0 < r) :
    (compX79 p q r).card = q * r := by
  classical
  unfold compX79
  rw [card_image_of_injOn, card_product, card_range, card_range]
  intro jk hjk jk' hjk' h
  simp only [Finset.mem_coe, mem_product, mem_range] at hjk hjk'
  have hQ : ((q * jk.1 : ℕ) : ZMod (q ^ 2)) =
      ((q * jk'.1 : ℕ) : ZMod (q ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.1) h
  have hR : ((r * jk.2 : ℕ) : ZMod (r ^ 2)) =
      ((r * jk'.2 : ℕ) : ZMod (r ^ 2)) :=
    congrArg (fun z : Sq p q r => z.2.2) h
  have h1 : jk.1 = jk'.1 := by
    have hv := congrArg ZMod.val hQ
    rw [ZMod.val_natCast_of_lt (by nlinarith [hjk.1, hq]),
      ZMod.val_natCast_of_lt (by nlinarith [hjk'.1, hq])] at hv
    exact Nat.eq_of_mul_eq_mul_left hq hv
  have h2 : jk.2 = jk'.2 := by
    have hv := congrArg ZMod.val hR
    rw [ZMod.val_natCast_of_lt (by nlinarith [hjk.2, hr]),
      ZMod.val_natCast_of_lt (by nlinarith [hjk'.2, hr])] at hv
    exact Nat.eq_of_mul_eq_mul_left hr hv
  exact Prod.ext h1 h2

/-- 差的低位为零 ⇒ 低位相同。 -/
theorem low_eq_of_sub_val_mod_eq_zero79 {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)} (h : (v - u).val % ℓ = 0) :
    u.val % ℓ = v.val % ℓ := by
  have hv : v = (v - u) + u := (sub_add_cancel v u).symm
  conv_rhs => rw [hv]
  rw [ZMod.val_add,
    Nat.mod_mod_of_dvd _ (dvd_pow_self ℓ (by norm_num : (2:ℕ) ≠ 0)),
    Nat.add_mod, h, zero_add, Nat.mod_mod]

/-- 加顶位移 `↑(ℓ*j)` 不改变低位。 -/
theorem val_add_mul_mod79 {ℓ : ℕ} [NeZero ℓ]
    (w : ZMod (ℓ ^ 2)) (j : ℕ) :
    (w + ((ℓ * j : ℕ) : ZMod (ℓ ^ 2))).val % ℓ =
      w.val % ℓ := by
  refine (low_eq_of_sub_val_mod_eq_zero79
    (u := w) (v := w + ((ℓ * j : ℕ) : ZMod (ℓ ^ 2))) ?_).symm
  have h : w + ((ℓ * j : ℕ) : ZMod (ℓ ^ 2)) - w =
      (ℓ : ZMod (ℓ ^ 2)) * ((j : ℕ) : ZMod (ℓ ^ 2)) := by
    rw [add_sub_cancel_left, ← Nat.cast_mul]
  rw [h]
  exact val_mul_mod_eq_zero79 _

/-! ## §4 固定低位片的相位和（相对提取后） -/

theorem sum_topQ_pow_eq_zero79 {X : Finset (Sq p q r)}
    {y y' : Sq p q r} (hP : y.1 = y'.1) (hR : y.2.2 = y'.2.2)
    (hgram : Selector.gram productChar
      (X.filter fun x => lowQ x = 0) y y' = 0) :
    ∑ x ∈ X.filter (fun x => lowQ x = 0),
      (ZMod.stdAddChar (1 : ZMod q) ^
        ((y'.2.1 - y.2.1).val % q)) ^ topQ x = 0 := by
  rw [gram_eq_sum_sub79] at hgram
  rw [← hgram]
  apply Finset.sum_congr rfl
  intro x hx
  have hlow : lowQ x = 0 := (mem_filter.mp hx).2
  unfold productChar
  simp only [Prod.fst_sub, Prod.snd_sub, ← hP, ← hR,
    sub_self, zero_mul]
  rw [stdAddChar_mul_cube (y'.2.1 - y.2.1) x.2.1 hlow]
  simp [topQ]

theorem sum_topR_pow_eq_zero79 {X : Finset (Sq p q r)}
    {y y' : Sq p q r} (hP : y.1 = y'.1) (hQ : y.2.1 = y'.2.1)
    (hgram : Selector.gram productChar
      (X.filter fun x => lowR x = 0) y y' = 0) :
    ∑ x ∈ X.filter (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod r) ^
        ((y'.2.2 - y.2.2).val % r)) ^ topR x = 0 := by
  rw [gram_eq_sum_sub79] at hgram
  rw [← hgram]
  apply Finset.sum_congr rfl
  intro x hx
  have hlow : lowR x = 0 := (mem_filter.mp hx).2
  unfold productChar
  simp only [Prod.fst_sub, Prod.snd_sub, ← hP, ← hQ,
    sub_self, zero_mul]
  rw [stdAddChar_mul_cube (y'.2.2 - y.2.2) x.2.2 hlow]
  simp [topR]

theorem sum_mixed_pow_eq_zero79 {X : Finset (Sq p q r)}
    {y y' : Sq p q r} (hP : y.1 = y'.1)
    (hgram : Selector.gram productChar
      ((X.filter fun x => lowQ x = 0).filter
        fun x => lowR x = 0) y y' = 0) :
    ∑ x ∈ (X.filter (fun x => lowQ x = 0)).filter
        (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod q) ^
          ((y'.2.1 - y.2.1).val % q)) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^
          ((y'.2.2 - y.2.2).val % r)) ^ topR x = 0 := by
  rw [gram_eq_sum_sub79] at hgram
  rw [← hgram]
  apply Finset.sum_congr rfl
  intro x hx
  have hlowQ : lowQ x = 0 :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have hlowR : lowR x = 0 := (mem_filter.mp hx).2
  unfold productChar
  simp only [Prod.fst_sub, Prod.snd_sub, ← hP,
    sub_self, zero_mul]
  rw [stdAddChar_mul_cube (y'.2.1 - y.2.1) x.2.1 hlowQ,
    stdAddChar_mul_cube (y'.2.2 - y.2.2) x.2.2 hlowR]
  simp [topQ, topR]

/-! ## §5 立方/片基数（每立方恰 `p` 点时） -/

theorem card_X79 {X : Finset (Sq p q r)}
    (hcard : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card = p) :
    X.card = p ^ 2 * q * r := by
  rw [SquareBatch6C.card_eq_sum_cube]
  have h1 : ∀ a ∈ range p,
      (∑ b ∈ range q, ∑ c ∈ range r, (cube X a b c).card) =
        q * (r * p) := by
    intro a ha
    rw [Finset.sum_congr rfl (g := fun _ => r * p)
      (fun b hb => by
        rw [Finset.sum_congr rfl (g := fun _ => p)
          (fun c hc => hcard a (mem_range.mp ha) b
            (mem_range.mp hb) c (mem_range.mp hc)),
          Finset.sum_const, card_range, smul_eq_mul]),
      Finset.sum_const, card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_range,
    smul_eq_mul]
  ring

theorem sliceQ_card79 {X : Finset (Sq p q r)} {b : ℕ}
    (hb : b < q)
    (hcard : ∀ a < p, ∀ b' < q, ∀ c < r,
      (cube X a b' c).card = p) :
    (X.filter fun x => lowQ x = b).card = p ^ 2 * r := by
  classical
  have h : (X.filter fun x => lowQ x = b).card =
      ∑ a ∈ range p, ∑ c ∈ range r, (cube X a b c).card := by
    rw [card_eq_sum_card_fiberwise
      (s := X.filter fun x => lowQ x = b)
      (t := range p ×ˢ range r)
      (f := fun x => (lowP x, lowR x))
      (fun x _ => mem_product.mpr
        ⟨mem_range.mpr (lowP_lt (NeZero.pos p) x),
          mem_range.mpr (lowR_lt (NeZero.pos r) x)⟩),
      sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    ext x
    simp only [cube, mem_filter, Prod.mk.injEq]
    tauto
  rw [h]
  have h1 : ∀ a ∈ range p,
      (∑ c ∈ range r, (cube X a b c).card) = r * p := by
    intro a ha
    rw [Finset.sum_congr rfl (g := fun _ => p)
      (fun c hc => hcard a (mem_range.mp ha) b hb c
        (mem_range.mp hc)),
      Finset.sum_const, card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_range,
    smul_eq_mul]
  ring

theorem sliceR_card79 {X : Finset (Sq p q r)} {c : ℕ}
    (hc : c < r)
    (hcard : ∀ a < p, ∀ b < q, ∀ c' < r,
      (cube X a b c').card = p) :
    (X.filter fun x => lowR x = c).card = p ^ 2 * q := by
  classical
  have h : (X.filter fun x => lowR x = c).card =
      ∑ a ∈ range p, ∑ b ∈ range q, (cube X a b c).card := by
    rw [card_eq_sum_card_fiberwise
      (s := X.filter fun x => lowR x = c)
      (t := range p ×ˢ range q)
      (f := fun x => (lowP x, lowQ x))
      (fun x _ => mem_product.mpr
        ⟨mem_range.mpr (lowP_lt (NeZero.pos p) x),
          mem_range.mpr (lowQ_lt (NeZero.pos q) x)⟩),
      sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    ext x
    simp only [cube, mem_filter, Prod.mk.injEq]
    tauto
  rw [h]
  have h1 : ∀ a ∈ range p,
      (∑ b ∈ range q, (cube X a b c).card) = q * p := by
    intro a ha
    rw [Finset.sum_congr rfl (g := fun _ => p)
      (fun b hb => hcard a (mem_range.mp ha) b
        (mem_range.mp hb) c hc),
      Finset.sum_const, card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_range,
    smul_eq_mul]
  ring

/-! ## §6 混合表整数 contrast（root §4 本体） -/

/-- **§4 整数障碍**：`lowQ = lowR = 0` 片上每立方
（`a < p`）恰 `p` 点、顶 R 常数 `z a < r`（即
`z ∈ ZMod r` 代表元；不假设 `p < r`），混合矩
（单位指数 `s, t`）为零 ⇒ `False`。

字面整数表 `M j k = #{x ∈ 片 : topQ = j, topR = k}`
additive（§1）；列总和 `∑_j M j k = p * c_k`，
`c_k = #{a < p : z a = k}`，`∑_k c_k = p`。行差
`M j k - M j 0` 与 `j` 无关的整数 ⇒
`q ∣ p * (c_k - c_0)` ⇒ `q ∣ c_k - c_0`（`q ∤ p`）；
`|c_k - c_0| ≤ p < q` ⇒ `c_k = c_0` 全等 ⇒
`r * c_0 = p`，与 `r` 素数、`r ≠ p` 矛盾。 -/
theorem mixed_contradiction79 {X : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq_lt : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcard : ∀ a < p, (cube X a 0 0).card = p)
    (hconstR : ∀ a < p, ∀ u ∈ cube X a 0 0,
      ∀ v ∈ cube X a 0 0, topR u = topR v)
    (hnonempty : ∀ a < p, (cube X a 0 0).Nonempty)
    {s t : ℕ} (hs : ¬ q ∣ s) (ht : ¬ r ∣ t)
    (hmixed : ∑ x ∈ (X.filter (fun x => lowQ x = 0)).filter
        (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ topR x = 0) :
    False := by
  classical
  -- 字面整数表 M
  set M : ℕ → ℕ → ℕ := fun j k =>
    (((X.filter (fun x => lowQ x = 0)).filter
      (fun x => lowR x = 0)).filter
      (fun x => topQ x = j ∧ topR x = k)).card with hMdef
  have hgroup : (∑ x ∈ (X.filter (fun x => lowQ x = 0)).filter
        (fun x => lowR x = 0),
      (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ topR x) =
      ∑ j ∈ range q, ∑ k ∈ range r, ((M j k : ℚ) : ℂ) *
        (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ j *
        (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ k := by
    rw [← sum_fiberwise_of_maps_to
      (s := (X.filter (fun x => lowQ x = 0)).filter
        (fun x => lowR x = 0))
      (t := range q ×ˢ range r)
      (g := fun x => (topQ x, topR x))
      (f := fun x => (ZMod.stdAddChar (1 : ZMod q) ^ s) ^
          topQ x *
        (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ topR x)
      (fun x _ => mem_product.mpr
        ⟨mem_range.mpr (topQ_lt hq.pos x),
          mem_range.mpr (topR_lt hr.pos x)⟩),
      sum_product]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have hfiber : ((X.filter (fun x => lowQ x = 0)).filter
          (fun x => lowR x = 0)).filter
          (fun x => (topQ x, topR x) = (j, k)) =
        ((X.filter (fun x => lowQ x = 0)).filter
          (fun x => lowR x = 0)).filter
          (fun x => topQ x = j ∧ topR x = k) := by
      ext x
      simp only [mem_filter, Prod.mk.injEq]
    rw [hfiber, Finset.sum_congr rfl
      (g := fun _ => (ZMod.stdAddChar (1 : ZMod q) ^ s) ^ j *
        (ZMod.stdAddChar (1 : ZMod r) ^ t) ^ k)
      (fun x hx => by
        rw [(mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2]),
      Finset.sum_const, nsmul_eq_mul]
    rw [hMdef]
    simp only []
    push_cast
    ring
  obtain ⟨A, B, hadd⟩ := additive_of_scaled_mixed_moment79
    hq hr hqr hs ht (hgroup ▸ hmixed)
  -- 每立方顶 R 常数 z a（z a < r）
  have hzex : ∀ a : ℕ, ∃ z : ℕ, a < p →
      z < r ∧ ∀ x ∈ cube X a 0 0, topR x = z := by
    intro a
    by_cases ha : a < p
    · obtain ⟨x, hx⟩ := hnonempty a ha
      exact ⟨topR x, fun _ => ⟨topR_lt hr.pos x,
        fun v hv => hconstR a ha v hv x hx⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose z hz using hzex
  set c : ℕ → ℕ := fun k =>
    ((range p).filter fun a => z a = k).card with hcdef
  -- 列总和 = p * c_k
  have hcol : ∀ k : ℕ, ∑ j ∈ range q, M j k = p * c k := by
    intro k
    have step1 : ∑ j ∈ range q, M j k =
        (((X.filter (fun x => lowQ x = 0)).filter
          (fun x => lowR x = 0)).filter
          (fun x => topR x = k)).card := by
      rw [card_eq_sum_card_fiberwise
        (s := ((X.filter (fun x => lowQ x = 0)).filter
          (fun x => lowR x = 0)).filter
          (fun x => topR x = k))
        (t := range q) (f := topQ)
        (fun x _ => mem_range.mpr (topQ_lt hq.pos x))]
      apply Finset.sum_congr rfl
      intro j _
      rw [hMdef]
      simp only []
      congr 1
      ext x
      simp only [mem_filter]
      tauto
    have step2 : (((X.filter (fun x => lowQ x = 0)).filter
          (fun x => lowR x = 0)).filter
          (fun x => topR x = k)).card =
        ∑ a ∈ range p,
          ((cube X a 0 0).filter (fun x => topR x = k)).card := by
      rw [card_eq_sum_card_fiberwise
        (s := ((X.filter (fun x => lowQ x = 0)).filter
          (fun x => lowR x = 0)).filter
          (fun x => topR x = k))
        (t := range p) (f := lowP)
        (fun x _ => mem_range.mpr (lowP_lt hp.pos x))]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ext x
      simp only [cube, mem_filter]
      tauto
    have step3 : ∀ a ∈ range p,
        ((cube X a 0 0).filter (fun x => topR x = k)).card =
          if z a = k then p else 0 := by
      intro a ha
      have hap : a < p := mem_range.mp ha
      by_cases hzk : z a = k
      · simp only [hzk, ite_true]
        have hfilter : (cube X a 0 0).filter
            (fun x => topR x = k) = cube X a 0 0 := by
          apply Finset.filter_true_of_mem
          intro x hx
          rw [(hz a hap).2 x hx, hzk]
        rw [hfilter, hcard a hap]
      · simp only [hzk, ite_false]
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_false_of_mem
        intro x hx
        rw [(hz a hap).2 x hx]
        exact hzk
    rw [step1, step2, Finset.sum_congr rfl step3,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      hcdef]
    simp only []
    ring
  -- c_k ≤ p，∑ c_k = p
  have hc_le : ∀ k : ℕ, c k ≤ p := by
    intro k
    rw [hcdef]
    simp only []
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by rw [card_range])
  have hc_sum : ∑ k ∈ range r, c k = p := by
    have h : (range p).card =
        ∑ k ∈ range r, ((range p).filter
          (fun a => z a = k)).card :=
      card_eq_sum_card_fiberwise (s := range p) (t := range r)
        (f := z) (fun a ha => mem_range.mpr
          ((hz a (mem_range.mp ha)).1))
    rw [card_range] at h
    rw [← h]
  -- 行差常数 ⇒ q ∣ c_k - c_0 ⇒ c_k = c_0（|·| ≤ p < q）
  have hceq : ∀ k < r, c k = c 0 := by
    intro k hk
    set δ : ℤ := (M 0 k : ℤ) - (M 0 0 : ℤ) with hδdef
    have hrow : ∀ j < q, (M j k : ℤ) - (M j 0 : ℤ) = δ := by
      intro j hj
      have h1 := hadd j hj k hk
      have h2 := hadd j hj 0 hr.pos
      have h3 := hadd 0 hq.pos k hk
      have h4 := hadd 0 hq.pos 0 hr.pos
      have hQ : ((M j k : ℚ) - (M j 0 : ℚ)) =
          ((M 0 k : ℚ) - (M 0 0 : ℚ)) := by
        rw [h1, h2, h3, h4]; ring
      have hZ : (((M j k : ℤ) - (M j 0 : ℤ) : ℤ) : ℚ) =
          (δ : ℚ) := by
        rw [hδdef]
        push_cast
        linarith [hQ]
      exact_mod_cast hZ
    have hsum : (p : ℤ) * ((c k : ℤ) - (c 0 : ℤ)) =
        (q : ℤ) * δ := by
      have hleft : ∑ j ∈ range q,
            ((M j k : ℤ) - (M j 0 : ℤ)) = (q : ℤ) * δ := by
        rw [Finset.sum_congr rfl
          (g := fun _ => δ)
          (fun j hj => hrow j (mem_range.mp hj)),
          Finset.sum_const, card_range, nsmul_eq_mul]
      rw [Finset.sum_sub_distrib] at hleft
      have hMk : (∑ j ∈ range q, (M j k : ℤ)) =
          ((p * c k : ℕ) : ℤ) := by
        rw [← hcol k]
        push_cast
        rfl
      have hM0 : (∑ j ∈ range q, (M j 0 : ℤ)) =
          ((p * c 0 : ℕ) : ℤ) := by
        rw [← hcol 0]
        push_cast
        rfl
      rw [hMk, hM0] at hleft
      push_cast at hleft
      linarith [hleft]
    have hdvd : (q : ℤ) ∣ (p : ℤ) * ((c k : ℤ) - (c 0 : ℤ)) :=
      ⟨δ, hsum⟩
    have hcop : IsCoprime (q : ℤ) (p : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr
        ((Nat.coprime_primes hq hp).mpr
          (fun h => hpq_lt.ne h.symm))
    have hdvd' : (q : ℤ) ∣ ((c k : ℤ) - (c 0 : ℤ)) :=
      hcop.dvd_of_dvd_mul_left hdvd
    obtain ⟨t, ht⟩ := hdvd'
    have hbound1 : (c k : ℤ) - (c 0 : ℤ) ≤ p := by
      have h1 : c k ≤ p := hc_le k
      have h2 : 0 ≤ c 0 := Nat.zero_le _
      omega
    have hbound2 : -(p : ℤ) ≤ (c k : ℤ) - (c 0 : ℤ) := by
      have h1 : c 0 ≤ p := hc_le 0
      have h2 : 0 ≤ c k := Nat.zero_le _
      omega
    have hdiff : (c k : ℤ) - (c 0 : ℤ) = 0 := by
      by_contra hne
      have htne : t ≠ 0 := by
        rintro rfl
        simp at ht
        exact hne ht
      rcases lt_or_gt_of_ne htne with htneg | htpos
      · have hle : (q : ℤ) * t ≤ -(q : ℤ) := by
          have hq0 : (0 : ℤ) ≤ q := by exact_mod_cast hq.pos.le
          calc (q : ℤ) * t ≤ (q : ℤ) * (-1) :=
                mul_le_mul_of_nonneg_left (by omega) hq0
            _ = -(q : ℤ) := by ring
        omega
      · have hge : (q : ℤ) ≤ (q : ℤ) * t := by
          have hq0 : (0 : ℤ) ≤ q := by exact_mod_cast hq.pos.le
          calc (q : ℤ) = (q : ℤ) * 1 := by ring
            _ ≤ (q : ℤ) * t :=
                mul_le_mul_of_nonneg_left (by omega) hq0
        omega
    omega
  -- 全 c_k 相等 ⇒ r * c_0 = p，矛盾
  have hrp : r * c 0 = p := by
    rw [← hc_sum, Finset.sum_congr rfl
      (g := fun _ => c 0)
      (fun k hk => hceq k (mem_range.mp hk)),
      Finset.sum_const, card_range, smul_eq_mul]
  have hdvd : r ∣ p := ⟨c 0, hrp.symm⟩
  rcases hp.eq_one_or_self_of_dvd r hdvd with h | h
  · exact hr.ne_one h
  · exact hpr h.symm

/-! ## §7 主定理：full `L = p*q` 双岸 packing -/

/-- **batch79 B2 主定理**（root §4 + §3 `L = p*q`）：
hPQ 原输入（`Peeled221Hyps + PairType01 + PQ 平面结构`）
+ `p < q` + full/`L = p*q` 实际输入形（每低位立方
非空，即低支撑 `S × C_r`、`S` 全低位）⇒
`|X| = p²qr`，X 以 `compX79` 铺砌、Y 以 `compY79`
（字面低位补集）铺砌。Y 侧碰撞三案：只 `f` 变 /
只 `d` 变走素数根计数整除，两者都变走 §6 整数
contrast；无 `p < r` 假设、无 norm。 -/
theorem full_Lpq_packing79 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfullLpq : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).Nonempty) :
    X.card = p ^ 2 * q * r ∧
      SquareMissing.TilesWith X (compX79 p q r : Set (Sq p q r)) ∧
      SquareMissing.TilesWith Y (compY79 p q r : Set (Sq p q r)) := by
  classical
  obtain ⟨cP, cQ, cR, -, hfull⟩ :=
    SquareBatch78B1.oneTypePQ_cubes_full78 hhyps h01 hstruct
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, -, -, -, -, -,
    -⟩ := hhyps
  -- 每立方恰 p 点、顶 P 单射、顶 R 常数
  have hcube : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card = p ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) := by
    intro a ha b hb c hc
    obtain ⟨-, hinjP, -, hconstR, hcardmin, -, -⟩ :=
      hfull a b c (hfullLpq a ha b hb c hc)
    exact ⟨by rw [hcardmin, min_eq_left hpq_lt.le],
      hinjP, hconstR⟩
  have hcardcube : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).card = p :=
    fun a ha b hb c hc => (hcube a ha b hb c hc).1
  have hXcard : X.card = p ^ 2 * q * r := card_X79 hcardcube
  refine ⟨hXcard, ?_, ?_⟩
  · -- X 侧：碰撞定同立方 + 顶 P 单射
    apply SquareBatch5A.tilesWith_of_injOn_card
    · intro a a' h
      obtain ⟨⟨x, hx⟩, ⟨c, hc⟩⟩ := a
      obtain ⟨⟨x', hx'⟩, ⟨c', hc'⟩⟩ := a'
      obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨⟨j', k'⟩, hjk', rfl⟩ := Finset.mem_image.mp hc'
      simp only [mem_product, mem_range] at hjk hjk'
      simp only [] at h
      have hP : x.1 = x'.1 := by
        have h1 := congrArg (fun z : Sq p q r => z.1) h
        simpa using h1
      have hQcoord : x.2.1 + ((q * j : ℕ) : ZMod (q ^ 2)) =
          x'.2.1 + ((q * j' : ℕ) : ZMod (q ^ 2)) :=
        congrArg (fun z : Sq p q r => z.2.1) h
      have hRcoord : x.2.2 + ((r * k : ℕ) : ZMod (r ^ 2)) =
          x'.2.2 + ((r * k' : ℕ) : ZMod (r ^ 2)) :=
        congrArg (fun z : Sq p q r => z.2.2) h
      have hlowP : lowP x = lowP x' := by
        unfold lowP; rw [hP]
      have htopP : topP x = topP x' := by
        unfold topP; rw [hP]
      have hlowQ : lowQ x = lowQ x' := by
        unfold lowQ
        rw [← val_add_mul_mod79 x.2.1 j,
          ← val_add_mul_mod79 x'.2.1 j', hQcoord]
      have hlowR : lowR x = lowR x' := by
        unfold lowR
        rw [← val_add_mul_mod79 x.2.2 k,
          ← val_add_mul_mod79 x'.2.2 k', hRcoord]
      have hx_cube : x ∈ cube X (lowP x) (lowQ x) (lowR x) := by
        simp [cube, hx]
      have hx'_cube : x' ∈ cube X (lowP x) (lowQ x)
          (lowR x) := by
        simp [cube, hx', ← hlowP, ← hlowQ, ← hlowR]
      have hxx : x = x' :=
        (hcube (lowP x) (lowP_lt hp.pos x) (lowQ x)
          (lowQ_lt hq.pos x) (lowR x)
          (lowR_lt hr.pos x)).2.1 x hx_cube x' hx'_cube htopP
      have hcc : ((0, ((q * j : ℕ) : ZMod (q ^ 2)),
            ((r * k : ℕ) : ZMod (r ^ 2))) : Sq p q r) =
          ((0, ((q * j' : ℕ) : ZMod (q ^ 2)),
            ((r * k' : ℕ) : ZMod (r ^ 2))) : Sq p q r) := by
        apply add_left_cancel (a := x)
        rw [← hxx] at h
        exact h
      exact Prod.ext (Subtype.ext hxx)
        (Subtype.ext (by simpa using hcc))
    · rw [hXcard, card_compX79 hq.pos hr.pos]
      ring
  · -- Y 侧：Fourier 碰撞三案
    apply SquareBatch5A.tilesWith_of_injOn_card
    · intro a a' h
      obtain ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ := a
      obtain ⟨⟨y', hy'⟩, ⟨c', hc'⟩⟩ := a'
      obtain ⟨⟨f, d⟩, hfd, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨⟨f', d'⟩, hfd', rfl⟩ := Finset.mem_image.mp hc'
      simp only [mem_product, mem_range] at hfd hfd'
      simp only [] at h
      have hP : y.1 = y'.1 := by
        have h1 := congrArg (fun z : Sq p q r => z.1) h
        simpa using h1
      have hQcoord : y.2.1 + ((f : ℕ) : ZMod (q ^ 2)) =
          y'.2.1 + ((f' : ℕ) : ZMod (q ^ 2)) :=
        congrArg (fun z : Sq p q r => z.2.1) h
      have hRcoord : y.2.2 + ((d : ℕ) : ZMod (r ^ 2)) =
          y'.2.2 + ((d' : ℕ) : ZMod (r ^ 2)) :=
        congrArg (fun z : Sq p q r => z.2.2) h
      by_cases hf : f = f'
      · by_cases hd : d = d'
        · subst hf; subst hd
          have hyy : y = y' := add_right_cancel h
          exact Prod.ext (Subtype.ext hyy) rfl
        · -- 只 d 变：r ∣ p²q 矛盾
          exfalso
          have hQeq : y.2.1 = y'.2.1 := by
            subst hf
            exact add_right_cancel hQcoord
          have hΔR : y'.2.2 - y.2.2 =
              ((d : ℕ) : ZMod (r ^ 2)) -
                ((d' : ℕ) : ZMod (r ^ 2)) := by
            have htmp : y'.2.2 - y.2.2 =
                (y'.2.2 + ((d' : ℕ) : ZMod (r ^ 2))) -
                  (y.2.2 + ((d' : ℕ) : ZMod (r ^ 2))) := by
              abel
            rw [htmp, ← hRcoord]; abel
          have hvalR : (y'.2.2 - y.2.2).val % r ≠ 0 := by
            rw [hΔR]
            exact sub_cast_val_mod_ne_zero79 hfd.2 hfd'.2 hd
          have hlowR : lowR y ≠ lowR y' := by
            intro hlow
            unfold lowR at hlow
            exact hvalR
              (sub_val_mod_eq_zero_of_low_eq79 hlow)
          have hyne : y ≠ y' := fun he =>
            hlowR (by rw [he])
          have hgram : Selector.gram productChar X y y' = 0 :=
            hs.orthogonal y hy y' hy' hyne
          have hsum := sum_topR_pow_eq_zero79 hP hQeq
            (gram_filter_lowR hp hq hr hpr hqr hgram hlowR
              (c := 0) hr.pos)
          have hdvd := prime_dvd_card_of_sum_pow_eq_zero79 hr
            (X.filter fun x => lowR x = 0) topR
            (fun x _ => topR_lt hr.pos x)
            (not_dvd_of_mod_ne_zero hr.pos hvalR) hsum
          rw [sliceR_card79 hr.pos hcardcube] at hdvd
          rcases (hr.dvd_mul.mp hdvd) with h1 | h1
          · have h2 := hr.dvd_of_dvd_pow h1
            rcases hp.eq_one_or_self_of_dvd r h2 with h3 | h3
            · exact hr.ne_one h3
            · exact hpr h3.symm
          · rcases hq.eq_one_or_self_of_dvd r h1 with h3 | h3
            · exact hr.ne_one h3
            · exact hqr h3.symm
      · by_cases hd : d = d'
        · -- 只 f 变：q ∣ p²r 矛盾
          exfalso
          have hReq : y.2.2 = y'.2.2 := by
            subst hd
            exact add_right_cancel hRcoord
          have hΔQ : y'.2.1 - y.2.1 =
              ((f : ℕ) : ZMod (q ^ 2)) -
                ((f' : ℕ) : ZMod (q ^ 2)) := by
            have htmp : y'.2.1 - y.2.1 =
                (y'.2.1 + ((f' : ℕ) : ZMod (q ^ 2))) -
                  (y.2.1 + ((f' : ℕ) : ZMod (q ^ 2))) := by
              abel
            rw [htmp, ← hQcoord]; abel
          have hvalQ : (y'.2.1 - y.2.1).val % q ≠ 0 := by
            rw [hΔQ]
            exact sub_cast_val_mod_ne_zero79 hfd.1 hfd'.1 hf
          have hlowQ : lowQ y ≠ lowQ y' := by
            intro hlow
            unfold lowQ at hlow
            exact hvalQ
              (sub_val_mod_eq_zero_of_low_eq79 hlow)
          have hyne : y ≠ y' := fun he =>
            hlowQ (by rw [he])
          have hgram : Selector.gram productChar X y y' = 0 :=
            hs.orthogonal y hy y' hy' hyne
          have hsum := sum_topQ_pow_eq_zero79 hP hReq
            (gram_filter_lowQ hp hq hr hpq hqr hgram hlowQ
              (b := 0) hq.pos)
          have hdvd := prime_dvd_card_of_sum_pow_eq_zero79 hq
            (X.filter fun x => lowQ x = 0) topQ
            (fun x _ => topQ_lt hq.pos x)
            (not_dvd_of_mod_ne_zero hq.pos hvalQ) hsum
          rw [sliceQ_card79 hq.pos hcardcube] at hdvd
          rcases (hq.dvd_mul.mp hdvd) with h1 | h1
          · have h2 := hq.dvd_of_dvd_pow h1
            rcases hp.eq_one_or_self_of_dvd q h2 with h3 | h3
            · exact hq.ne_one h3
            · exact hpq_lt.ne h3.symm
          · rcases hr.eq_one_or_self_of_dvd q h1 with h3 | h3
            · exact hq.ne_one h3
            · exact hqr h3
        · -- 两者都变：§6 整数 contrast
          exfalso
          have hΔQ : y'.2.1 - y.2.1 =
              ((f : ℕ) : ZMod (q ^ 2)) -
                ((f' : ℕ) : ZMod (q ^ 2)) := by
            have htmp : y'.2.1 - y.2.1 =
                (y'.2.1 + ((f' : ℕ) : ZMod (q ^ 2))) -
                  (y.2.1 + ((f' : ℕ) : ZMod (q ^ 2))) := by
              abel
            rw [htmp, ← hQcoord]; abel
          have hΔR : y'.2.2 - y.2.2 =
              ((d : ℕ) : ZMod (r ^ 2)) -
                ((d' : ℕ) : ZMod (r ^ 2)) := by
            have htmp : y'.2.2 - y.2.2 =
                (y'.2.2 + ((d' : ℕ) : ZMod (r ^ 2))) -
                  (y.2.2 + ((d' : ℕ) : ZMod (r ^ 2))) := by
              abel
            rw [htmp, ← hRcoord]; abel
          have hvalQ : (y'.2.1 - y.2.1).val % q ≠ 0 := by
            rw [hΔQ]
            exact sub_cast_val_mod_ne_zero79 hfd.1 hfd'.1 hf
          have hvalR : (y'.2.2 - y.2.2).val % r ≠ 0 := by
            rw [hΔR]
            exact sub_cast_val_mod_ne_zero79 hfd.2 hfd'.2 hd
          have hlowQ : lowQ y ≠ lowQ y' := by
            intro hlow
            unfold lowQ at hlow
            exact hvalQ
              (sub_val_mod_eq_zero_of_low_eq79 hlow)
          have hlowR : lowR y ≠ lowR y' := by
            intro hlow
            unfold lowR at hlow
            exact hvalR
              (sub_val_mod_eq_zero_of_low_eq79 hlow)
          have hyne : y ≠ y' := fun he =>
            hlowQ (by rw [he])
          have hgram : Selector.gram productChar X y y' = 0 :=
            hs.orthogonal y hy y' hy' hyne
          have hmixed := sum_mixed_pow_eq_zero79 hP
            (gram_filter_lowR hp hq hr hpr hqr
              (gram_filter_lowQ hp hq hr hpq hqr hgram hlowQ
                (b := 0) hq.pos)
              hlowR (c := 0) hr.pos)
          exact mixed_contradiction79 hp hq hr hpq_lt hpr hqr
            (fun a ha => hcardcube a ha 0 hq.pos 0 hr.pos)
            (fun a ha => (hcube a ha 0 hq.pos 0 hr.pos).2.2)
            (fun a ha => hfullLpq a ha 0 hq.pos 0 hr.pos)
            (not_dvd_of_mod_ne_zero hq.pos hvalQ)
            (not_dvd_of_mod_ne_zero hr.pos hvalR) hmixed
    · rw [← hs.card_eq, hXcard, card_compY79 hq.pos hr.pos]
      ring

/-- **TilesG 版**（C2 直接消费形）：同输入 ⇒
`TilesG X ∧ TilesG Y`。 -/
theorem tilesG79_full_Lpq {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfullLpq : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).Nonempty) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y := by
  obtain ⟨-, hX, hY⟩ := full_Lpq_packing79 hhyps h01 hstruct
    hpq_lt hfullLpq
  exact ⟨⟨_, hX⟩, ⟨_, hY⟩⟩

/-- Y 侧单独版（同输入）。 -/
theorem tilesG_Y79_full_Lpq {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfullLpq : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).Nonempty) :
    SquareMissing.TilesG Y :=
  (tilesG79_full_Lpq hhyps h01 hstruct hpq_lt hfullLpq).2

/-- X 侧单独版（同输入）。 -/
theorem tilesG_X79_full_Lpq {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hfullLpq : ∀ a < p, ∀ b < q, ∀ c < r,
      (cube X a b c).Nonempty) :
    SquareMissing.TilesG X :=
  (tilesG79_full_Lpq hhyps h01 hstruct hpq_lt hfullLpq).1

/-! ## 回归真调用（`(2,3,5)`，含 `r > p`；另 `(3,5,2)`
含 `r = 2 < p`，验无 `p < r` 假设） -/

theorem example79b2_235 {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 2 3)
    (hfullLpq : ∀ a < 2, ∀ b < 3, ∀ c < 5,
      (cube X a b c).Nonempty) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  tilesG79_full_Lpq hhyps h01 hstruct (by norm_num) hfullLpq

theorem example79b2_352 {X Y : Finset (Sq 3 5 2)}
    (hhyps : SquareBatch6C.Peeled221Hyps 3 5 2 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min 3 5)
    (hfullLpq : ∀ a < 3, ∀ b < 5, ∀ c < 2,
      (cube X a b c).Nonempty) :
    SquareMissing.TilesG X ∧ SquareMissing.TilesG Y :=
  tilesG79_full_Lpq hhyps h01 hstruct (by norm_num) hfullLpq

#check @full_Lpq_packing79
#check @tilesG79_full_Lpq
#check @tilesG_Y79_full_Lpq
#check @tilesG_X79_full_Lpq
#check @mixed_contradiction79
#check @additive_of_scaled_mixed_moment79

#print axioms full_Lpq_packing79
#print axioms tilesG79_full_Lpq
#print axioms tilesG_Y79_full_Lpq
#print axioms tilesG_X79_full_Lpq
#print axioms mixed_contradiction79
#print axioms additive_of_scaled_mixed_moment79
#print axioms example79b2_235
#print axioms example79b2_352

/-! ## 残余登记（batch79 B2，2026-12-26）

full `L = p*q` 支（`p < q`）双岸真闭合：Y 字面低位
补集 Fourier 三案（§4 整数 contrast，`z a < r` 即
`z ∈ ZMod r` 代表元，`q ∤ p`、`|c_k - c_0| ≤ p < q`）
+ X 顶位补集直接碰撞。输入为 hPQ 原假设 + `p < q` +
每低位立方非空（full + `L = p*q` 的实际形，B1/C2
供给）；无新 supply Prop、无 `p < r`、无 norm。
`q < p` 镜像由 C2 经 swap12 搬运（78B5 先例）或
B3/C2 组装时处理，本文件不冒充。 -/

end PaqBRC.SquareBatch79B2
