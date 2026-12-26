module

public import PaqBRC.ReverseV7
public import Mathlib.Data.ZMod.Units

@[expose] public section

/-!
# LL splitting 硬核 `SplittingHardCore` 的证明

文献：I. Łaba, I. Londner, *Splitting for integer tilings*,
arXiv:2407.11374（文本存 `refs/laba_londner_2407.11374.txt`），
Theorem 1.2 / Corollary 1.5 在门槛三素数
`M = p^a q^b r^c`、`p < q < r`、`p^(a-1) q^(b-1) < r` 下的精确
子结论 `ReverseV7.SplittingHardCore`：三素数都整除铺砌两边基数时
mask (T2) 成立。指数自动 `≥ 2` 见
`ReverseV7.hardCore_exponents_ge_two`。

原始输入：`ReverseV7.SplittingHardCore` 签名、
`ReverseV7.maskT2Three_of_tiles_induction`（子群约化已把反向缩到
硬核；本文件对 `a+b+c` 强归纳，降阶铺砌的 (T2) 由它供给）、
`ReverseV7.pureLevelsMask_partition`（mask 版 (T1) 划分）、
`ReverseV7.tilesPair_image_dilate_of_coprime_card`（Tijdeman 膨胀）、
mask 求值桥 `cyclotomic_dvd_mask_iff_maskEval`、修正版
`FiniteT2'` 的 mask 形式 `ReverseT2.MaskT2Three`（不引旧
`FiniteT2`）。

证明产物（论文 §4–§6 路线，只补本情形需要的子结论）：
1. divisor exclusion（Sands Thm 3.1 本情形版）+ fiber splitting
   Lemma 4.3 的成对形式：同一 `r`-纤维的两个表示恰有一边
   `π_r` 相同。
2. plane bound（[24, Lemma 2.3] 本情形版）：纯层级
   `Φ_{r^γ} ∣ B` 给出 `π_r` 边际均匀分布（Fourier 抽取），
   数字阵列引理给出平面交集 `≤ p^(a-1) q^(b-1) < r`。
3. uniform splitting Prop. 6.1 本情形版：`M/r ∉ Div(B)` 时
   `r` 方向 uniform `(B,A)` 分裂奇偶（反之亦然）。
4. slab reduction Thm. 5.1(i) 本情形版：uniform 奇偶 ⇒ 每片
   `A_ν` 投影到 `ZMod (M/r)` 与 `B` 投影铺砌；平移同样成立。
5. Lemma 6.4（[24]）顶层特化的初等 Fourier 平均证明：平移
   切片的 `Φ_{p^α q^β}` 整除性平均出 `Φ_{p^α q^β r^c} ∣ A`，
   不搬 cuboid 机制。
6. 组装：对 `a+b+c` 强归纳，`γ < c` 用切片 (T2) 求和，
   `γ = c` 用平均；另一奇偶情形用投影侧 (T2) +
   `Φ_{r^c}` 落在 slab 侧。由此
   `splittingHardCore_proved : SplittingHardCore`，进而
   `thresholdTilingSpectral_proved : ThresholdTilingSpectral`
   （经 `ReverseV7.thresholdTilingSpectral_of_hardCore`）。

下一站：把本文件并入入口 `PaqBRC.lean` 并更新
`STATEMENT_MAP.md` / `DEPENDENCIES.md` 的缺口状态（本文件按
任务约束不改其他文件、不改入口）。
-/

namespace PaqBRC.SplittingHardCore

open Finset Polynomial ReverseDirection ReverseT1 ReverseT2 ReverseV7

/-! ## 基本记号：`π_r` 投影、降阶投影、纤维步长、切片 -/

/-- `π_r` 坐标：`ZMod (p^a q^b r^c) → ZMod (r^c)`。 -/
def projR {p q r a b c : ℕ} :
    ZMod (p ^ a * q ^ b * r ^ c) → ZMod (r ^ c) :=
  ZMod.castHom ⟨p ^ a * q ^ b, by ring⟩ _

/-- 降阶投影：`ZMod (p^a q^b r^c) → ZMod (p^a q^b r^(c-1))`，
即模 `M/r`（`c ≥ 1` 时）。 -/
def redMap {p q r a b c : ℕ} :
    ZMod (p ^ a * q ^ b * r ^ c) → ZMod (p ^ a * q ^ b * r ^ (c - 1)) :=
  ZMod.castHom
    (mul_dvd_mul_left _ (pow_dvd_pow r (Nat.sub_le c 1))) _

/-- `r` 方向纤维步长 `M/r = p^a q^b r^(c-1)` 在 `ZMod M` 中的像。 -/
def fiberStep {p q r a b c : ℕ} : ZMod (p ^ a * q ^ b * r ^ c) :=
  ((p ^ a * q ^ b * r ^ (c - 1) : ℕ) : ZMod (p ^ a * q ^ b * r ^ c))

theorem projR_apply {p q r a b c : ℕ} [NeZero (p ^ a * q ^ b * r ^ c)]
    (x : ZMod (p ^ a * q ^ b * r ^ c)) :
    projR x = (x.val : ZMod (r ^ c)) := by
  show ZMod.castHom _ _ x = _
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast _ _

theorem redMap_apply {p q r a b c : ℕ} [NeZero (p ^ a * q ^ b * r ^ c)]
    (x : ZMod (p ^ a * q ^ b * r ^ c)) :
    redMap x = (x.val : ZMod (p ^ a * q ^ b * r ^ (c - 1))) := by
  show ZMod.castHom _ _ x = _
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast _ _

theorem projR_add {p q r a b c : ℕ}
    (x y : ZMod (p ^ a * q ^ b * r ^ c)) :
    projR (x + y) = projR x + projR y :=
  map_add _ _ _

theorem projR_sub {p q r a b c : ℕ}
    (x y : ZMod (p ^ a * q ^ b * r ^ c)) :
    projR (x - y) = projR x - projR y :=
  map_sub _ _ _

theorem redMap_add {p q r a b c : ℕ}
    (x y : ZMod (p ^ a * q ^ b * r ^ c)) :
    redMap (x + y) = redMap x + redMap y :=
  map_add _ _ _

theorem redMap_sub {p q r a b c : ℕ}
    (x y : ZMod (p ^ a * q ^ b * r ^ c)) :
    redMap (x - y) = redMap x - redMap y :=
  map_sub _ _ _

theorem redMap_nsmul {p q r a b c : ℕ} (k : ℕ)
    (x : ZMod (p ^ a * q ^ b * r ^ c)) :
    redMap (k • x) = k • redMap x :=
  map_nsmul _ _ _

theorem projR_nsmul {p q r a b c : ℕ} (k : ℕ)
    (x : ZMod (p ^ a * q ^ b * r ^ c)) :
    projR (k • x) = k • projR x :=
  map_nsmul _ _ _

/-- `π_r` 的最高位数字（`0 ≤ ν < r`，`c ≥ 1`）。 -/
def topDigit {p q r a b c : ℕ} (x : ZMod (p ^ a * q ^ b * r ^ c)) : ℕ :=
  (projR x).val / r ^ (c - 1)

/-- slab 切片：`π_r` 最高位为 `ν` 的元素。 -/
def slice {p q r a b c : ℕ} (A : Finset (ZMod (p ^ a * q ^ b * r ^ c)))
    (ν : ℕ) : Finset (ZMod (p ^ a * q ^ b * r ^ c)) :=
  A.filter (fun x => topDigit x = ν)

theorem mem_slice {p q r a b c : ℕ}
    {A : Finset (ZMod (p ^ a * q ^ b * r ^ c))} {ν : ℕ}
    {x : ZMod (p ^ a * q ^ b * r ^ c)} :
    x ∈ slice A ν ↔ x ∈ A ∧ topDigit x = ν :=
  Finset.mem_filter

/-! ## 同阶元差一个单位倍数（divisor exclusion 的代数核心） -/

/-- `ZMod m` 中同加法阶的元差一个与 `m` 互素的倍数
（LL Lemma 3.5 的本情形版；证法同 `ConductorTransfer` 的
`exists_unit_mul_eq_of_addOrderOf_eq`，此处自带以免引入无关链）。 -/
theorem exists_unit_mul_eq_of_addOrderOf_eq {m : ℕ} [NeZero m]
    {a b : ZMod m} (h : addOrderOf a = addOrderOf b) :
    ∃ u : ℕ, Nat.Coprime u m ∧ b = (u : ZMod m) * a := by
  have hm : 0 < m := NeZero.pos m
  set A := a.val with hA
  set Bv := b.val with hBv
  have ha : a = (A : ZMod m) := (ZMod.natCast_zmod_val a).symm
  have hb : b = (Bv : ZMod m) := (ZMod.natCast_zmod_val b).symm
  have hord : m / m.gcd A = m / m.gcd Bv := by
    have h1 : addOrderOf a = m / m.gcd A := by
      rw [ha]; exact ZMod.addOrderOf_coe A hm.ne'
    have h2 : addOrderOf b = m / m.gcd Bv := by
      rw [hb]; exact ZMod.addOrderOf_coe Bv hm.ne'
    rw [h1, h2] at h; exact h
  have hgcd : m.gcd A = m.gcd Bv := by
    have e1 : m / (m / m.gcd A) = m.gcd A :=
      Nat.div_div_self (Nat.gcd_dvd_left m A) hm.ne'
    have e2 : m / (m / m.gcd Bv) = m.gcd Bv :=
      Nat.div_div_self (Nat.gcd_dvd_left m Bv) hm.ne'
    rw [hord] at e1
    exact e1.symm.trans e2
  set g := m.gcd A with hg
  obtain ⟨m', hm'⟩ : g ∣ m := Nat.gcd_dvd_left m A
  obtain ⟨A', hA'⟩ : g ∣ A := Nat.gcd_dvd_right m A
  obtain ⟨B', hB'⟩ : g ∣ Bv := hgcd ▸ Nat.gcd_dvd_right m Bv
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left A hm
  have hm'pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | hpos
    · rw [h0, mul_zero] at hm'; omega
    · exact hpos
  have hcopA : Nat.Coprime A' m' := by
    have h1 : Nat.Coprime (m / g) (A / g) :=
      Nat.coprime_div_gcd_div_gcd hgpos
    rw [hm', hA', Nat.mul_div_cancel_left _ hgpos,
      Nat.mul_div_cancel_left _ hgpos] at h1
    exact h1.symm
  have hcopB : Nat.Coprime B' m' := by
    have h1 : Nat.Coprime (m / m.gcd Bv) (Bv / m.gcd Bv) :=
      Nat.coprime_div_gcd_div_gcd (hgcd ▸ hgpos)
    rw [← hgcd, hm', hB', Nat.mul_div_cancel_left _ hgpos,
      Nat.mul_div_cancel_left _ hgpos] at h1
    exact h1.symm
  have : NeZero m' := ⟨hm'pos.ne'⟩
  set u' : (ZMod m')ˣ :=
    ZMod.unitOfCoprime B' hcopB * (ZMod.unitOfCoprime A' hcopA)⁻¹ with hu'
  obtain ⟨U, hU⟩ :=
    ZMod.unitsMap_surjective (⟨g, by rw [hm']; ring⟩ : m' ∣ m) u'
  refine ⟨(U : ZMod m).val, ZMod.val_coe_unit_coprime U, ?_⟩
  have hcast : (((U : ZMod m).val : ℕ) : ZMod m') = (u' : ZMod m') := by
    have h1 := ZMod.unitsMap_val (⟨g, by rw [hm']; ring⟩ : m' ∣ m) U
    rw [hU] at h1
    rw [h1]
    exact ZMod.natCast_val (U : ZMod m)
  have hu'A : (u' : ZMod m') * (A' : ZMod m') = (B' : ZMod m') := by
    have hunit : u' * ZMod.unitOfCoprime A' hcopA
        = ZMod.unitOfCoprime B' hcopB := by
      rw [hu', mul_assoc, inv_mul_cancel, mul_one]
    have h2 := congrArg Units.val hunit
    simpa [ZMod.coe_unitOfCoprime] using h2
  have hmod' : (U : ZMod m).val * A' ≡ B' [MOD m'] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hcast]
    exact hu'A
  have hmod : (U : ZMod m).val * A ≡ Bv [MOD m] := by
    have h1 : g * ((U : ZMod m).val * A') ≡ g * B' [MOD g * m'] := by
      unfold Nat.ModEq
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (g * ·) hmod'
    have h2 : (U : ZMod m).val * A ≡ Bv [MOD g * m'] := by
      rw [hA', hB']
      calc (U : ZMod m).val * (g * A')
          = g * ((U : ZMod m).val * A') := by ring
        _ ≡ g * B' [MOD g * m'] := h1
    rwa [← hm'] at h2
  rw [hb, ha, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact hmod.symm

/-- **Divisor exclusion**（Sands Thm 3.1 本情形版）：
铺砌两边不能有同加法阶的非零差。 -/
theorem not_addOrderOf_eq_of_tilesPair {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : TilesPair A B)
    {a a' b b' : ZMod M}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (hne : a ≠ a')
    (hord : addOrderOf (a - a') = addOrderOf (b - b')) : False := by
  classical
  have hord' : addOrderOf (a - a') = addOrderOf (-(b - b')) := by
    rw [addOrderOf_neg]; exact hord
  obtain ⟨u, hucop, hu⟩ := exists_unit_mul_eq_of_addOrderOf_eq hord'
  have hAcard_dvd : A.card ∣ M := by
    have hcard := card_mul_of_tilesPair h
    rw [ZMod.card M] at hcard
    exact ⟨B.card, hcard.symm⟩
  have hcop : Nat.Coprime u A.card :=
    hucop.coprime_dvd_right hAcard_dvd
  obtain ⟨hdil, hinj⟩ := tilesPair_image_dilate_of_coprime_card h hcop
  have hcollision : u • a + b = u • a' + b' := by
    have h1 : (u : ZMod M) * (a - a') = -(b - b') := hu.symm
    have h2 : u • a - u • a' = -(b - b') := by
      rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_sub]
      exact h1
    calc u • a + b = u • a' + (u • a - u • a') + b := by abel
      _ = u • a' + (-(b - b')) + b := by rw [h2]
      _ = u • a' + b' := by abel
  have hpair := hdil.injective
    (a₁ := (⟨u • a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, ⟨b, hb⟩))
    (a₂ := (⟨u • a', Finset.mem_image.mpr ⟨a', ha', rfl⟩⟩, ⟨b', hb'⟩))
    hcollision
  have hua : u • a = u • a' :=
    congrArg (fun p : ↥(A.image (fun x => u • x)) × ↥B => p.1.val) hpair
  exact hne (hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr ha') hua)


/-! ## 纤维分裂（Lemma 4.3 成对形式）与 uniform 奇偶定义 -/

/-- `M/r ∈ Div(X)`：`X` 中有差的加法阶恰为 `r`。 -/
def DivMemR {p q r a b c : ℕ}
    (X : Finset (ZMod (p ^ a * q ^ b * r ^ c))) : Prop :=
  ∃ x ∈ X, ∃ x' ∈ X, addOrderOf (x - x') = r

/-- uniform `(B,A)` 分裂奇偶（`r` 方向）：同一纤维的两个表示中
`B` 侧 `π_r` 相同。 -/
def UniformBA {p q r a b c : ℕ}
    (A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B,
    (∃ k : ℕ, a + b = a' + b' + k • fiberStep) → projR b = projR b'

/-- uniform `(A,B)` 分裂奇偶：同一纤维的两个表示中 `A` 侧
`π_r` 相同。 -/
def UniformAB {p q r a b c : ℕ}
    (A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B,
    (∃ k : ℕ, a + b = a' + b' + k • fiberStep) → projR a = projR a'

theorem modulus_eq_red_mul {p q r a b c : ℕ} (hc : 0 < c) :
    p ^ a * q ^ b * r ^ c = (p ^ a * q ^ b * r ^ (c - 1)) * r := by
  conv_lhs => rw [show c = (c - 1) + 1 from (Nat.sub_add_cancel hc).symm]
  rw [pow_succ]; ring

theorem redMap_fiberStep {p q r a b c : ℕ} :
    redMap (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b)
      (c := c)) = 0 := by
  show ZMod.castHom _ _ ((p ^ a * q ^ b * r ^ (c - 1) : ℕ) :
    ZMod (p ^ a * q ^ b * r ^ c)) = 0
  rw [map_natCast]
  exact ZMod.natCast_self _

theorem redMap_eq_iff {p q r a b c : ℕ}
    [NeZero (p ^ a * q ^ b * r ^ c)]
    [NeZero (p ^ a * q ^ b * r ^ (c - 1))]
    {x y : ZMod (p ^ a * q ^ b * r ^ c)} :
    redMap x = redMap y ↔ ∃ k : ℕ, x = y + k • fiberStep := by
  constructor
  · intro h
    have hd : redMap (x - y) = 0 := by
      rw [redMap_sub, h, sub_self]
    rw [redMap_apply] at hd
    have hdvd : p ^ a * q ^ b * r ^ (c - 1) ∣ (x - y).val :=
      (ZMod.natCast_eq_zero_iff _ _).mp hd
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hxy : x - y = k • fiberStep := by
      show x - y = k • ((p ^ a * q ^ b * r ^ (c - 1) : ℕ) :
        ZMod (p ^ a * q ^ b * r ^ c))
      rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm k _, ← hk,
        ZMod.natCast_zmod_val]
    calc x = y + (x - y) := by abel
      _ = y + k • fiberStep := by rw [hxy]
  · rintro ⟨k, rfl⟩
    rw [redMap_add, redMap_nsmul, redMap_fiberStep, smul_zero, add_zero]

theorem projR_eq_iff_dvd {p q r a b c : ℕ}
    [NeZero (p ^ a * q ^ b * r ^ c)]
    {x y : ZMod (p ^ a * q ^ b * r ^ c)} :
    projR x = projR y ↔ r ^ c ∣ (x - y).val := by
  have h1 : projR (x - y) = ((x - y).val : ZMod (r ^ c)) :=
    projR_apply _
  constructor
  · intro h
    have : projR (x - y) = 0 := by rw [projR_sub, h, sub_self]
    rw [h1] at this
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  · intro h
    have : projR (x - y) = 0 := by
      rw [h1]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [projR_sub] at this
    exact sub_eq_zero.mp this

/-- `d ∣ M`、`d ∣ x.val`、`r^c ∤ x.val` ⇒ `d ∣ M/r`。 -/
theorem dvd_red_of_dvd {p q r a b c : ℕ} (hr : r.Prime) (hc : 0 < c)
    {d : ℕ} (hdM : d ∣ p ^ a * q ^ b * r ^ c)
    {x : ZMod (p ^ a * q ^ b * r ^ c)}
    (hdx : d ∣ x.val) (hx : ¬ r ^ c ∣ x.val) :
    d ∣ p ^ a * q ^ b * r ^ (c - 1) := by
  obtain ⟨t, ht⟩ := hdM
  have hrt : r ∣ t := by
    by_contra hrt
    have hcop : Nat.Coprime (r ^ c) t :=
      Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrt)
    have hdvd : r ^ c ∣ d * t := by
      rw [← ht]
      exact ⟨p ^ a * q ^ b, by ring⟩
    have : r ^ c ∣ d := hcop.dvd_of_dvd_mul_right hdvd
    exact hx (dvd_trans this hdx)
  obtain ⟨t', rfl⟩ := hrt
  refine ⟨t', ?_⟩
  have hM := modulus_eq_red_mul (p := p) (q := q) (r := r) (a := a)
    (b := b) (c := c) hc
  rw [ht] at hM
  have : (p ^ a * q ^ b * r ^ (c - 1)) * r = (d * t') * r := by
    rw [← hM]; ring
  exact Nat.mul_right_cancel hr.pos this

/-- **Fiber splitting 成对形式**（LL Lemma 4.3）：同一 `r`-纤维的
两个表示中，至少一边 `π_r` 相同。 -/
theorem projR_eq_or_projR_eq_of_fiber {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hc : 0 < c)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B)
    {a₀ b₀ a₁ b₁ : ZMod (p ^ a * q ^ b * r ^ c)}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B)
    {k : ℕ} (hk : a₀ + b₀ = a₁ + b₁ + k • fiberStep) :
    projR a₀ = projR a₁ ∨ projR b₀ = projR b₁ := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hneA, hneB⟩ := hcon
  set x := a₀ - a₁ with hxdef
  set y := b₀ - b₁ with hydef
  have hxy : x + y = k • fiberStep := by
    have : x + y = (a₀ + b₀) - (a₁ + b₁) := by
      rw [hxdef, hydef]; abel
    rw [this, hk]; abel
  have hnx : ¬ r ^ c ∣ x.val := by
    intro hdvd
    exact hneA ((projR_eq_iff_dvd).mpr hdvd)
  have hny : ¬ r ^ c ∣ y.val := by
    intro hdvd
    exact hneB ((projR_eq_iff_dvd).mpr hdvd)
  -- `gcd(M, x.val) ∣ y.val` 及对称式
  have key : ∀ u v : ZMod (p ^ a * q ^ b * r ^ c),
      u + v = k • fiberStep → ¬ r ^ c ∣ u.val →
      Nat.gcd (p ^ a * q ^ b * r ^ c) u.val ∣ v.val := by
    intro u v huv hu
    set d := Nat.gcd (p ^ a * q ^ b * r ^ c) u.val with hddef
    have hdM : d ∣ p ^ a * q ^ b * r ^ c := Nat.gcd_dvd_left _ _
    have hdu : d ∣ u.val := Nat.gcd_dvd_right _ _
    have hdN : d ∣ p ^ a * q ^ b * r ^ (c - 1) :=
      dvd_red_of_dvd hr hc hdM hdu hu
    have hcong : u.val + v.val ≡
        k * (p ^ a * q ^ b * r ^ (c - 1)) [MOD p ^ a * q ^ b * r ^ c] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have e1 : ((u.val + v.val : ℕ) :
          ZMod (p ^ a * q ^ b * r ^ c)) = u + v := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have e2 : ((k * (p ^ a * q ^ b * r ^ (c - 1)) : ℕ) :
          ZMod (p ^ a * q ^ b * r ^ c)) = k • fiberStep := by
        rw [fiberStep, nsmul_eq_mul]
        push_cast
        ring
      rw [e1, e2]
      exact huv
    have hcong_d := Nat.ModEq.of_dvd hdM hcong
    have h1 : u.val + v.val ≡ 0 [MOD d] :=
      hcong_d.trans (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right hdN k))
    have h2 : u.val ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdu
    have h3 : (0 : ℕ) + v.val ≡ 0 [MOD d] :=
      (h2.add_right v.val).symm.trans h1
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using h3)
  have hgcd : Nat.gcd (p ^ a * q ^ b * r ^ c) x.val
      = Nat.gcd (p ^ a * q ^ b * r ^ c) y.val := by
    apply dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (key x y hxy hnx)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (key y x (by rw [add_comm]; exact hxy) hny)
  have hord : addOrderOf (a₀ - a₁) = addOrderOf (b₀ - b₁) := by
    have e1 : addOrderOf x
        = (p ^ a * q ^ b * r ^ c)
          / Nat.gcd (p ^ a * q ^ b * r ^ c) x.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact ZMod.addOrderOf_coe x.val hMpos.ne'
    have e2 : addOrderOf y
        = (p ^ a * q ^ b * r ^ c)
          / Nat.gcd (p ^ a * q ^ b * r ^ c) y.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      exact ZMod.addOrderOf_coe y.val hMpos.ne'
    rw [← hxdef, ← hydef, e1, e2, hgcd]
  have hne : a₀ ≠ a₁ := fun he => hneA (by rw [he])
  exact not_addOrderOf_eq_of_tilesPair h ha₀ ha₁ hb₀ hb₁ hne hord


/-! ## Plane bound：边际均匀分布（Fourier 抽取） -/

theorem geom_sum_eq_zero_of_pow_eq_one {z : ℂ} {n : ℕ}
    (hz : z ^ n = 1) (h1 : z ≠ 1) :
    ∑ k ∈ Finset.range n, z ^ k = 0 := by
  have h := geom_sum_mul z n
  rw [hz, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)

/-- **边际均匀分布**：`Φ_{r^γ} ∣ mask X` 时，`x.val mod r^γ`
落在 `ℓ + ν r^(γ-1)` 的计数与 `ν` 无关（`ℓ < r^(γ-1)`）。 -/
theorem marginal_uniform {p q r a b c γ : ℕ}
    (hr : r.Prime) (hγ : 1 ≤ γ)
    {X : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hΦ : cyclotomic (r ^ γ) ℤ ∣ mask X)
    {ℓ ν : ℕ} (hℓ : ℓ < r ^ (γ - 1)) (hν : ν < r) :
    r * (X.filter (fun x => x.val % r ^ γ = ℓ + ν * r ^ (γ - 1))).card
      = (X.filter (fun x => x.val % r ^ (γ - 1) = ℓ)).card := by
  classical
  set t := r ^ (γ - 1) with htdef
  have htpos : 0 < t := pow_pos hr.pos _
  have hγeq : r ^ γ = t * r := by
    rw [htdef, ← pow_succ, Nat.sub_add_cancel hγ]
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot (r ^ γ) (pow_pos hr.pos γ)
  set η := ζ ^ r with hηdef
  have hη : IsPrimitiveRoot η t :=
    hζ.pow (pow_pos hr.pos γ) (by rw [hγeq]; ring)
  set ω := ζ ^ t with hωdef
  have hω : IsPrimitiveRoot ω r :=
    hζ.pow (pow_pos hr.pos γ) hγeq
  have hζne : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero γ hr.ne_zero)
  -- 计数函数（复数版）
  set Mν : ℕ → ℂ := fun ν' =>
    ((X.filter (fun x => x.val % r ^ γ = ℓ + ν' * t)).card : ℂ)
    with hMνdef
  -- 纤维刻画：`Pℓ` 层按 `ν' = (x.val % r^γ) / t` 分解
  have hfiber : ∀ ν' : ℕ, ν' < r →
      (X.filter (fun x => x.val % t = ℓ)).filter
          (fun x => (x.val % r ^ γ) / t = ν')
        = X.filter (fun x => x.val % r ^ γ = ℓ + ν' * t) := by
    intro ν' hν'
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxX, hxℓ⟩, hxν⟩
      refine ⟨hxX, ?_⟩
      have hmod : (x.val % r ^ γ) % t = ℓ := by
        rw [Nat.mod_mod_of_dvd _ (by rw [hγeq]; exact dvd_mul_right t r)]
        exact hxℓ
      have hdecomp := Nat.div_add_mod (x.val % r ^ γ) t
      rw [hxν, hmod] at hdecomp
      rw [← hdecomp]; ring
    · rintro ⟨hxX, hx⟩
      refine ⟨⟨hxX, ?_⟩, ?_⟩
      · have : x.val % t = (x.val % r ^ γ) % t := by
          rw [Nat.mod_mod_of_dvd _ (by rw [hγeq]; exact dvd_mul_right t r)]
        rw [this, hx]
        rw [mul_comm ν' t, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hℓ]
      · rw [hx, mul_comm ν' t, Nat.add_mul_div_left _ _ htpos,
          Nat.div_eq_of_lt hℓ, zero_add]
  have hsumM : (∑ ν' ∈ Finset.range r, Mν ν')
      = ((X.filter (fun x => x.val % t = ℓ)).card : ℂ) := by
    have hcard : (X.filter (fun x => x.val % t = ℓ)).card
        = ∑ ν' ∈ Finset.range r,
            (X.filter (fun x => x.val % r ^ γ = ℓ + ν' * t)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x => (x.val % r ^ γ) / t)
        (t := Finset.range r)]
      · exact Finset.sum_congr rfl fun ν' hν' =>
          congrArg Finset.card (hfiber ν' (Finset.mem_range.mp hν'))
      · intro x hx
        show x.val % r ^ γ / t ∈ Finset.range r
        rw [Finset.mem_range]
        have h1 : x.val % r ^ γ < t * r := by
          rw [← hγeq]; exact Nat.mod_lt _ (pow_pos hr.pos γ)
        exact (Nat.div_lt_iff_lt_mul htpos).mpr (by rwa [mul_comm t r] at h1)
    rw [hcard]
    push_cast
    rfl
  -- Fourier 系数消失：`∑ ν', Mν ν' * ω^(u ν') = 0`（`r ∤ u`）
  have hfourier : ∀ u : ℕ, ¬ r ∣ u →
      ∑ ν' ∈ Finset.range r, Mν ν' * ω ^ (u * ν') = 0 := by
    intro u hu
    -- 加权求和抽取
    have hweighted : (∑ k ∈ Finset.range t,
        ((η ^ ℓ)⁻¹) ^ k * maskEval X (ζ ^ (u + r * k))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hcop : Nat.Coprime (u + r * k) (r ^ γ) := by
        rw [Nat.coprime_pow_right_iff hγ]
        have hnot : ¬ r ∣ u + r * k := by
          intro hdvd
          apply hu
          have : r ∣ (u + r * k) - r * k :=
            Nat.dvd_sub hdvd (dvd_mul_right r k)
          rwa [Nat.add_sub_cancel] at this
        exact ((Nat.Prime.coprime_iff_not_dvd hr).mpr hnot).symm
      have hprim : IsPrimitiveRoot (ζ ^ (u + r * k)) (r ^ γ) :=
        hζ.pow_of_coprime _ hcop
      have h0 : maskEval X (ζ ^ (u + r * k)) = 0 :=
        (cyclotomic_dvd_mask_iff_maskEval (pow_pos hr.pos γ) hprim).mp hΦ
      rw [h0, mul_zero]
    -- 展开并交换求和
    have hexpand : (∑ k ∈ Finset.range t,
          ((η ^ ℓ)⁻¹) ^ k * maskEval X (ζ ^ (u + r * k)))
        = ∑ x ∈ X, ζ ^ (u * x.val)
            * (∑ k ∈ Finset.range t, ((η ^ ℓ)⁻¹ * η ^ x.val) ^ k) := by
      have step1 : (∑ k ∈ Finset.range t,
            ((η ^ ℓ)⁻¹) ^ k * maskEval X (ζ ^ (u + r * k)))
          = ∑ k ∈ Finset.range t, ∑ x ∈ X,
              ((η ^ ℓ)⁻¹) ^ k * (ζ ^ (u + r * k)) ^ x.val := by
        apply Finset.sum_congr rfl
        intro k _
        show ((η ^ ℓ)⁻¹) ^ k * (∑ x ∈ X, (ζ ^ (u + r * k)) ^ x.val) = _
        rw [Finset.mul_sum]
      rw [step1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      show ((η ^ ℓ)⁻¹) ^ k * (ζ ^ (u + r * k)) ^ x.val
          = ζ ^ (u * x.val) * ((η ^ ℓ)⁻¹ * η ^ x.val) ^ k
      have e1 : (ζ ^ (u + r * k)) ^ x.val
          = ζ ^ (u * x.val) * (η ^ x.val) ^ k := by
        rw [← pow_mul, Nat.add_mul, pow_add]
        congr 1
        rw [hηdef, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [e1, mul_pow]
      ring
    rw [hexpand] at hweighted
    -- 内层几何和：`x.val % t = ℓ` 时为 `t`，否则为 `0`
    have hinner : ∀ x : ZMod (p ^ a * q ^ b * r ^ c),
        (∑ k ∈ Finset.range t, ((η ^ ℓ)⁻¹ * η ^ x.val) ^ k)
          = if x.val % t = ℓ then (t : ℂ) else 0 := by
      intro x
      by_cases hx : x.val % t = ℓ
      · rw [if_pos hx]
        have hηx : η ^ x.val = η ^ ℓ := by
          have e : η ^ x.val = η ^ (x.val % t) :=
            pow_eq_of_modEq hη.pow_eq_one (Nat.mod_modEq x.val t).symm
          rw [hx] at e
          exact e
        have : (η ^ ℓ)⁻¹ * η ^ x.val = 1 := by
          rw [hηx, inv_mul_cancel₀]
          exact pow_ne_zero _ (hη.ne_zero htpos.ne')
        simp [this]
      · rw [if_neg hx]
        apply geom_sum_eq_zero_of_pow_eq_one
        · have e : ((η ^ ℓ)⁻¹ * η ^ x.val) ^ t
              = ((η ^ t) ^ ℓ)⁻¹ * (η ^ t) ^ x.val := by
            rw [mul_pow, ← inv_pow, ← pow_mul, ← pow_mul,
              mul_comm ℓ t, mul_comm x.val t, pow_mul, pow_mul,
              inv_pow, inv_pow]
          rw [e, hη.pow_eq_one]
          simp
        · intro hbase
          apply hx
          have hηx : η ^ x.val = η ^ ℓ := by
            have hne : η ^ ℓ ≠ 0 := pow_ne_zero _ (hη.ne_zero htpos.ne')
            have h2 := congrArg (η ^ ℓ * ·) hbase
            rwa [mul_inv_cancel_left₀ hne, mul_one] at h2
          have e : η ^ (x.val % t) = η ^ ℓ := by
            have e1 : η ^ x.val = η ^ (x.val % t) :=
              pow_eq_of_modEq hη.pow_eq_one (Nat.mod_modEq x.val t).symm
            rw [hηx] at e1
            exact e1.symm
          exact hη.pow_inj (Nat.mod_lt _ htpos) hℓ e
    rw [Finset.sum_congr rfl (fun x _ => by rw [hinner x])] at hweighted
    -- 化为 `t * ζ^(uℓ) * ∑ ν', Mν ν' ω^(uν') = 0`
    have hgroup : (∑ x ∈ X, ζ ^ (u * x.val)
          * (if x.val % t = ℓ then (t : ℂ) else 0))
        = (t : ℂ) * ζ ^ (u * ℓ)
            * (∑ ν' ∈ Finset.range r, Mν ν' * ω ^ (u * ν')) := by
      have hfilter : (∑ x ∈ X, ζ ^ (u * x.val)
            * (if x.val % t = ℓ then (t : ℂ) else 0))
          = ∑ x ∈ X.filter (fun x => x.val % t = ℓ),
              ζ ^ (u * x.val) * (t : ℂ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x.val % t = ℓ <;> simp [hx]
      rw [hfilter]
      have h1 : (∑ x ∈ X.filter (fun x => x.val % t = ℓ),
            ζ ^ (u * x.val) * (t : ℂ))
          = (t : ℂ) * ∑ x ∈ X.filter (fun x => x.val % t = ℓ),
              ζ ^ (u * x.val) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [h1]
      have hgroup2 : (∑ x ∈ X.filter (fun x => x.val % t = ℓ),
            ζ ^ (u * x.val))
          = ζ ^ (u * ℓ)
            * ∑ ν' ∈ Finset.range r, Mν ν' * ω ^ (u * ν') := by
        rw [← Finset.sum_fiberwise_of_maps_to
        (s := X.filter (fun x => x.val % t = ℓ))
        (g := fun x : ZMod (p ^ a * q ^ b * r ^ c) =>
          (x.val % r ^ γ) / t)
        (t := Finset.range r)
        (f := fun x : ZMod (p ^ a * q ^ b * r ^ c) =>
          (ζ ^ (u * x.val) : ℂ))]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ν' hν'
          rw [hfiber ν' (Finset.mem_range.mp hν')]
          rw [Finset.sum_congr rfl (g := fun _ =>
            ζ ^ (u * ℓ) * ω ^ (u * ν'))]
          · rw [Finset.sum_const, nsmul_eq_mul]
            show Mν ν' * (ζ ^ (u * ℓ) * ω ^ (u * ν'))
                = ζ ^ (u * ℓ) * (Mν ν' * ω ^ (u * ν'))
            ring
          · intro x hx
            rw [Finset.mem_filter] at hx
            have hmodeq : u * x.val ≡ u * (ℓ + ν' * t) [MOD r ^ γ] :=
              Nat.ModEq.mul_left u (by
                rw [Nat.ModEq, hx.2,
                  Nat.mod_eq_of_lt (by
                    have hν'r : ν' ≤ r - 1 := by
                      have := Finset.mem_range.mp hν'
                      omega
                    have h1 : ℓ + ν' * t < t + (r - 1) * t :=
                      Nat.add_lt_add_of_lt_of_le hℓ
                        (Nat.mul_le_mul_right t hν'r)
                    have h2 : t + (r - 1) * t = t * r := by
                      calc t + (r - 1) * t = (1 + (r - 1)) * t := by ring
                        _ = r * t := by
                            rw [Nat.add_sub_cancel' hr.pos]
                        _ = t * r := mul_comm _ _
                    rw [hγeq]
                    omega)])
            have hpow : ζ ^ (u * x.val) = ζ ^ (u * (ℓ + ν' * t)) :=
              pow_eq_of_modEq hζ.pow_eq_one hmodeq
            rw [hpow]
            show ζ ^ (u * (ℓ + ν' * t)) = ζ ^ (u * ℓ) * ω ^ (u * ν')
            rw [hωdef, ← pow_mul, ← pow_add]
            congr 1
            ring
        · intro x hx
          show x.val % r ^ γ / t ∈ Finset.range r
          rw [Finset.mem_range]
          have h1 : x.val % r ^ γ < t * r := by
            rw [← hγeq]; exact Nat.mod_lt _ (pow_pos hr.pos γ)
          exact (Nat.div_lt_iff_lt_mul htpos).mpr (by rwa [mul_comm t r] at h1)
      rw [hgroup2]
      ring
    rw [hgroup] at hweighted
    have htne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htpos.ne'
    have hζune : ζ ^ (u * ℓ) ≠ 0 := pow_ne_zero _ hζne
    exact (mul_eq_zero.mp hweighted).resolve_left
      (mul_ne_zero htne hζune)
  -- Fourier 反演
  have hinv : (r : ℂ) * Mν ν = ∑ ν' ∈ Finset.range r, Mν ν' := by
    have hT : (∑ u ∈ Finset.range r, ((ω ^ ν)⁻¹) ^ u
          * (∑ ν' ∈ Finset.range r, Mν ν' * ω ^ (u * ν')))
        = ∑ ν' ∈ Finset.range r, Mν ν' := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro u hu hu0
        rw [Finset.mem_range] at hu
        have hnot : ¬ r ∣ u := by
          intro hdvd
          obtain ⟨k, hk⟩ := hdvd
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp at hk; exact hu0 hk
          · have : r ≤ u := by
              rw [hk]
              exact Nat.le_mul_of_pos_right r hkpos
            omega
        rw [hfourier u hnot, mul_zero]
      · simp [hr.pos]
    have hT2 : (∑ u ∈ Finset.range r, ((ω ^ ν)⁻¹) ^ u
          * (∑ ν' ∈ Finset.range r, Mν ν' * ω ^ (u * ν')))
        = (r : ℂ) * Mν ν := by
      have step1 : (∑ u ∈ Finset.range r, ((ω ^ ν)⁻¹) ^ u
            * (∑ ν' ∈ Finset.range r, Mν ν' * ω ^ (u * ν')))
          = ∑ ν' ∈ Finset.range r, ∑ u ∈ Finset.range r,
              Mν ν' * (((ω ^ ν)⁻¹) ^ u * ω ^ (u * ν')) := by
        have e : (∑ u ∈ Finset.range r, ((ω ^ ν)⁻¹) ^ u
              * (∑ ν' ∈ Finset.range r, Mν ν' * ω ^ (u * ν')))
            = ∑ u ∈ Finset.range r, ∑ ν' ∈ Finset.range r,
                ((ω ^ ν)⁻¹) ^ u * (Mν ν' * ω ^ (u * ν')) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
        rw [e, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ν' _
        apply Finset.sum_congr rfl
        intro u _
        ring
      rw [step1, Finset.sum_eq_single ν]
      · rw [← Finset.mul_sum]
        have hgeom : (∑ u ∈ Finset.range r,
              ((ω ^ ν)⁻¹) ^ u * ω ^ (u * ν)) = (r : ℂ) := by
          have hsum1 : (∑ u ∈ Finset.range r,
                ((ω ^ ν)⁻¹) ^ u * ω ^ (u * ν))
              = ∑ _u ∈ Finset.range r, (1 : ℂ) := by
            apply Finset.sum_congr rfl
            intro u _
            have hωne : ω ≠ 0 := hω.ne_zero hr.ne_zero
            rw [mul_comm u ν, pow_mul, ← mul_pow,
              inv_mul_cancel₀ (pow_ne_zero _ hωne), one_pow]
          rw [hsum1]
          simp
        rw [hgeom, mul_comm]
      · intro ν' hν' hν'ν
        rw [Finset.mem_range] at hν'
        rw [← Finset.mul_sum]
        have hgeom : (∑ u ∈ Finset.range r,
              ((ω ^ ν)⁻¹) ^ u * ω ^ (u * ν')) = 0 := by
          have hbase : ∀ u : ℕ,
              ((ω ^ ν)⁻¹) ^ u * ω ^ (u * ν')
                = ((ω ^ ν)⁻¹ * ω ^ ν') ^ u := by
            intro u
            rw [mul_pow, mul_comm u ν', pow_mul]
          rw [Finset.sum_congr rfl (fun u _ => hbase u)]
          apply geom_sum_eq_zero_of_pow_eq_one
          · have e : ((ω ^ ν)⁻¹ * ω ^ ν') ^ r
                = ((ω ^ r) ^ ν)⁻¹ * (ω ^ r) ^ ν' := by
              rw [mul_pow, ← inv_pow, ← pow_mul, ← pow_mul,
                mul_comm ν r, mul_comm ν' r, pow_mul, pow_mul,
                inv_pow, inv_pow]
            rw [e, hω.pow_eq_one]
            simp
          · intro hbase1
            apply hν'ν
            have hωeq : ω ^ ν' = ω ^ ν := by
              have hne : ω ^ ν ≠ 0 :=
                pow_ne_zero _ (hω.ne_zero hr.ne_zero)
              have h2 := congrArg (ω ^ ν * ·) hbase1
              rwa [mul_inv_cancel_left₀ hne, mul_one] at h2
            exact hω.pow_inj hν' hν hωeq
        rw [hgeom, mul_zero]
      · intro hνnot
        rw [Finset.mem_range] at hνnot
        exact absurd hν hνnot
    rw [← hT, hT2]
  -- 回到自然数
  have hfinal : ((r * (X.filter
        (fun x => x.val % r ^ γ = ℓ + ν * r ^ (γ - 1))).card : ℕ) : ℂ)
      = ((X.filter (fun x => x.val % r ^ (γ - 1) = ℓ)).card : ℂ) := by
    push_cast
    rw [← hsumM]
    exact hinv
  exact Nat.cast_injective hfinal


/-! ## Plane bound：数字阵列引理 -/

/-- 数字阵列引理：`n : ZMod (r^c) → ℕ` 在层级集 `S` 上边际均匀
⇒ `r^|S| * n t₀ ≤ ∑ n`。对 `c` 归纳。 -/
theorem plane_array_le {r : ℕ} [NeZero r] (hr : r.Prime) :
    ∀ (c : ℕ) (n : ZMod (r ^ c) → ℕ) (S : Finset ℕ),
      S ⊆ Finset.Icc 1 c →
      (∀ γ ∈ S, ∀ ℓ : ℕ, ℓ < r ^ (γ - 1) → ∀ ν : ℕ, ν < r →
        r * (∑ t ∈ Finset.univ.filter
              (fun t => t.val % r ^ γ = ℓ + ν * r ^ (γ - 1)), n t)
          = ∑ t ∈ Finset.univ.filter
              (fun t => t.val % r ^ (γ - 1) = ℓ), n t) →
      ∀ t₀ : ZMod (r ^ c), r ^ S.card * n t₀ ≤ ∑ t, n t := by
  intro c
  induction c with
  | zero =>
    intro n S hS _ t₀
    have hSempty : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro γ hγ
      have := hS hγ
      rw [Finset.mem_Icc] at this
      omega
    rw [hSempty]
    simp only [Finset.card_empty, pow_zero, one_mul]
    exact Finset.single_le_sum (fun t _ => Nat.zero_le _) (Finset.mem_univ t₀)
  | succ c ih =>
    intro n S hS hmarg t₀
    classical
    -- 降阶投影与纤维和
    set f : ZMod (r ^ (c + 1)) → ZMod (r ^ c) :=
      ⇑(ZMod.castHom (⟨r, pow_succ r c⟩ : r ^ c ∣ r ^ (c + 1))
        (ZMod (r ^ c))) with hfdef
    have hfval : ∀ t : ZMod (r ^ (c + 1)), (f t).val = t.val % r ^ c := by
      intro t
      have h1 : f t = (t.val : ZMod (r ^ c)) := by
        show ZMod.castHom _ _ t = _
        conv_lhs => rw [← ZMod.natCast_zmod_val t]
        exact map_natCast _ _
      rw [h1, ZMod.val_natCast]
    set n' : ZMod (r ^ c) → ℕ := fun s =>
      ∑ t ∈ Finset.univ.filter (fun t => f t = s), n t with hn'def
    set S' := S.filter (· ≤ c) with hS'def
    have hsum_fiber : ∀ P : ZMod (r ^ c) → Prop,
        ∀ [DecidablePred P],
        (∑ s ∈ Finset.univ.filter P, n' s)
          = ∑ t ∈ Finset.univ.filter (fun t => P (f t)), n t := by
      intro P _
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun t => P (f t)))
        (t := Finset.univ.filter P) (g := f) (f := n)]
      · apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.mem_filter] at hs
        show (∑ t ∈ Finset.univ.filter (fun t => f t = s), n t)
            = ∑ t ∈ (Finset.univ.filter
                (fun t => P (f t))).filter (fun t => f t = s), n t
        congr 1
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hft
          exact ⟨by rw [hft]; exact hs.2, hft⟩
        · rintro ⟨-, hft⟩; exact hft
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, ht.2⟩
    have hsum_n' : (∑ s, n' s) = ∑ t, n t := by
      have h := hsum_fiber (fun _ => True)
      simpa using h
    -- `n'` 的边际均匀
    have hmarg' : ∀ γ ∈ S', ∀ ℓ : ℕ, ℓ < r ^ (γ - 1) →
        ∀ ν : ℕ, ν < r →
        r * (∑ s ∈ Finset.univ.filter
              (fun s => s.val % r ^ γ = ℓ + ν * r ^ (γ - 1)), n' s)
          = ∑ s ∈ Finset.univ.filter
              (fun s => s.val % r ^ (γ - 1) = ℓ), n' s := by
      intro γ hγS' ℓ hℓ ν hν
      rw [hS'def, Finset.mem_filter] at hγS'
      obtain ⟨hγS, hγc⟩ := hγS'
      have hγ1 : 1 ≤ γ := (Finset.mem_Icc.mp (hS hγS)).1
      have hmodγ : ∀ t : ZMod (r ^ (c + 1)),
          (f t).val % r ^ γ = t.val % r ^ γ := by
        intro t
        rw [hfval, Nat.mod_mod_of_dvd _
          (pow_dvd_pow r hγc)]
      have hmodγ1 : ∀ t : ZMod (r ^ (c + 1)),
          (f t).val % r ^ (γ - 1) = t.val % r ^ (γ - 1) := by
        intro t
        rw [hfval, Nat.mod_mod_of_dvd _
          (pow_dvd_pow r (by omega : γ - 1 ≤ c))]
      rw [hsum_fiber (fun s => s.val % r ^ γ = ℓ + ν * r ^ (γ - 1)),
        hsum_fiber (fun s => s.val % r ^ (γ - 1) = ℓ)]
      have e1 : Finset.univ.filter
            (fun t => (f t).val % r ^ γ = ℓ + ν * r ^ (γ - 1))
          = Finset.univ.filter
            (fun t => t.val % r ^ γ = ℓ + ν * r ^ (γ - 1)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmodγ]
      have e2 : Finset.univ.filter
            (fun t => (f t).val % r ^ (γ - 1) = ℓ)
          = Finset.univ.filter
            (fun t => t.val % r ^ (γ - 1) = ℓ) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmodγ1]
      rw [e1, e2]
      exact hmarg γ hγS ℓ hℓ ν hν
    have hS'sub : S' ⊆ Finset.Icc 1 c := by
      intro γ hγ
      rw [hS'def, Finset.mem_filter] at hγ
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (hS hγ.1)).1, hγ.2⟩
    have hih := ih n' S' hS'sub hmarg' (f t₀)
    rw [hsum_n'] at hih
    by_cases htop : c + 1 ∈ S
    · -- 顶层在 `S` 中：`r * n t₀ = n' (f t₀)`
      have hScard : S.card = S'.card + 1 := by
        have herase : S' = S.erase (c + 1) := by
          ext γ
          rw [hS'def, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hγS, hγc⟩
            exact ⟨by omega, hγS⟩
          · rintro ⟨hne, hγS⟩
            have hγle := (Finset.mem_Icc.mp (hS hγS)).2
            exact ⟨hγS, by omega⟩
        rw [herase, Finset.card_erase_of_mem htop]
        have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨c + 1, htop⟩
        omega
      have ht₀val : t₀.val < r ^ (c + 1) :=
        ZMod.val_lt t₀
      set ℓ := t₀.val % r ^ c with hℓdef
      set ν := t₀.val / r ^ c with hνdef
      have hℓ : ℓ < r ^ c := Nat.mod_lt _ (pow_pos hr.pos c)
      have hν : ν < r := by
        apply (Nat.div_lt_iff_lt_mul (pow_pos hr.pos c)).mpr
        rw [mul_comm]
        calc t₀.val < r ^ (c + 1) := ht₀val
          _ = r ^ c * r := by rw [pow_succ]
      have hm := hmarg (c + 1) htop ℓ
        (by rwa [Nat.add_sub_cancel] ) ν hν
      rw [Nat.add_sub_cancel] at hm
      -- 左边过滤集是单点 `{t₀}`
      have hsingle : Finset.univ.filter
            (fun t : ZMod (r ^ (c + 1)) =>
              t.val % r ^ (c + 1) = ℓ + ν * r ^ c)
          = {t₀} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        have htval : t.val < r ^ (c + 1) :=
          ZMod.val_lt t
        rw [Nat.mod_eq_of_lt htval]
        constructor
        · intro h
          apply ZMod.val_injective (r ^ (c + 1))
          rw [h, hℓdef, hνdef]
          have hmd := Nat.mod_add_div t₀.val (r ^ c)
          have hmd2 : t₀.val % r ^ c + (t₀.val / r ^ c) * r ^ c
              = t₀.val := by
            calc t₀.val % r ^ c + (t₀.val / r ^ c) * r ^ c
                = t₀.val % r ^ c + r ^ c * (t₀.val / r ^ c) := by ring
              _ = t₀.val := hmd
          omega
        · intro h
          rw [h, hℓdef, hνdef]
          have hmd := Nat.mod_add_div t₀.val (r ^ c)
          have hmd2 : t₀.val % r ^ c + (t₀.val / r ^ c) * r ^ c
              = t₀.val := by
            calc t₀.val % r ^ c + (t₀.val / r ^ c) * r ^ c
                = t₀.val % r ^ c + r ^ c * (t₀.val / r ^ c) := by ring
              _ = t₀.val := hmd
          omega
      rw [hsingle] at hm
      simp only [Finset.sum_singleton] at hm
      -- 右边等于 `n' (f t₀)`
      have hright : (∑ t ∈ Finset.univ.filter
            (fun t : ZMod (r ^ (c + 1)) => t.val % r ^ c = ℓ), n t)
          = n' (f t₀) := by
        show _ = ∑ t ∈ Finset.univ.filter (fun t => f t = f t₀), n t
        congr 1
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          apply ZMod.val_injective (r ^ c)
          rw [hfval, hfval, h, hℓdef]
        · intro h
          have := congrArg ZMod.val h
          rw [hfval, hfval] at this
          rw [this, hℓdef]
      rw [hright] at hm
      -- 组装
      calc r ^ S.card * n t₀
          = r ^ S'.card * (r * n t₀) := by
            rw [hScard, pow_succ]
            ring
        _ = r ^ S'.card * n' (f t₀) := by rw [hm]
        _ ≤ ∑ t, n t := hih
    · -- 顶层不在 `S` 中：`S' = S`，`n t₀ ≤ n' (f t₀)`
      have hS'eq : S' = S := by
        ext γ
        rw [hS'def, Finset.mem_filter]
        constructor
        · rintro ⟨hγS, -⟩; exact hγS
        · intro hγS
          have hγle := (Finset.mem_Icc.mp (hS hγS)).2
          exact ⟨hγS, by
            by_contra hgt
            push Not at hgt
            have : γ = c + 1 := by omega
            exact htop (this ▸ hγS)⟩
      have hle : n t₀ ≤ n' (f t₀) := by
        show n t₀ ≤ ∑ t ∈ Finset.univ.filter (fun t => f t = f t₀), n t
        exact Finset.single_le_sum (fun t _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, rfl⟩)
      calc r ^ S.card * n t₀
          ≤ r ^ S'.card * n' (f t₀) := by
            rw [hS'eq]
            exact Nat.mul_le_mul_left _ hle
        _ ≤ ∑ t, n t := hih

/-- **Plane bound**（[24, Lemma 2.3] 本情形版）：
`p, q ∣ |Y|` 时 `X` 与任一 `π_r` 平面的交 `≤ p^(a-1) q^(b-1)`。 -/
theorem plane_card_le {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {X Y : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair X Y) (hpY : p ∣ Y.card) (hqY : q ∣ Y.card)
    (t : ZMod (r ^ c)) :
    (X.filter (fun x => projR x = t)).card
      ≤ p ^ (a - 1) * q ^ (b - 1) := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  set S := pureLevelsMask X r c with hSdef
  set n : ZMod (r ^ c) → ℕ := fun s =>
    (X.filter (fun x => projR x = s)).card with hndef
  -- 纤维计数恒等式
  have hfiber_sum : ∀ P : ZMod (r ^ c) → Prop, ∀ [DecidablePred P],
      (∑ s ∈ Finset.univ.filter P, n s)
        = (X.filter (fun x => P (projR x))).card := by
    intro P _
    rw [Finset.card_eq_sum_card_fiberwise
      (s := X.filter (fun x => P (projR x)))
      (t := Finset.univ.filter P) (f := projR)]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_filter] at hs
      show (X.filter (fun x => projR x = s)).card
          = ((X.filter (fun x => P (projR x))).filter
            (fun x => projR x = s)).card
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxX, hxs⟩
        exact ⟨⟨hxX, by rw [hxs]; exact hs.2⟩, hxs⟩
      · rintro ⟨⟨hxX, -⟩, hxs⟩; exact ⟨hxX, hxs⟩
    · intro x hx
      have hx' : x ∈ X.filter (fun x => P (projR x)) := hx
      rw [Finset.mem_filter] at hx'
      show projR x ∈ Finset.univ.filter P
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx'.2⟩
  have hprojval : ∀ x : ZMod (p ^ a * q ^ b * r ^ c),
      (projR x).val = x.val % r ^ c := by
    intro x
    rw [projR_apply, ZMod.val_natCast]
  -- 边际均匀（`n` 版）
  have hmarg : ∀ γ ∈ S, ∀ ℓ : ℕ, ℓ < r ^ (γ - 1) →
      ∀ ν : ℕ, ν < r →
      r * (∑ s ∈ Finset.univ.filter
            (fun s => s.val % r ^ γ = ℓ + ν * r ^ (γ - 1)), n s)
        = ∑ s ∈ Finset.univ.filter
            (fun s => s.val % r ^ (γ - 1) = ℓ), n s := by
    intro γ hγS ℓ hℓ ν hν
    rw [hSdef, mem_pureLevelsMask] at hγS
    obtain ⟨hγ1, hγc, hΦ⟩ := hγS
    have hmodγ : ∀ x : ZMod (p ^ a * q ^ b * r ^ c),
        (projR x).val % r ^ γ = x.val % r ^ γ := by
      intro x
      rw [hprojval, Nat.mod_mod_of_dvd _ (pow_dvd_pow r hγc)]
    have hmodγ1 : ∀ x : ZMod (p ^ a * q ^ b * r ^ c),
        (projR x).val % r ^ (γ - 1) = x.val % r ^ (γ - 1) := by
      intro x
      rw [hprojval, Nat.mod_mod_of_dvd _
        (pow_dvd_pow r (by omega : γ - 1 ≤ c))]
    rw [hfiber_sum (fun s => s.val % r ^ γ = ℓ + ν * r ^ (γ - 1)),
      hfiber_sum (fun s => s.val % r ^ (γ - 1) = ℓ)]
    have e1 : X.filter
          (fun x => (projR x).val % r ^ γ = ℓ + ν * r ^ (γ - 1))
        = X.filter (fun x => x.val % r ^ γ = ℓ + ν * r ^ (γ - 1)) := by
      ext x
      simp only [Finset.mem_filter, hmodγ]
    have e2 : X.filter
          (fun x => (projR x).val % r ^ (γ - 1) = ℓ)
        = X.filter (fun x => x.val % r ^ (γ - 1) = ℓ) := by
      ext x
      simp only [Finset.mem_filter, hmodγ1]
    rw [e1, e2]
    exact marginal_uniform hr hγ1 hΦ hℓ hν
  have hSsub : S ⊆ Finset.Icc 1 c := by
    intro γ hγ
    rw [hSdef, mem_pureLevelsMask] at hγ
    rw [Finset.mem_Icc]
    exact ⟨hγ.1, hγ.2.1⟩
  have harray := plane_array_le hr c n S hSsub hmarg t
  have hsumn : (∑ s, n s) = X.card := by
    have h1 := hfiber_sum (fun _ => True)
    simpa using h1
  rw [hsumn] at harray
  -- 基数公式与指数界
  obtain ⟨hcardX, -, -, -⟩ :=
    pureLevelsMask_partition hp hq hr hpq hpr hqr h
  set u := (pureLevelsMask X p a).card with hudef
  set v := (pureLevelsMask X q b).card with hvdef
  have hnt : n t ≤ p ^ u * q ^ v := by
    have hle : n t * r ^ S.card ≤ (p ^ u * q ^ v) * r ^ S.card := by
      calc n t * r ^ S.card = r ^ S.card * n t := by ring
        _ ≤ X.card := harray
        _ = (p ^ u * q ^ v) * r ^ S.card := by
            rw [hcardX]
    exact Nat.le_of_mul_le_mul_right hle (pow_pos hr.pos _)
  have hcard_mul : X.card * Y.card = p ^ a * q ^ b * r ^ c := by
    have h1 := card_mul_of_tilesPair h
    rwa [ZMod.card] at h1
  have hu_le : u ≤ a - 1 := by
    have hu_a : u ≤ a := by
      have hsub : pureLevelsMask X p a ⊆ Finset.Icc 1 a := by
        intro γ hγ
        rw [mem_pureLevelsMask] at hγ
        rw [Finset.mem_Icc]
        exact ⟨hγ.1, hγ.2.1⟩
      calc u ≤ (Finset.Icc 1 a).card := Finset.card_le_card hsub
        _ = a := by rw [Nat.card_Icc]; omega
    by_contra hgt
    push Not at hgt
    have hua : u = a := by omega
    have hdvd : p ^ (a + 1) ∣ p ^ a * q ^ b * r ^ c := by
      have h1 : p ^ a ∣ X.card := by
        have hcardX' : X.card = p ^ u * q ^ v * r ^ S.card := hcardX
        rw [hcardX', ← hua]
        exact ⟨q ^ v * r ^ S.card, by ring⟩
      have h2 : p ^ a * p ∣ X.card * Y.card :=
        Nat.mul_dvd_mul h1 hpY
      rw [hcard_mul] at h2
      rw [pow_succ]
      exact h2
    obtain ⟨k, hk⟩ := hdvd
    have hpk : p * k = q ^ b * r ^ c := by
      have h1 : p ^ a * (p * k) = p ^ a * (q ^ b * r ^ c) := by
        calc p ^ a * (p * k) = (p ^ a * p) * k := by ring
          _ = p ^ (a + 1) * k := by rw [pow_succ]
          _ = p ^ a * q ^ b * r ^ c := hk.symm
          _ = p ^ a * (q ^ b * r ^ c) := by ring
      exact Nat.mul_left_cancel (pow_pos hp.pos a) h1
    have hdvd2 : p ∣ q ^ b * r ^ c := ⟨k, hpk.symm⟩
    rcases (hp.dvd_mul.mp hdvd2) with hd | hd
    · by_cases hb0 : b = 0
      · rw [hb0, pow_zero] at hd
        exact hp.not_dvd_one hd
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
          (hp.dvd_of_dvd_pow hd))
    · by_cases hc0 : c = 0
      · rw [hc0, pow_zero] at hd
        exact hp.not_dvd_one hd
      · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp
          (hp.dvd_of_dvd_pow hd))
  have hv_le : v ≤ b - 1 := by
    have hv_b : v ≤ b := by
      have hsub : pureLevelsMask X q b ⊆ Finset.Icc 1 b := by
        intro γ hγ
        rw [mem_pureLevelsMask] at hγ
        rw [Finset.mem_Icc]
        exact ⟨hγ.1, hγ.2.1⟩
      calc v ≤ (Finset.Icc 1 b).card := Finset.card_le_card hsub
        _ = b := by rw [Nat.card_Icc]; omega
    by_contra hgt
    push Not at hgt
    have hvb : v = b := by omega
    have hdvd : q ^ (b + 1) ∣ p ^ a * q ^ b * r ^ c := by
      have h1 : q ^ b ∣ X.card := by
        have hcardX' : X.card = p ^ u * q ^ v * r ^ S.card := hcardX
        rw [hcardX', ← hvb]
        exact ⟨p ^ u * r ^ S.card, by ring⟩
      have h2 : q ^ b * q ∣ X.card * Y.card :=
        Nat.mul_dvd_mul h1 hqY
      rw [hcard_mul] at h2
      have h3 : q ^ (b + 1) ∣ p ^ a * q ^ b * r ^ c := by
        rw [pow_succ]
        exact h2
      exact h3
    obtain ⟨k, hk⟩ := hdvd
    have hqk : q * k = p ^ a * r ^ c := by
      have h1 : q ^ b * (q * k) = q ^ b * (p ^ a * r ^ c) := by
        calc q ^ b * (q * k) = (q ^ b * q) * k := by ring
          _ = q ^ (b + 1) * k := by rw [pow_succ]
          _ = p ^ a * q ^ b * r ^ c := hk.symm
          _ = q ^ b * (p ^ a * r ^ c) := by ring
      exact Nat.mul_left_cancel (pow_pos hq.pos b) h1
    have hdvd2 : q ∣ p ^ a * r ^ c := ⟨k, hqk.symm⟩
    rcases (hq.dvd_mul.mp hdvd2) with hd | hd
    · by_cases ha0 : a = 0
      · rw [ha0, pow_zero] at hd
        exact hq.not_dvd_one hd
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
          (hq.dvd_of_dvd_pow hd)).symm
    · by_cases hc0 : c = 0
      · rw [hc0, pow_zero] at hd
        exact hq.not_dvd_one hd
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp
          (hq.dvd_of_dvd_pow hd))
  calc (X.filter (fun x => projR x = t)).card = n t := rfl
    _ ≤ p ^ u * q ^ v := hnt
    _ ≤ p ^ (a - 1) * q ^ (b - 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hu_le)
          (Nat.pow_le_pow_right hq.pos hv_le)


/-! ## Uniform splitting（Prop. 6.1 本情形版） -/

theorem addOrderOf_fiberStep {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hc : 0 < c) :
    addOrderOf (fiberStep (p := p) (q := q) (r := r) (a := a)
      (b := b) (c := c)) = r := by
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  have hNpos : 0 < p ^ a * q ^ b * r ^ (c - 1) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos _)
  have hgcd : Nat.gcd (p ^ a * q ^ b * r ^ c)
        (p ^ a * q ^ b * r ^ (c - 1))
      = p ^ a * q ^ b * r ^ (c - 1) := by
    apply dvd_antisymm (Nat.gcd_dvd_right _ _)
    apply Nat.dvd_gcd _ dvd_rfl
    rw [modulus_eq_red_mul hc]
    exact dvd_mul_right _ _
  show addOrderOf ((p ^ a * q ^ b * r ^ (c - 1) : ℕ) :
    ZMod (p ^ a * q ^ b * r ^ c)) = r
  rw [ZMod.addOrderOf_coe _ hMpos.ne', hgcd,
    modulus_eq_red_mul hc, Nat.mul_div_cancel_left r hNpos]

/-- 两边不能同时有 `M/r ∈ Div`。 -/
theorem not_divMem_or_not_divMem {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) : ¬ DivMemR A ∨ ¬ DivMemR B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, x', hx', hordx⟩, ⟨y, hy, y', hy', hordy⟩⟩ := hcon
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  have hne : x ≠ x' := by
    intro he
    rw [he, sub_self, addOrderOf_zero] at hordx
    have := hr.two_le
    omega
  exact not_addOrderOf_eq_of_tilesPair h hx hx' hy hy' hne
    (by rw [hordx, hordy])

/-- **Uniform splitting**（LL Prop. 6.1）：`M/r ∉ Div(Y)` 且
门槛成立时，`r` 方向 uniform `(Y,X)` 奇偶。 -/
theorem uniform_of_not_divMem {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hthresh : p ^ (a - 1) * q ^ (b - 1) < r)
    {X Y : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair X Y) (hpY : p ∣ Y.card) (hqY : q ∣ Y.card)
    (hdiv : ¬ DivMemR Y) : UniformBA X Y := by
  classical
  haveI : NeZero (p ^ a * q ^ b * r ^ c) :=
    ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c) |>.ne'⟩
  intro x₀ hx₀ y₀ hy₀ x₁ hx₁ y₁ hy₁ hk
  obtain ⟨k, hk⟩ := hk
  by_contra hne
  -- fiber splitting 成对形式给出 `π_r x₀ = π_r x₁`
  have hx01 : projR x₀ = projR x₁ := by
    rcases projR_eq_or_projR_eq_of_fiber hp hq hr hc h
        hx₀ hy₀ hx₁ hy₁ hk with h1 | h1
    · exact h1
    · exact absurd h1 hne
  -- 整条纤维的表示
  have hrep : ∀ ν : ℕ, ∃ x' ∈ X, ∃ y' ∈ Y,
      x' + y' = x₀ + y₀ + ν • fiberStep := by
    intro ν
    obtain ⟨⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, hsum⟩ :=
      h.surjective (x₀ + y₀ + ν • fiberStep)
    exact ⟨x', hx', y', hy', hsum⟩
  choose xf hxf yf hyf hsumf using hrep
  -- 每条纤维表示的 `X` 侧 `π_r` 都等于 `π_r x₀`
  have hproj : ∀ ν : ℕ, projR (xf ν) = projR x₀ := by
    intro ν
    rcases projR_eq_or_projR_eq_of_fiber hp hq hr hc h
        (hxf ν) (hyf ν) hx₀ hy₀ (hsumf ν) with h1 | h1
    · exact h1
    · -- `π_r (yf ν) = π_r y₀` 时与 `(x₁,y₁)` 比较得矛盾，
      -- 除非 `π_r (xf ν) = π_r x₀`
      by_contra hne2
      have hsum1 : xf ν + yf ν = x₁ + y₁ + (k + ν) • fiberStep := by
        rw [hsumf ν, hk, add_nsmul]
        abel
      rcases projR_eq_or_projR_eq_of_fiber hp hq hr hc h
          (hxf ν) (hyf ν) hx₁ hy₁ hsum1 with h2 | h2
      · exact hne2 (by rw [h2, hx01])
      · exact hne (by rw [← h1, h2])
  -- `ν ↦ xf ν` 在 `range r` 上单射（否则 `M/r ∈ Div(Y)`）
  have hstep_ord : addOrderOf (fiberStep (p := p) (q := q) (r := r)
        (a := a) (b := b) (c := c)) = r :=
      addOrderOf_fiberStep hp hq hr hc
  have key : ∀ i j : ℕ, j < i → i < r → xf i = xf j →
      addOrderOf (yf i - yf j) = r := by
    intro i j hji hir hEq
    have hdiff : yf i - yf j = (i - j) • fiberStep := by
      have hsum : xf i + yf i
          = xf j + (yf j + (i - j) • fiberStep) := by
        have hstep_eq : i • (fiberStep (p := p) (q := q) (r := r)
              (a := a) (b := b) (c := c))
            = j • fiberStep + (i - j) • fiberStep := by
          rw [← add_nsmul, Nat.add_sub_cancel' hji.le]
        calc xf i + yf i = x₀ + y₀ + i • fiberStep := hsumf i
          _ = (x₀ + y₀ + j • fiberStep) + (i - j) • fiberStep := by
              rw [hstep_eq]
              abel
          _ = xf j + (yf j + (i - j) • fiberStep) := by
              rw [← hsumf j]
              abel
      rw [hEq] at hsum
      have hyi : yf i = yf j + (i - j) • fiberStep :=
        add_left_cancel hsum
      rw [hyi, add_sub_cancel_left]
    have hcop : Nat.Coprime r (i - j) := by
      apply (Nat.Prime.coprime_iff_not_dvd hr).mpr
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hji) hdvd
      omega
    rw [hdiff, addOrderOf_nsmul, hstep_ord]
    show r / Nat.gcd r (i - j) = r
    rw [hcop, Nat.div_one]
  have hinj : Set.InjOn xf ↑(Finset.range r) := by
    intro ν hν μ hμ hEq
    rw [Finset.coe_range, Set.mem_Iio] at hν hμ
    by_contra hneνμ
    rcases lt_trichotomy ν μ with hlt | heq | hgt
    · exact hdiv ⟨yf μ, hyf μ, yf ν, hyf ν,
        key μ ν hlt hμ hEq.symm⟩
    · exact hneνμ heq
    · exact hdiv ⟨yf ν, hyf ν, yf μ, hyf μ,
        key ν μ hgt hν hEq⟩
  -- 计数：`r` 个不同元落在同一 `π_r` 平面，与 plane bound 矛盾
  have hcard_le : r
      ≤ (X.filter (fun x => projR x = projR x₀)).card := by
    have h1 := Finset.card_le_card_of_injOn xf
      (s := Finset.range r)
      (t := X.filter (fun x => projR x = projR x₀))
      (fun ν _ => Finset.mem_filter.mpr ⟨hxf ν, hproj ν⟩) hinj
    simpa using h1
  have hplane := plane_card_le hp hq hr hpq hpr hqr ha hb hc h
    hpY hqY (projR x₀)
  omega


/-! ## Slab reduction（Thm. 5.1(i) 本情形版） -/

theorem topDigit_lt {p q r a b c : ℕ} (hr : r.Prime) (hc : 0 < c)
    (x : ZMod (p ^ a * q ^ b * r ^ c)) : topDigit x < r := by
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  show (projR x).val / r ^ (c - 1) < r
  apply (Nat.div_lt_iff_lt_mul (pow_pos hr.pos _)).mpr
  have h1 : (projR x).val < r ^ c :=
    ZMod.val_lt _
  calc (projR x).val < r ^ c := h1
    _ = r * r ^ (c - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hc]

theorem projR_fiberStep {p q r a b c : ℕ}
    [NeZero (p ^ a * q ^ b * r ^ c)] :
    projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b)
        (c := c))
      = ((p ^ a * q ^ b * r ^ (c - 1) : ℕ) : ZMod (r ^ c)) := by
  show ZMod.castHom _ _ ((p ^ a * q ^ b * r ^ (c - 1) : ℕ) :
    ZMod (p ^ a * q ^ b * r ^ c)) = _
  rw [map_natCast]

/-- slab 切片的关键单射性：uniform 奇偶下，
`redMap (a+b) = redMap (a'+b')`（`a,a'` 同片）⇒ 两对相等。 -/
theorem slab_injective {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r) (hc : 0 < c)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) (hunif : UniformBA A B) {ν : ℕ}
    {a₀ b₀ a₁ b₁ : ZMod (p ^ a * q ^ b * r ^ c)}
    (ha₀ : a₀ ∈ slice A ν) (hb₀ : b₀ ∈ B)
    (ha₁ : a₁ ∈ slice A ν) (hb₁ : b₁ ∈ B)
    (hred : redMap (a₀ + b₀) = redMap (a₁ + b₁)) :
    a₀ = a₁ ∧ b₀ = b₁ := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  have hNpos : 0 < p ^ a * q ^ b * r ^ (c - 1) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos _)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  haveI : NeZero (p ^ a * q ^ b * r ^ (c - 1)) := ⟨hNpos.ne'⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  rw [mem_slice] at ha₀ ha₁
  obtain ⟨k, hk⟩ := redMap_eq_iff.mp hred
  have hprojB : projR b₀ = projR b₁ :=
    hunif a₀ ha₀.1 b₀ hb₀ a₁ ha₁.1 b₁ hb₁ ⟨k, hk⟩
  -- `π_r a₀` 与 `π_r a₁` 低位相同
  have hlow : (projR a₀).val % r ^ (c - 1)
      = (projR a₁).val % r ^ (c - 1) := by
    have hdiff : projR a₀ - projR a₁ = k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) := by
      have h1 : projR (a₀ + b₀)
          = projR (a₁ + b₁) + k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) := by
        rw [hk, projR_add, projR_nsmul]
      rw [projR_add, projR_add, hprojB] at h1
      -- `projR a₀ + projR b₁ = (projR a₁ + projR b₁) + k • …`
      have h2 : projR a₀ = projR a₁ + k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) := by
        have := add_left_cancel (a := projR b₁) (by
          calc projR b₁ + projR a₀ = projR a₀ + projR b₁ := by ring
            _ = (projR a₁ + projR b₁) + k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) := h1
            _ = projR b₁ + (projR a₁ + k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c))) := by ring)
        exact this
      rw [h2]
      abel
    -- 投影到 `ZMod (r^(c-1))`，右边为零
    set φ : ZMod (r ^ c) →+* ZMod (r ^ (c - 1)) :=
      ZMod.castHom (pow_dvd_pow r (Nat.sub_le c 1)) _ with hφdef
    have hφproj : ∀ x : ZMod (p ^ a * q ^ b * r ^ c),
        φ (projR x) = ((x.val : ℕ) : ZMod (r ^ (c - 1))) := by
      intro x
      have e1 : φ (projR x)
          = ((projR x).val : ZMod (r ^ (c - 1))) := by
        show ZMod.castHom _ _ (projR x) = _
        conv_lhs => rw [← ZMod.natCast_zmod_val (projR x)]
        exact map_natCast _ _
      rw [e1, projR_apply, ZMod.val_natCast,
        ZMod.natCast_eq_natCast_iff]
      exact Nat.ModEq.of_dvd (pow_dvd_pow r (Nat.sub_le c 1))
        (Nat.mod_modEq _ _)
    have hφstep : φ (projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c))) = 0 := by
      rw [projR_fiberStep]
      show ZMod.castHom _ _
          ((p ^ a * q ^ b * r ^ (c - 1) : ℕ) : ZMod (r ^ c)) = 0
      rw [map_natCast]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact ⟨p ^ a * q ^ b, by ring⟩
    have h3 : φ (projR a₀) = φ (projR a₁) := by
      have h4 := congrArg φ hdiff
      rw [map_sub, map_nsmul, hφstep, smul_zero] at h4
      exact sub_eq_zero.mp h4
    rw [hφproj, hφproj] at h3
    have h5 := congrArg ZMod.val h3
    rw [ZMod.val_natCast, ZMod.val_natCast] at h5
    -- `(projR x).val % r^(c-1) = x.val % r^(c-1)`
    have e : ∀ x : ZMod (p ^ a * q ^ b * r ^ c),
        (projR x).val % r ^ (c - 1) = x.val % r ^ (c - 1) := by
      intro x
      rw [projR_apply, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow r (Nat.sub_le c 1))]
    rw [e, e]
    exact h5
  -- 高位同为 `ν`，故 `π_r a₀ = π_r a₁`
  have hprojA : projR a₀ = projR a₁ := by
    apply ZMod.val_injective (r ^ c)
    have htop0 : (projR a₀).val / r ^ (c - 1) = ν := ha₀.2
    have htop1 : (projR a₁).val / r ^ (c - 1) = ν := ha₁.2
    have e0 := Nat.div_add_mod (projR a₀).val (r ^ (c - 1))
    have e1 := Nat.div_add_mod (projR a₁).val (r ^ (c - 1))
    rw [htop0] at e0
    rw [htop1] at e1
    omega
  -- 于是 `k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) = 0`，推出 `r ∣ k`，`k • fiberStep = 0`
  have hkstep : k • (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) = 0 := by
    have h1 : k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) = 0 := by
      have h2 : projR (a₀ + b₀)
          = projR (a₁ + b₁) + k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c)) := by
        rw [hk, projR_add, projR_nsmul]
      rw [projR_add, projR_add, hprojA, hprojB] at h2
      have h3 : (projR a₁ + projR b₁) + k • projR (fiberStep (p := p) (q := q) (r := r) (a := a) (b := b) (c := c))
          = projR a₁ + projR b₁ := h2.symm
      exact add_eq_left.mp h3
    rw [projR_fiberStep] at h1
    have hdvd : r ^ c ∣ k * (p ^ a * q ^ b * r ^ (c - 1)) := by
      have h2 : ((k * (p ^ a * q ^ b * r ^ (c - 1)) : ℕ) :
          ZMod (r ^ c)) = 0 := by
        rw [Nat.cast_mul]
        rw [nsmul_eq_mul] at h1
        push_cast at h1 ⊢
        exact h1
      exact (ZMod.natCast_eq_zero_iff _ _).mp h2
    have hrk : r ∣ k := by
      have hrc : r ^ c = r ^ (c - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel hc]
      rw [hrc] at hdvd
      have h3 : r ∣ k * (p ^ a * q ^ b) := by
        obtain ⟨t, ht⟩ := hdvd
        refine ⟨t, ?_⟩
        have h4 : r ^ (c - 1) * (k * (p ^ a * q ^ b))
            = r ^ (c - 1) * (r * t) := by
          calc r ^ (c - 1) * (k * (p ^ a * q ^ b))
              = k * (p ^ a * q ^ b * r ^ (c - 1)) := by ring
            _ = (r ^ (c - 1) * r) * t := ht
            _ = r ^ (c - 1) * (r * t) := by ring
        exact Nat.mul_left_cancel (pow_pos hr.pos _) h4
      have hcop : Nat.Coprime r (p ^ a * q ^ b) := by
        apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow_right a
            ((Nat.Prime.coprime_iff_not_dvd hr).mpr
              (fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm))
        · exact Nat.Coprime.pow_right b
            ((Nat.Prime.coprime_iff_not_dvd hr).mpr
              (fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm))
      exact hcop.dvd_of_dvd_mul_right h3
    obtain ⟨k', rfl⟩ := hrk
    rw [mul_nsmul]
    have hord : addOrderOf (fiberStep (p := p) (q := q) (r := r)
          (a := a) (b := b) (c := c)) = r :=
        addOrderOf_fiberStep hp hq hr hc
    have hrstep : r • (fiberStep (p := p) (q := q) (r := r)
          (a := a) (b := b) (c := c)) = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
    rw [hrstep, smul_zero]
  -- 故 `a₀ + b₀ = a₁ + b₁`，铺砌单射给出两对相等
  have hsum : a₀ + b₀ = a₁ + b₁ := by
    rw [hk, hkstep, add_zero]
  have hpair := h.injective
    (a₁ := (⟨a₀, ha₀.1⟩, ⟨b₀, hb₀⟩))
    (a₂ := (⟨a₁, ha₁.1⟩, ⟨b₁, hb₁⟩)) hsum
  exact ⟨congrArg (fun p : ↥A × ↥B => p.1.val) hpair,
    congrArg (fun p : ↥A × ↥B => p.2.val) hpair⟩


/-- **Slab 切片铺砌**（LL Thm. 5.1(i)）：uniform `(B,A)` 奇偶下，
每片 `A_ν`（`ν < r`）投影到 `ZMod (M/r)` 与 `B` 投影铺砌；
投影在两边单射；`|A_ν| * |B| = M/r`。 -/
theorem slab_tilesPair {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r) (hc : 0 < c)
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (h : TilesPair A B) (hunif : UniformBA A B)
    {ν : ℕ} (hν : ν < r) :
    TilesPair ((slice A ν).image redMap) (B.image redMap)
      ∧ Set.InjOn redMap (↑(slice A ν) : Set (ZMod (p ^ a * q ^ b * r ^ c)))
      ∧ Set.InjOn redMap (↑B : Set (ZMod (p ^ a * q ^ b * r ^ c)))
      ∧ (slice A ν).card * B.card = p ^ a * q ^ b * r ^ (c - 1) := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  have hNpos : 0 < p ^ a * q ^ b * r ^ (c - 1) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos _)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  haveI : NeZero (p ^ a * q ^ b * r ^ (c - 1)) := ⟨hNpos.ne'⟩
  -- 每片基数界
  have hbound : ∀ ν' : ℕ, ν' < r →
      (slice A ν').card * B.card ≤ p ^ a * q ^ b * r ^ (c - 1) := by
    intro ν' _
    have hinj : Function.Injective
        (fun p : ↥(slice A ν') × ↥B => redMap (p.1.val + p.2.val)) := by
      rintro ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ hEq
      have hpair := slab_injective hp hq hr hpr hqr hc h hunif
        ha₀ hb₀ ha₁ hb₁ hEq
      exact Prod.ext (Subtype.ext hpair.1) (Subtype.ext hpair.2)
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      ZMod.card] at hle
    exact hle
  -- 切片划分 `A`
  have hpartition : (∑ ν' ∈ Finset.range r, (slice A ν').card)
      = A.card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := A) (t := Finset.range r) (f := topDigit)]
    · apply Finset.sum_congr rfl
      intro ν' _
      rfl
    · intro x _
      show topDigit x ∈ Finset.range r
      rw [Finset.mem_range]
      exact topDigit_lt hr hc x
  have hcard_mul : A.card * B.card = p ^ a * q ^ b * r ^ c := by
    have h1 := card_mul_of_tilesPair h
    rwa [ZMod.card] at h1
  -- 求和迫使每片取等
  have heq : (slice A ν).card * B.card
      = p ^ a * q ^ b * r ^ (c - 1) := by
    by_contra hne
    have hlt : (slice A ν).card * B.card
        < p ^ a * q ^ b * r ^ (c - 1) :=
      lt_of_le_of_ne (hbound ν hν) hne
    have hsum_lt : (∑ ν' ∈ Finset.range r,
          (slice A ν').card * B.card)
        < ∑ _ν' ∈ Finset.range r, p ^ a * q ^ b * r ^ (c - 1) := by
      apply Finset.sum_lt_sum
      · intro ν' hν'
        exact hbound ν' (Finset.mem_range.mp hν')
      · exact ⟨ν, Finset.mem_range.mpr hν, hlt⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hsum_eq : (∑ ν' ∈ Finset.range r,
          (slice A ν').card * B.card) = A.card * B.card := by
      rw [← Finset.sum_mul, hpartition]
    rw [hsum_eq, hcard_mul, modulus_eq_red_mul hc] at hsum_lt
    -- `N * r < r * N` 矛盾
    rw [mul_comm] at hsum_lt
    exact lt_irrefl _ hsum_lt
  -- 非空性与投影单射
  have hBne : B.Nonempty := by
    by_contra hB
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB, Finset.card_empty, mul_zero] at heq
    exact hNpos.ne' heq.symm
  have hAne : (slice A ν).Nonempty := by
    by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.card_empty, zero_mul] at heq
    exact hNpos.ne' heq.symm
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨a₀, ha₀⟩ := hAne
  have hinjA : Set.InjOn redMap (↑(slice A ν) : Set (ZMod (p ^ a * q ^ b * r ^ c))) := by
    intro x hx y hy hEq
    have hred : redMap (x + b₀) = redMap (y + b₀) := by
      rw [redMap_add, redMap_add, hEq]
    exact (slab_injective hp hq hr hpr hqr hc h hunif
      (Finset.mem_coe.mp hx) hb₀ (Finset.mem_coe.mp hy) hb₀ hred).1
  have hinjB : Set.InjOn redMap (↑B : Set (ZMod (p ^ a * q ^ b * r ^ c))) := by
    intro x hx y hy hEq
    have hred : redMap (a₀ + x) = redMap (a₀ + y) := by
      rw [redMap_add, redMap_add, hEq]
    exact (slab_injective hp hq hr hpr hqr hc h hunif
      ha₀ (Finset.mem_coe.mp hx) ha₀ (Finset.mem_coe.mp hy) hred).2
  -- 投影铺砌：单射 + 基数相等 ⇒ 双射
  have htiles : TilesPair ((slice A ν).image redMap)
      (B.image redMap) := by
    have hinj : Function.Injective
        (fun p : ↥((slice A ν).image redMap) × ↥(B.image redMap) =>
          p.1.val + p.2.val) := by
      rintro ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩ ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ hEq
      rw [Finset.mem_image] at hu₀ hu₁ hv₀ hv₁
      obtain ⟨a₀', ha₀', rfl⟩ := hu₀
      obtain ⟨a₁', ha₁', rfl⟩ := hu₁
      obtain ⟨b₀', hb₀', rfl⟩ := hv₀
      obtain ⟨b₁', hb₁', rfl⟩ := hv₁
      have hred : redMap (a₀' + b₀') = redMap (a₁' + b₁') := by
        rw [redMap_add, redMap_add]
        exact hEq
      have hpair := slab_injective hp hq hr hpr hqr hc h hunif
        ha₀' hb₀' ha₁' hb₁' hred
      exact Prod.ext (Subtype.ext (congrArg redMap hpair.1))
        (Subtype.ext (congrArg redMap hpair.2))
    apply hinj.bijective_of_nat_card_le
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      ZMod.card, Finset.card_image_of_injOn hinjA,
      Finset.card_image_of_injOn hinjB, heq]
  exact ⟨htiles, hinjA, hinjB, heq⟩

/-- uniform 奇偶在平移 slab 侧后保持：`(A + t) ⊕ B` 仍 uniform
`(B, A+t)`。 -/
theorem uniformBA_translate {p q r a b c : ℕ}
    {A B : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hunif : UniformBA A B) (t : ZMod (p ^ a * q ^ b * r ^ c)) :
    UniformBA (A.image (· + t)) B := by
  classical
  intro a₀ ha₀ b₀ hb₀ a₁ ha₁ b₁ hb₁ hk
  rw [Finset.mem_image] at ha₀ ha₁
  obtain ⟨a₀', ha₀', rfl⟩ := ha₀
  obtain ⟨a₁', ha₁', rfl⟩ := ha₁
  obtain ⟨k, hk⟩ := hk
  apply hunif a₀' ha₀' b₀ hb₀ a₁' ha₁' b₁ hb₁
  exact ⟨k, by
    have h1 : (a₀' + t) + b₀ = (a₁' + t) + b₁ + k • fiberStep := hk
    calc a₀' + b₀ = ((a₀' + t) + b₀) - t := by abel
      _ = ((a₁' + t) + b₁ + k • fiberStep) - t := by rw [h1]
      _ = a₁' + b₁ + k • fiberStep := by abel⟩

/-- 平移铺砌对。 -/
theorem tilesPair_translate {M : ℕ}
    {A B : Finset (ZMod M)} (h : TilesPair A B)
    (t : ZMod M) : TilesPair (A.image (· + t)) B := by
  classical
  constructor
  · rintro ⟨⟨u₀, hu₀⟩, ⟨b₀, hb₀⟩⟩ ⟨⟨u₁, hu₁⟩, ⟨b₁, hb₁⟩⟩ hEq
    rw [Finset.mem_image] at hu₀ hu₁
    obtain ⟨a₀, ha₀, rfl⟩ := hu₀
    obtain ⟨a₁, ha₁, rfl⟩ := hu₁
    have hsum : a₀ + b₀ = a₁ + b₁ := by
      have h1 : (a₀ + t) + b₀ = (a₁ + t) + b₁ := hEq
      calc a₀ + b₀ = ((a₀ + t) + b₀) - t := by abel
        _ = ((a₁ + t) + b₁) - t := by rw [h1]
        _ = a₁ + b₁ := by abel
    have hpair := h.injective
      (a₁ := (⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩))
      (a₂ := (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) hsum
    exact Prod.ext
      (Subtype.ext (congrArg (· + t)
        (congrArg (fun p : ↥A × ↥B => p.1.val) hpair)))
      (Subtype.ext (congrArg (fun p : ↥A × ↥B => p.2.val) hpair))
  · intro z
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hsum⟩ := h.surjective (z - t)
    refine ⟨⟨⟨a + t, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, ⟨b, hb⟩⟩, ?_⟩
    show a + t + b = z
    have : a + b = z - t := hsum
    calc a + t + b = (a + b) + t := by abel
      _ = (z - t) + t := by rw [this]
      _ = z := by abel


/-! ## Mask 求值在降阶投影下的转移 -/

/-- `d ∣ M/r` 时，投影前后 mask 求值（`d` 次本原根处）相同。 -/
theorem maskEval_image_redMap {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hc : 0 < c)
    {S : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hinj : Set.InjOn redMap (↑S : Set (ZMod (p ^ a * q ^ b * r ^ c))))
    {d : ℕ} (hd : d ∣ p ^ a * q ^ b * r ^ (c - 1))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    maskEval (S.image redMap) ζ = maskEval S ζ := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  have hζN : ζ ^ (p ^ a * q ^ b * r ^ (c - 1)) = 1 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, pow_mul, hζ.pow_eq_one, one_pow]
  show (∑ y ∈ S.image redMap, ζ ^ y.val) = ∑ x ∈ S, ζ ^ x.val
  rw [Finset.sum_image (fun x hx y hy hEq =>
      hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hEq)]
  apply Finset.sum_congr rfl
  intro x _
  have hval : (redMap x).val = x.val % (p ^ a * q ^ b * r ^ (c - 1)) := by
    rw [redMap_apply, ZMod.val_natCast]
  rw [hval]
  exact pow_eq_of_modEq hζN (Nat.mod_modEq _ _)

/-- `d ∣ M/r` 时，`Φ_d` 整除性在投影前后等价。 -/
theorem cyclotomic_dvd_mask_image_redMap_iff {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hc : 0 < c)
    {S : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (hinj : Set.InjOn redMap (↑S : Set (ZMod (p ^ a * q ^ b * r ^ c))))
    {d : ℕ} (hdpos : 0 < d)
    (hd : d ∣ p ^ a * q ^ b * r ^ (c - 1)) :
    cyclotomic d ℤ ∣ mask (S.image redMap)
      ↔ cyclotomic d ℤ ∣ mask S := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d hdpos
  rw [cyclotomic_dvd_mask_iff_maskEval hdpos hζ,
    cyclotomic_dvd_mask_iff_maskEval hdpos hζ,
    maskEval_image_redMap hp hq hr hc hinj hd hζ]

/-! ## 平移平均（[24] Lemma 6.4 顶层特化的初等证明） -/

/-- **平均提升**：`d' ∣ p^a q^b`，若对每个 `τ ∈ ZMod (r^c)`，
`S` 中 `π_r x + τ` 落入底片的元素在 `ξ^(r^c)`（`ξ` 为
`d' r^c` 次本原根）处的降阶 mask 求值与 `τ` 无关，则
`Φ_{d' r^c} ∣ mask S`。 -/
theorem averaging_lift {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r) (hc : 0 < c)
    {S : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    {d' : ℕ} (hd'pos : 0 < d') (hd'dvd : d' ∣ p ^ a * q ^ b)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (d' * r ^ c))
    (hconst : ∃ F₀ : ℂ, ∀ τ : ZMod (r ^ c),
      ∑ x ∈ S.filter (fun x => (projR x + τ).val < r ^ (c - 1)),
          (ξ ^ (r ^ c)) ^ (redMap x).val = F₀) :
    cyclotomic (d' * r ^ c) ℤ ∣ mask S := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  have hNpos : 0 < p ^ a * q ^ b * r ^ (c - 1) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos _)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  haveI : NeZero (p ^ a * q ^ b * r ^ (c - 1)) := ⟨hNpos.ne'⟩
  haveI : NeZero (r ^ c) := ⟨pow_ne_zero c hr.ne_zero⟩
  set ζ' := ξ ^ (r ^ c) with hζ'def
  set ω := ξ ^ d' with hωdef
  have hω : IsPrimitiveRoot ω (r ^ c) :=
    hξ.pow (Nat.mul_pos hd'pos (pow_pos hr.pos c)) rfl
  have hcop_d'r : Nat.Coprime d' (r ^ c) := by
    apply Nat.Coprime.coprime_dvd_left hd'dvd
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow _ _
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr
          (fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)))
    · exact Nat.Coprime.pow _ _
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr
          (fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)))
  -- 常数 `C = ∑_{k<r^(c-1)} (ω⁻¹)^k ≠ 0`
  set C : ℂ := ∑ k ∈ Finset.range (r ^ (c - 1)), (ω⁻¹) ^ k with hCdef
  have hCne : C ≠ 0 := by
    intro hC0
    have hgeom := geom_sum_mul (ω⁻¹) (r ^ (c - 1))
    rw [← hCdef, hC0, zero_mul] at hgeom
    have h1 : (ω⁻¹) ^ (r ^ (c - 1)) = 1 := by
      have := hgeom.symm
      rwa [sub_eq_zero] at this
    have hωpow : IsPrimitiveRoot (ω ^ (r ^ (c - 1))) r := by
      apply hω.pow (pow_pos hr.pos c)
      rw [← pow_succ, Nat.sub_add_cancel hc]
    have hne1 : ω ^ (r ^ (c - 1)) ≠ 1 :=
      hωpow.ne_one hr.two_le
    apply hne1
    have h2 : (ω ^ (r ^ (c - 1)))⁻¹ = 1 := by
      rw [← inv_pow]
      exact h1
    rwa [inv_eq_one] at h2
  -- 加权平均：`F` 常数且 `∑_τ (ω⁻¹)^τ.val = 0`
  obtain ⟨F₀, hF₀⟩ := hconst
  have hweighted : (∑ τ : ZMod (r ^ c), (ω⁻¹) ^ τ.val
        * ∑ x ∈ S.filter (fun x => (projR x + τ).val < r ^ (c - 1)),
            ζ' ^ (redMap x).val) = 0 := by
    rw [Finset.sum_congr rfl (fun τ _ => by rw [hF₀ τ]),
      ← Finset.sum_mul]
    have hsum0 : (∑ τ : ZMod (r ^ c), (ω⁻¹) ^ τ.val) = 0 := by
      have hbij : (∑ τ : ZMod (r ^ c), (ω⁻¹) ^ τ.val)
          = ∑ k ∈ Finset.range (r ^ c), (ω⁻¹) ^ k := by
        apply Finset.sum_bij (fun τ _ => τ.val)
        · intro τ _
          exact Finset.mem_range.mpr
            (ZMod.val_lt τ)
        · intro τ₁ _ τ₂ _ hEq
          exact ZMod.val_injective _ hEq
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨(k : ZMod (r ^ c)), Finset.mem_univ _,
            ZMod.val_natCast_of_lt hk⟩
        · intro τ _
          rfl
      rw [hbij]
      apply geom_sum_eq_zero_of_pow_eq_one
      · rw [inv_pow, hω.pow_eq_one, inv_one]
      · intro h1
        have hω1 : ω = 1 := by
          have := congrArg Inv.inv h1
          rwa [inv_inv, inv_one] at this
        exact hω.ne_one (by
          calc 1 < r := hr.one_lt
            _ ≤ r ^ c := Nat.le_self_pow hc.ne' r) hω1
    rw [hsum0, zero_mul]
  -- 交换求和
  have hswap : (∑ τ : ZMod (r ^ c), (ω⁻¹) ^ τ.val
        * ∑ x ∈ S.filter (fun x => (projR x + τ).val < r ^ (c - 1)),
            ζ' ^ (redMap x).val)
      = ∑ x ∈ S, ζ' ^ (redMap x).val
          * ∑ τ ∈ Finset.univ.filter
              (fun τ => (projR x + τ).val < r ^ (c - 1)),
              (ω⁻¹) ^ τ.val := by
    have step1 : ∀ τ : ZMod (r ^ c),
        (ω⁻¹) ^ τ.val
            * ∑ x ∈ S.filter
                (fun x => (projR x + τ).val < r ^ (c - 1)),
                ζ' ^ (redMap x).val
          = ∑ x ∈ S, if (projR x + τ).val < r ^ (c - 1)
              then ζ' ^ (redMap x).val * (ω⁻¹) ^ τ.val else 0 := by
      intro τ
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : (projR x + τ).val < r ^ (c - 1) <;> simp [hx, mul_comm]
    rw [Finset.sum_congr rfl (fun τ _ => step1 τ)]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hswap] at hweighted
  -- 内层和 `= ω^(π_r x).val * C`
  have hinner : ∀ x : ZMod (p ^ a * q ^ b * r ^ c),
      (∑ τ ∈ Finset.univ.filter
          (fun τ => (projR x + τ).val < r ^ (c - 1)), (ω⁻¹) ^ τ.val)
        = ω ^ (projR x).val * C := by
    intro x
    have hωinv_pow : (ω⁻¹) ^ (r ^ c) = 1 := by
      rw [inv_pow, hω.pow_eq_one, inv_one]
    -- 代换 `u = π_r x + τ`
    have hbij : (∑ τ ∈ Finset.univ.filter
          (fun τ => (projR x + τ).val < r ^ (c - 1)), (ω⁻¹) ^ τ.val)
        = ∑ u ∈ Finset.univ.filter
            (fun u : ZMod (r ^ c) => u.val < r ^ (c - 1)),
            (ω⁻¹) ^ u.val * ω ^ (projR x).val := by
      apply Finset.sum_bij (fun τ _ => projR x + τ)
      · intro τ hτ
        rw [Finset.mem_filter] at hτ ⊢
        exact ⟨Finset.mem_univ _, hτ.2⟩
      · intro τ₁ _ τ₂ _ hEq
        exact add_left_cancel hEq
      · intro u hu
        rw [Finset.mem_filter] at hu
        refine ⟨u - projR x, ?_, by abel⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : projR x + (u - projR x) = u := by abel
        rw [this]
        exact hu.2
      · intro τ _
        -- `(ω⁻¹)^τ.val = (ω⁻¹)^(π_r x + τ).val * ω^(π_r x).val`
        have h1 : (ω⁻¹) ^ (projR x + τ).val
            = (ω⁻¹) ^ (projR x).val * (ω⁻¹) ^ τ.val :=
          pow_val_add hωinv_pow (projR x) τ
        have hωne : ω ≠ 0 := hω.ne_zero (pow_ne_zero c hr.ne_zero)
        calc (ω⁻¹) ^ τ.val
            = ((ω⁻¹) ^ (projR x).val)⁻¹
                * ((ω⁻¹) ^ (projR x).val * (ω⁻¹) ^ τ.val) := by
              rw [inv_mul_cancel_left₀]
              exact pow_ne_zero _ (inv_ne_zero hωne)
          _ = ω ^ (projR x).val * (ω⁻¹) ^ (projR x + τ).val := by
              rw [← h1, ← inv_pow, inv_inv]
          _ = (ω⁻¹) ^ (projR x + τ).val * ω ^ (projR x).val := by
              ring
    rw [hbij, ← Finset.sum_mul, mul_comm]
    congr 1
    -- `∑_{u : u.val < r^(c-1)} (ω⁻¹)^u.val = C`
    show (∑ u ∈ Finset.univ.filter
        (fun u : ZMod (r ^ c) => u.val < r ^ (c - 1)), (ω⁻¹) ^ u.val)
      = ∑ k ∈ Finset.range (r ^ (c - 1)), (ω⁻¹) ^ k
    apply Finset.sum_bij (fun u _ => u.val)
    · intro u hu
      rw [Finset.mem_filter] at hu
      exact Finset.mem_range.mpr hu.2
    · intro u₁ hu₁ u₂ hu₂ hEq
      exact ZMod.val_injective _ hEq
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k : ZMod (r ^ c)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast]
        have hlt : k < r ^ c := by
          calc k < r ^ (c - 1) := hk
            _ < r ^ c := by
                apply Nat.pow_lt_pow_right hr.two_le
                omega
        rwa [Nat.mod_eq_of_lt hlt]
      · rw [ZMod.val_natCast]
        have hlt : k < r ^ c := by
          calc k < r ^ (c - 1) := hk
            _ < r ^ c := by
                apply Nat.pow_lt_pow_right hr.two_le
                omega
        exact Nat.mod_eq_of_lt hlt
    · intro u _
      rfl
  rw [Finset.sum_congr rfl (fun x _ => by rw [hinner x])] at hweighted
  -- 消去 `C`
  have hsum0 : (∑ x ∈ S, ζ' ^ (redMap x).val
      * ω ^ (projR x).val) = 0 := by
    have h1 : (∑ x ∈ S, ζ' ^ (redMap x).val
          * (ω ^ (projR x).val * C))
        = C * ∑ x ∈ S, ζ' ^ (redMap x).val
            * ω ^ (projR x).val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [h1] at hweighted
    exact (mul_eq_zero.mp hweighted).resolve_left hCne
  -- CRT 指数 `k`：`ξ^k` 本原且逐项等于上式被加项
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop_d'r (r ^ c) d'
  have hcop_k_d' : Nat.Coprime k d' := by
    have h1 : Nat.gcd k d' ∣ r ^ c := by
      have hgcd_dvd : Nat.gcd k d' ∣ d' := Nat.gcd_dvd_right _ _
      have hmodeq : k ≡ r ^ c [MOD Nat.gcd k d'] :=
        Nat.ModEq.of_dvd hgcd_dvd hk1
      have hk0 : k ≡ 0 [MOD Nat.gcd k d'] :=
        Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
      have : r ^ c ≡ 0 [MOD Nat.gcd k d'] :=
        hmodeq.symm.trans hk0
      exact Nat.modEq_zero_iff_dvd.mp this
    have h2 : Nat.gcd k d' ∣ Nat.gcd (r ^ c) d' :=
      Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
    rw [hcop_d'r.symm] at h2
    exact Nat.dvd_one.mp h2
  have hcop_k_r : Nat.Coprime k (r ^ c) := by
    have h1 : Nat.gcd k (r ^ c) ∣ d' := by
      have hgcd_dvd : Nat.gcd k (r ^ c) ∣ r ^ c :=
        Nat.gcd_dvd_right _ _
      have hmodeq : k ≡ d' [MOD Nat.gcd k (r ^ c)] :=
        Nat.ModEq.of_dvd hgcd_dvd hk2
      have hk0 : k ≡ 0 [MOD Nat.gcd k (r ^ c)] :=
        Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
      have : d' ≡ 0 [MOD Nat.gcd k (r ^ c)] :=
        hmodeq.symm.trans hk0
      exact Nat.modEq_zero_iff_dvd.mp this
    have h2 : Nat.gcd k (r ^ c) ∣ Nat.gcd d' (r ^ c) :=
      Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
    rw [hcop_d'r] at h2
    exact Nat.dvd_one.mp h2
  have hcop_k : Nat.Coprime k (d' * r ^ c) :=
    Nat.coprime_mul_iff_right.mpr ⟨hcop_k_d', hcop_k_r⟩
  have hη : IsPrimitiveRoot (ξ ^ k) (d' * r ^ c) :=
    hξ.pow_of_coprime k hcop_k
  rw [cyclotomic_dvd_mask_iff_maskEval
    (Nat.mul_pos hd'pos (pow_pos hr.pos c)) hη]
  show (∑ x ∈ S, (ξ ^ k) ^ x.val) = 0
  rw [← hsum0]
  apply Finset.sum_congr rfl
  intro x _
  -- 逐项恒等式
  have hterm : ζ' ^ (redMap x).val * ω ^ (projR x).val
      = ξ ^ (r ^ c * (redMap x).val + d' * (projR x).val) := by
    rw [hζ'def, hωdef, ← pow_mul, ← pow_mul, ← pow_add]
  rw [hterm, ← pow_mul]
  apply pow_eq_of_modEq hξ.pow_eq_one
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop_d'r]
  apply And.intro <;> apply Nat.ModEq.symm
  · -- 模 `d'`
    have hred : (redMap x).val ≡ x.val [MOD d'] := by
      have h1 : (redMap x).val = x.val % (p ^ a * q ^ b * r ^ (c - 1)) := by
        rw [redMap_apply, ZMod.val_natCast]
      rw [h1]
      apply Nat.ModEq.of_dvd _ (Nat.mod_modEq _ _)
      exact dvd_trans hd'dvd ⟨r ^ (c - 1), by ring⟩
    calc r ^ c * (redMap x).val + d' * (projR x).val
        ≡ r ^ c * (redMap x).val [MOD d'] := by
          rw [Nat.ModEq, Nat.add_mul_mod_self_left]
      _ ≡ r ^ c * x.val [MOD d'] :=
          Nat.ModEq.mul_left _ hred
      _ ≡ k * x.val [MOD d'] :=
          Nat.ModEq.mul_right _ hk1.symm
  · -- 模 `r^c`
    have hproj : (projR x).val ≡ x.val [MOD r ^ c] := by
      rw [projR_apply, ZMod.val_natCast]
      exact Nat.mod_modEq _ _
    calc r ^ c * (redMap x).val + d' * (projR x).val
        ≡ d' * (projR x).val [MOD r ^ c] := by
          rw [Nat.ModEq, Nat.mul_add_mod_self_left]
      _ ≡ d' * x.val [MOD r ^ c] :=
          Nat.ModEq.mul_left _ hproj
      _ ≡ k * x.val [MOD r ^ c] :=
          Nat.ModEq.mul_right _ hk2.symm


/-- `Φ_d` 整除性在平移下不变（`d ∣ M`）。 -/
theorem cyclotomic_dvd_mask_translate_iff {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {S : Finset (ZMod (p ^ a * q ^ b * r ^ c))}
    (t : ZMod (p ^ a * q ^ b * r ^ c))
    {d : ℕ} (hdpos : 0 < d) (hd : d ∣ p ^ a * q ^ b * r ^ c) :
    cyclotomic d ℤ ∣ mask (S.image (· + t))
      ↔ cyclotomic d ℤ ∣ mask S := by
  classical
  have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
      (pow_pos hr.pos c)
  haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot d hdpos
  have hζM : ζ ^ (p ^ a * q ^ b * r ^ c) = 1 := by
    obtain ⟨u, hu⟩ := hd
    rw [hu, pow_mul, hζ.pow_eq_one, one_pow]
  rw [cyclotomic_dvd_mask_iff_maskEval hdpos hζ,
    cyclotomic_dvd_mask_iff_maskEval hdpos hζ]
  have heval : maskEval (S.image (· + t)) ζ
      = ζ ^ t.val * maskEval S ζ := by
    show (∑ y ∈ S.image (· + t), ζ ^ y.val)
        = ζ ^ t.val * ∑ x ∈ S, ζ ^ x.val
    rw [Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [pow_val_add hζM x t]
      ring
    · intro x _ y _ hEq
      exact add_right_cancel hEq
  rw [heval]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left
      (pow_ne_zero _ (hζ.ne_zero hdpos.ne'))
  · intro h
    rw [h, mul_zero]


/-! ## 主定理组装 -/

/-- **SplittingHardCore 证明**：Łaba–Londner arXiv:2407.11374
Corollary 1.5 在门槛三素数下需要的精确子结论。
对 `a + b + c` 强归纳；降阶 (T2) 由
`maskT2Three_of_tiles_induction` 供给；uniform 分裂奇偶二选一，
slab 切片 + 平移平均完成顶层。 -/
theorem splittingHardCore_proved : ReverseV7.SplittingHardCore := by
  intro p q r
  -- 对指数和强归纳
  have key : ∀ n a b c : ℕ, a + b + c = n →
      p.Prime → q.Prime → r.Prime → p < q → q < r →
      0 < a → 0 < b → 0 < c →
      p ^ (a - 1) * q ^ (b - 1) < r →
      ∀ A B : Finset (ZMod (p ^ a * q ^ b * r ^ c)),
        TilesPair A B →
        p ∣ A.card → q ∣ A.card → r ∣ A.card →
        p ∣ B.card → q ∣ B.card → r ∣ B.card →
        MaskT2Three p q r A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro a b c hn hp hq hr hpq_lt hqr_lt ha hb hc hthresh
        A B h hpA hqA hrA hpB hqB hrB
      classical
      have hpq : p ≠ q := ne_of_lt hpq_lt
      have hpr : p ≠ r := ne_of_lt (lt_trans hpq_lt hqr_lt)
      have hqr : q ≠ r := ne_of_lt hqr_lt
      have hMpos : 0 < p ^ a * q ^ b * r ^ c :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
          (pow_pos hr.pos c)
      have hNpos : 0 < p ^ a * q ^ b * r ^ (c - 1) :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
          (pow_pos hr.pos _)
      haveI : NeZero (p ^ a * q ^ b * r ^ c) := ⟨hMpos.ne'⟩
      haveI : NeZero (p ^ a * q ^ b * r ^ (c - 1)) := ⟨hNpos.ne'⟩
      -- 降阶铺砌的 (T2)：子群约化 + 归纳假设
      have hredT2 : ∀ A' B' :
            Finset (ZMod (p ^ a * q ^ b * r ^ (c - 1))),
          TilesPair A' B' → MaskT2Three p q r A' := by
        intro A' B' h'
        apply maskT2Three_of_tiles_induction hp hq hr hpq hpr hqr
          (a + b + (c - 1)) a b (c - 1) rfl hthresh _ A'
          (tiles_of_tilesPair h')
        intro a' b' c' ha' hb' hc' ha'pos hb'pos hc'pos
          A'' B'' h'' hpA'' hqA'' hrA'' hpB'' hqB'' hrB''
        apply IH (a' + b' + c') _ a' b' c' rfl hp hq hr hpq_lt hqr_lt
          ha'pos hb'pos hc'pos _ A'' B'' h''
          hpA'' hqA'' hrA'' hpB'' hqB'' hrB''
        · omega
        · calc p ^ (a' - 1) * q ^ (b' - 1)
              ≤ p ^ (a - 1) * q ^ (b - 1) :=
                Nat.mul_le_mul
                  (Nat.pow_le_pow_right hp.pos (by omega))
                  (Nat.pow_le_pow_right hq.pos (by omega))
            _ < r := hthresh
      obtain ⟨-, hpart_p, hpart_q, hpart_r⟩ :=
        pureLevelsMask_partition hp hq hr hpq hpr hqr h
      -- 纯层级转移到 slab 切片的通用论证
      have pure_slice : ∀ {A₀ : Finset (ZMod (p ^ a * q ^ b * r ^ c))},
          TilesPair A₀ B → UniformBA A₀ B →
          ∀ {ν : ℕ}, ν < r →
          ∀ {d : ℕ}, 0 < d → d ∣ p ^ a * q ^ b * r ^ (c - 1) →
            (cyclotomic d ℤ ∣ mask A₀
              ↔ ¬ cyclotomic d ℤ ∣ mask B) →
            (∀ _ : TilesPair ((slice A₀ ν).image redMap)
                  (B.image redMap),
              cyclotomic d ℤ ∣ mask ((slice A₀ ν).image redMap)
                ↔ ¬ cyclotomic d ℤ ∣ mask (B.image redMap)) →
            cyclotomic d ℤ ∣ mask A₀ →
            cyclotomic d ℤ ∣ mask ((slice A₀ ν).image redMap) := by
        intro A₀ h₀ hunif₀ ν hν d hdpos hdvdN hpart_orig hpart_red hΦ
        obtain ⟨htiles, -, hinjB, -⟩ :=
          slab_tilesPair hp hq hr hpr hqr hc h₀ hunif₀ hν
        by_contra hnot
        have hΦBred : cyclotomic d ℤ ∣ mask (B.image redMap) := by
          by_contra hnotB
          exact hnot ((hpart_red htiles).mpr hnotB)
        have hΦB : cyclotomic d ℤ ∣ mask B :=
          (cyclotomic_dvd_mask_image_redMap_iff hp hq hr hc hinjB
            hdpos hdvdN).mp hΦBred
        exact (hpart_orig.mp hΦ) hΦB
      -- 常用整除
      have hdvd_p_pow : ∀ α : ℕ, α ≤ a →
          p ^ α ∣ p ^ a * q ^ b * r ^ (c - 1) := by
        intro α hα
        refine ⟨p ^ (a - α) * q ^ b * r ^ (c - 1), ?_⟩
        calc p ^ a * q ^ b * r ^ (c - 1)
            = (p ^ α * p ^ (a - α)) * q ^ b * r ^ (c - 1) := by
              rw [← pow_add, Nat.add_sub_cancel' hα]
          _ = p ^ α * (p ^ (a - α) * q ^ b * r ^ (c - 1)) := by ring
      have hdvd_q_pow : ∀ β : ℕ, β ≤ b →
          q ^ β ∣ p ^ a * q ^ b * r ^ (c - 1) := by
        intro β hβ
        refine ⟨p ^ a * q ^ (b - β) * r ^ (c - 1), ?_⟩
        calc p ^ a * q ^ b * r ^ (c - 1)
            = p ^ a * (q ^ β * q ^ (b - β)) * r ^ (c - 1) := by
              rw [← pow_add, Nat.add_sub_cancel' hβ]
          _ = q ^ β * (p ^ a * q ^ (b - β) * r ^ (c - 1)) := by ring
      have hdvd_r_pow : ∀ γ : ℕ, γ ≤ c - 1 →
          r ^ γ ∣ p ^ a * q ^ b * r ^ (c - 1) := by
        intro γ hγ
        refine ⟨p ^ a * q ^ b * r ^ (c - 1 - γ), ?_⟩
        calc p ^ a * q ^ b * r ^ (c - 1)
            = p ^ a * q ^ b * (r ^ γ * r ^ (c - 1 - γ)) := by
              rw [← pow_add, Nat.add_sub_cancel' hγ]
          _ = r ^ γ * (p ^ a * q ^ b * r ^ (c - 1 - γ)) := by ring
      -- 情形一：uniform `(B,A)`，slab 在 `A` 侧
      have caseBA : UniformBA A B → MaskT2Three p q r A := by
        intro hunif α β γ hα hβ hγ hpos
        have hαle : α ≤ a := by
          rcases Nat.eq_zero_or_pos α with rfl | hαpos
          · omega
          · exact level_le_fst hp hq hr hpq hpr hqr h hαpos
              (hα.resolve_left (by omega))
        have hβle : β ≤ b := by
          rcases Nat.eq_zero_or_pos β with rfl | hβpos
          · omega
          · exact level_le_snd hp hq hr hpq hpr hqr h hβpos
              (hβ.resolve_left (by omega))
        have hγle : γ ≤ c := by
          rcases Nat.eq_zero_or_pos γ with rfl | hγpos
          · omega
          · exact level_le_thd hp hq hr hpq hpr hqr h hγpos
              (hγ.resolve_left (by omega))
        -- 纯层级到切片
        have pure_p : ∀ ν : ℕ, ν < r →
            α = 0 ∨ cyclotomic (p ^ α) ℤ ∣
              mask ((slice A ν).image redMap) := by
          intro ν hν
          rcases Nat.eq_zero_or_pos α with rfl | hαpos
          · exact Or.inl rfl
          · refine Or.inr (pure_slice h hunif hν (pow_pos hp.pos α)
              (hdvd_p_pow α hαle) (hpart_p α hαpos hαle) ?_
              (hα.resolve_left (by omega)))
            intro htiles
            obtain ⟨-, hp_red, -, -⟩ :=
              pureLevelsMask_partition hp hq hr hpq hpr hqr htiles
            exact hp_red α hαpos hαle
        have pure_q : ∀ ν : ℕ, ν < r →
            β = 0 ∨ cyclotomic (q ^ β) ℤ ∣
              mask ((slice A ν).image redMap) := by
          intro ν hν
          rcases Nat.eq_zero_or_pos β with rfl | hβpos
          · exact Or.inl rfl
          · refine Or.inr (pure_slice h hunif hν (pow_pos hq.pos β)
              (hdvd_q_pow β hβle) (hpart_q β hβpos hβle) ?_
              (hβ.resolve_left (by omega)))
            intro htiles
            obtain ⟨-, -, hq_red, -⟩ :=
              pureLevelsMask_partition hp hq hr hpq hpr hqr htiles
            exact hq_red β hβpos hβle
        by_cases hγsmall : γ ≤ c - 1
        · -- `γ < c`：切片 (T2) 求和
          have pure_r : ∀ ν : ℕ, ν < r →
              γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣
                mask ((slice A ν).image redMap) := by
            intro ν hν
            rcases Nat.eq_zero_or_pos γ with rfl | hγpos
            · exact Or.inl rfl
            · refine Or.inr (pure_slice h hunif hν (pow_pos hr.pos γ)
                (hdvd_r_pow γ hγsmall) (hpart_r γ hγpos hγle) ?_
                (hγ.resolve_left (by omega)))
              intro htiles
              obtain ⟨-, -, -, hr_red⟩ :=
                pureLevelsMask_partition hp hq hr hpq hpr hqr htiles
              exact hr_red γ hγpos hγsmall
          set d := p ^ α * q ^ β * r ^ γ with hddef
          have hdpos : 0 < d :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α)
              (pow_pos hq.pos β)) (pow_pos hr.pos γ)
          have hdvdN : d ∣ p ^ a * q ^ b * r ^ (c - 1) := by
            refine ⟨p ^ (a - α) * q ^ (b - β) * r ^ (c - 1 - γ), ?_⟩
            calc p ^ a * q ^ b * r ^ (c - 1)
                = (p ^ α * p ^ (a - α)) * (q ^ β * q ^ (b - β))
                    * (r ^ γ * r ^ (c - 1 - γ)) := by
                  rw [← pow_add, ← pow_add, ← pow_add,
                    Nat.add_sub_cancel' hαle, Nat.add_sub_cancel' hβle,
                    Nat.add_sub_cancel' hγsmall]
              _ = d * (p ^ (a - α) * q ^ (b - β)
                    * r ^ (c - 1 - γ)) := by
                  rw [hddef]; ring
          obtain ⟨ξ, hξ⟩ := exists_primitiveRoot d hdpos
          rw [cyclotomic_dvd_mask_iff_maskEval hdpos hξ]
          -- 按切片分解 mask 求值
          have hdecomp : maskEval A ξ
              = ∑ ν ∈ Finset.range r,
                  maskEval ((slice A ν).image redMap) ξ := by
            show (∑ x ∈ A, ξ ^ x.val) = _
            rw [← Finset.sum_fiberwise_of_maps_to
              (s := A) (t := Finset.range r) (g := topDigit)
              (f := fun x : ZMod (p ^ a * q ^ b * r ^ c) =>
                (ξ ^ x.val : ℂ))]
            · apply Finset.sum_congr rfl
              intro ν hν
              rw [Finset.mem_range] at hν
              obtain ⟨-, hinj_slice, -, -⟩ :=
                slab_tilesPair hp hq hr hpr hqr hc h hunif hν
              have hfiber : A.filter (fun x => topDigit x = ν)
                  = slice A ν := rfl
              rw [hfiber]
              exact (maskEval_image_redMap hp hq hr hc hinj_slice
                hdvdN hξ).symm
            · intro x _
              rw [Finset.mem_range]
              exact topDigit_lt hr hc x
          rw [hdecomp]
          apply Finset.sum_eq_zero
          intro ν hν
          rw [Finset.mem_range] at hν
          obtain ⟨htiles, -, -, -⟩ :=
            slab_tilesPair hp hq hr hpr hqr hc h hunif hν
          have hΦd : cyclotomic d ℤ ∣
              mask ((slice A ν).image redMap) :=
            hredT2 _ _ htiles α β γ (pure_p ν hν) (pure_q ν hν)
              (pure_r ν hν) hpos
          exact (cyclotomic_dvd_mask_iff_maskEval hdpos hξ).mp hΦd
        · -- `γ = c`：平移平均
          have hγc : γ = c := by omega
          rw [hγc] at hγ hpos ⊢
          by_cases hαβ : α = 0 ∧ β = 0
          · obtain ⟨rfl, rfl⟩ := hαβ
            simpa using hγ.resolve_left (by omega)
          · set d' := p ^ α * q ^ β with hd'def
            have hd'pos : 0 < d' :=
              Nat.mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β)
            have hd'dvd : d' ∣ p ^ a * q ^ b := by
              refine ⟨p ^ (a - α) * q ^ (b - β), ?_⟩
              calc p ^ a * q ^ b
                  = (p ^ α * p ^ (a - α)) * (q ^ β * q ^ (b - β)) := by
                    rw [← pow_add, ← pow_add,
                      Nat.add_sub_cancel' hαle, Nat.add_sub_cancel' hβle]
                _ = d' * (p ^ (a - α) * q ^ (b - β)) := by
                    rw [hd'def]; ring
            have hdvdN : d' ∣ p ^ a * q ^ b * r ^ (c - 1) :=
              dvd_trans hd'dvd ⟨r ^ (c - 1), by ring⟩
            obtain ⟨ξ, hξ⟩ := exists_primitiveRoot (d' * r ^ c)
              (Nat.mul_pos hd'pos (pow_pos hr.pos c))
            have hgoal : cyclotomic (d' * r ^ c) ℤ ∣ mask A := by
              refine averaging_lift hp hq hr hpr hqr hc hd'pos hd'dvd
                hξ ⟨0, ?_⟩
              intro τ
              -- 取平移 `t` 使 `π_r t = τ`
              obtain ⟨t, ht⟩ : ∃ t : ZMod (p ^ a * q ^ b * r ^ c),
                  projR t = τ :=
                ZMod.castHom_surjective ⟨p ^ a * q ^ b, by ring⟩ τ
              set A_t := A.image (· + t) with hA_tdef
              have hunif_t : UniformBA A_t B :=
                uniformBA_translate hunif t
              have h_t : TilesPair A_t B := tilesPair_translate h t
              obtain ⟨htiles_t, hinj_slice_t, -, -⟩ :=
                slab_tilesPair hp hq hr hpr hqr hc h_t hunif_t hr.pos
              -- 纯层级到平移切片
              have pure_p_t : α = 0 ∨ cyclotomic (p ^ α) ℤ ∣
                  mask ((slice A_t 0).image redMap) := by
                rcases Nat.eq_zero_or_pos α with rfl | hαpos
                · exact Or.inl rfl
                · refine Or.inr (pure_slice h_t hunif_t hr.pos
                    (pow_pos hp.pos α) (hdvd_p_pow α hαle) ?_ ?_ ?_)
                  · constructor
                    · intro hΦt
                      have hΦ : cyclotomic (p ^ α) ℤ ∣ mask A :=
                        (cyclotomic_dvd_mask_translate_iff hp hq hr t
                          (pow_pos hp.pos α)
                          (dvd_trans (hdvd_p_pow α hαle)
                            ⟨r, by rw [modulus_eq_red_mul hc]⟩)).mp hΦt
                      exact (hpart_p α hαpos hαle).mp hΦ
                    · intro hnotB
                      have hΦ : cyclotomic (p ^ α) ℤ ∣ mask A :=
                        (hpart_p α hαpos hαle).mpr hnotB
                      exact (cyclotomic_dvd_mask_translate_iff hp hq hr t
                        (pow_pos hp.pos α)
                        (dvd_trans (hdvd_p_pow α hαle)
                          ⟨r, by rw [modulus_eq_red_mul hc]⟩)).mpr hΦ
                  · intro htiles
                    obtain ⟨-, hp_red, -, -⟩ :=
                      pureLevelsMask_partition hp hq hr hpq hpr hqr htiles
                    exact hp_red α hαpos hαle
                  · exact (cyclotomic_dvd_mask_translate_iff hp hq hr t
                      (pow_pos hp.pos α)
                      (dvd_trans (hdvd_p_pow α hαle)
                        ⟨r, by rw [modulus_eq_red_mul hc]⟩)).mpr
                      (hα.resolve_left (by omega))
              have pure_q_t : β = 0 ∨ cyclotomic (q ^ β) ℤ ∣
                  mask ((slice A_t 0).image redMap) := by
                rcases Nat.eq_zero_or_pos β with rfl | hβpos
                · exact Or.inl rfl
                · refine Or.inr (pure_slice h_t hunif_t hr.pos
                    (pow_pos hq.pos β) (hdvd_q_pow β hβle) ?_ ?_ ?_)
                  · constructor
                    · intro hΦt
                      have hΦ : cyclotomic (q ^ β) ℤ ∣ mask A :=
                        (cyclotomic_dvd_mask_translate_iff hp hq hr t
                          (pow_pos hq.pos β)
                          (dvd_trans (hdvd_q_pow β hβle)
                            ⟨r, by rw [modulus_eq_red_mul hc]⟩)).mp hΦt
                      exact (hpart_q β hβpos hβle).mp hΦ
                    · intro hnotB
                      have hΦ : cyclotomic (q ^ β) ℤ ∣ mask A :=
                        (hpart_q β hβpos hβle).mpr hnotB
                      exact (cyclotomic_dvd_mask_translate_iff hp hq hr t
                        (pow_pos hq.pos β)
                        (dvd_trans (hdvd_q_pow β hβle)
                          ⟨r, by rw [modulus_eq_red_mul hc]⟩)).mpr hΦ
                  · intro htiles
                    obtain ⟨-, -, hq_red, -⟩ :=
                      pureLevelsMask_partition hp hq hr hpq hpr hqr htiles
                    exact hq_red β hβpos hβle
                  · exact (cyclotomic_dvd_mask_translate_iff hp hq hr t
                      (pow_pos hq.pos β)
                      (dvd_trans (hdvd_q_pow β hβle)
                        ⟨r, by rw [modulus_eq_red_mul hc]⟩)).mpr
                      (hβ.resolve_left (by omega))
              have hαβpos : 0 < α + β + 0 := by
                by_cases hα0 : α = 0
                · have hβ0 : β ≠ 0 := fun hβ0 => hαβ ⟨hα0, hβ0⟩
                  omega
                · omega
              have hΦd' : cyclotomic d' ℤ ∣
                  mask ((slice A_t 0).image redMap) := by
                have h1 := hredT2 _ _ htiles_t α β 0 pure_p_t pure_q_t
                  (Or.inl rfl) hαβpos
                simpa [hd'def] using h1
              -- 化为切片 mask 求值消失
              set ζ' := ξ ^ (r ^ c) with hζ'def
              have hζ' : IsPrimitiveRoot ζ' d' :=
                hξ.pow (Nat.mul_pos hd'pos (pow_pos hr.pos c))
                  (by ring)
              have hζ'N : ζ' ^ (p ^ a * q ^ b * r ^ (c - 1)) = 1 := by
                obtain ⟨u, hu⟩ := hdvdN
                rw [hu, pow_mul, hζ'.pow_eq_one, one_pow]
              have hζ'M : ζ' ^ (p ^ a * q ^ b * r ^ c) = 1 := by
                rw [modulus_eq_red_mul hc, pow_mul, hζ'N, one_pow]
              have hslice0 : maskEval (slice A_t 0) ζ' = 0 := by
                have h1 : maskEval ((slice A_t 0).image redMap) ζ' = 0 :=
                  (cyclotomic_dvd_mask_iff_maskEval hd'pos hζ').mp hΦd'
                rwa [maskEval_image_redMap hp hq hr hc hinj_slice_t
                  hdvdN hζ'] at h1
              -- 双射 `x ↦ x + t` 化为底片和
              have hbij : (∑ y ∈ slice A_t 0, ζ' ^ y.val)
                  = ζ' ^ t.val
                    * ∑ x ∈ A.filter
                        (fun x => (projR x + τ).val < r ^ (c - 1)),
                        ζ' ^ (redMap x).val := by
                rw [Finset.mul_sum]
                symm
                apply Finset.sum_bij (fun x _ => x + t)
                · intro x hx
                  rw [Finset.mem_filter] at hx
                  rw [mem_slice]
                  refine ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, ?_⟩
                  show topDigit (x + t) = 0
                  show (projR (x + t)).val / r ^ (c - 1) = 0
                  rw [projR_add, ht]
                  exact Nat.div_eq_zero_iff.mpr (Or.inr hx.2)
                · intro x₁ _ x₂ _ hEq
                  exact add_right_cancel hEq
                · intro y hy
                  rw [mem_slice] at hy
                  obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy.1
                  refine ⟨x, ?_, rfl⟩
                  rw [Finset.mem_filter]
                  refine ⟨hxA, ?_⟩
                  have htop : (projR (x + t)).val / r ^ (c - 1) = 0 :=
                    hy.2
                  rw [projR_add, ht] at htop
                  exact (Nat.div_eq_zero_iff.mp htop).resolve_left
                    (pow_ne_zero _ hr.ne_zero)
                · intro x hx
                  show ζ' ^ t.val * ζ' ^ (redMap x).val
                      = ζ' ^ (x + t).val
                  rw [pow_val_add hζ'M x t]
                  have hred : ζ' ^ (redMap x).val = ζ' ^ x.val := by
                    have hval : (redMap x).val
                        = x.val % (p ^ a * q ^ b * r ^ (c - 1)) := by
                      rw [redMap_apply, ZMod.val_natCast]
                    rw [hval]
                    exact pow_eq_of_modEq hζ'N (Nat.mod_modEq _ _)
                  rw [hred]
                  ring
              have hF : ζ' ^ t.val
                  * ∑ x ∈ A.filter
                      (fun x => (projR x + τ).val < r ^ (c - 1)),
                      ζ' ^ (redMap x).val = 0 := by
                rw [← hbij]
                exact hslice0
              exact (mul_eq_zero.mp hF).resolve_left
                (pow_ne_zero _ (hζ'.ne_zero hd'pos.ne'))
            have hdeq : p ^ α * q ^ β * r ^ c = d' * r ^ c := by
              rw [hd'def]
            rwa [hdeq]
      -- 情形二：uniform `(A,B)`，slab 在 `B` 侧，投影侧为 `A`
      have caseAB : UniformBA B A → MaskT2Three p q r A := by
        intro hunifBA
        obtain ⟨htilesB, hinj_sliceB, hinjA, hcard_sliceB⟩ :=
          slab_tilesPair hp hq hr hpr hqr hc (tilesPair_symm h)
            hunifBA hr.pos
        -- `Φ_{r^c} ∣ B`：平均（`d' = 1`，底片计数常数）
        have hΦrB : cyclotomic (r ^ c) ℤ ∣ mask B := by
          obtain ⟨ξ, hξ⟩ := exists_primitiveRoot (1 * r ^ c)
            (Nat.mul_pos one_pos (pow_pos hr.pos c))
          have h1 := averaging_lift (a := a) (b := b) (S := B)
            hp hq hr hpr hqr hc
            (d' := 1) one_pos (one_dvd _) hξ
            ⟨((slice B 0).card : ℂ), ?_⟩
          · simpa using h1
          · intro τ
            have hξpow : ξ ^ (r ^ c) = 1 := by
              have := hξ.pow_eq_one
              simpa using this
            -- 底片计数与 `τ` 无关
            have hcount : ∀ τ' : ZMod (r ^ c),
                r * (B.filter
                  (fun x => (projR x + τ').val < r ^ (c - 1))).card
                  = B.card := by
              intro τ'
              obtain ⟨t, ht⟩ : ∃ t : ZMod (p ^ a * q ^ b * r ^ c),
                  projR t = τ' :=
                ZMod.castHom_surjective ⟨p ^ a * q ^ b, by ring⟩ τ'
              have hfilter_card :
                  (B.filter
                    (fun x => (projR x + τ').val < r ^ (c - 1))).card
                    = (slice (B.image (· + t)) 0).card := by
                have himage : slice (B.image (· + t)) 0
                    = (B.filter
                        (fun x => (projR x + τ').val
                          < r ^ (c - 1))).image (· + t) := by
                  ext y
                  simp only [mem_slice, Finset.mem_image,
                    Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨x, hxB, rfl⟩, htop⟩
                    refine ⟨x, ⟨hxB, ?_⟩, rfl⟩
                    have htop' : (projR (x + t)).val / r ^ (c - 1)
                        = 0 := htop
                    rw [projR_add, ht] at htop'
                    exact (Nat.div_eq_zero_iff.mp htop').resolve_left
                      (pow_ne_zero _ hr.ne_zero)
                  · rintro ⟨x, ⟨hxB, hxlt⟩, rfl⟩
                    refine ⟨⟨x, hxB, rfl⟩, ?_⟩
                    show (projR (x + t)).val / r ^ (c - 1) = 0
                    rw [projR_add, ht]
                    exact Nat.div_eq_zero_iff.mpr (Or.inr hxlt)
                rw [himage, Finset.card_image_of_injOn]
                intro x _ y _ hEq
                exact add_right_cancel hEq
              have hunif_t : UniformBA (B.image (· + t)) A :=
                uniformBA_translate hunifBA t
              have h_t : TilesPair (B.image (· + t)) A :=
                tilesPair_translate (tilesPair_symm h) t
              obtain ⟨-, -, -, hcard_t⟩ :=
                slab_tilesPair hp hq hr hpr hqr hc h_t hunif_t hr.pos
              have hApos : 0 < A.card :=
                Finset.card_pos.mpr (nonempty_of_tilesPair h)
              have hcard_mul : B.card * A.card
                  = p ^ a * q ^ b * r ^ c := by
                have h2 := card_mul_of_tilesPair (tilesPair_symm h)
                rwa [ZMod.card] at h2
              rw [hfilter_card]
              apply Nat.mul_right_cancel (m := A.card) hApos
              calc (r * (slice (B.image (· + t)) 0).card) * A.card
                  = r * ((slice (B.image (· + t)) 0).card
                      * A.card) := by ring
                _ = r * (p ^ a * q ^ b * r ^ (c - 1)) := by
                    rw [hcard_t]
                _ = B.card * A.card := by
                    rw [hcard_mul, modulus_eq_red_mul hc]
                    ring
            have hcount0 : r * (slice B 0).card = B.card := by
              have h0 := hcount 0
              have hfilter0 : B.filter
                    (fun x => (projR x + 0).val < r ^ (c - 1))
                  = slice B 0 := by
                ext x
                simp only [Finset.mem_filter, mem_slice, add_zero]
                constructor
                · rintro ⟨hxB, hxlt⟩
                  refine ⟨hxB, ?_⟩
                  show (projR x).val / r ^ (c - 1) = 0
                  exact Nat.div_eq_zero_iff.mpr (Or.inr hxlt)
                · rintro ⟨hxB, htop⟩
                  refine ⟨hxB, ?_⟩
                  have htop' : (projR x).val / r ^ (c - 1) = 0 := htop
                  exact (Nat.div_eq_zero_iff.mp htop').resolve_left
                    (pow_ne_zero _ hr.ne_zero)
              rwa [hfilter0] at h0
            have hcard_eq :
                (B.filter
                  (fun x => (projR x + τ).val < r ^ (c - 1))).card
                  = (slice B 0).card :=
              Nat.mul_left_cancel hr.pos
                ((hcount τ).trans hcount0.symm)
            calc (∑ x ∈ B.filter
                    (fun x => (projR x + τ).val < r ^ (c - 1)),
                    (ξ ^ (r ^ c)) ^ (redMap x).val)
                = ∑ _x ∈ B.filter
                    (fun x => (projR x + τ).val < r ^ (c - 1)),
                    (1 : ℂ) := by
                  apply Finset.sum_congr rfl
                  intro x _
                  rw [hξpow, one_pow]
              _ = ((slice B 0).card : ℂ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one,
                    hcard_eq]
        -- `A` 的 (T2)：`γ = c` 不可能，其余用投影侧
        intro α β γ hα hβ hγ hpos
        have hαle : α ≤ a := by
          rcases Nat.eq_zero_or_pos α with rfl | hαpos
          · omega
          · exact level_le_fst hp hq hr hpq hpr hqr h hαpos
              (hα.resolve_left (by omega))
        have hβle : β ≤ b := by
          rcases Nat.eq_zero_or_pos β with rfl | hβpos
          · omega
          · exact level_le_snd hp hq hr hpq hpr hqr h hβpos
              (hβ.resolve_left (by omega))
        have hγle : γ ≤ c := by
          rcases Nat.eq_zero_or_pos γ with rfl | hγpos
          · omega
          · exact level_le_thd hp hq hr hpq hpr hqr h hγpos
              (hγ.resolve_left (by omega))
        have hγsmall : γ ≤ c - 1 := by
          by_contra hgt
          push Not at hgt
          have hγc : γ = c := by omega
          rw [hγc] at hγ
          have hΦA : cyclotomic (r ^ c) ℤ ∣ mask A :=
            hγ.resolve_left (by omega)
          exact (hpart_r c hc le_rfl).mp hΦA hΦrB
        have pure_p : α = 0 ∨ cyclotomic (p ^ α) ℤ ∣
            mask (A.image redMap) := by
          rcases Nat.eq_zero_or_pos α with rfl | hαpos
          · exact Or.inl rfl
          · refine Or.inr ((cyclotomic_dvd_mask_image_redMap_iff
              hp hq hr hc hinjA (pow_pos hp.pos α)
              (hdvd_p_pow α hαle)).mpr
              (hα.resolve_left (by omega)))
        have pure_q : β = 0 ∨ cyclotomic (q ^ β) ℤ ∣
            mask (A.image redMap) := by
          rcases Nat.eq_zero_or_pos β with rfl | hβpos
          · exact Or.inl rfl
          · refine Or.inr ((cyclotomic_dvd_mask_image_redMap_iff
              hp hq hr hc hinjA (pow_pos hq.pos β)
              (hdvd_q_pow β hβle)).mpr
              (hβ.resolve_left (by omega)))
        have pure_r : γ = 0 ∨ cyclotomic (r ^ γ) ℤ ∣
            mask (A.image redMap) := by
          rcases Nat.eq_zero_or_pos γ with rfl | hγpos
          · exact Or.inl rfl
          · refine Or.inr ((cyclotomic_dvd_mask_image_redMap_iff
              hp hq hr hc hinjA (pow_pos hr.pos γ)
              (hdvd_r_pow γ hγsmall)).mpr
              (hγ.resolve_left (by omega)))
        have hΦd_red : cyclotomic (p ^ α * q ^ β * r ^ γ) ℤ ∣
            mask (A.image redMap) :=
          hredT2 _ _ (tilesPair_symm htilesB) α β γ
            pure_p pure_q pure_r hpos
        have hdpos : 0 < p ^ α * q ^ β * r ^ γ :=
          Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos α)
            (pow_pos hq.pos β)) (pow_pos hr.pos γ)
        have hdvdN : p ^ α * q ^ β * r ^ γ
            ∣ p ^ a * q ^ b * r ^ (c - 1) := by
          refine ⟨p ^ (a - α) * q ^ (b - β) * r ^ (c - 1 - γ), ?_⟩
          calc p ^ a * q ^ b * r ^ (c - 1)
              = (p ^ α * p ^ (a - α)) * (q ^ β * q ^ (b - β))
                  * (r ^ γ * r ^ (c - 1 - γ)) := by
                rw [← pow_add, ← pow_add, ← pow_add,
                  Nat.add_sub_cancel' hαle, Nat.add_sub_cancel' hβle,
                  Nat.add_sub_cancel' hγsmall]
            _ = (p ^ α * q ^ β * r ^ γ)
                  * (p ^ (a - α) * q ^ (b - β)
                    * r ^ (c - 1 - γ)) := by ring
        exact (cyclotomic_dvd_mask_image_redMap_iff hp hq hr hc
          hinjA hdpos hdvdN).mp hΦd_red
      -- uniform 奇偶二选一
      rcases not_divMem_or_not_divMem hp hq hr h with hdivA | hdivB
      · exact caseAB (uniform_of_not_divMem hp hq hr hpq hpr hqr
          ha hb hc hthresh (tilesPair_symm h) hpA hqA hdivA)
      · exact caseBA (uniform_of_not_divMem hp hq hr hpq hpr hqr
          ha hb hc hthresh h hpB hqB hdivB)
  intro a b c _ _ _ hp hq hr hpq_lt hqr_lt ha hb hc hthresh
    A B h hpA hqA hrA hpB hqB hrB
  exact key (a + b + c) a b c rfl hp hq hr hpq_lt hqr_lt ha hb hc
    hthresh A B h hpA hqA hrA hpB hqB hrB

/-- 由硬核经 `ReverseV7` 组装得到门槛铺砌⇒谱。 -/
theorem thresholdTilingSpectral_proved :
    ThresholdTilingSpectral :=
  thresholdTilingSpectral_of_hardCore splittingHardCore_proved

#check @splittingHardCore_proved
#check @thresholdTilingSpectral_proved
#print axioms splittingHardCore_proved
#print axioms thresholdTilingSpectral_proved

end PaqBRC.SplittingHardCore
