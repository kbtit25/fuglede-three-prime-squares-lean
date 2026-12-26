module

public import PaqBRC.SquareBatch75B10

@[expose] public section

/-!
# 三平方 batch76 线 A2：note-220 §§2–3 injective-layer 分支

目标原核心 `SquareBatch11C.GridTiles220InjectiveSmallCore11`
（原签名逐字，q 为 D 轴：每立方 `k` 点、`topQ` 随 `lowQ`
切片恒定、`topP/topR` 立方内单射、`k ≤ min p r`，
四案 `k=1 / k=p / k=r / 2≤k<min p r`）。

路线（原稿 §§2–3 在本核心强假设下的实际形）：
* `k=p` / `k=r`：Y 显式低位补集（free `lowQ,lowR` /
  `lowP,lowQ`），补集差避零由相对分离
  （`gram_filter_lowQ/lowR`）+ 短正根和
  （`sum_zeta_pow_ne_zero`，原稿 short positive root-sum，
  不做素数枚举）；X 侧 75B4。
* `k=1`：comparer 被根和强制（无横向顶位差 ⇒ 矩形给
  `r` 个 `p` 根和为零，与 `p∤r` 矛盾，75B10 矩形真消费）
  ⇒ product 图 `α(a,b), β(b,c)`；Y shear 补集
  （图随 `b` 变则 shear 该横向低位，否则 free 低位），
  逐案 Fourier 避零（相对分离 + 系数分离
  `HeightSeparation.equal_top_digit_coefficients`）。
* `2≤k<min p r`：`Y_P/Y_R` 比较器二分。
  有 `topQ` 异的比较对 ⇒ mixed moment 跨 `b` 全等
  （相对 `p²/r²` 分离 + `q` 系数分离）⇒ matching 表
  跨 `b` 全同（单 mixed moment + matching 结构，
  `matching_table_eq_of_moment_eq`）⇒ free 低位打包
  与基数矛盾（matching moment 非零：系数分离）。
  无比较对 ⇒ 两臂 `topQ` 同常值，mask 计数
  `N = p·aP + r·aR`（立方 PR 对的星形 mask）+
  palette 不交质量界（64C1 `mass_le_of_disjoint_palettes`
  真消费）与 `N ≥ 4pr` 矛盾。

无 sorry / admit / custom axiom / 新 supply Prop；
不改历史定义。边写边编（Modal）。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch76A2

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## 0. 短正根和与 moment 基础 -/

/-- **短正根和非零**（220 §3 原稿形）：`E` 素数、
项数不被 `E` 整除 ⇒ `E` 阶根（任意指数）之和非零。
计数向量经相对素数分离全等 ⇒ `E ∣` 项数，矛盾。
`64C1 sum_prime_roots_ne_zero` 的任意指数/任意指标形。 -/
theorem sum_zeta_pow_ne_zero {E : ℕ} [NeZero E] (hE : E.Prime)
    {ι : Type*} [Fintype ι] (g : ι → ℕ)
    (hcard : ¬ E ∣ Fintype.card ι) :
    (∑ i : ι, (ZMod.stdAddChar (1 : ZMod E)) ^ g i) ≠ 0 := by
  classical
  intro hz
  haveI : NeZero E := ⟨hE.pos.ne'⟩
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod E) with hζdef
  have hζE : ζ ^ E = 1 := (CoarseChar.prim E).pow_eq_one
  have hpow : ∀ i : ι, ζ ^ g i = ζ ^ (g i % E) := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div (g i) E]
    rw [pow_add, pow_mul, hζE, one_pow, mul_one]
  set C : ℕ → ℂ := fun a =>
    ((univ.filter fun i : ι => g i % E = a).card : ℂ) with hC
  have hz' : ∑ a ∈ range E, (ζ ^ 1) ^ a * C a = 0 := by
    have hgroup : ∑ a ∈ range E,
        ∑ i ∈ univ.filter (fun i : ι => g i % E = a), ζ ^ g i =
        ∑ i : ι, ζ ^ g i :=
      sum_fiberwise_of_maps_to
        (fun i _ => mem_range.mpr (Nat.mod_lt _ hE.pos))
        (fun i => ζ ^ g i)
    rw [hz] at hgroup
    rw [← hgroup]
    apply sum_congr rfl
    intro a _
    rw [pow_one, hC]
    simp only []
    rw [Finset.sum_congr rfl (g := fun _ : ι => ζ ^ a)
      (fun i hi => by rw [hpow i, (mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hCeq : ∀ a < E, C a = C 0 := fun a ha =>
    coeff_eq_of_prime_sum hE (Nat.coprime_one_right E) C
      (fun i _ => IntermediateField.natCast_mem _ _) 1
      (fun h => by
        have h1 := Nat.le_of_dvd one_pos h
        have h2 := hE.two_le
        omega) hz' ha hE.pos
  have hcount : ∀ a < E,
      (univ.filter fun i : ι => g i % E = a).card =
        (univ.filter fun i : ι => g i % E = 0).card := by
    intro a ha
    have h := hCeq a ha
    rw [hC] at h
    simp only [] at h
    exact_mod_cast h
  have hsum : Fintype.card ι = E *
      (univ.filter fun i : ι => g i % E = 0).card := by
    have h1 : (univ : Finset ι).card =
        ∑ a ∈ range E,
          (univ.filter fun i : ι => g i % E = a).card :=
      card_eq_sum_card_fiberwise
        (fun i _ => mem_range.mpr (Nat.mod_lt _ hE.pos))
    rw [card_univ] at h1
    calc Fintype.card ι = ∑ a ∈ range E,
            (univ.filter fun i : ι => g i % E = a).card := h1
      _ = ∑ _a ∈ range E,
            (univ.filter fun i : ι => g i % E = 0).card :=
          sum_congr rfl (fun a ha => hcount a (mem_range.mp ha))
      _ = E * (univ.filter fun i : ι => g i % E = 0).card := by
          rw [Finset.sum_const, card_range, smul_eq_mul]
  exact hcard ⟨_, hsum⟩

/-- Finset 形短正根和。 -/
theorem sum_zeta_pow_ne_zero_finset {E : ℕ} [NeZero E] (hE : E.Prime)
    {α : Type*} (S : Finset α) (g : α → ℕ)
    (hcard : ¬ E ∣ S.card) :
    (∑ x ∈ S, (ZMod.stdAddChar (1 : ZMod E)) ^ g x) ≠ 0 := by
  rw [← Finset.sum_coe_sort S (fun x =>
    (ZMod.stdAddChar (1 : ZMod E)) ^ g x)]
  apply sum_zeta_pow_ne_zero hE (fun x : S => g x.val)
  rwa [Fintype.card_coe]

/-- `productChar x 0 = 1`。 -/
theorem productChar_zero_right (x : Sq p q r) :
    productChar x 0 = 1 := by
  simp [productChar]

/-- moment 形：`gram X 0 (y - y') = gram X y' y`。 -/
theorem gram_zero_sub {X : Finset (Sq p q r)}
    (y y' : Sq p q r) :
    Selector.gram productChar X 0 (y - y') =
      Selector.gram productChar X y' y := by
  unfold Selector.gram
  apply sum_congr rfl
  intro x _
  rw [productChar_zero_right, star_one, one_mul]
  unfold productChar
  have hgen : ∀ A B C D E F : ℂ,
      star (A * B * C) * (D * E * F) =
        (star A * D) * (star B * E) * (star C * F) := by
    intro A B C D E F
    simp only [star_mul]
    ring
  rw [hgen, star_stdAddChar_mul, star_stdAddChar_mul,
    star_stdAddChar_mul]
  congr 1
  · congr 1
    · congr 1
      simp [Prod.fst_sub, mul_sub]
    · congr 1
      simp [Prod.snd_sub, mul_sub]
  · congr 1
    simp [Prod.snd_sub, mul_sub]

/-- **shear 补集避零接收器**：谱对 + shear 像单射 +
基数填满 + 每个非零补集差的 moment 非零
⇒ `TilesG Y`（63B3 `tilesWith_shear_of_diff_avoid`
真消费；`Y` 差 moment 为零由正交性）。 -/
theorem tilesG_of_shear_moment_ne_zero
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {ι : Type*} [Fintype ι] {φ : ι → Sq p q r}
    (hφ : Function.Injective φ)
    (hcard : Y.card * Fintype.card ι = Fintype.card (Sq p q r))
    (hmom : ∀ i i' : ι, i ≠ i' →
      Selector.gram productChar X 0 (φ i' - φ i) ≠ 0) :
    SquareMissing.TilesG Y := by
  refine ⟨Set.range φ,
    SquareBatch63B3.tilesWith_shear_of_diff_avoid hφ hcard ?_⟩
  intro y hy y' hy' hyy i i' heq
  by_cases hii : i = i'
  · subst hii
    simp at heq
    exact hyy (sub_eq_zero.mp heq)
  · have hzero : Selector.gram productChar X 0 (y - y') = 0 := by
      rw [gram_zero_sub]
      exact hs.orthogonal y' hy' y hy (Ne.symm hyy)
    rw [heq] at hzero
    exact hmom i i' hii hzero

/-! ## 1. 相位与切片基数辅助 -/

/-- 低位零坐标的相位：`χ(u·v) = ζ_ℓ^{top(u)·low(v)}`。 -/
theorem stdAddChar_low_zero_mul {ℓ : ℕ} [NeZero ℓ]
    {u v : ZMod (ℓ ^ 2)} (hu : u.val % ℓ = 0) :
    ZMod.stdAddChar (u * v) =
      (ZMod.stdAddChar (1 : ZMod ℓ)) ^ ((u.val / ℓ) * (v.val % ℓ)) := by
  calc ZMod.stdAddChar (u * v) =
        ZMod.stdAddChar (((ℓ * (u.val / ℓ) : ℕ) : ZMod (ℓ ^ 2)) * v) := by
        conv_lhs => rw [SquareBatch5C.eq_cast_mul_top u hu]
    _ = (ZMod.stdAddChar (1 : ZMod ℓ)) ^ ((u.val / ℓ) * (v.val % ℓ)) :=
        stdAddChar_top_mul ℓ (u.val / ℓ) v

/-- cast 差的低位非零：`b ≠ b' < ℓ ⇒ low(b' - b) ≠ 0`。 -/
theorem cast_sub_val_mod_ne_zero {ℓ : ℕ} [NeZero ℓ]
    {b b' : ℕ} (hb : b < ℓ) (hb' : b' < ℓ) (hne : b ≠ b') :
    (((b' : ℕ) : ZMod (ℓ ^ 2)) - ((b : ℕ) : ZMod (ℓ ^ 2))).val % ℓ ≠ 0 := by
  have hval : (((b : ℕ) : ZMod (ℓ ^ 2))).val = b :=
    ZMod.val_natCast_of_lt (by nlinarith [NeZero.pos ℓ])
  have hval' : (((b' : ℕ) : ZMod (ℓ ^ 2))).val = b' :=
    ZMod.val_natCast_of_lt (by nlinarith [NeZero.pos ℓ])
  apply sub_val_mod_ne_zero
  rw [hval, hval', Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb']
  exact hne

/-- 网格下双低位切片基数：`lowQ=b, lowR=c` 切片 `p·k` 点。 -/
theorem card_filter_lowQ_lowR {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {b c : ℕ} (hb : b < q) (hc : c < r) :
    ((X.filter fun x => lowQ x = b).filter
      fun x => lowR x = c).card = p * k := by
  classical
  rw [card_eq_sum_card_fiberwise
    (s := (X.filter fun x => lowQ x = b).filter fun x => lowR x = c)
    (t := range p) (f := lowP)
    (fun x _ => mem_range.mpr (lowP_lt (NeZero.pos p) x))]
  rw [sum_congr rfl (g := fun _ : ℕ => k) (fun a ha => ?_)]
  · simp [sum_const, card_range, smul_eq_mul]
  · have hfib : ((X.filter fun x => lowQ x = b).filter
        fun x => lowR x = c).filter (fun x => lowP x = a) =
        cube X a b c := by
      ext x
      simp only [cube, mem_filter]
      tauto
    rw [hfib]
    exact hgrid a (mem_range.mp ha) b hb c hc

/-- 网格下 `lowR=c` 切片基数 `p·q·k`（11C 真消费）。 -/
theorem card_filter_lowR_of_grid (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {c : ℕ} (hc : c < r) :
    (X.filter fun x => lowR x = c).card = p * q * k :=
  (SquareBatch11C.slice_cards_of_grid hp hq hr hgrid).2.2 c hc

/-- 网格下 `lowQ=b` 切片基数 `p·r·k`。 -/
theorem card_filter_lowQ_of_grid (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {b : ℕ} (hb : b < q) :
    (X.filter fun x => lowQ x = b).card = p * r * k :=
  (SquareBatch11C.slice_cards_of_grid hp hq hr hgrid).1 b hb

/-! ## 2. `k = p`：Y 低位补集（220 §3 `k=E` 形） -/

/-- **`k = p` 时 `TilesG Y`**：补集 free `lowQ,lowR`
（`φ(b,c) = (0,b,c)`，基数 `q·r`，原 carry 为低位
cast 差）。补集差 `d=(0,Δb,Δc)` 的 moment 非零：
`Δb≠0` 相对 `q²` 分离到 `lowQ=0` 切片，
`Δc≠0` 再相对 `r²` 分离到 `lowR=0` 切片，
余下 `p²` 个 `r` 根和（`r∤p²`）非零；
`Δb=0,Δc≠0` 相对 `r²` 分离，余下 `p²q` 个
`r` 根和（`r∤p²q`）非零；`Δc=0` 切片计数相位非零。
谱输入只用正交性与 `|Y|=|X|`。 -/
theorem tilesG_Y_of_grid_k_eq_p
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = p)
    (hj0 : ∃ j₀ : ℕ, ∀ x ∈ X, lowQ x = 0 → topQ x = j₀)
    (hYcard : Y.card = p * (p * q * r)) :
    SquareMissing.TilesG Y := by
  classical
  obtain ⟨j₀, hj₀⟩ := hj0
  set φ : Fin q × Fin r → Sq p q r := fun t =>
    (0, ((t.1.val : ℕ) : ZMod (q ^ 2)),
      ((t.2.val : ℕ) : ZMod (r ^ 2))) with hφdef
  have hφinj : Function.Injective φ := by
    intro t t' h
    have h1 : t.1.val = t'.1.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) h
      simp only [hφdef] at hc
      have hlt : t.1.val < q ^ 2 := by
        have := t.1.isLt
        nlinarith [hq.pos]
      have hlt' : t'.1.val < q ^ 2 := by
        have := t'.1.isLt
        nlinarith [hq.pos]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h2 : t.2.val = t'.2.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) h
      simp only [hφdef] at hc
      have hlt : t.2.val < r ^ 2 := by
        have := t.2.isLt
        nlinarith [hr.pos]
      have hlt' : t'.2.val < r ^ 2 := by
        have := t'.2.isLt
        nlinarith [hr.pos]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  apply tilesG_of_shear_moment_ne_zero hs hφinj
  · rw [hYcard, SquareBatch75B4.card_Sq]
    simp [Fintype.card_prod]
    ring
  · intro t t' htt hzero
    -- d = φ t' - φ t 的坐标形
    set d : Sq p q r := φ t' - φ t with hddef
    have hdP : d.1 = 0 := by simp [hddef, hφdef]
    have hdQ : d.2.1 = ((t'.1.val : ℕ) : ZMod (q ^ 2)) -
        ((t.1.val : ℕ) : ZMod (q ^ 2)) := by
      simp [hddef, hφdef, Prod.snd_sub]
    have hdR : d.2.2 = ((t'.2.val : ℕ) : ZMod (r ^ 2)) -
        ((t.2.val : ℕ) : ZMod (r ^ 2)) := by
      simp [hddef, hφdef, Prod.snd_sub]
    have hlowQ0 : lowQ (0 : Sq p q r) = 0 := by
      simp [lowQ]
    have hlowR0 : lowR (0 : Sq p q r) = 0 := by
      simp [lowR]
    -- 切片上 gram 项的相位形（lowQ=0, lowR=0 时）
    have htermQR : ∀ x ∈ X, lowQ x = 0 → lowR x = 0 →
        star (productChar x 0) * productChar x d =
          (ZMod.stdAddChar (1 : ZMod q)) ^ (j₀ * (d.2.1.val % q)) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (topR x * (d.2.2.val % r)) := by
      intro x hx hxQ hxR
      rw [productChar_zero_right, star_one, one_mul]
      unfold productChar
      have hP : ZMod.stdAddChar (x.1 * d.1) = 1 := by
        rw [hdP, mul_zero]
        exact AddChar.map_zero_eq_one _
      have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) =
          (ZMod.stdAddChar (1 : ZMod q)) ^
            (j₀ * (d.2.1.val % q)) := by
        rw [stdAddChar_low_zero_mul (u := x.2.1) (v := d.2.1) hxQ]
        congr 2
        have htop : x.2.1.val / q = topQ x := rfl
        rw [htop, hj₀ x hx hxQ]
      have hR : ZMod.stdAddChar (x.2.2 * d.2.2) =
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (topR x * (d.2.2.val % r)) := by
        exact stdAddChar_low_zero_mul hxR
      rw [hP, hQ, hR, one_mul]
    by_cases hb : t.1 = t'.1
    · -- Δb = 0, Δc ≠ 0
      have hc : t.2 ≠ t'.2 := by
        intro hc
        exact htt (Prod.ext hb hc)
      have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
        rw [hlowR0]
        intro h0
        apply cast_sub_val_mod_ne_zero t.2.isLt t'.2.isLt
          (fun h => hc (Fin.ext h))
        rw [← hdR]
        exact h0.symm
      have hslice := gram_filter_lowR hp hq hr hpr hqr hzero
        hlowRne (c := 0) hr.pos
      -- 切片 gram = r 根和
      have hgram : Selector.gram productChar
          (X.filter fun x => lowR x = 0) 0 d =
          ∑ x ∈ X.filter (fun x => lowR x = 0),
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (topR x * (d.2.2.val % r)) := by
        unfold Selector.gram
        apply sum_congr rfl
        intro x hx
        obtain ⟨hxX, hxR⟩ := mem_filter.mp hx
        rw [productChar_zero_right, star_one, one_mul]
        unfold productChar
        have hP : ZMod.stdAddChar (x.1 * d.1) = 1 := by
          rw [hdP, mul_zero]
          exact AddChar.map_zero_eq_one _
        have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) = 1 := by
          have hdQ0 : d.2.1 = 0 := by
            rw [hdQ]
            have : t'.1.val = t.1.val := by rw [hb]
            rw [this, sub_self]
          rw [hdQ0, mul_zero]
          exact AddChar.map_zero_eq_one _
        have hR : ZMod.stdAddChar (x.2.2 * d.2.2) =
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (topR x * (d.2.2.val % r)) :=
          stdAddChar_low_zero_mul hxR
        rw [hP, hQ, hR, one_mul, one_mul]
      rw [hgram] at hslice
      have hcard : (X.filter fun x => lowR x = 0).card =
          p * q * p :=
        card_filter_lowR_of_grid hp hq hr hgrid hr.pos
      have hndvd : ¬ r ∣ p * q * p := by
        intro hdvd
        have hprime := (Nat.Prime.dvd_mul hr).mp hdvd
        rcases hprime with h | h
        · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
          · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
          · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
        · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
      exact sum_zeta_pow_ne_zero_finset hr _ _
        (by rw [hcard]; exact hndvd) hslice
    · -- Δb ≠ 0
      have hlowQne : lowQ (0 : Sq p q r) ≠ lowQ d := by
        rw [hlowQ0]
        intro h0
        apply cast_sub_val_mod_ne_zero t.1.isLt t'.1.isLt
          (fun h => hb (Fin.ext h))
        rw [← hdQ]
        exact h0.symm
      have hsliceQ := gram_filter_lowQ hp hq hr hpq hqr hzero
        hlowQne (b := 0) hq.pos
      by_cases hc : t.2 = t'.2
      · -- Δc = 0: 切片计数相位
        have hgram : Selector.gram productChar
            (X.filter fun x => lowQ x = 0) 0 d =
            ((X.filter fun x => lowQ x = 0).card : ℂ) *
              (ZMod.stdAddChar (1 : ZMod q)) ^
                (j₀ * (d.2.1.val % q)) := by
          unfold Selector.gram
          rw [Finset.sum_congr rfl (g := fun _ : Sq p q r =>
            (ZMod.stdAddChar (1 : ZMod q)) ^
              (j₀ * (d.2.1.val % q))) (fun x hx => ?_),
            Finset.sum_const, nsmul_eq_mul]
          obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx
          rw [productChar_zero_right, star_one, one_mul]
          unfold productChar
          have hP : ZMod.stdAddChar (x.1 * d.1) = 1 := by
            rw [hdP, mul_zero]
            exact AddChar.map_zero_eq_one _
          have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) =
              (ZMod.stdAddChar (1 : ZMod q)) ^
                (j₀ * (d.2.1.val % q)) := by
            rw [stdAddChar_low_zero_mul (u := x.2.1) (v := d.2.1) hxQ]
            congr 2
            have htop : x.2.1.val / q = topQ x := rfl
            rw [htop, hj₀ x hxX hxQ]
          have hR : ZMod.stdAddChar (x.2.2 * d.2.2) = 1 := by
            have hdR0 : d.2.2 = 0 := by
              rw [hdR]
              have : t'.2.val = t.2.val := by rw [hc]
              rw [this, sub_self]
            rw [hdR0, mul_zero]
            exact AddChar.map_zero_eq_one _
          rw [hP, hQ, hR, one_mul, mul_one]
        rw [hgram] at hsliceQ
        have hcard : (X.filter fun x => lowQ x = 0).card =
            p * r * p :=
          card_filter_lowQ_of_grid hp hq hr hgrid hq.pos
        rw [hcard] at hsliceQ
        have hne : ((p * r * p : ℕ) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod q)) ^
              (j₀ * (d.2.1.val % q)) ≠ 0 :=
          mul_ne_zero
            (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
              (Nat.mul_ne_zero hp.pos.ne' hr.pos.ne') hp.pos.ne'))
            (pow_ne_zero _ (stdAddChar_ne_zero _))
        exact hne hsliceQ
      · -- Δc ≠ 0: 双分离 + p² 个 r 根和
        have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
          rw [hlowR0]
          intro h0
          apply cast_sub_val_mod_ne_zero t.2.isLt t'.2.isLt
            (fun h => hc (Fin.ext h))
          rw [← hdR]
          exact h0.symm
        have hslice := gram_filter_lowR hp hq hr hpr hqr hsliceQ
          hlowRne (c := 0) hr.pos
        have hgram : Selector.gram productChar
            ((X.filter fun x => lowQ x = 0).filter
              fun x => lowR x = 0) 0 d =
            (ZMod.stdAddChar (1 : ZMod q)) ^
                (j₀ * (d.2.1.val % q)) *
              ∑ x ∈ (X.filter fun x => lowQ x = 0).filter
                  (fun x => lowR x = 0),
                (ZMod.stdAddChar (1 : ZMod r)) ^
                  (topR x * (d.2.2.val % r)) := by
          unfold Selector.gram
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro x hx
          have hx1 := mem_filter.mp hx
          obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx1.1
          have hxR := hx1.2
          exact htermQR x hxX hxQ hxR
        rw [hgram] at hslice
        have hcard : ((X.filter fun x => lowQ x = 0).filter
            fun x => lowR x = 0).card = p * p :=
          card_filter_lowQ_lowR hgrid hq.pos hr.pos
        have hndvd : ¬ r ∣ p * p := by
          intro hdvd
          rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h <;>
            exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
        have hsumne := sum_zeta_pow_ne_zero_finset hr
          ((X.filter fun x => lowQ x = 0).filter
            fun x => lowR x = 0)
          (fun x => topR x * (d.2.2.val % r))
          (by rw [hcard]; exact hndvd)
        exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
          hsumne hslice


/-- `swap13` 铺砌搬运：`Y.image swap13` 铺砌 ⇒ `Y` 铺砌
（`swap13` 加性对合，补集取像）。 -/
theorem tilesG_of_tilesG_image_swap13 {Y : Finset (Sq p q r)}
    (h : SquareMissing.TilesG
      (Y.image SquareBatch75B10.swap13)) :
    SquareMissing.TilesG Y := by
  obtain ⟨T, hT⟩ := h
  refine ⟨SquareBatch75B10.swap13 '' T, ?_⟩
  intro z
  obtain ⟨⟨⟨y', hy'⟩, ⟨t', ht'⟩⟩, hsum, huniq⟩ :=
    hT (SquareBatch75B10.swap13 z)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
  refine ⟨(⟨y, hy⟩,
    ⟨SquareBatch75B10.swap13 t', t', ht', rfl⟩), ?_, ?_⟩
  · -- y + swap13 t' = z，由 swap13 z = swap13 y + t' 施 swap13
    apply SquareBatch75B10.swap13_injective
    show SquareBatch75B10.swap13 y + t' =
      SquareBatch75B10.swap13 z
    exact hsum
  · rintro ⟨⟨y₁, hy₁⟩, ⟨t₁, ht₁⟩⟩ hsum₁
    obtain ⟨t₂, ht₂, rfl⟩ := ht₁
    have hsum₂ : SquareBatch75B10.swap13 y₁ + t₂ =
        SquareBatch75B10.swap13 z := by
      apply SquareBatch75B10.swap13_injective
      show y₁ + SquareBatch75B10.swap13 t₂ = z
      exact hsum₁
    have hred := huniq
      (⟨SquareBatch75B10.swap13 y₁,
        mem_image.mpr ⟨y₁, hy₁, rfl⟩⟩, ⟨t₂, ht₂⟩) hsum₂
    have hy₁eq : SquareBatch75B10.swap13 y₁ =
        SquareBatch75B10.swap13 y :=
      congrArg (fun a => a.1.val) hred
    have ht₂eq : t₂ = t' := congrArg (fun a => a.2.val) hred
    have hyy : y₁ = y :=
      SquareBatch75B10.swap13_injective hy₁eq
    exact Prod.ext (Subtype.ext hyy)
      (Subtype.ext (congrArg SquareBatch75B10.swap13 ht₂eq))

/-- **`k = r` 时 `TilesG Y`**：经 `swap13` 搬运 `k=p` 形
（补集 free `lowP,lowQ`，基数 `p·q`）。 -/
theorem tilesG_Y_of_grid_k_eq_r
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = r)
    (hj0 : ∃ j₀ : ℕ, ∀ x ∈ X, lowQ x = 0 → topQ x = j₀)
    (hYcard : Y.card = r * (p * q * r)) :
    SquareMissing.TilesG Y := by
  obtain ⟨j₀, hj₀⟩ := hj0
  apply tilesG_of_tilesG_image_swap13
  apply tilesG_Y_of_grid_k_eq_p (p := r) (q := q) (r := p)
    hr hq hp (Ne.symm hqr) (Ne.symm hpr) (Ne.symm hpq)
    (SquareBatch75B10.spectralPair_swap13 hs)
  · intro a ha b hb c hc
    rw [SquareBatch75B10.cube_swap13,
      card_image_of_injOn
        SquareBatch75B10.swap13_injective.injOn]
    exact hgrid c hc b hb a ha
  · refine ⟨j₀, ?_⟩
    intro x' hx' hx'Q
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    rw [SquareBatch75B10.topQ_swap13]
    exact hj₀ x hx (by
      rwa [SquareBatch75B10.lowQ_swap13] at hx'Q)
  · rw [card_image_of_injOn
      SquareBatch75B10.swap13_injective.injOn, hYcard]
    ring


/-! ## 3. matching 表：mixed moment 非零与表全同 -/

/-- matching 表的列系数 `C α = ∑_{(α,β)∈T} ζ_r^{sβ}`。 -/
noncomputable def matchCoeff (T : Finset (ℕ × ℕ)) (s α : ℕ) : ℂ :=
  ∑ x ∈ T.filter (fun x => x.1 = α),
    (ZMod.stdAddChar (1 : ZMod r)) ^ (s * x.2)

/-- 系数在 `ℚ(ζ_r)` 中（相对分离输入）。 -/
theorem matchCoeff_mem_adjoin (T : Finset (ℕ × ℕ)) (s α : ℕ) :
    matchCoeff (r := r) T s α ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod r)} : Set ℂ) := by
  unfold matchCoeff
  apply sum_mem
  intro x _
  exact zeta_pow_mem_adjoin (dvd_refl r) _

/-- matching moment 按行分组：
`∑_{(α,β)∈T} ζ_p^{tα}ζ_r^{sβ} = ∑_{α<p} (ζ_p^t)^α C α`。 -/
theorem matchMoment_eq_sum_coeff {T : Finset (ℕ × ℕ)}
    (hbound : ∀ x ∈ T, x.1 < p) (t s : ℕ) :
    (∑ x ∈ T, (ZMod.stdAddChar (1 : ZMod p)) ^ (t * x.1) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (s * x.2)) =
      ∑ α ∈ range p, ((ZMod.stdAddChar (1 : ZMod p)) ^ t) ^ α *
        matchCoeff (r := r) T s α := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := T) (t := range p)
    (g := Prod.fst)
    (fun x hx => mem_range.mpr (hbound x hx))
    (fun x => (ZMod.stdAddChar (1 : ZMod p)) ^ (t * x.1) *
      (ZMod.stdAddChar (1 : ZMod r)) ^ (s * x.2))]
  apply sum_congr rfl
  intro α _
  unfold matchCoeff
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  obtain ⟨-, hxα⟩ := mem_filter.mp hx
  rw [← pow_mul, hxα]

/-- 行内有元 ⇒ 系数即该元的 `r` 根（行单射）。 -/
theorem matchCoeff_of_mem {T : Finset (ℕ × ℕ)}
    (hinj : Set.InjOn Prod.fst (↑T : Set (ℕ × ℕ)))
    {α β : ℕ} (hmem : (α, β) ∈ T) (s : ℕ) :
    matchCoeff (r := r) T s α =
      (ZMod.stdAddChar (1 : ZMod r)) ^ (s * β) := by
  classical
  unfold matchCoeff
  have hfilter : T.filter (fun x => x.1 = α) = {(α, β)} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_filter.mpr ⟨hmem, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨hxT, hxα⟩ := mem_filter.mp hx
    exact hinj hxT hmem hxα
  rw [hfilter, sum_singleton]

/-- 行空 ⇒ 系数零。 -/
theorem matchCoeff_eq_zero_of_notMem {T : Finset (ℕ × ℕ)}
    {α : ℕ} (hα : α ∉ T.image Prod.fst) (s : ℕ) :
    matchCoeff (r := r) T s α = 0 := by
  classical
  unfold matchCoeff
  rw [Finset.filter_false_of_mem, sum_empty]
  intro x hx hxα
  exact hα (mem_image.mpr ⟨x, hx, hxα⟩)

/-- **matching mixed moment 非零**（220 §3 短正根和的
matching 形）：行单射、表基数 `0<k<p`、`p∤t`
⇒ `∑ ζ_p^{tα}ζ_r^{sβ} ≠ 0`。系数分离：列系数全等，
但空行系数零、实出行系数为根，非零。 -/
theorem matchMoment_ne_zero (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) {T : Finset (ℕ × ℕ)} {k : ℕ}
    (hcard : T.card = k) (hk0 : 0 < k) (hkp : k < p)
    (hbound : ∀ x ∈ T, x.1 < p ∧ x.2 < r)
    (hinj : Set.InjOn Prod.fst (↑T : Set (ℕ × ℕ)))
    {t s : ℕ} (ht : ¬ p ∣ t) :
    (∑ x ∈ T, (ZMod.stdAddChar (1 : ZMod p)) ^ (t * x.1) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (s * x.2)) ≠ 0 := by
  classical
  intro hz
  rw [matchMoment_eq_sum_coeff (fun x hx => (hbound x hx).1) t s]
    at hz
  -- 空行存在
  have himagecard : (T.image Prod.fst).card = k := by
    rw [card_image_of_injOn hinj, hcard]
  obtain ⟨α₀, hα₀lt, hα₀⟩ : ∃ α₀ < p, α₀ ∉ T.image Prod.fst := by
    by_contra hcon
    push Not at hcon
    have hsub : range p ⊆ T.image Prod.fst := by
      intro α hα
      exact hcon α (mem_range.mp hα)
    have := card_le_card hsub
    rw [card_range, himagecard] at this
    omega
  -- 实出行存在
  obtain ⟨⟨α₁, β₁⟩, hmem⟩ : T.Nonempty := by
    rw [← card_pos, hcard]
    exact hk0
  have hα₁lt : α₁ < p := (hbound _ hmem).1
  have heq := coeff_eq_of_prime_sum hp
    ((Nat.coprime_primes hp hr).mpr hpr)
    (matchCoeff (r := r) T s)
    (fun α _ => matchCoeff_mem_adjoin T s α) t ht hz hα₁lt hα₀lt
  rw [matchCoeff_of_mem (r := r) hinj hmem s,
    matchCoeff_eq_zero_of_notMem (r := r) hα₀ s] at heq
  exact pow_ne_zero _ (stdAddChar_ne_zero _) heq

/-- **单 mixed moment ⇒ matching 表全同**（220 §3
bundle 对齐的实际形）：两表行单射、基数同为 `k<p`、
`r` 奇、`p∤t`、`r∤s`、mixed moment 相等 ⇒ 表相等。
列系数差经 `p` 分离为常值 `D`；有公共空行则 `D=0`
逐行定表；否则两行像并满，两侧各有独行给出
`ζ_r^{sβ} = -ζ_r^{sβ'}`，与 `r` 奇矛盾。 -/
theorem matchTable_eq_of_moment_eq (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hr2 : r ≠ 2)
    {T T' : Finset (ℕ × ℕ)} {k : ℕ}
    (hcard : T.card = k) (hcard' : T'.card = k) (hkp : k < p)
    (hbound : ∀ x ∈ T, x.1 < p ∧ x.2 < r)
    (hbound' : ∀ x ∈ T', x.1 < p ∧ x.2 < r)
    (hinj : Set.InjOn Prod.fst (↑T : Set (ℕ × ℕ)))
    (hinj' : Set.InjOn Prod.fst (↑T' : Set (ℕ × ℕ)))
    {t s : ℕ} (ht : ¬ p ∣ t) (hs : ¬ r ∣ s)
    (hmom : (∑ x ∈ T, (ZMod.stdAddChar (1 : ZMod p)) ^ (t * x.1) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (s * x.2)) =
      ∑ x ∈ T', (ZMod.stdAddChar (1 : ZMod p)) ^ (t * x.1) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (s * x.2)) :
    T = T' := by
  classical
  -- 列系数差常值
  set D : ℕ → ℂ := fun α =>
    matchCoeff (r := r) T s α - matchCoeff (r := r) T' s α with hDdef
  have hDsum : ∑ α ∈ range p,
      ((ZMod.stdAddChar (1 : ZMod p)) ^ t) ^ α * D α = 0 := by
    have h1 := matchMoment_eq_sum_coeff (p := p) (r := r)
      (fun x hx => (hbound x hx).1) t s
    have h2 := matchMoment_eq_sum_coeff (p := p) (r := r)
      (fun x hx => (hbound' x hx).1) t s
    rw [h1, h2] at hmom
    rw [← sub_eq_zero] at hmom
    rw [← hmom, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro α _
    rw [hDdef]
    simp only []
    ring
  have hDconst : ∀ α < p, ∀ α' < p, D α = D α' := fun α hα α' hα' =>
    coeff_eq_of_prime_sum hp
      ((Nat.coprime_primes hp hr).mpr hpr) D
      (fun α _ => sub_mem (matchCoeff_mem_adjoin T s α)
        (matchCoeff_mem_adjoin T' s α)) t ht hDsum hα hα'
  by_cases hex : ∃ α < p, α ∉ T.image Prod.fst ∧
      α ∉ T'.image Prod.fst
  · obtain ⟨α₀, hα₀lt, hα₀, hα₀'⟩ := hex
    have hD0 : ∀ α < p, D α = 0 := by
      intro α hα
      have h := hDconst α hα α₀ hα₀lt
      rw [hDdef] at h
      simp only [] at h
      rw [matchCoeff_eq_zero_of_notMem (r := r) hα₀ s,
        matchCoeff_eq_zero_of_notMem (r := r) hα₀' s, sub_self] at h
      exact h
    have hCeq : ∀ α < p, matchCoeff (r := r) T s α =
        matchCoeff (r := r) T' s α := by
      intro α hα
      have h := hD0 α hα
      rw [hDdef] at h
      simp only [] at h
      exact sub_eq_zero.mp h
    -- 逐行定表
    ext ⟨α, β⟩
    constructor
    · intro hmem
      have hα : α < p := (hbound _ hmem).1
      have hβ : β < r := (hbound _ hmem).2
      have hC : matchCoeff (r := r) T' s α =
          (ZMod.stdAddChar (1 : ZMod r)) ^ (s * β) := by
        rw [← hCeq α hα]
        exact matchCoeff_of_mem (r := r) hinj hmem s
      -- T' 的 α 行非空
      have hne : (T'.filter (fun x => x.1 = α)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        unfold matchCoeff at hC
        rw [hempty, sum_empty] at hC
        exact pow_ne_zero _ (stdAddChar_ne_zero _) hC.symm
      obtain ⟨⟨α', β'⟩, hmem'⟩ := hne
      obtain ⟨hmem'T, hα'eq⟩ := mem_filter.mp hmem'
      simp only [] at hα'eq
      subst hα'eq
      have hC' := matchCoeff_of_mem (r := r) hinj' hmem'T s
      rw [hC] at hC'
      -- ζ_r^{sβ'} = ζ_r^{sβ} ⇒ β' = β
      have hβ' : β' < r := (hbound' _ hmem'T).2
      have hprim : IsPrimitiveRoot
          ((ZMod.stdAddChar (1 : ZMod r)) ^ s) r :=
        (CoarseChar.prim r).pow_of_coprime s
          ((hr.coprime_iff_not_dvd.mpr hs).symm)
      have hβeq : β' = β := by
        apply hprim.pow_inj hβ' hβ
        rw [← pow_mul, ← pow_mul]
        exact hC'.symm
      rw [hβeq] at hmem'T
      exact hmem'T
    · intro hmem
      have hα : α < p := (hbound' _ hmem).1
      have hβ : β < r := (hbound' _ hmem).2
      have hC : matchCoeff (r := r) T s α =
          (ZMod.stdAddChar (1 : ZMod r)) ^ (s * β) := by
        rw [hCeq α hα]
        exact matchCoeff_of_mem (r := r) hinj' hmem s
      have hne : (T.filter (fun x => x.1 = α)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        unfold matchCoeff at hC
        rw [hempty, sum_empty] at hC
        exact pow_ne_zero _ (stdAddChar_ne_zero _) hC.symm
      obtain ⟨⟨α', β'⟩, hmem'⟩ := hne
      obtain ⟨hmem'T, hα'eq⟩ := mem_filter.mp hmem'
      simp only [] at hα'eq
      subst hα'eq
      have hC' := matchCoeff_of_mem (r := r) hinj hmem'T s
      rw [hC] at hC'
      have hβ' : β' < r := (hbound _ hmem'T).2
      have hprim : IsPrimitiveRoot
          ((ZMod.stdAddChar (1 : ZMod r)) ^ s) r :=
        (CoarseChar.prim r).pow_of_coprime s
          ((hr.coprime_iff_not_dvd.mpr hs).symm)
      have hβeq : β' = β := by
        apply hprim.pow_inj hβ' hβ
        rw [← pow_mul, ← pow_mul]
        exact hC'.symm
      rw [hβeq] at hmem'T
      exact hmem'T
  · -- 行像并满 ⇒ 两侧独行 ⇒ ζ = -ζ'，r 奇矛盾
    push Not at hex
    have hAcard : (T.image Prod.fst).card = k := by
      rw [card_image_of_injOn hinj, hcard]
    have hA'card : (T'.image Prod.fst).card = k := by
      rw [card_image_of_injOn hinj', hcard']
    have hAne : T.image Prod.fst ≠ T'.image Prod.fst := by
      intro hEq
      -- 并满 + 相等 ⇒ 行像 = range p，基数 p ≠ k
      have hsub : range p ⊆ T.image Prod.fst := by
        intro α hα
        have hαlt := mem_range.mp hα
        by_cases hαT : α ∈ T.image Prod.fst
        · exact hαT
        · have hαT' := hex α hαlt hαT
          rwa [← hEq] at hαT'
      have := card_le_card hsub
      rw [card_range, hAcard] at this
      omega
    obtain ⟨α, hαA, hαA'⟩ : ∃ α ∈ T.image Prod.fst,
        α ∉ T'.image Prod.fst := by
      by_contra hcon
      push Not at hcon
      apply hAne
      apply eq_of_subset_of_card_le hcon
      rw [hAcard, hA'card]
    obtain ⟨α', hα'A', hα'A⟩ : ∃ α' ∈ T'.image Prod.fst,
        α' ∉ T.image Prod.fst := by
      by_contra hcon
      push Not at hcon
      apply hAne
      exact (eq_of_subset_of_card_le hcon
        (by rw [hAcard, hA'card])).symm
    obtain ⟨⟨α₁, β⟩, hmem, hα₁⟩ := mem_image.mp hαA
    simp only [] at hα₁
    subst hα₁
    obtain ⟨⟨α₂, β'⟩, hmem', hα₂⟩ := mem_image.mp hα'A'
    simp only [] at hα₂
    subst hα₂
    have hαlt : α₁ < p := (hbound _ hmem).1
    have hα'lt : α₂ < p := (hbound' _ hmem').1
    have hDeq := hDconst α₁ hαlt α₂ hα'lt
    rw [hDdef] at hDeq
    simp only [] at hDeq
    rw [matchCoeff_of_mem (r := r) hinj hmem s,
      matchCoeff_eq_zero_of_notMem (r := r) hαA' s,
      matchCoeff_eq_zero_of_notMem (r := r) hα'A s,
      matchCoeff_of_mem (r := r) hinj' hmem' s, sub_zero, zero_sub] at hDeq
    -- ζ_r^{sβ} = -ζ_r^{sβ'}，两边 r 次幂
    have hpow := congrArg (· ^ r) hDeq
    have hζr : (ZMod.stdAddChar (1 : ZMod r)) ^ r = 1 :=
      (CoarseChar.prim r).pow_eq_one
    have hodd : Odd r := hr.odd_of_ne_two hr2
    rw [neg_pow, hodd.neg_one_pow] at hpow
    have h1 : ((ZMod.stdAddChar (1 : ZMod r)) ^ (s * β)) ^ r = 1 := by
      rw [← pow_mul, show s * β * r = r * (s * β) by ring,
        pow_mul, hζr, one_pow]
    have h2 : ((ZMod.stdAddChar (1 : ZMod r)) ^ (s * β')) ^ r = 1 := by
      rw [← pow_mul, show s * β' * r = r * (s * β') by ring,
        pow_mul, hζr, one_pow]
    rw [h1, h2, mul_one] at hpow
    norm_num at hpow


/-! ## 4. 立方 matching 表与 mixed moment 跨切片全等 -/

/-- 立方 `(a,b,c)` 的上层 matching 表
`{(topP x, topR x) : x ∈ cube}`。 -/
def cubeTable (X : Finset (Sq p q r)) (a b c : ℕ) :
    Finset (ℕ × ℕ) :=
  (cube X a b c).image (fun x => (topP x, topR x))

/-- 表基数 = 立方基数（顶对在立方内单射：
低位同、`topQ` 切片恒定）。 -/
theorem cubeTable_card {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    (cubeTable X a b c).card = k := by
  classical
  unfold cubeTable
  rw [card_image_of_injOn, hgrid a ha b hb c hc]
  intro x hx x' hx' hEq
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'P, hx'Q, hx'R⟩ := mem_filter.mp hx'
  have htopP : topP x = topP x' := congrArg Prod.fst hEq
  have htopR : topR x = topR x' := congrArg Prod.snd hEq
  apply eq_of_low_top
  · rw [hxP, hx'P]
  · exact htopP
  · rw [hxQ, hx'Q]
  · rw [hj b hb a ha c hc x hx, hj b hb a ha c hc x' hx']
  · rw [hxR, hx'R]
  · exact htopR

/-- 表元界。 -/
theorem cubeTable_bound (hp : p.Prime) (hr : r.Prime)
    {X : Finset (Sq p q r)} {a b c : ℕ}
    {u : ℕ × ℕ} (hu : u ∈ cubeTable X a b c) :
    u.1 < p ∧ u.2 < r := by
  obtain ⟨x, -, rfl⟩ := mem_image.mp hu
  exact ⟨topP_lt hp.pos x, topR_lt hr.pos x⟩

/-- 表行单射（`topP` 立方内单射）。 -/
theorem cubeTable_fst_injOn {X : Finset (Sq p q r)}
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x'))
    (a b c : ℕ) :
    Set.InjOn Prod.fst (↑(cubeTable X a b c) : Set (ℕ × ℕ)) := by
  intro u hu v hv hfst
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hv
  simp only [] at hfst
  have hxx : x = x' := by
    by_contra hne
    exact (hstruct a b c).1 x hx x' hx' hne hfst
  rw [hxx]

/-- 立方 moment = 表 moment。 -/
theorem cube_moment_eq_table {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r)
    (t s : ℕ) :
    (∑ x ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (s * topR x)) =
      ∑ u ∈ cubeTable X a b c,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (t * u.1) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (s * u.2) := by
  classical
  unfold cubeTable
  rw [sum_image]
  intro x hx x' hx' hEq
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'P, hx'Q, hx'R⟩ := mem_filter.mp hx'
  apply eq_of_low_top
  · rw [hxP, hx'P]
  · exact congrArg Prod.fst hEq
  · rw [hxQ, hx'Q]
  · rw [hj b hb a ha c hc x hx, hj b hb a ha c hc x' hx']
  · rw [hxR, hx'R]
  · exact congrArg Prod.snd hEq

/-- **mixed moment 跨 `lowQ` 切片全等**（220 §3
`Y_P/Y_R` 异 `topQ` 比较的实际导出）：相对 `p²/r²`
分离隔离列 `(a,c)`，相位分解后 `q` 系数分离
（系数在 `ℚ(ζ_{pr})`）⇒ 每切片 moment 全等。 -/
theorem cube_moment_eq_of_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {yP yR : Sq p q r} (hyP : yP ∈ Y) (hyR : yR ∈ Y)
    {t s : ℕ} (ht0 : t ≠ 0) (ht : t < p)
    (hs0 : s ≠ 0) (hsr : s < r)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0) (hPR : lowR yP = 0)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0) (hR : lowR yR = s)
    (htopQ : topQ yP ≠ topQ yR)
    {a c : ℕ} (ha : a < p) (hc : c < r)
    {b b' : ℕ} (hb : b < q) (hb' : b' < q) :
    (∑ x ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ ((r - s) * topR x)) =
      ∑ x ∈ cube X a b' c,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ ((r - s) * topR x) := by
  classical
  set S := (X.filter fun x => lowP x = a).filter
    fun x => lowR x = c with hSdef
  set Δ : ℕ := topQ yP + q - topQ yR with hΔdef
  have hyne : yR ≠ yP := by
    intro h
    apply ht0
    rw [← hP, ← h, hRP]
  have hgram : Selector.gram productChar S yR yP = 0 :=
    gram_filter_lowR hp hq hr hpr hqr
      (gram_filter_lowP hp hq hr hpq hpr
        (hs.orthogonal yR hyR yP hyP hyne)
        (by rw [hRP, hP]; exact Ne.symm ht0) ha)
      (by rw [hR, hPR]; exact hs0) hc
  -- 列内相位分解
  have hterm : ∀ x ∈ S,
      star (productChar x yR) * productChar x yP =
        (ZMod.stdAddChar ((yP.1 - yR.1) *
            ((a : ℕ) : ZMod (p ^ 2))) *
          ZMod.stdAddChar ((yP.2.2 - yR.2.2) *
            ((c : ℕ) : ZMod (r ^ 2)))) *
        (((ZMod.stdAddChar (1 : ZMod q)) ^ Δ) ^ lowQ x *
          ((ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              ((r - s) * topR x))) := by
    intro x hx
    have hx1 := mem_filter.mp hx
    obtain ⟨hxX, hxP⟩ := mem_filter.mp hx1.1
    have hxR := hx1.2
    have hcoordP : star (ZMod.stdAddChar (x.1 * yR.1)) *
          ZMod.stdAddChar (x.1 * yP.1) =
        ZMod.stdAddChar ((yP.1 - yR.1) *
            ((a : ℕ) : ZMod (p ^ 2))) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) := by
      rw [star_stdAddChar_mul,
        show x.1 * yP.1 - x.1 * yR.1 = (yP.1 - yR.1) * x.1 by
          ring,
        stdAddChar_mul_cube (yP.1 - yR.1) x.1 hxP,
        SquareBatch75B10.sub_val_mod_of_low_zero hRP hP ht,
        ← pow_mul]
      rfl
    have hcoordQ : star (ZMod.stdAddChar (x.2.1 * yR.2.1)) *
          ZMod.stdAddChar (x.2.1 * yP.2.1) =
        ((ZMod.stdAddChar (1 : ZMod q)) ^ Δ) ^ lowQ x := by
      have hsub : yP.2.1 - yR.2.1 =
          ((q * Δ : ℕ) : ZMod (q ^ 2)) := by
        have h := SquareBatch5C.sub_eq_cast_mul hq.pos
          yR.2.1 yP.2.1 hRQ hPQ
        rw [hΔdef]
        exact h
      rw [star_stdAddChar_mul,
        show x.2.1 * yP.2.1 - x.2.1 * yR.2.1 =
          (yP.2.1 - yR.2.1) * x.2.1 by ring, hsub,
        stdAddChar_top_mul, ← pow_mul]
      rfl
    have hcoordR : star (ZMod.stdAddChar (x.2.2 * yR.2.2)) *
          ZMod.stdAddChar (x.2.2 * yP.2.2) =
        ZMod.stdAddChar ((yP.2.2 - yR.2.2) *
            ((c : ℕ) : ZMod (r ^ 2))) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ ((r - s) * topR x) := by
      have hval : yR.2.2.val % r = s := hR
      have hpos : 0 < yR.2.2.val % r := by
        rw [hval]; exact Nat.pos_of_ne_zero hs0
      have hlt : yR.2.2.val % r < r := by
        rw [hval]; exact hsr
      rw [star_stdAddChar_mul,
        show x.2.2 * yP.2.2 - x.2.2 * yR.2.2 =
          (yP.2.2 - yR.2.2) * x.2.2 by ring,
        stdAddChar_mul_cube (yP.2.2 - yR.2.2) x.2.2 hxR,
        SquareBatch5C.sub_val_mod_eq yR.2.2 yP.2.2 hPR hpos hlt,
        hval, ← pow_mul]
      rfl
    have hgen : ∀ A B C D E F : ℂ,
        star (A * B * C) * (D * E * F) =
          (star A * D) * (star B * E) * (star C * F) := by
      intro A B C D E F
      simp only [star_mul]
      ring
    unfold productChar
    rw [hgen, hcoordP, hcoordQ, hcoordR]
    ring
  -- 消去列常数，按 lowQ 分组
  set M : ℕ → ℂ := fun b'' =>
    ∑ x ∈ cube X a b'' c,
      (ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ ((r - s) * topR x)
    with hMdef
  have hgroup : ∑ b'' ∈ range q,
      ((ZMod.stdAddChar (1 : ZMod q)) ^ Δ) ^ b'' * M b'' = 0 := by
    have hC : (ZMod.stdAddChar ((yP.1 - yR.1) *
          ((a : ℕ) : ZMod (p ^ 2))) *
        ZMod.stdAddChar ((yP.2.2 - yR.2.2) *
          ((c : ℕ) : ZMod (r ^ 2)))) ≠ 0 :=
      mul_ne_zero (stdAddChar_ne_zero _) (stdAddChar_ne_zero _)
    have h := hgram
    unfold Selector.gram at h
    rw [sum_congr rfl (g := fun x =>
      (ZMod.stdAddChar ((yP.1 - yR.1) *
            ((a : ℕ) : ZMod (p ^ 2))) *
          ZMod.stdAddChar ((yP.2.2 - yR.2.2) *
            ((c : ℕ) : ZMod (r ^ 2)))) *
        (((ZMod.stdAddChar (1 : ZMod q)) ^ Δ) ^ lowQ x *
          ((ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              ((r - s) * topR x))))
      (fun x hx => hterm x hx), ← Finset.mul_sum] at h
    have hsum := (mul_eq_zero.mp h).resolve_left hC
    rw [← hsum, ← sum_fiberwise_of_maps_to (s := S)
      (t := range q) (g := lowQ)
      (fun x _ => mem_range.mpr (lowQ_lt hq.pos x))
      (fun x => ((ZMod.stdAddChar (1 : ZMod q)) ^ Δ) ^ lowQ x *
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (t * topP x) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            ((r - s) * topR x)))]
    apply sum_congr rfl
    intro b'' _
    have hfib : S.filter (fun x => lowQ x = b'') =
        cube X a b'' c := by
      ext x
      simp only [hSdef, cube, mem_filter]
      tauto
    rw [hfib, hMdef]
    simp only []
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    obtain ⟨-, -, hxQ, -⟩ := mem_filter.mp hx
    rw [hxQ]
  haveI : NeZero (p * r) :=
    ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne r)⟩
  have hMmem : ∀ b'' < q, M b'' ∈
      IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * r))} : Set ℂ) := by
    intro b'' _
    rw [hMdef]
    simp only []
    apply sum_mem
    intro x _
    exact mul_mem
      (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
      (zeta_pow_mem_adjoin (dvd_mul_left r p) _)
  have hΔ : ¬ q ∣ Δ := by
    have htopP' : topQ yP < q := topQ_lt hq.pos yP
    have htopR' : topQ yR < q := topQ_lt hq.pos yR
    intro hdvd
    have hq2 := hq.two_le
    obtain ⟨m, hm⟩ := hdvd
    rw [hΔdef] at hm
    have hm2 : m = 1 := by
      have hlt : q * m < q * 2 := by omega
      have hm_lt : m < 2 :=
        Nat.lt_of_mul_lt_mul_left hlt
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
        omega
      omega
    rw [hm2, mul_one] at hm
    apply htopQ
    omega
  exact coeff_eq_of_prime_sum hq
    (Nat.Coprime.mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
      ((Nat.coprime_primes hq hr).mpr hqr))
    M hMmem Δ hΔ hgroup hb hb'


/-- 网格下 `lowQ=b, lowP=a` 切片基数 `r·k`。 -/
theorem card_filter_lowQ_lowP {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {a b : ℕ} (ha : a < p) (hb : b < q) :
    ((X.filter fun x => lowQ x = b).filter
      fun x => lowP x = a).card = r * k := by
  classical
  rw [card_eq_sum_card_fiberwise
    (s := (X.filter fun x => lowQ x = b).filter fun x => lowP x = a)
    (t := range r) (f := lowR)
    (fun x _ => mem_range.mpr (lowR_lt (NeZero.pos r) x))]
  rw [sum_congr rfl (g := fun _ : ℕ => k) (fun c hc => ?_)]
  · simp [sum_const, card_range, smul_eq_mul]
  · have hfib : ((X.filter fun x => lowQ x = b).filter
        fun x => lowP x = a).filter (fun x => lowR x = c) =
        cube X a b c := by
      ext x
      simp only [cube, mem_filter]
      tauto
    rw [hfib]
    exact hgrid a ha b hb c (mem_range.mp hc)

/-- 网格下 `lowP=a` 切片基数 `q·r·k`。 -/
theorem card_filter_lowP_of_grid (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {X : Finset (Sq p q r)} {k : ℕ}
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {a : ℕ} (ha : a < p) :
    (X.filter fun x => lowP x = a).card = q * r * k :=
  (SquareBatch11C.slice_cards_of_grid hp hq hr hgrid).2.1 a ha

/-- **中间 `k` 比较器支打包矛盾**（220 §3）：matching 表
跨 `lowQ` 切片全同 ⇒ free 低位移位集与 `Y` 打包注入
（差 moment 逐案非零：相对分离 + matching moment /
短正根和），基数 `k(pqr)² ≤ (pqr)²` 与 `k≥2` 矛盾。 -/
theorem false_of_table_const_intermediate
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k < p) (hkr : k < r)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x'))
    (htable : ∀ a < p, ∀ b < q, ∀ b' < q, ∀ c < r,
      cubeTable X a b c = cubeTable X a b' c)
    (hYcard : Y.card = k * (p * q * r)) : False := by
  classical
  set φ : Fin p × Fin q × Fin r → Sq p q r := fun t =>
    (((t.1.val : ℕ) : ZMod (p ^ 2)),
     ((t.2.1.val : ℕ) : ZMod (q ^ 2)),
     ((t.2.2.val : ℕ) : ZMod (r ^ 2))) with hφdef
  have hφinj : Function.Injective φ := by
    intro t t' h
    have h1 : t.1.val = t'.1.val := by
      have hc := congrArg Prod.fst h
      simp only [hφdef] at hc
      have hlt : t.1.val < p ^ 2 := by
        have := t.1.isLt
        nlinarith [hp.pos]
      have hlt' : t'.1.val < p ^ 2 := by
        have := t'.1.isLt
        nlinarith [hp.pos]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h2 : t.2.1.val = t'.2.1.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.1) h
      simp only [hφdef] at hc
      have hlt : t.2.1.val < q ^ 2 := by
        have := t.2.1.isLt
        nlinarith [hq.pos]
      have hlt' : t'.2.1.val < q ^ 2 := by
        have := t'.2.1.isLt
        nlinarith [hq.pos]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h3 : t.2.2.val = t'.2.2.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) h
      simp only [hφdef] at hc
      have hlt : t.2.2.val < r ^ 2 := by
        have := t.2.2.isLt
        nlinarith [hr.pos]
      have hlt' : t'.2.2.val < r ^ 2 := by
        have := t'.2.2.isLt
        nlinarith [hr.pos]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    exact Prod.ext (Fin.ext h1)
      (Prod.ext (Fin.ext h2) (Fin.ext h3))
  -- 补集差 moment 非零
  have hmom : ∀ t t' : Fin p × Fin q × Fin r, t ≠ t' →
      Selector.gram productChar X 0 (φ t' - φ t) ≠ 0 := by
    intro t t' htt hzero
    set d : Sq p q r := φ t' - φ t with hddef
    have hdP : d.1 = ((t'.1.val : ℕ) : ZMod (p ^ 2)) -
        ((t.1.val : ℕ) : ZMod (p ^ 2)) := by
      simp [hddef, hφdef]
    have hdQ : d.2.1 = ((t'.2.1.val : ℕ) : ZMod (q ^ 2)) -
        ((t.2.1.val : ℕ) : ZMod (q ^ 2)) := by
      simp [hddef, hφdef]
    have hdR : d.2.2 = ((t'.2.2.val : ℕ) : ZMod (r ^ 2)) -
        ((t.2.2.val : ℕ) : ZMod (r ^ 2)) := by
      simp [hddef, hφdef]
    have hlowP0 : lowP (0 : Sq p q r) = 0 := by simp [lowP]
    have hlowQ0 : lowQ (0 : Sq p q r) = 0 := by simp [lowQ]
    have hlowR0 : lowR (0 : Sq p q r) = 0 := by simp [lowR]
    -- 低位全零点的相位形
    have hterm0 : ∀ x : Sq p q r, lowP x = 0 → lowQ x = 0 →
        lowR x = 0 →
        star (productChar x 0) * productChar x d =
          (ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * (d.1.val % p)) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (topQ x * (d.2.1.val % q)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (topR x * (d.2.2.val % r))) := by
      intro x hxP hxQ hxR
      rw [productChar_zero_right, star_one, one_mul]
      unfold productChar
      rw [stdAddChar_low_zero_mul hxP,
        stdAddChar_low_zero_mul hxQ,
        stdAddChar_low_zero_mul hxR, mul_assoc]
      rfl
    have htopQ0 : ∀ x ∈ X, lowQ x = 0 → topQ x = j 0 := by
      intro x hx hxQ
      exact hj 0 hq.pos (lowP x) (lowP_lt hp.pos x)
        (lowR x) (lowR_lt hr.pos x) x
        (mem_filter.mpr ⟨hx, rfl, hxQ, rfl⟩)
    by_cases hb : t.2.1 = t'.2.1
    · -- Δb = 0
      have hdQ0 : d.2.1 = 0 := by
        rw [hdQ]
        have : t'.2.1.val = t.2.1.val := by rw [hb]
        rw [this, sub_self]
      by_cases ha : t.1 = t'.1
      · -- Δa=0, Δc≠0
        have hc : t.2.2 ≠ t'.2.2 := by
          intro hc
          exact htt (Prod.ext ha (Prod.ext hb hc))
        have hdP0 : d.1 = 0 := by
          rw [hdP]
          have : t'.1.val = t.1.val := by rw [ha]
          rw [this, sub_self]
        have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
          rw [hlowR0]
          intro h0
          apply cast_sub_val_mod_ne_zero t.2.2.isLt t'.2.2.isLt
            (fun h => hc (Fin.ext h))
          rw [← hdR]
          exact h0.symm
        have hslice := gram_filter_lowR hp hq hr hpr hqr hzero
          hlowRne (c := 0) hr.pos
        have hgram : Selector.gram productChar
            (X.filter fun x => lowR x = 0) 0 d =
            ∑ x ∈ X.filter (fun x => lowR x = 0),
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (topR x * (d.2.2.val % r)) := by
          unfold Selector.gram
          apply sum_congr rfl
          intro x hx
          obtain ⟨hxX, hxR⟩ := mem_filter.mp hx
          rw [productChar_zero_right, star_one, one_mul]
          unfold productChar
          have hP : ZMod.stdAddChar (x.1 * d.1) = 1 := by
            rw [hdP0, mul_zero]
            exact AddChar.map_zero_eq_one _
          have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) = 1 := by
            rw [hdQ0, mul_zero]
            exact AddChar.map_zero_eq_one _
          have hR : ZMod.stdAddChar (x.2.2 * d.2.2) =
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (topR x * (d.2.2.val % r)) :=
            stdAddChar_low_zero_mul hxR
          rw [hP, hQ, hR, one_mul, one_mul]
        rw [hgram] at hslice
        have hcard : (X.filter fun x => lowR x = 0).card =
            p * q * k :=
          card_filter_lowR_of_grid hp hq hr hgrid hr.pos
        have hndvd : ¬ r ∣ p * q * k := by
          intro hdvd
          rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
          · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
            · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
            · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
          · have := Nat.le_of_dvd (by omega) h
            omega
        exact sum_zeta_pow_ne_zero_finset hr _ _
          (by rw [hcard]; exact hndvd) hslice
      · by_cases hc : t.2.2 = t'.2.2
        · -- Δa≠0, Δc=0
          have hdR0 : d.2.2 = 0 := by
            rw [hdR]
            have : t'.2.2.val = t.2.2.val := by rw [hc]
            rw [this, sub_self]
          have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
            rw [hlowP0]
            intro h0
            apply cast_sub_val_mod_ne_zero t.1.isLt t'.1.isLt
              (fun h => ha (Fin.ext h))
            rw [← hdP]
            exact h0.symm
          have hslice := gram_filter_lowP hp hq hr hpq hpr hzero
            hlowPne (a := 0) hp.pos
          have hgram : Selector.gram productChar
              (X.filter fun x => lowP x = 0) 0 d =
              ∑ x ∈ X.filter (fun x => lowP x = 0),
                (ZMod.stdAddChar (1 : ZMod p)) ^
                  (topP x * (d.1.val % p)) := by
            unfold Selector.gram
            apply sum_congr rfl
            intro x hx
            obtain ⟨hxX, hxP⟩ := mem_filter.mp hx
            rw [productChar_zero_right, star_one, one_mul]
            unfold productChar
            have hP : ZMod.stdAddChar (x.1 * d.1) =
                (ZMod.stdAddChar (1 : ZMod p)) ^
                  (topP x * (d.1.val % p)) :=
              stdAddChar_low_zero_mul hxP
            have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) = 1 := by
              rw [hdQ0, mul_zero]
              exact AddChar.map_zero_eq_one _
            have hR : ZMod.stdAddChar (x.2.2 * d.2.2) = 1 := by
              rw [hdR0, mul_zero]
              exact AddChar.map_zero_eq_one _
            rw [hP, hQ, hR, mul_one, mul_one]
          rw [hgram] at hslice
          have hcard : (X.filter fun x => lowP x = 0).card =
              q * r * k :=
            card_filter_lowP_of_grid hp hq hr hgrid hp.pos
          have hndvd : ¬ p ∣ q * r * k := by
            intro hdvd
            rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
            · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
              · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
              · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
            · have := Nat.le_of_dvd (by omega) h
              omega
          exact sum_zeta_pow_ne_zero_finset hp _ _
            (by rw [hcard]; exact hndvd) hslice
        · -- Δa≠0, Δc≠0, Δb=0: 表全同 ⇒ q × matching moment
          have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
            rw [hlowP0]
            intro h0
            apply cast_sub_val_mod_ne_zero t.1.isLt t'.1.isLt
              (fun h => ha (Fin.ext h))
            rw [← hdP]
            exact h0.symm
          have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
            rw [hlowR0]
            intro h0
            apply cast_sub_val_mod_ne_zero t.2.2.isLt t'.2.2.isLt
              (fun h => hc (Fin.ext h))
            rw [← hdR]
            exact h0.symm
          have hslice := gram_filter_lowR hp hq hr hpr hqr
            (gram_filter_lowP hp hq hr hpq hpr hzero hlowPne
              (a := 0) hp.pos) hlowRne (c := 0) hr.pos
          set S := (X.filter fun x => lowP x = 0).filter
            fun x => lowR x = 0 with hSdef
          have hgram : Selector.gram productChar S 0 d =
              (q : ℂ) * ∑ u ∈ cubeTable X 0 0 0,
                (ZMod.stdAddChar (1 : ZMod p)) ^
                    ((d.1.val % p) * u.1) *
                  (ZMod.stdAddChar (1 : ZMod r)) ^
                    ((d.2.2.val % r) * u.2) := by
            unfold Selector.gram
            rw [← sum_fiberwise_of_maps_to (s := S)
              (t := range q) (g := lowQ)
              (fun x _ => mem_range.mpr (lowQ_lt hq.pos x))
              (fun x => star (productChar x 0) * productChar x d)]
            rw [Finset.sum_congr rfl (g := fun _ : ℕ =>
              ∑ u ∈ cubeTable X 0 0 0,
                (ZMod.stdAddChar (1 : ZMod p)) ^
                    ((d.1.val % p) * u.1) *
                  (ZMod.stdAddChar (1 : ZMod r)) ^
                    ((d.2.2.val % r) * u.2)) (fun b'' hb'' => ?_)]
            · rw [Finset.sum_const, card_range, nsmul_eq_mul]
            · have hb''lt : b'' < q := mem_range.mp hb''
              have hfib : S.filter (fun x => lowQ x = b'') =
                  cube X 0 b'' 0 := by
                ext x
                simp only [hSdef, cube, mem_filter]
                tauto
              rw [hfib]
              have hterm : ∀ x ∈ cube X 0 b'' 0,
                  star (productChar x 0) * productChar x d =
                    (ZMod.stdAddChar (1 : ZMod p)) ^
                        ((d.1.val % p) * topP x) *
                      (ZMod.stdAddChar (1 : ZMod r)) ^
                        ((d.2.2.val % r) * topR x) := by
                intro x hx
                obtain ⟨hxX, hxP, hxQ, hxR⟩ := mem_filter.mp hx
                rw [productChar_zero_right, star_one, one_mul]
                unfold productChar
                have hP : ZMod.stdAddChar (x.1 * d.1) =
                    (ZMod.stdAddChar (1 : ZMod p)) ^
                      ((d.1.val % p) * topP x) := by
                  rw [stdAddChar_low_zero_mul hxP,
                    mul_comm (x.1.val / p) (d.1.val % p)]
                  rfl
                have hQ1 : ZMod.stdAddChar (x.2.1 * d.2.1) = 1 := by
                  rw [hdQ0, mul_zero]
                  exact AddChar.map_zero_eq_one _
                have hR : ZMod.stdAddChar (x.2.2 * d.2.2) =
                    (ZMod.stdAddChar (1 : ZMod r)) ^
                      ((d.2.2.val % r) * topR x) := by
                  rw [stdAddChar_low_zero_mul hxR,
                    mul_comm (x.2.2.val / r) (d.2.2.val % r)]
                  rfl
                rw [hP, hQ1, hR, mul_one]
              rw [sum_congr rfl hterm,
                cube_moment_eq_table hgrid hj hp.pos hb''lt hr.pos,
                htable 0 hp.pos b'' hb''lt 0 hq.pos 0 hr.pos]
          rw [hgram] at hslice
          have htndvd : ¬ p ∣ d.1.val % p := by
            apply not_dvd_of_mod_ne_zero hp.pos
            intro h0
            apply cast_sub_val_mod_ne_zero t.1.isLt t'.1.isLt
              (fun h => ha (Fin.ext h))
            rw [← hdP]
            exact h0
          have hmoment := matchMoment_ne_zero (t := d.1.val % p)
            (s := d.2.2.val % r) hp hr hpr
            (cubeTable_card hgrid hj hp.pos hq.pos hr.pos)
            (by omega) hkp
            (fun u hu => cubeTable_bound hp hr hu)
            (cubeTable_fst_injOn hstruct 0 0 0) htndvd
          exact mul_ne_zero (by exact_mod_cast hq.pos.ne')
            hmoment hslice
    · -- Δb ≠ 0
      have hlowQne : lowQ (0 : Sq p q r) ≠ lowQ d := by
        rw [hlowQ0]
        intro h0
        apply cast_sub_val_mod_ne_zero t.2.1.isLt t'.2.1.isLt
          (fun h => hb (Fin.ext h))
        rw [← hdQ]
        exact h0.symm
      have hsliceQ := gram_filter_lowQ hp hq hr hpq hqr hzero
        hlowQne (b := 0) hq.pos
      by_cases ha : t.1 = t'.1
      · by_cases hc : t.2.2 = t'.2.2
        · -- 仅 Δb≠0: 切片计数相位
          have hdP0 : d.1 = 0 := by
            rw [hdP]
            have : t'.1.val = t.1.val := by rw [ha]
            rw [this, sub_self]
          have hdR0 : d.2.2 = 0 := by
            rw [hdR]
            have : t'.2.2.val = t.2.2.val := by rw [hc]
            rw [this, sub_self]
          have hgram : Selector.gram productChar
              (X.filter fun x => lowQ x = 0) 0 d =
              ((X.filter fun x => lowQ x = 0).card : ℂ) *
                (ZMod.stdAddChar (1 : ZMod q)) ^
                  (j 0 * (d.2.1.val % q)) := by
            unfold Selector.gram
            rw [Finset.sum_congr rfl (g := fun _ : Sq p q r =>
              (ZMod.stdAddChar (1 : ZMod q)) ^
                (j 0 * (d.2.1.val % q))) (fun x hx => ?_),
              Finset.sum_const, nsmul_eq_mul]
            obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx
            rw [productChar_zero_right, star_one, one_mul]
            unfold productChar
            have hP : ZMod.stdAddChar (x.1 * d.1) = 1 := by
              rw [hdP0, mul_zero]
              exact AddChar.map_zero_eq_one _
            have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) =
                (ZMod.stdAddChar (1 : ZMod q)) ^
                  (j 0 * (d.2.1.val % q)) := by
              rw [stdAddChar_low_zero_mul hxQ,
                show x.2.1.val / q = j 0 from htopQ0 x hxX hxQ]
            have hR : ZMod.stdAddChar (x.2.2 * d.2.2) = 1 := by
              rw [hdR0, mul_zero]
              exact AddChar.map_zero_eq_one _
            rw [hP, hQ, hR, one_mul, mul_one]
          rw [hgram] at hsliceQ
          have hcard : (X.filter fun x => lowQ x = 0).card =
              p * r * k :=
            card_filter_lowQ_of_grid hp hq hr hgrid hq.pos
          rw [hcard] at hsliceQ
          exact mul_ne_zero
            (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
              (Nat.mul_ne_zero hp.pos.ne' hr.pos.ne')
              (by omega : k ≠ 0)))
            (pow_ne_zero _ (stdAddChar_ne_zero _)) hsliceQ
        · -- Δb,Δc≠0, Δa=0
          have hdP0 : d.1 = 0 := by
            rw [hdP]
            have : t'.1.val = t.1.val := by rw [ha]
            rw [this, sub_self]
          have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
            rw [hlowR0]
            intro h0
            apply cast_sub_val_mod_ne_zero t.2.2.isLt t'.2.2.isLt
              (fun h => hc (Fin.ext h))
            rw [← hdR]
            exact h0.symm
          have hslice := gram_filter_lowR hp hq hr hpr hqr
            hsliceQ hlowRne (c := 0) hr.pos
          have hgram : Selector.gram productChar
              ((X.filter fun x => lowQ x = 0).filter
                fun x => lowR x = 0) 0 d =
              (ZMod.stdAddChar (1 : ZMod q)) ^
                  (j 0 * (d.2.1.val % q)) *
                ∑ x ∈ (X.filter fun x => lowQ x = 0).filter
                    (fun x => lowR x = 0),
                  (ZMod.stdAddChar (1 : ZMod r)) ^
                    (topR x * (d.2.2.val % r)) := by
            unfold Selector.gram
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro x hx
            have hx1 := mem_filter.mp hx
            obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx1.1
            have hxR := hx1.2
            rw [productChar_zero_right, star_one, one_mul]
            unfold productChar
            have hP : ZMod.stdAddChar (x.1 * d.1) = 1 := by
              rw [hdP0, mul_zero]
              exact AddChar.map_zero_eq_one _
            have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) =
                (ZMod.stdAddChar (1 : ZMod q)) ^
                  (j 0 * (d.2.1.val % q)) := by
              rw [stdAddChar_low_zero_mul hxQ,
                show x.2.1.val / q = j 0 from htopQ0 x hxX hxQ]
            have hR : ZMod.stdAddChar (x.2.2 * d.2.2) =
                (ZMod.stdAddChar (1 : ZMod r)) ^
                  (topR x * (d.2.2.val % r)) :=
              stdAddChar_low_zero_mul hxR
            rw [hP, hQ, hR, one_mul]
          rw [hgram] at hslice
          have hcard : ((X.filter fun x => lowQ x = 0).filter
              fun x => lowR x = 0).card = p * k :=
            card_filter_lowQ_lowR hgrid hq.pos hr.pos
          have hndvd : ¬ r ∣ p * k := by
            intro hdvd
            rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
            · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
            · have := Nat.le_of_dvd (by omega) h
              omega
          exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
            (sum_zeta_pow_ne_zero_finset hr _ _
              (by rw [hcard]; exact hndvd)) hslice
      · by_cases hc : t.2.2 = t'.2.2
        · -- Δb,Δa≠0, Δc=0
          have hdR0 : d.2.2 = 0 := by
            rw [hdR]
            have : t'.2.2.val = t.2.2.val := by rw [hc]
            rw [this, sub_self]
          have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
            rw [hlowP0]
            intro h0
            apply cast_sub_val_mod_ne_zero t.1.isLt t'.1.isLt
              (fun h => ha (Fin.ext h))
            rw [← hdP]
            exact h0.symm
          have hslice := gram_filter_lowP hp hq hr hpq hpr
            hsliceQ hlowPne (a := 0) hp.pos
          have hgram : Selector.gram productChar
              ((X.filter fun x => lowQ x = 0).filter
                fun x => lowP x = 0) 0 d =
              (ZMod.stdAddChar (1 : ZMod q)) ^
                  (j 0 * (d.2.1.val % q)) *
                ∑ x ∈ (X.filter fun x => lowQ x = 0).filter
                    (fun x => lowP x = 0),
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                    (topP x * (d.1.val % p)) := by
            unfold Selector.gram
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro x hx
            have hx1 := mem_filter.mp hx
            obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx1.1
            have hxP := hx1.2
            rw [productChar_zero_right, star_one, one_mul]
            unfold productChar
            have hP : ZMod.stdAddChar (x.1 * d.1) =
                (ZMod.stdAddChar (1 : ZMod p)) ^
                  (topP x * (d.1.val % p)) :=
              stdAddChar_low_zero_mul hxP
            have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) =
                (ZMod.stdAddChar (1 : ZMod q)) ^
                  (j 0 * (d.2.1.val % q)) := by
              rw [stdAddChar_low_zero_mul hxQ,
                show x.2.1.val / q = j 0 from htopQ0 x hxX hxQ]
            have hR : ZMod.stdAddChar (x.2.2 * d.2.2) = 1 := by
              rw [hdR0, mul_zero]
              exact AddChar.map_zero_eq_one _
            rw [hP, hQ, hR, mul_one]
            ring
          rw [hgram] at hslice
          have hcard : ((X.filter fun x => lowQ x = 0).filter
              fun x => lowP x = 0).card = r * k :=
            card_filter_lowQ_lowP hgrid hp.pos hq.pos
          have hndvd : ¬ p ∣ r * k := by
            intro hdvd
            rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
            · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
            · have := Nat.le_of_dvd (by omega) h
              omega
          exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
            (sum_zeta_pow_ne_zero_finset hp _ _
              (by rw [hcard]; exact hndvd)) hslice
        · -- Δa,Δb,Δc≠0: 立方 matching moment
          have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
            rw [hlowP0]
            intro h0
            apply cast_sub_val_mod_ne_zero t.1.isLt t'.1.isLt
              (fun h => ha (Fin.ext h))
            rw [← hdP]
            exact h0.symm
          have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
            rw [hlowR0]
            intro h0
            apply cast_sub_val_mod_ne_zero t.2.2.isLt t'.2.2.isLt
              (fun h => hc (Fin.ext h))
            rw [← hdR]
            exact h0.symm
          have hslice := gram_filter_lowR hp hq hr hpr hqr
            (gram_filter_lowP hp hq hr hpq hpr hsliceQ hlowPne
              (a := 0) hp.pos) hlowRne (c := 0) hr.pos
          have hseteq : ((X.filter fun x => lowQ x = 0).filter
                fun x => lowP x = 0).filter
                (fun x => lowR x = 0) = cube X 0 0 0 := by
            ext x
            simp only [cube, mem_filter]
            tauto
          rw [hseteq] at hslice
          have hgram : Selector.gram productChar
              (cube X 0 0 0) 0 d =
              (ZMod.stdAddChar (1 : ZMod q)) ^
                  (j 0 * (d.2.1.val % q)) *
                ∑ u ∈ cubeTable X 0 0 0,
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                      ((d.1.val % p) * u.1) *
                    (ZMod.stdAddChar (1 : ZMod r)) ^
                      ((d.2.2.val % r) * u.2) := by
            unfold Selector.gram
            rw [← cube_moment_eq_table hgrid hj
              hp.pos hq.pos hr.pos (d.1.val % p) (d.2.2.val % r),
              Finset.mul_sum]
            apply sum_congr rfl
            intro x hx
            obtain ⟨hxX, hxP, hxQ, hxR⟩ := mem_filter.mp hx
            rw [hterm0 x hxP hxQ hxR, htopQ0 x hxX hxQ,
              mul_comm (topP x) (d.1.val % p),
              mul_comm (topR x) (d.2.2.val % r)]
            ring
          rw [hgram] at hslice
          have htndvd : ¬ p ∣ d.1.val % p := by
            apply not_dvd_of_mod_ne_zero hp.pos
            intro h0
            apply cast_sub_val_mod_ne_zero t.1.isLt t'.1.isLt
              (fun h => ha (Fin.ext h))
            rw [← hdP]
            exact h0
          have hmoment := matchMoment_ne_zero (t := d.1.val % p)
            (s := d.2.2.val % r) hp hr hpr
            (cubeTable_card hgrid hj hp.pos hq.pos hr.pos)
            (by omega) hkp
            (fun u hu => cubeTable_bound hp hr hu)
            (cubeTable_fst_injOn hstruct 0 0 0) htndvd
          exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
            hmoment hslice
  -- 打包注入 + 基数
  have hinj : Function.Injective
      (fun a : Y × (Fin p × Fin q × Fin r) =>
        (a.1 : Sq p q r) + φ a.2) := by
    intro ⟨y, t⟩ ⟨y', t'⟩ h
    simp only [] at h
    by_cases hyy : y = y'
    · subst hyy
      have hφ : φ t = φ t' := add_left_cancel h
      exact Prod.ext rfl (hφinj hφ)
    · exfalso
      have hdiff : (y : Sq p q r) - y' = φ t' - φ t := by
        rw [sub_eq_sub_iff_add_eq_add]
        rw [h, add_comm]
      by_cases htt : t = t'
      · subst htt
        simp at hdiff
        exact hyy (Subtype.ext (sub_eq_zero.mp hdiff))
      · have hzero : Selector.gram productChar X 0
            (φ t' - φ t) = 0 := by
          rw [← hdiff, gram_zero_sub]
          exact hs.orthogonal y' y'.2 y y.2
            (fun h => hyy (Subtype.ext h.symm))
        exact hmom t t' htt hzero
  have hcardle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_coe, hYcard,
    SquareBatch75B4.card_Sq] at hcardle
  simp only [Fintype.card_prod, Fintype.card_fin] at hcardle
  have hpos : 0 < p * q * r :=
    Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  nlinarith [hcardle, hpos, hk2,
    Nat.mul_pos hpos hpos]


/-- **中间 `k` 有比较器支**：`Y_P/Y_R` 两臂点 `topQ` 异
⇒ mixed moment 跨切片全等 ⇒ matching 表跨 `b` 全同
⇒ 打包矛盾。 -/
theorem false_of_intermediate_of_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k < p) (hkr : k < r)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x'))
    (hYcard : Y.card = k * (p * q * r))
    {yP yR : Sq p q r} (hyP : yP ∈ Y) (hyR : yR ∈ Y)
    {t s : ℕ} (ht0 : t ≠ 0) (ht : t < p)
    (hs0 : s ≠ 0) (hsr : s < r)
    (hP : lowP yP = t) (hPQ : lowQ yP = 0) (hPR : lowR yP = 0)
    (hRP : lowP yR = 0) (hRQ : lowQ yR = 0) (hR : lowR yR = s)
    (htopQ : topQ yP ≠ topQ yR) : False := by
  have htable : ∀ a < p, ∀ b < q, ∀ b' < q, ∀ c < r,
      cubeTable X a b c = cubeTable X a b' c := by
    intro a ha b hb b' hb' c hc
    have hmom := cube_moment_eq_of_comparer hp hq hr hpq hpr hqr
      hs hyP hyR ht0 ht hs0 hsr hP hPQ hPR hRP hRQ hR htopQ
      ha hc hb hb'
    rw [cube_moment_eq_table hgrid hj ha hb hc t (r - s),
      cube_moment_eq_table hgrid hj ha hb' hc t (r - s)] at hmom
    exact matchTable_eq_of_moment_eq (t := t) (s := r - s)
      hp hr hpr (by omega)
      (cubeTable_card hgrid hj ha hb hc)
      (cubeTable_card hgrid hj ha hb' hc) hkp
      (fun u hu => cubeTable_bound hp hr hu)
      (fun u hu => cubeTable_bound hp hr hu)
      (cubeTable_fst_injOn hstruct a b c)
      (cubeTable_fst_injOn hstruct a b' c)
      (fun hdvd => ht0 (by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdvd
        omega))
      (fun hdvd => by
        have hpos : 0 < r - s := by omega
        have := Nat.le_of_dvd hpos hdvd
        omega)
      hmom
  exact false_of_table_const_intermediate hp hq hr hpq hpr hqr
    hs hk2 hkp hkr hgrid hj hstruct htable hYcard


/-- **mask 计数**（220 §3 无比较支）：立方内两点
（`topP/topR` 均异、`topQ` 同）的星形 mask 经
`p/r` 系数分离 ⇒ 两臂每非零低标签计数恒定
`aP/aR`，且 `|Y| = p·aP + r·aR`。 -/
theorem mask_counts_intermediate
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k < p) (hkr : k < r)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x')) :
    ∃ aP aR : ℕ,
      (∀ a, a ≠ 0 → a < p →
        (Y.filter fun y => lowP y = a).card = aP) ∧
      (∀ c, c ≠ 0 → c < r →
        (Y.filter fun y => lowR y = c).card = aR) ∧
      Y.card = p * aP + r * aR := by
  classical
  have hp3 : 3 ≤ p := by omega
  have hr3 : 3 ≤ r := by omega
  -- 立方内两点
  have hcardcube : (cube X 0 0 0).card = k :=
    hgrid 0 hp.pos 0 hq.pos 0 hr.pos
  obtain ⟨x, hx, x', hx', hne⟩ :=
    Finset.one_lt_card.mp (by rw [hcardcube]; omega)
  obtain ⟨hxX, hxP, hxQ, hxR⟩ := mem_filter.mp hx
  obtain ⟨hx'X, hx'P, hx'Q, hx'R⟩ := mem_filter.mp hx'
  have htopPne : topP x ≠ topP x' := (hstruct 0 0 0).1 x hx x' hx' hne
  have htopRne : topR x ≠ topR x' := (hstruct 0 0 0).2 x hx x' hx' hne
  have htopQx : topQ x = j 0 := hj 0 hq.pos 0 hp.pos 0 hr.pos x hx
  have htopQx' : topQ x' = j 0 := hj 0 hq.pos 0 hp.pos 0 hr.pos x' hx'
  set d : Sq p q r := x' - x with hddef
  -- d 的坐标形
  have hdP : d.1 = ((p * (topP x' + p - topP x) : ℕ) :
      ZMod (p ^ 2)) := by
    have hΔ : (topP x' + p - topP x) + topP x = topP x' + p := by
      have := topP_lt hp.pos x
      omega
    have hnat : p * (topP x' + p - topP x) + p * topP x =
        p * topP x' + p ^ 2 := by
      have h := congrArg (fun n => p * n) hΔ
      simp only [mul_add] at h
      rw [h]
      ring
    have hcast : ((p * (topP x' + p - topP x) : ℕ) :
          ZMod (p ^ 2)) + ((p * topP x : ℕ) : ZMod (p ^ 2)) =
        ((p * topP x' : ℕ) : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, hnat, Nat.cast_add]
      simp
    have hx1 : x.1 = ((p * topP x : ℕ) : ZMod (p ^ 2)) := by
      rw [coordP_eq_cast, hxP, zero_add]
    have hx'1 : x'.1 = ((p * topP x' : ℕ) : ZMod (p ^ 2)) := by
      rw [coordP_eq_cast, hx'P, zero_add]
    show x'.1 - x.1 = _
    rw [hx1, hx'1, ← hcast, add_sub_cancel_right]
  have hdR : d.2.2 = ((r * (topR x' + r - topR x) : ℕ) :
      ZMod (r ^ 2)) := by
    have hΔ : (topR x' + r - topR x) + topR x = topR x' + r := by
      have := topR_lt hr.pos x
      omega
    have hnat : r * (topR x' + r - topR x) + r * topR x =
        r * topR x' + r ^ 2 := by
      have h := congrArg (fun n => r * n) hΔ
      simp only [mul_add] at h
      rw [h]
      ring
    have hcast : ((r * (topR x' + r - topR x) : ℕ) :
          ZMod (r ^ 2)) + ((r * topR x : ℕ) : ZMod (r ^ 2)) =
        ((r * topR x' : ℕ) : ZMod (r ^ 2)) := by
      rw [← Nat.cast_add, hnat, Nat.cast_add]
      simp
    have hx1 : x.2.2 = ((r * topR x : ℕ) : ZMod (r ^ 2)) := by
      rw [coordR_eq_cast, hxR, zero_add]
    have hx'1 : x'.2.2 = ((r * topR x' : ℕ) : ZMod (r ^ 2)) := by
      rw [coordR_eq_cast, hx'R, zero_add]
    show x'.2.2 - x.2.2 = _
    rw [hx1, hx'1, ← hcast, add_sub_cancel_right]
  have hdQ : d.2.1 = 0 := by
    have hx1 : x.2.1 = ((q * j 0 : ℕ) : ZMod (q ^ 2)) := by
      rw [coordQ_eq_cast, hxQ, htopQx, zero_add]
    have hx'1 : x'.2.1 = ((q * j 0 : ℕ) : ZMod (q ^ 2)) := by
      rw [coordQ_eq_cast, hx'Q, htopQx', zero_add]
    show x'.2.1 - x.2.1 = 0
    rw [hx1, hx'1, sub_self]
  have hlowPd : d.1.val % p = 0 := by
    rw [hdP]
    have h1 : (((p * (topP x' + p - topP x) : ℕ) :
        ZMod (p ^ 2))).val = (p * (topP x' + p - topP x)) % p ^ 2 :=
      ZMod.val_natCast _ _
    rw [h1, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : 2 ≠ 0))]
    exact Nat.mul_mod_right p _
  have hlowRd : d.2.2.val % r = 0 := by
    rw [hdR]
    have h1 : (((r * (topR x' + r - topR x) : ℕ) :
        ZMod (r ^ 2))).val = (r * (topR x' + r - topR x)) % r ^ 2 :=
      ZMod.val_natCast _ _
    rw [h1, Nat.mod_mod_of_dvd _ (dvd_pow_self r (by norm_num : 2 ≠ 0))]
    exact Nat.mul_mod_right r _
  set sα : ℕ := d.1.val / p with hsαdef
  set sβ : ℕ := d.2.2.val / r with hsβdef
  have hsα : ¬ p ∣ sα := by
    have hval : d.1.val = p * ((topP x' + p - topP x) % p) := by
      rw [hdP, ZMod.val_natCast, pow_two,
        Nat.mul_mod_mul_left]
    have hsαeq : sα = (topP x' + p - topP x) % p := by
      rw [hsαdef, hval, Nat.mul_div_cancel_left _ hp.pos]
    rw [hsαeq]
    apply not_dvd_of_mod_ne_zero hp.pos
    intro h0
    have h1 := topP_lt hp.pos x
    have h2 := topP_lt hp.pos x'
    have hdvd : p ∣ topP x' + p - topP x :=
      Nat.dvd_iff_mod_eq_zero.mpr h0
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : m < 2 := by
      by_contra hcon
      push Not at hcon
      have : p * 2 ≤ p * m := Nat.mul_le_mul_left p hcon
      omega
    interval_cases m
    · omega
    · exact htopPne (by omega)
  have hsβ : ¬ r ∣ sβ := by
    have hval : d.2.2.val = r * ((topR x' + r - topR x) % r) := by
      rw [hdR, ZMod.val_natCast, pow_two,
        Nat.mul_mod_mul_left]
    have hsβeq : sβ = (topR x' + r - topR x) % r := by
      rw [hsβdef, hval, Nat.mul_div_cancel_left _ hr.pos]
    rw [hsβeq]
    apply not_dvd_of_mod_ne_zero hr.pos
    intro h0
    have h1 := topR_lt hr.pos x
    have h2 := topR_lt hr.pos x'
    have hdvd : r ∣ topR x' + r - topR x :=
      Nat.dvd_iff_mod_eq_zero.mpr h0
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : m < 2 := by
      by_contra hcon
      push Not at hcon
      have : r * 2 ≤ r * m := Nat.mul_le_mul_left r hcon
      omega
    interval_cases m
    · omega
    · exact htopRne (by omega)
  -- mask 和
  have hgram : Selector.gram productChar Y 0 d = 0 := by
    rw [hddef, gram_zero_sub]
    exact hs.symm.orthogonal x hxX x' hx'X hne
  have hterm : ∀ y : Sq p q r,
      star (productChar y 0) * productChar y d =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (sα * lowP y) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * lowR y) := by
    intro y
    rw [productChar_zero_right, star_one, one_mul]
    unfold productChar
    have hP : ZMod.stdAddChar (y.1 * d.1) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (sα * lowP y) := by
      rw [mul_comm y.1 d.1,
        stdAddChar_low_zero_mul (u := d.1) (v := y.1) hlowPd]
      rfl
    have hQ : ZMod.stdAddChar (y.2.1 * d.2.1) = 1 := by
      rw [hdQ, mul_zero]
      exact AddChar.map_zero_eq_one _
    have hR : ZMod.stdAddChar (y.2.2 * d.2.2) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * lowR y) := by
      rw [mul_comm y.2.2 d.2.2,
        stdAddChar_low_zero_mul (u := d.2.2) (v := y.2.2) hlowRd]
      rfl
    rw [hP, hQ, hR, mul_one]
  have hsum : ∑ y ∈ Y,
      (ZMod.stdAddChar (1 : ZMod p)) ^ (sα * lowP y) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * lowR y) = 0 := by
    rw [← hgram]
    unfold Selector.gram
    exact sum_congr rfl fun y _ => (hterm y).symm
  -- 按 lowP 分组系数分离
  set C : ℕ → ℂ := fun a =>
    ∑ y ∈ Y.filter (fun y => lowP y = a),
      (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * lowR y) with hCdef
  have hCeq : ∀ a < p, C a = C 1 := by
    intro a ha
    have hgroup : ∑ a ∈ range p,
        ((ZMod.stdAddChar (1 : ZMod p)) ^ sα) ^ a * C a = 0 := by
      rw [← hsum,
        ← sum_fiberwise_of_maps_to (s := Y) (t := range p)
          (g := lowP)
          (fun y _ => mem_range.mpr (lowP_lt hp.pos y))
          (fun y => (ZMod.stdAddChar (1 : ZMod p)) ^
              (sα * lowP y) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * lowR y))]
      apply sum_congr rfl
      intro a _
      rw [hCdef]
      simp only []
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y hy
      have hyP : lowP y = a := (mem_filter.mp hy).2
      rw [hyP, pow_mul (ZMod.stdAddChar (1 : ZMod p)) sα a]
    exact coeff_eq_of_prime_sum hp
      ((Nat.coprime_primes hp hr).mpr hpr) C
      (fun a _ => sum_mem fun y _ =>
        zeta_pow_mem_adjoin (dvd_refl r) _) sα hsα hgroup ha
      (by omega)
  -- 按 lowR 分组系数分离
  set D : ℕ → ℂ := fun c =>
    ∑ y ∈ Y.filter (fun y => lowR y = c),
      (ZMod.stdAddChar (1 : ZMod p)) ^ (sα * lowP y) with hDdef
  have hDeq : ∀ c < r, D c = D 1 := by
    intro c hc
    have hgroup : ∑ c ∈ range r,
        ((ZMod.stdAddChar (1 : ZMod r)) ^ sβ) ^ c * D c = 0 := by
      rw [← hsum,
        ← sum_fiberwise_of_maps_to (s := Y) (t := range r)
          (g := lowR)
          (fun y _ => mem_range.mpr (lowR_lt hr.pos y))
          (fun y => (ZMod.stdAddChar (1 : ZMod p)) ^
              (sα * lowP y) *
            (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * lowR y))]
      apply sum_congr rfl
      intro c _
      rw [hDdef]
      simp only []
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y hy
      have hyR : lowR y = c := (mem_filter.mp hy).2
      rw [hyR, pow_mul (ZMod.stdAddChar (1 : ZMod r)) sβ c]
      ring
    exact coeff_eq_of_prime_sum hr
      ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)) D
      (fun c _ => sum_mem fun y _ =>
        zeta_pow_mem_adjoin (dvd_refl p) _) sβ hsβ hgroup hc
      (by omega)
  -- 星形低位提取
  have hstarP : ∀ y ∈ Y, lowP y ≠ 0 → lowQ y = 0 ∧ lowR y = 0 := by
    intro y hy hyP
    rcases hY.1 y hy with ⟨h1, -⟩ | ⟨h1, -⟩ | h
    · exact absurd h1 hyP
    · exact absurd h1 hyP
    · exact h
  have hstarR : ∀ y ∈ Y, lowR y ≠ 0 → lowP y = 0 ∧ lowQ y = 0 := by
    intro y hy hyR
    rcases hY.1 y hy with h | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h
    · exact absurd h2 hyR
    · exact absurd h2 hyR
  set aP : ℕ := (Y.filter fun y => lowP y = 1).card with haPdef
  set aR : ℕ := (Y.filter fun y => lowR y = 1).card with haRdef
  have hCcard : ∀ a, a ≠ 0 → C a =
      ((Y.filter fun y => lowP y = a).card : ℂ) := by
    intro a ha
    rw [hCdef]
    simp only []
    rw [Finset.sum_congr rfl (g := fun _ : Sq p q r => (1 : ℂ))
      (fun y hy => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨hyY, hyP⟩ := mem_filter.mp hy
    have hyR : lowR y = 0 :=
      (hstarP y hyY (by rw [hyP]; exact ha)).2
    rw [hyR, mul_zero, pow_zero]
  have hDcard : ∀ c, c ≠ 0 → D c =
      ((Y.filter fun y => lowR y = c).card : ℂ) := by
    intro c hc
    rw [hDdef]
    simp only []
    rw [Finset.sum_congr rfl (g := fun _ : Sq p q r => (1 : ℂ))
      (fun y hy => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨hyY, hyR⟩ := mem_filter.mp hy
    have hyP : lowP y = 0 :=
      (hstarR y hyY (by rw [hyR]; exact hc)).1
    rw [hyP, mul_zero, pow_zero]
  have hlabelP : ∀ a, a ≠ 0 → a < p →
      (Y.filter fun y => lowP y = a).card = aP := by
    intro a ha0 ha
    have h := hCeq a ha
    rw [hCcard a ha0, hCcard 1 one_ne_zero] at h
    exact Nat.cast_injective h
  have hlabelR : ∀ c, c ≠ 0 → c < r →
      (Y.filter fun y => lowR y = c).card = aR := by
    intro c hc0 hc
    have h := hDeq c hc
    rw [hDcard c hc0, hDcard 1 one_ne_zero] at h
    exact Nat.cast_injective h
  -- C 0 计算：n00 - aR
  set n00 : ℕ := (Y.filter fun y => lowP y = 0 ∧ lowR y = 0).card
    with hn00def
  have hC0 : C 0 = (n00 : ℂ) - aR := by
    have hfull : ∑ c ∈ range r,
        (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c) = 0 := by
      have hgeom := geom_sum_mul
        ((ZMod.stdAddChar (1 : ZMod r)) ^ sβ) r
      have hpow : ((ZMod.stdAddChar (1 : ZMod r)) ^ sβ) ^ r = 1 := by
        rw [← pow_mul, mul_comm sβ r, pow_mul]
        have hζ : (ZMod.stdAddChar (1 : ZMod r)) ^ r = 1 := by
          rw [← stdAddChar_natCast_pow]
          simp
        rw [hζ, one_pow]
      rw [hpow, sub_self] at hgeom
      have hne1 : (ZMod.stdAddChar (1 : ZMod r)) ^ sβ ≠ 1 := by
        intro h1
        have hprim : IsPrimitiveRoot
            (ZMod.stdAddChar (1 : ZMod r)) r :=
          CoarseChar.prim r
        have hdvd : r ∣ sβ :=
          (hprim.pow_eq_one_iff_dvd sβ).mp h1
        exact hsβ hdvd
      have hsum0 : ∑ c ∈ range r,
          ((ZMod.stdAddChar (1 : ZMod r)) ^ sβ) ^ c = 0 := by
        rcases mul_eq_zero.mp hgeom with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hne1
      rw [← hsum0]
      apply sum_congr rfl
      intro c _
      rw [← pow_mul]
    have hfiber : C 0 = ∑ c ∈ range r,
        (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c) *
          ((Y.filter fun y => lowP y = 0 ∧ lowR y = c).card : ℂ) := by
      rw [hCdef]
      simp only []
      rw [← sum_fiberwise_of_maps_to
        (s := Y.filter fun y => lowP y = 0) (t := range r)
        (g := lowR)
        (fun y _ => mem_range.mpr (lowR_lt hr.pos y))
        (fun y => (ZMod.stdAddChar (1 : ZMod r)) ^
          (sβ * lowR y))]
      apply sum_congr rfl
      intro c _
      have hset : (Y.filter fun y => lowP y = 0).filter
            (fun y => lowR y = c) =
          Y.filter (fun y => lowP y = 0 ∧ lowR y = c) := by
        ext y
        simp only [mem_filter]
        tauto
      rw [hset, Finset.sum_congr rfl
        (g := fun _ : Sq p q r =>
          (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c))
        (fun y hy => by rw [(mem_filter.mp hy).2.2]),
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hfiber]
    have hcardc : ∀ c ∈ range r, c ≠ 0 →
        (Y.filter fun y => lowP y = 0 ∧ lowR y = c).card = aR := by
      intro c hc hc0
      have hset : Y.filter (fun y => lowP y = 0 ∧ lowR y = c) =
          Y.filter (fun y => lowR y = c) := by
        ext y
        simp only [mem_filter]
        constructor
        · rintro ⟨hy, -, h2⟩
          exact ⟨hy, h2⟩
        · rintro ⟨hy, h2⟩
          exact ⟨hy, (hstarR y hy (by rw [h2]; exact hc0)).1, h2⟩
      rw [hset]
      exact hlabelR c hc0 (mem_range.mp hc)
    rw [← Finset.add_sum_erase (range r)
      (fun c => (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c) *
        ((Y.filter fun y => lowP y = 0 ∧ lowR y = c).card : ℂ))
      (mem_range.mpr hr.pos),
      ← Finset.sdiff_singleton_eq_erase]
    have h0term : (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * 0) *
        ((Y.filter fun y => lowP y = 0 ∧ lowR y = 0).card : ℂ) =
        (n00 : ℂ) := by
      simp [hn00def]
    rw [h0term]
    have hrest : ∑ c ∈ range r \ {0},
        (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c) *
          ((Y.filter fun y => lowP y = 0 ∧ lowR y = c).card : ℂ) =
        -(aR : ℂ) := by
      rw [Finset.sum_congr rfl (g := fun c =>
        (aR : ℂ) * (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c))
        (fun c hc => by
          have hc0 : c ≠ 0 := by
            have := mem_sdiff.mp hc
            simpa using this.2
          rw [hcardc c (mem_sdiff.mp hc).1 hc0]
          ring),
        ← Finset.mul_sum]
      have hsplit : ∑ c ∈ range r,
            (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c) =
          (1 : ℂ) + ∑ c ∈ range r \ {0},
            (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c) := by
        rw [← Finset.add_sum_erase (range r)
          (fun c => (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c))
          (mem_range.mpr hr.pos),
          ← Finset.sdiff_singleton_eq_erase]
        simp
      rw [hfull] at hsplit
      have : ∑ c ∈ range r \ {0},
          (ZMod.stdAddChar (1 : ZMod r)) ^ (sβ * c) = -1 := by
        linear_combination -hsplit
      rw [this]
      ring
    rw [hrest]
    ring
  have hn00 : n00 = aP + aR := by
    have h := hCeq 0 hp.pos
    rw [hC0, hCcard 1 one_ne_zero] at h
    have hcast : ((n00 : ℂ) - aR) = (aP : ℂ) := h
    have hnat : n00 = aP + aR := by
      by_contra hcon
      have h1 : (n00 : ℂ) = (aP : ℂ) + aR := by
        linear_combination hcast
      have h2 : n00 = aP + aR := by
        have := congrArg Complex.re h1
        simp at this
        exact_mod_cast this
      exact hcon h2
    exact hnat
  -- 总计数
  have hlowP0card : (Y.filter fun y => lowP y = 0).card =
      n00 + (r - 1) * aR := by
    rw [card_eq_sum_card_fiberwise
      (s := Y.filter fun y => lowP y = 0) (t := range r)
      (f := lowR)
      (fun y _ => mem_range.mpr (lowR_lt hr.pos y))]
    rw [← Finset.add_sum_erase (range r)
      (fun c => ((Y.filter fun y => lowP y = 0).filter
        fun y => lowR y = c).card) (mem_range.mpr hr.pos),
      ← Finset.sdiff_singleton_eq_erase]
    have h0 : ((Y.filter fun y => lowP y = 0).filter
        fun y => lowR y = 0).card = n00 := by
      congr 1
      ext y
      simp only [mem_filter, hn00def]
      tauto
    rw [h0]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ : ℕ => aR)
      (fun c hc => ?_), Finset.sum_const, nsmul_eq_mul]
    · rw [card_sdiff_of_subset (by
        intro z hz
        simp only [mem_singleton] at hz
        rw [hz]
        exact mem_range.mpr hr.pos), card_range, card_singleton]
      simp only [Nat.cast_id]
    · have hc0 : c ≠ 0 := by
        have := mem_sdiff.mp hc
        simpa using this.2
      have hset : (Y.filter fun y => lowP y = 0).filter
            (fun y => lowR y = c) =
          Y.filter (fun y => lowR y = c) := by
        ext y
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hy, -⟩, h2⟩
          exact ⟨hy, h2⟩
        · rintro ⟨hy, h2⟩
          exact ⟨⟨hy, (hstarR y hy (by rw [h2]; exact hc0)).1⟩, h2⟩
      rw [hset]
      exact hlabelR c hc0 (mem_range.mp (mem_sdiff.mp hc).1)
  have htotal : Y.card = p * aP + r * aR := by
    rw [card_eq_sum_card_fiberwise (s := Y) (t := range p)
      (f := lowP) (fun y _ => mem_range.mpr (lowP_lt hp.pos y))]
    rw [← Finset.add_sum_erase (range p)
      (fun a => (Y.filter fun y => lowP y = a).card)
      (mem_range.mpr hp.pos), ← Finset.sdiff_singleton_eq_erase,
      hlowP0card]
    have hrest : ∑ a ∈ range p \ {0},
        (Y.filter fun y => lowP y = a).card = (p - 1) * aP := by
      rw [Finset.sum_congr rfl (g := fun _ : ℕ => aP)
        (fun a ha => ?_), Finset.sum_const, nsmul_eq_mul]
      · rw [card_sdiff_of_subset (by
          intro z hz
          simp only [mem_singleton] at hz
          rw [hz]
          exact mem_range.mpr hp.pos), card_range, card_singleton]
        simp only [Nat.cast_id]
      · have ha0 : a ≠ 0 := by
          have := mem_sdiff.mp ha
          simpa using this.2
        exact hlabelP a ha0 (mem_range.mp (mem_sdiff.mp ha).1)
    rw [hrest, hn00]
    have e1 : (p - 1) * aP + aP = p * aP := by
      rw [Nat.sub_mul, one_mul,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left aP hp.pos)]
    have e2 : (r - 1) * aR + aR = r * aR := by
      rw [Nat.sub_mul, one_mul,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left aR hr.pos)]
    omega
  exact ⟨aP, aR, hlabelP, hlabelR, htotal⟩


/-- **中间 `k` 无比较器支**：两臂 `topQ` 同常值 `δ`
⇒ mask 计数 `|Y|=p·aP+r·aR` + 两轴 palette 不交
（交 ⇒ 纯满比较 ⇒ `p²∣|X|`/`r²∣|X|`，与 `k<p,r`
矛盾；64C1 质量界真消费）⇒ `2|Y|≤6pr<8pr≤2|Y|`。 -/
theorem false_of_intermediate_no_comparer
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k < p) (hkr : k < r)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x'))
    {δ : ℕ}
    (hδP : ∀ y ∈ Y, lowP y ≠ 0 → lowQ y = 0 → lowR y = 0 →
      topQ y = δ)
    (hδR : ∀ y ∈ Y, lowP y = 0 → lowQ y = 0 → lowR y ≠ 0 →
      topQ y = δ)
    (hPureP : PureTopP Y) (hPureR : PureTopR Y)
    (hXcard : X.card = k * (p * q * r))
    (hYcard : Y.card = k * (p * q * r)) : False := by
  classical
  obtain ⟨aP, aR, hlabelP, hlabelR, hmask⟩ :=
    mask_counts_intermediate hp hq hr hpq hpr hqr hs hY hk2 hkp
      hkr hgrid hj hstruct
  have hstarP : ∀ y ∈ Y, lowP y ≠ 0 → lowQ y = 0 ∧ lowR y = 0 := by
    intro y hy hyP
    rcases hY.1 y hy with ⟨h1, -⟩ | ⟨h1, -⟩ | h
    · exact absurd h1 hyP
    · exact absurd h1 hyP
    · exact h
  have hstarR : ∀ y ∈ Y, lowR y ≠ 0 → lowP y = 0 ∧ lowQ y = 0 := by
    intro y hy hyR
    rcases hY.1 y hy with h | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h
    · exact absurd h2 hyR
    · exact absurd h2 hyR
  -- p 轴 palette 界
  have hpalP : (p - 1) * aP ≤ p * r := by
    apply SquareBatch64C1.mass_le_of_disjoint_palettes
      (S := fun i : Fin (p - 1) =>
        (Y.filter fun y => lowP y = i.val + 1).image
          fun y => ((⟨topP y, topP_lt hp.pos y⟩ : Fin p),
            (⟨topR y, topR_lt hr.pos y⟩ : Fin r)))
    · intro i
      rw [card_image_of_injOn]
      · exact hlabelP (i.val + 1) (by omega)
          (by have := i.isLt; omega)
      · intro y hy y' hy' h
        obtain ⟨hyY, hyP⟩ := mem_filter.mp hy
        obtain ⟨hy'Y, hy'P⟩ := mem_filter.mp hy'
        have htopP : topP y = topP y' :=
          congrArg (fun z : Fin p × Fin r => z.1.val) h
        have htopR : topR y = topR y' :=
          congrArg (fun z : Fin p × Fin r => z.2.val) h
        have hy0 := hstarP y hyY (by rw [hyP]; omega)
        have hy'0 := hstarP y' hy'Y (by rw [hy'P]; omega)
        exact eq_of_low_top (by rw [hyP, hy'P]) htopP
          (by rw [hy0.1, hy'0.1])
          (by rw [hδP y hyY (by rw [hyP]; omega) hy0.1 hy0.2,
            hδP y' hy'Y (by rw [hy'P]; omega) hy'0.1 hy'0.2])
          (by rw [hy0.2, hy'0.2]) htopR
    · intro i j hij
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨y', hy', hzz⟩ := mem_image.mp hz'
      obtain ⟨hyY, hyP⟩ := mem_filter.mp hy
      obtain ⟨hy'Y, hy'P⟩ := mem_filter.mp hy'
      have htopP : topP y = topP y' :=
        congrArg (fun z : Fin p × Fin r => z.1.val) hzz.symm
      have htopR : topR y = topR y' :=
        congrArg (fun z : Fin p × Fin r => z.2.val) hzz.symm
      have hy0 := hstarP y hyY (by rw [hyP]; omega)
      have hy'0 := hstarP y' hy'Y (by rw [hy'P]; omega)
      have hlowne : lowP y ≠ lowP y' := by
        rw [hyP, hy'P]
        intro h
        apply hij
        apply Fin.ext
        omega
      have h2 : y.2 = y'.2 := by
        apply Prod.ext
        · rw [coordQ_eq_cast, coordQ_eq_cast, hy0.1, hy'0.1,
            hδP y hyY (by rw [hyP]; omega) hy0.1 hy0.2,
            hδP y' hy'Y (by rw [hy'P]; omega) hy'0.1 hy'0.2]
        · rw [coordR_eq_cast, coordR_eq_cast, hy0.2, hy'0.2,
            htopR]
      have hmark2 : SquareBatch3B.MarkP2 X :=
        SquareBatch3B.markP2_of_lowP_ne hp hs.symm hyY hy'Y
          (congrArg Prod.fst h2) (congrArg Prod.snd h2) hlowne
      obtain ⟨z, hz, z', hz', hz2, hzlow, hztop⟩ := hPureP
      have hmark1 : SquareBatch3B.MarkP1 X :=
        SquareBatch3B.markP1_of_topP_ne hp hs.symm hz hz'
          (congrArg Prod.fst hz2) (congrArg Prod.snd hz2) hzlow
          hztop
      have hdvd : p ^ 2 ∣ X.card :=
        SquareBatch3B.sq_dvd_card_of_marks hp hmark1 hmark2
      rw [hXcard] at hdvd
      obtain ⟨m, hm⟩ := hdvd
      have hkm : k * (q * r) = p * m := by
        apply Nat.mul_right_cancel (m := p) hp.pos
        calc k * (q * r) * p = k * (p * q * r) := by ring
          _ = p ^ 2 * m := hm
          _ = p * m * p := by ring
      have hdvd2 : p ∣ k * (q * r) := ⟨m, hkm⟩
      rcases (Nat.Prime.dvd_mul hp).mp hdvd2 with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
        · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  -- r 轴 palette 界（swap13 搬运纯满比较）
  have hpalR : (r - 1) * aR ≤ r * p := by
    apply SquareBatch64C1.mass_le_of_disjoint_palettes
      (S := fun i : Fin (r - 1) =>
        (Y.filter fun y => lowR y = i.val + 1).image
          fun y => ((⟨topR y, topR_lt hr.pos y⟩ : Fin r),
            (⟨topP y, topP_lt hp.pos y⟩ : Fin p)))
    · intro i
      rw [card_image_of_injOn]
      · exact hlabelR (i.val + 1) (by omega)
          (by have := i.isLt; omega)
      · intro y hy y' hy' h
        obtain ⟨hyY, hyR⟩ := mem_filter.mp hy
        obtain ⟨hy'Y, hy'R⟩ := mem_filter.mp hy'
        have htopR : topR y = topR y' :=
          congrArg (fun z : Fin r × Fin p => z.1.val) h
        have htopP : topP y = topP y' :=
          congrArg (fun z : Fin r × Fin p => z.2.val) h
        have hy0 := hstarR y hyY (by rw [hyR]; omega)
        have hy'0 := hstarR y' hy'Y (by rw [hy'R]; omega)
        exact eq_of_low_top (by rw [hy0.1, hy'0.1]) htopP
          (by rw [hy0.2, hy'0.2])
          (by rw [hδR y hyY hy0.1 hy0.2 (by rw [hyR]; omega),
            hδR y' hy'Y hy'0.1 hy'0.2 (by rw [hy'R]; omega)])
          (by rw [hyR, hy'R]) htopR
    · intro i j hij
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨y', hy', hzz⟩ := mem_image.mp hz'
      obtain ⟨hyY, hyR⟩ := mem_filter.mp hy
      obtain ⟨hy'Y, hy'R⟩ := mem_filter.mp hy'
      have htopR : topR y = topR y' :=
        congrArg (fun z : Fin r × Fin p => z.1.val) hzz.symm
      have htopP : topP y = topP y' :=
        congrArg (fun z : Fin r × Fin p => z.2.val) hzz.symm
      have hy0 := hstarR y hyY (by rw [hyR]; omega)
      have hy'0 := hstarR y' hy'Y (by rw [hy'R]; omega)
      have hlowne : lowR y ≠ lowR y' := by
        rw [hyR, hy'R]
        intro h
        apply hij
        apply Fin.ext
        omega
      have h1 : y.1 = y'.1 := by
        rw [coordP_eq_cast, coordP_eq_cast, hy0.1, hy'0.1, htopP]
      have h2 : y.2.1 = y'.2.1 := by
        rw [coordQ_eq_cast, coordQ_eq_cast, hy0.2, hy'0.2,
          hδR y hyY hy0.1 hy0.2 (by rw [hyR]; omega),
          hδR y' hy'Y hy'0.1 hy'0.2 (by rw [hy'R]; omega)]
      have hs' := (SquareBatch75B10.spectralPair_swap13 hs).symm
      have hmark2 : SquareBatch3B.MarkP2
          (X.image SquareBatch75B10.swap13) :=
        SquareBatch3B.markP2_of_lowP_ne hr hs'
          (mem_image.mpr ⟨y, hyY, rfl⟩)
          (mem_image.mpr ⟨y', hy'Y, rfl⟩) h2 h1 hlowne
      obtain ⟨z, hz, z', hz', hz1, hz2, hzlow, hztop⟩ := hPureR
      have hmark1 : SquareBatch3B.MarkP1
          (X.image SquareBatch75B10.swap13) :=
        SquareBatch3B.markP1_of_topP_ne hr hs'
          (mem_image.mpr ⟨z, hz, rfl⟩)
          (mem_image.mpr ⟨z', hz', rfl⟩) hz2 hz1 hzlow hztop
      have hdvd : r ^ 2 ∣ (X.image SquareBatch75B10.swap13).card :=
        SquareBatch3B.sq_dvd_card_of_marks hr hmark1 hmark2
      rw [card_image_of_injective _
        SquareBatch75B10.swap13_injective, hXcard] at hdvd
      obtain ⟨m, hm⟩ := hdvd
      have hkm : k * (p * q) = r * m := by
        apply Nat.mul_right_cancel (m := r) hr.pos
        calc k * (p * q) * r = k * (p * q * r) := by ring
          _ = r ^ 2 * m := hm
          _ = r * m * r := by ring
      have hdvd2 : r ∣ k * (p * q) := ⟨m, hkm⟩
      rcases (Nat.Prime.dvd_mul hr).mp hdvd2 with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
        · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
        · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
  -- 算术
  have h2aP : 2 * aP ≤ p * r := by
    have h : 2 * aP ≤ (p - 1) * aP :=
      Nat.mul_le_mul_right aP (by omega)
    omega
  have h2aR : 2 * aR ≤ p * r := by
    have h : 2 * aR ≤ (r - 1) * aR :=
      Nat.mul_le_mul_right aR (by omega)
    have hcomm : r * p = p * r := Nat.mul_comm r p
    omega
  have e1 : 2 * (p * aP) ≤ 3 * (p * r) := by
    have h : (p - 1) * aP + aP = p * aP := by
      rw [Nat.sub_mul, one_mul,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left aP hp.pos)]
    omega
  have e2 : 2 * (r * aR) ≤ 3 * (p * r) := by
    have h : (r - 1) * aR + aR = r * aR := by
      rw [Nat.sub_mul, one_mul,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left aR hr.pos)]
    have hcomm : r * p = p * r := Nat.mul_comm r p
    omega
  have hNge : 4 * (p * r) ≤ Y.card := by
    rw [hYcard]
    have h1 : 2 * (p * r) ≤ q * (p * r) :=
      Nat.mul_le_mul_right (p * r) hq.two_le
    have h2 : 2 * (2 * (p * r)) ≤ k * (q * (p * r)) :=
      Nat.mul_le_mul hk2 h1
    have h3 : k * (p * q * r) = k * (q * (p * r)) := by ring
    omega
  have hprpos : 0 < p * r := Nat.mul_pos hp.pos hr.pos
  omega

/-- **中间 `k` 全闭合**：比较器二分（有 ⇒ 表全同打包；
无 ⇒ mask+palette）。 -/
theorem false_of_intermediate
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k < p) (hkr : k < r)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = k)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x') ∧
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topR x ≠ topR x'))
    (hPureP : PureTopP Y) (hPureR : PureTopR Y)
    (hXcard : X.card = k * (p * q * r))
    (hYcard : Y.card = k * (p * q * r)) : False := by
  classical
  by_cases hcomp : ∃ yP ∈ Y, ∃ yR ∈ Y,
      lowP yP ≠ 0 ∧ lowQ yP = 0 ∧ lowR yP = 0 ∧
      lowP yR = 0 ∧ lowQ yR = 0 ∧ lowR yR ≠ 0 ∧
      topQ yP ≠ topQ yR
  · obtain ⟨yP, hyP, yR, hyR, h1, h2, h3, h4, h5, h6, h7⟩ := hcomp
    exact false_of_intermediate_of_comparer hp hq hr hpq hpr hqr
      hs hk2 hkp hkr hgrid hj hstruct hYcard hyP hyR h1
      (lowP_lt hp.pos yP) h6 (lowR_lt hr.pos yR) rfl h2 h3 h4 h5
      rfl h7
  · obtain ⟨yP0, hyP0, hP0, hQ0, hR0⟩ :=
      hY.2.1 1 (by omega) one_ne_zero
    obtain ⟨yR0, hyR0, hP0', hQ0', hR0'⟩ :=
      hY.2.2.2 1 (by omega) one_ne_zero
    have hδ0 : topQ yR0 = topQ yP0 := by
      by_contra hne
      exact hcomp ⟨yP0, hyP0, yR0, hyR0,
        by rw [hP0]; exact one_ne_zero, hQ0, hR0, hP0', hQ0',
        by rw [hR0']; exact one_ne_zero, Ne.symm hne⟩
    refine false_of_intermediate_no_comparer hp hq hr hpq hpr hqr
      hs hY hk2 hkp hkr hgrid hj hstruct (δ := topQ yP0) ?_ ?_
      hPureP hPureR hXcard hYcard
    · intro y hy hyP hyQ hyR
      by_contra hne
      exact hcomp ⟨y, hy, yR0, hyR0, hyP, hyQ, hyR, hP0', hQ0',
        by rw [hR0']; exact one_ne_zero,
        fun h => hne (h.trans hδ0)⟩
    · intro y hy hyP hyQ hyR
      by_contra hne
      exact hcomp ⟨yP0, hyP0, y, hy, by rw [hP0]; exact one_ne_zero,
        hQ0, hR0, hyP, hyQ, hyR, Ne.symm hne⟩


/-! ## 7. `k=1`：混合根和与 product 图 -/

/-- **混合根和非零**：`E>q`、`F≠q` 素数 ⇒
`∑_{b<q} ζ_E^{s·f b} ζ_F^{t·g b} ≠ 0`
（`f` 值域漏一 bin ⇒ `E` 系数分离给每 bin 的
`F` 根和为零 ⇒ `F ∣` 每 bin 基数 ⇒ `F ∣ q` 矛盾）。 -/
theorem mixed_root_sum_ne_zero {E F : ℕ} [NeZero E] [NeZero F]
    (hq : q.Prime) (hE : E.Prime) (hF : F.Prime) (hEF : E ≠ F)
    (hFq : F ≠ q) (hgt : q < E)
    {f g : ℕ → ℕ} (hf : ∀ b < q, f b < E)
    {s t : ℕ} (hs : ¬ E ∣ s) :
    (∑ b ∈ range q, (ZMod.stdAddChar (1 : ZMod E)) ^ (s * f b) *
      (ZMod.stdAddChar (1 : ZMod F)) ^ (t * g b)) ≠ 0 := by
  classical
  intro hz
  set C : ℕ → ℂ := fun α =>
    ∑ b ∈ (range q).filter (fun b => f b = α),
      (ZMod.stdAddChar (1 : ZMod F)) ^ (t * g b) with hCdef
  have hgroup : ∑ α ∈ range E,
      ((ZMod.stdAddChar (1 : ZMod E)) ^ s) ^ α * C α = 0 := by
    rw [← hz,
      ← sum_fiberwise_of_maps_to (s := range q) (t := range E)
        (g := f)
        (fun b hb => mem_range.mpr (hf b (mem_range.mp hb)))
        (fun b => (ZMod.stdAddChar (1 : ZMod E)) ^ (s * f b) *
          (ZMod.stdAddChar (1 : ZMod F)) ^ (t * g b))]
    apply sum_congr rfl
    intro α _
    rw [hCdef]
    simp only []
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    have hfb : f b = α := (mem_filter.mp hb).2
    rw [hfb, pow_mul (ZMod.stdAddChar (1 : ZMod E)) s α]
  have hCeq : ∀ α < E, ∀ α' < E, C α = C α' := by
    intro α hα α' hα'
    exact coeff_eq_of_prime_sum hE
      ((Nat.coprime_primes hE hF).mpr hEF) C
      (fun α _ => sum_mem fun b _ =>
        zeta_pow_mem_adjoin (dvd_refl F) _) s hs hgroup hα hα'
  -- 空 bin
  obtain ⟨α₀, hα₀, hempty⟩ : ∃ α₀ < E, ∀ b < q, f b ≠ α₀ := by
    by_contra hcon
    push Not at hcon
    have hsurj : (range E) ⊆ (range q).image f := by
      intro α hα
      obtain ⟨b, hb, hfb⟩ := hcon α (mem_range.mp hα)
      exact mem_image.mpr ⟨b, mem_range.mpr hb, hfb⟩
    have hcard := card_le_card hsurj
    rw [card_range] at hcard
    have := card_image_le (s := range q) (f := f)
    rw [card_range] at this
    omega
  have hC0 : ∀ α < E, C α = 0 := by
    intro α hα
    rw [hCeq α hα α₀ hα₀, hCdef]
    simp only []
    rw [Finset.filter_false_of_mem]
    · simp
    · intro b hb
      exact hempty b (mem_range.mp hb)
  -- 每 bin 基数被 F 整除
  have hdvd : ∀ α ∈ range E,
      F ∣ ((range q).filter (fun b => f b = α)).card := by
    intro α hα
    by_contra hndvd
    have hsum := hC0 α (mem_range.mp hα)
    rw [hCdef] at hsum
    simp only [] at hsum
    exact sum_zeta_pow_ne_zero_finset hF _ _ hndvd hsum
  have hsumcard : ∑ α ∈ range E,
      ((range q).filter (fun b => f b = α)).card = q := by
    rw [← card_eq_sum_card_fiberwise (s := range q)
      (t := range E) (f := f)
      (fun b hb => mem_range.mpr (hf b (mem_range.mp hb))),
      card_range]
  have hFq' : F ∣ q := by
    rw [← hsumcard]
    exact Finset.dvd_sum hdvd
  exact hFq ((Nat.prime_dvd_prime_iff_eq hF hq).mp hFq')


/-- **`k=1` product 图**（220 §2）：comparer 横向顶位差
被矩形 + 短正根和强制 ⇒ `topP` 只依赖 `(a,b)`、
`topR` 只依赖 `(b,c)`（75B10 真消费）。 -/
theorem exists_product_graph_k1
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1)
    (hinj : ∀ b < q, ∃ j₀ < q, ∀ a' < p, ∀ c < r,
      SquareBatch5C.tableW X b j₀ a' c = (cube X a' b c).card) :
    ∃ α β : ℕ → ℕ → ℕ,
      (∀ a < p, ∀ b < q, ∀ c < r, ∀ x ∈ cube X a b c,
        topP x = α a b ∧ topR x = β b c) ∧
      (∀ a < p, ∀ b < q, α a b < p) ∧
      (∀ b < q, ∀ c < r, β b c < r) := by
  classical
  obtain ⟨yP, hyP, hP1, hPQ0, hPR0⟩ :=
    hY.2.1 1 hp.one_lt one_ne_zero
  obtain ⟨yQ, hyQ, hQP0, hQ1, hQR0⟩ :=
    hY.2.2.1 1 hq.one_lt one_ne_zero
  obtain ⟨yR, hyR, hRP0, hRQ0, hR1⟩ :=
    hY.2.2.2 1 hr.one_lt one_ne_zero
  have hζp : (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← stdAddChar_natCast_pow]
    simp
  have hζr : (ZMod.stdAddChar (1 : ZMod r)) ^ r = 1 := by
    rw [← stdAddChar_natCast_pow]
    simp
  have htopRne : topR yP ≠ topR yQ := by
    intro heq
    have hrect := SquareBatch75B10.comparer_rectangle_armQP
      hp hq hr hpq hpr hqr hs hyP hyQ (t := 1) (s := 1)
      one_ne_zero hp.one_lt one_ne_zero hq.one_lt hP1 hPQ0 hPR0
      hQP0 hQ1 hQR0 hp.pos hq.pos (hinj 0 hq.pos)
    rw [heq, show topR yQ + r - topR yQ = r by omega, hζr]
      at hrect
    simp only [one_pow, one_mul] at hrect
    have hg : ∀ c ∈ range r, ∃ g : ℕ,
        (∑ x ∈ cube X 0 0 c,
          (ZMod.stdAddChar (1 : ZMod p) ^ 1) ^ topP x) =
          (ZMod.stdAddChar (1 : ZMod p)) ^ g := by
      intro c hc
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (hgrid 0 hp.pos 0 hq.pos c (mem_range.mp hc))
      exact ⟨topP x, by rw [hx]; simp⟩
    choose g hg using hg
    set g' : ℕ → ℕ := fun c => if hc : c < r then g c (mem_range.mpr hc) else 0
      with hg'def
    rw [Finset.sum_congr rfl (g := fun c =>
      (ZMod.stdAddChar (1 : ZMod p)) ^ g' c)
      (fun c hc => by
        rw [hg c hc]
        congr 1
        rw [hg'def]
        simp only []
        rw [dif_pos (mem_range.mp hc)])] at hrect
    exact sum_zeta_pow_ne_zero_finset hp (range r) g'
      (by rw [card_range]
          intro hdvd
          exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hdvd))
      hrect
  have htopPne : topP yR ≠ topP yQ := by
    intro heq
    have hrect := SquareBatch75B10.comparer_rectangle_armQR
      hp hq hr hpq hpr hqr hs hyR hyQ (t' := 1) (s := 1)
      one_ne_zero hr.one_lt one_ne_zero hq.one_lt hRP0 hRQ0 hR1
      hQP0 hQ1 hQR0 hq.pos hr.pos (hinj 0 hq.pos)
    rw [heq, show topP yQ + p - topP yQ = p by omega, hζp]
      at hrect
    simp only [one_pow, one_mul] at hrect
    have hg : ∀ a ∈ range p, ∃ g : ℕ,
        (∑ x ∈ cube X a 0 0,
          (ZMod.stdAddChar (1 : ZMod r) ^ 1) ^ topR x) =
          (ZMod.stdAddChar (1 : ZMod r)) ^ g := by
      intro a ha
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (hgrid a (mem_range.mp ha) 0 hq.pos 0 hr.pos)
      exact ⟨topR x, by rw [hx]; simp⟩
    choose g hg using hg
    set g' : ℕ → ℕ := fun a => if ha : a < p then g a (mem_range.mpr ha) else 0
      with hg'def
    rw [Finset.sum_congr rfl (g := fun a =>
      (ZMod.stdAddChar (1 : ZMod r)) ^ g' a)
      (fun a ha => by
        rw [hg a ha]
        congr 1
        rw [hg'def]
        simp only []
        rw [dif_pos (mem_range.mp ha)])] at hrect
    exact sum_zeta_pow_ne_zero_finset hr (range p) g'
      (by rw [card_range]
          intro hdvd
          exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp
            hdvd).symm)
      hrect
  refine ⟨fun a b => ∑ x ∈ cube X a b 0, topP x,
    fun b c => ∑ x ∈ cube X 0 b c, topR x, ?_, ?_, ?_⟩
  · intro a ha b hb c hc x hx
    constructor
    · have himage := SquareBatch75B10.topP_image_indep_lowR_of_comparer
        hp hq hr hpq hpr hqr hs hyP hyQ (s := 1) one_ne_zero
        hq.one_lt hP1 hPQ0 hPR0 hQP0 hQ1 hQR0 htopRne ha hb
        (hinj b hb) (fun c' hc' => hgrid a ha b hb c' hc') hc
        hr.pos
      have hmem : topP x ∈ (cube X a b 0).image topP := by
        rw [← himage]
        exact mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨x0, hx0, hx0eq⟩ := mem_image.mp hmem
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
        (hgrid a ha b hb 0 hr.pos)
      have hx0y : x0 = y := by
        rw [hy] at hx0
        exact mem_singleton.mp hx0
      show topP x = ∑ x' ∈ cube X a b 0, topP x'
      rw [hy, Finset.sum_singleton, ← hx0y, hx0eq]
    · have himage := SquareBatch75B10.topR_image_indep_lowP_of_comparer
        hp hq hr hpq hpr hqr hs hyR hyQ (s := 1) one_ne_zero
        hq.one_lt hRP0 hRQ0 hR1 hQP0 hQ1 hQR0 htopPne hb hc
        (hinj b hb) (fun a' ha' => hgrid a' ha' b hb c hc) ha
        hp.pos
      have hmem : topR x ∈ (cube X 0 b c).image topR := by
        rw [← himage]
        exact mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨x0, hx0, hx0eq⟩ := mem_image.mp hmem
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
        (hgrid 0 hp.pos b hb c hc)
      have hx0y : x0 = y := by
        rw [hy] at hx0
        exact mem_singleton.mp hx0
      show topR x = ∑ x' ∈ cube X 0 b c, topR x'
      rw [hy, Finset.sum_singleton, ← hx0y, hx0eq]
  · intro a ha b hb
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (hgrid a ha b hb 0 hr.pos)
    show (∑ x' ∈ cube X a b 0, topP x') < p
    rw [hx, Finset.sum_singleton]
    exact topP_lt hp.pos x
  · intro b hb c hc
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (hgrid 0 hp.pos b hb c hc)
    show (∑ x' ∈ cube X 0 b c, topR x') < r
    rw [hx, Finset.sum_singleton]
    exact topR_lt hr.pos x


/-- `(cast a' - cast a).val % ℓ = (a' + ℓ - a) % ℓ`。 -/
theorem cast_sub_val_mod_eq {ℓ : ℕ} [NeZero ℓ]
    {a a' : ℕ} (ha : a < ℓ) (ha' : a' < ℓ) :
    (((a' : ℕ) : ZMod (ℓ ^ 2)) -
      ((a : ℕ) : ZMod (ℓ ^ 2))).val % ℓ = (a' + ℓ - a) % ℓ := by
  have hadd := ZMod.val_add
    (((a' : ℕ) : ZMod (ℓ ^ 2)) - ((a : ℕ) : ZMod (ℓ ^ 2)))
    ((a : ℕ) : ZMod (ℓ ^ 2))
  rw [sub_add_cancel] at hadd
  have haval : (((a : ℕ) : ZMod (ℓ ^ 2))).val = a :=
    ZMod.val_natCast_of_lt (by
      have := NeZero.pos ℓ
      nlinarith)
  have ha'val : (((a' : ℕ) : ZMod (ℓ ^ 2))).val = a' :=
    ZMod.val_natCast_of_lt (by
      have := NeZero.pos ℓ
      nlinarith)
  have h1 : ((((a' : ℕ) : ZMod (ℓ ^ 2)) -
        ((a : ℕ) : ZMod (ℓ ^ 2))).val + a) % ℓ = a' := by
    have h := congrArg (fun n : ℕ => n % ℓ) hadd
    rw [haval, ha'val, Nat.mod_mod_of_dvd _
      (dvd_pow_self ℓ (by norm_num : 2 ≠ 0)),
      Nat.mod_eq_of_lt ha'] at h
    exact h.symm
  have hℓ := NeZero.pos ℓ
  have hu : (((a' : ℕ) : ZMod (ℓ ^ 2)) -
      ((a : ℕ) : ZMod (ℓ ^ 2))).val % ℓ < ℓ :=
    Nat.mod_lt _ hℓ
  have h2 : ((((a' : ℕ) : ZMod (ℓ ^ 2)) -
        ((a : ℕ) : ZMod (ℓ ^ 2))).val % ℓ + a) % ℓ = a' := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha] at h1
    exact h1
  have hmod : (((a' : ℕ) : ZMod (ℓ ^ 2)) -
        ((a : ℕ) : ZMod (ℓ ^ 2))).val % ℓ + a ≡
      (a' + ℓ - a) + a [MOD ℓ] := by
    rw [Nat.ModEq, h2]
    have h3 : a' + ℓ - a + a = a' + ℓ := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt ha']
  have hcancel : (((a' : ℕ) : ZMod (ℓ ^ 2)) -
        ((a : ℕ) : ZMod (ℓ ^ 2))).val % ℓ ≡
      a' + ℓ - a [MOD ℓ] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl a)
      (by simpa [add_comm] using hmod)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hu] at hcancel
  exact hcancel

/-- 立方点相位分解：低位常数因子 × 三轴顶位根。 -/
theorem phase_cube_point {x d : Sq p q r} {a₀ b c α β jv : ℕ}
    (hxP : lowP x = a₀) (hxQ : lowQ x = b) (hxR : lowR x = c)
    (htopP : topP x = α) (htopQ : topQ x = jv)
    (htopR : topR x = β) :
    star (productChar x 0) * productChar x d =
      (ZMod.stdAddChar (((a₀ : ℕ) : ZMod (p ^ 2)) * d.1) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (α * (d.1.val % p))) *
      ((ZMod.stdAddChar (((b : ℕ) : ZMod (q ^ 2)) * d.2.1) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (jv * (d.2.1.val % q))) *
      (ZMod.stdAddChar (((c : ℕ) : ZMod (r ^ 2)) * d.2.2) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (β * (d.2.2.val % r)))) := by
  rw [productChar_zero_right, star_one, one_mul]
  unfold productChar
  have hP : ZMod.stdAddChar (x.1 * d.1) =
      ZMod.stdAddChar (((a₀ : ℕ) : ZMod (p ^ 2)) * d.1) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (α * (d.1.val % p)) := by
    conv_lhs => rw [coordP_eq_cast, hxP, htopP]
    rw [Nat.cast_add, add_mul, AddChar.map_add_eq_mul, Nat.cast_mul,
      show ((p : ℕ) : ZMod (p ^ 2)) * ((α : ℕ) : ZMod (p ^ 2)) =
        ((p * α : ℕ) : ZMod (p ^ 2)) by push_cast; ring,
      stdAddChar_top_mul]
  have hQ : ZMod.stdAddChar (x.2.1 * d.2.1) =
      ZMod.stdAddChar (((b : ℕ) : ZMod (q ^ 2)) * d.2.1) *
        (ZMod.stdAddChar (1 : ZMod q)) ^ (jv * (d.2.1.val % q)) := by
    conv_lhs => rw [coordQ_eq_cast, hxQ, htopQ]
    rw [Nat.cast_add, add_mul, AddChar.map_add_eq_mul, Nat.cast_mul,
      show ((q : ℕ) : ZMod (q ^ 2)) * ((jv : ℕ) : ZMod (q ^ 2)) =
        ((q * jv : ℕ) : ZMod (q ^ 2)) by push_cast; ring,
      stdAddChar_top_mul]
  have hR : ZMod.stdAddChar (x.2.2 * d.2.2) =
      ZMod.stdAddChar (((c : ℕ) : ZMod (r ^ 2)) * d.2.2) *
        (ZMod.stdAddChar (1 : ZMod r)) ^ (β * (d.2.2.val % r)) := by
    conv_lhs => rw [coordR_eq_cast, hxR, htopR]
    rw [Nat.cast_add, add_mul, AddChar.map_add_eq_mul, Nat.cast_mul,
      show ((r : ℕ) : ZMod (r ^ 2)) * ((β : ℕ) : ZMod (r ^ 2)) =
        ((r * β : ℕ) : ZMod (r ^ 2)) by push_cast; ring,
      stdAddChar_top_mul]
  rw [hP, hQ, hR]
  ring


/-- **`k=1` 通用 shear 补集**：补集
`(a, b+q·(ψa mod q), c)`；`Δb≠0` 相对分离到常相位
切片，`Δa=0` 短正根和，`Δa≠0` 切片 `lowP=a₀` 化为
`hsingle/hmixed` 两和（应用处分别由根和/系数分离/
混合根和供给）。 -/
theorem tilesG_Y_of_k1_shear
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {α β : ℕ → ℕ → ℕ} {j : ℕ → ℕ}
    (hchar : ∀ a < p, ∀ b < q, ∀ c < r, ∀ x ∈ cube X a b c,
      topP x = α a b ∧ topR x = β b c)
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1)
    (hYcard : Y.card = p * q * r)
    {ψ : ℕ → ℕ} {a₀ : ℕ} (ha₀ : a₀ < p)
    (hsingle : ∀ a < p, ∀ a' < p, a ≠ a' →
      (∑ b ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q)) ^
            (((ψ a' % q) + q - (ψ a % q)) % q * b) *
          (ZMod.stdAddChar (1 : ZMod p)) ^
            ((a' + p - a) % p * α a₀ b)) ≠ 0)
    (hmixed : ∀ a < p, ∀ a' < p, a ≠ a' →
      ∀ c < r, ∀ c' < r, c ≠ c' →
      (∑ b ∈ range q,
        (ZMod.stdAddChar (1 : ZMod q)) ^
            (((ψ a' % q) + q - (ψ a % q)) % q * b) *
          ((ZMod.stdAddChar (1 : ZMod p)) ^
              ((a' + p - a) % p * α a₀ b) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              ((c' + r - c) % r * β b 0))) ≠ 0) :
    SquareMissing.TilesG Y := by
  classical
  set φ : Fin p × Fin q × Fin r → Sq p q r := fun t =>
    (((t.1.val : ℕ) : ZMod (p ^ 2)),
     ((t.2.1.val + q * (ψ t.1.val % q) : ℕ) : ZMod (q ^ 2)),
     ((t.2.2.val : ℕ) : ZMod (r ^ 2))) with hφdef
  have hφQval : ∀ t : Fin p × Fin q × Fin r,
      (φ t).2.1.val % q = t.2.1.val := by
    intro t
    have hlt : t.2.1.val + q * (ψ t.1.val % q) < q ^ 2 := by
      have h1 := t.2.1.isLt
      have h2 : ψ t.1.val % q < q := Nat.mod_lt _ hq.pos
      nlinarith [hq.pos]
    show (((t.2.1.val + q * (ψ t.1.val % q) : ℕ) :
      ZMod (q ^ 2))).val % q = t.2.1.val
    rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt t.2.1.isLt]
  have hφinj : Function.Injective φ := by
    intro t t' h
    have h1 : t.1.val = t'.1.val := by
      have hc := congrArg Prod.fst h
      simp only [hφdef] at hc
      have hlt : t.1.val < p ^ 2 := by
        have := t.1.isLt
        nlinarith [hp.pos]
      have hlt' : t'.1.val < p ^ 2 := by
        have := t'.1.isLt
        nlinarith [hp.pos]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    have h2 : t.2.1.val = t'.2.1.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.1.val % q) h
      rwa [hφQval, hφQval] at hc
    have h3 : t.2.2.val = t'.2.2.val := by
      have hc := congrArg (fun z : Sq p q r => z.2.2) h
      simp only [hφdef] at hc
      have hlt : t.2.2.val < r ^ 2 := by
        have := t.2.2.isLt
        nlinarith [hr.pos]
      have hlt' : t'.2.2.val < r ^ 2 := by
        have := t'.2.2.isLt
        nlinarith [hr.pos]
      have := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt hlt'] at this
    exact Prod.ext (Fin.ext h1)
      (Prod.ext (Fin.ext h2) (Fin.ext h3))
  apply tilesG_of_shear_moment_ne_zero hs hφinj
  · rw [hYcard, SquareBatch75B4.card_Sq]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  intro t t' htt hzero
  set a : ℕ := t.1.val with hadef
  set a' : ℕ := t'.1.val with ha'def
  set b : ℕ := t.2.1.val with hbdef
  set b' : ℕ := t'.2.1.val with hb'def
  set c : ℕ := t.2.2.val with hcdef
  set c' : ℕ := t'.2.2.val with hc'def
  have ha : a < p := t.1.isLt
  have ha' : a' < p := t'.1.isLt
  have hb : b < q := t.2.1.isLt
  have hb' : b' < q := t'.2.1.isLt
  have hc : c < r := t.2.2.isLt
  have hc' : c' < r := t'.2.2.isLt
  set d : Sq p q r := φ t' - φ t with hddef
  have hdP : d.1 = ((a' : ℕ) : ZMod (p ^ 2)) -
      ((a : ℕ) : ZMod (p ^ 2)) := rfl
  have hdQ : d.2.1 =
      ((b' + q * (ψ a' % q) : ℕ) : ZMod (q ^ 2)) -
        ((b + q * (ψ a % q) : ℕ) : ZMod (q ^ 2)) := rfl
  have hdR : d.2.2 = ((c' : ℕ) : ZMod (r ^ 2)) -
      ((c : ℕ) : ZMod (r ^ 2)) := rfl
  have hlowP0 : lowP (0 : Sq p q r) = 0 := by simp [lowP]
  have hlowQ0 : lowQ (0 : Sq p q r) = 0 := by simp [lowQ]
  have hlowR0 : lowR (0 : Sq p q r) = 0 := by simp [lowR]
  -- 切片常相位通用收尾
  have hconst_slice : ∀ (S : Finset (Sq p q r)) (K : ℂ),
      S.card ≠ 0 → K ≠ 0 →
      (∀ x ∈ S, star (productChar x 0) * productChar x d = K) →
      Selector.gram productChar S 0 d ≠ 0 := by
    intro S K hcard hK hterm hgram
    unfold Selector.gram at hgram
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      nsmul_eq_mul] at hgram
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard) hK hgram
  by_cases hbb : b = b'
  · -- Δb = 0
    have hdQtop : d.2.1 =
        ((q * (((ψ a' % q) + q - (ψ a % q)) % q) : ℕ) :
          ZMod (q ^ 2)) := by
      have hcast : ((q * (((ψ a' % q) + q - (ψ a % q)) % q) :
            ℕ) : ZMod (q ^ 2)) =
          ((q * (ψ a' % q) : ℕ) : ZMod (q ^ 2)) -
            ((q * (ψ a % q) : ℕ) : ZMod (q ^ 2)) := by
        set u : ℕ := ψ a % q with hudef
        set u' : ℕ := ψ a' % q with hu'def
        have hu : u < q := Nat.mod_lt _ hq.pos
        have hu' : u' < q := Nat.mod_lt _ hq.pos
        by_cases hle : u ≤ u'
        · have hΔ : (u' + q - u) % q = u' - u := by
            rw [show u' + q - u = (u' - u) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hΔ, Nat.mul_sub, Nat.cast_sub
            (Nat.mul_le_mul_left q hle)]
        · push Not at hle
          have hΔ : (u' + q - u) % q = u' + q - u :=
            Nat.mod_eq_of_lt (by omega)
          rw [hΔ]
          have hnat : q * (u' + q - u) + q * u =
              q * u' + q ^ 2 := by
            have h1 : (u' + q - u) + u = u' + q := by omega
            have h2 := congrArg (fun n => q * n) h1
            simp only [mul_add] at h2
            rw [h2]
            ring
          have hcast2 : ((q * (u' + q - u) : ℕ) :
                ZMod (q ^ 2)) + ((q * u : ℕ) : ZMod (q ^ 2)) =
              ((q * u' : ℕ) : ZMod (q ^ 2)) := by
            rw [← Nat.cast_add, hnat, Nat.cast_add]
            simp
          rw [← hcast2, add_sub_cancel_right]
      rw [hdQ, ← hbb, Nat.cast_add, Nat.cast_add]
      linear_combination -hcast
    have hphase : ∀ x ∈ X, lowP x = a₀ →
        star (productChar x 0) * productChar x d =
          ZMod.stdAddChar (((a₀ : ℕ) : ZMod (p ^ 2)) * d.1) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (((ψ a' % q) + q - (ψ a % q)) % q * lowQ x) *
              ((ZMod.stdAddChar (1 : ZMod p)) ^
                  ((a' + p - a) % p * α a₀ (lowQ x)) *
                (ZMod.stdAddChar
                    (((lowR x : ℕ) : ZMod (r ^ 2)) * d.2.2) *
                  (ZMod.stdAddChar (1 : ZMod r)) ^
                    ((c' + r - c) % r *
                      β (lowQ x) (lowR x))))) := by
      intro x hxX hxP
      have hbx : lowQ x < q := lowQ_lt hq.pos x
      have hcx : lowR x < r := lowR_lt hr.pos x
      have hxcube : x ∈ cube X a₀ (lowQ x) (lowR x) :=
        mem_filter.mpr ⟨hxX, hxP, rfl, rfl⟩
      rw [phase_cube_point hxP rfl rfl
        (hchar a₀ ha₀ (lowQ x) hbx (lowR x) hcx x hxcube).1
        (hj (lowQ x) hbx a₀ ha₀ (lowR x) hcx x hxcube)
        (hchar a₀ ha₀ (lowQ x) hbx (lowR x) hcx x hxcube).2]
      have hPval : d.1.val % p = (a' + p - a) % p := by
        rw [hdP]
        exact cast_sub_val_mod_eq ha ha'
      have hRval : d.2.2.val % r = (c' + r - c) % r := by
        rw [hdR]
        exact cast_sub_val_mod_eq hc hc'
      have hQval : d.2.1.val % q = 0 := by
        rw [hdQtop, ZMod.val_natCast,
          Nat.mod_mod_of_dvd _ (dvd_pow_self q (by norm_num : 2 ≠ 0))]
        exact Nat.mul_mod_right q _
      have hQfactor : ZMod.stdAddChar
            (((lowQ x : ℕ) : ZMod (q ^ 2)) * d.2.1) =
          (ZMod.stdAddChar (1 : ZMod q)) ^
            (((ψ a' % q) + q - (ψ a % q)) % q * lowQ x) := by
        rw [hdQtop, ← Nat.cast_mul,
          show lowQ x * (q * (((ψ a' % q) + q - (ψ a % q)) % q)) =
            q * ((((ψ a' % q) + q - (ψ a % q)) % q) * lowQ x) by
            ring,
          show ((q * ((((ψ a' % q) + q - (ψ a % q)) % q) *
              lowQ x) : ℕ) : ZMod (q ^ 2)) =
            ((q * ((((ψ a' % q) + q - (ψ a % q)) % q) *
              lowQ x) : ℕ) : ZMod (q ^ 2)) * 1 by ring,
          stdAddChar_top_mul]
        haveI : Fact (1 < q ^ 2) := ⟨by nlinarith [hq.two_le]⟩
        rw [ZMod.val_one, Nat.mod_eq_of_lt hq.one_lt,
          mul_one]
      rw [hPval, hRval, hQval, hQfactor,
        mul_comm (α a₀ (lowQ x)) ((a' + p - a) % p),
        mul_comm (β (lowQ x) (lowR x)) ((c' + r - c) % r)]
      simp only [mul_zero, pow_zero, mul_one]
      ring
    by_cases haa : a = a'
    · -- Δa=0, Δc≠0
      have hcc : c ≠ c' := by
        intro hcc
        apply htt
        exact Prod.ext (Fin.ext haa)
          (Prod.ext (Fin.ext hbb) (Fin.ext hcc))
      have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
        rw [hlowR0]
        intro h0
        apply cast_sub_val_mod_ne_zero hc hc' hcc
        rw [← hdR]
        exact h0.symm
      have hslice := gram_filter_lowR hp hq hr hpr hqr hzero
        hlowRne (c := 0) hr.pos
      have hgram : Selector.gram productChar
            (X.filter fun x => lowR x = 0) 0 d =
          (p : ℂ) * ∑ bx ∈ range q,
            (ZMod.stdAddChar (1 : ZMod r)) ^
              ((c' + r - c) % r * β bx 0) := by
        unfold Selector.gram
        rw [← sum_fiberwise_of_maps_to
          (s := X.filter fun x => lowR x = 0) (t := range q)
          (g := lowQ)
          (fun x _ => mem_range.mpr (lowQ_lt hq.pos x))
          (fun x => star (productChar x 0) * productChar x d),
          Finset.mul_sum]
        apply sum_congr rfl
        intro bx hbx
        have hbxlt : bx < q := mem_range.mp hbx
        have hset : (X.filter fun x => lowR x = 0).filter
              (fun x => lowQ x = bx) =
            (X.filter fun x => lowQ x = bx).filter
              (fun x => lowR x = 0) := by
          ext x
          simp only [mem_filter]
          tauto
        rw [hset, Finset.sum_congr rfl
          (g := fun _ : Sq p q r =>
            (ZMod.stdAddChar (1 : ZMod r)) ^
              ((c' + r - c) % r * β bx 0)) (fun x hx => ?_),
          Finset.sum_const, nsmul_eq_mul,
          card_filter_lowQ_lowR hgrid hbxlt hr.pos]
        · simp
        · obtain ⟨hx1, hxR⟩ := mem_filter.mp hx
          obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx1
          have hxcube : x ∈ cube X (lowP x) bx 0 :=
            mem_filter.mpr ⟨hxX, rfl, hxQ, hxR⟩
          rw [phase_cube_point rfl hxQ hxR
            (hchar (lowP x) (lowP_lt hp.pos x) bx hbxlt 0 hr.pos
              x hxcube).1
            (hj bx hbxlt (lowP x) (lowP_lt hp.pos x) 0 hr.pos
              x hxcube)
            (hchar (lowP x) (lowP_lt hp.pos x) bx hbxlt 0 hr.pos
              x hxcube).2]
          have hdP0 : d.1 = 0 := by
            rw [hdP, ← haa, sub_self]
          have hdQ0 : d.2.1 = 0 := by
            rw [hdQ, ← hbb, ← haa, sub_self]
          have hRval : d.2.2.val % r = (c' + r - c) % r := by
            rw [hdR]
            exact cast_sub_val_mod_eq hc hc'
          rw [hdP0, hdQ0, hRval]
          simp [mul_comm]
      rw [hgram] at hslice
      exact mul_ne_zero (by exact_mod_cast hp.pos.ne')
        (sum_zeta_pow_ne_zero_finset hr (range q) _
          (by rw [card_range]
              intro hdvd
              exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp
                hdvd).symm)) hslice
    · by_cases hcc : c = c'
      · -- Δa≠0, Δc=0: hsingle
        have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
          rw [hlowP0]
          intro h0
          apply cast_sub_val_mod_ne_zero ha ha' haa
          rw [← hdP]
          exact h0.symm
        have hslice := gram_filter_lowP hp hq hr hpq hpr hzero
          hlowPne (a := a₀) ha₀
        have hgram : Selector.gram productChar
              (X.filter fun x => lowP x = a₀) 0 d =
            (ZMod.stdAddChar (((a₀ : ℕ) : ZMod (p ^ 2)) * d.1) *
              (r : ℂ)) *
              ∑ bx ∈ range q,
                (ZMod.stdAddChar (1 : ZMod q)) ^
                    (((ψ a' % q) + q - (ψ a % q)) % q * bx) *
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                    ((a' + p - a) % p * α a₀ bx) := by
          unfold Selector.gram
          rw [← sum_fiberwise_of_maps_to
            (s := X.filter fun x => lowP x = a₀) (t := range q)
            (g := lowQ)
            (fun x _ => mem_range.mpr (lowQ_lt hq.pos x))
            (fun x => star (productChar x 0) * productChar x d),
            Finset.mul_sum]
          apply sum_congr rfl
          intro bx hbx
          have hbxlt : bx < q := mem_range.mp hbx
          have hset : (X.filter fun x => lowP x = a₀).filter
                (fun x => lowQ x = bx) =
              (X.filter fun x => lowQ x = bx).filter
                (fun x => lowP x = a₀) := by
            ext x
            simp only [mem_filter]
            tauto
          rw [hset, Finset.sum_congr rfl
            (g := fun _ : Sq p q r =>
              ZMod.stdAddChar (((a₀ : ℕ) : ZMod (p ^ 2)) * d.1) *
                ((ZMod.stdAddChar (1 : ZMod q)) ^
                    (((ψ a' % q) + q - (ψ a % q)) % q * bx) *
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                    ((a' + p - a) % p * α a₀ bx)))
            (fun x hx => ?_),
            Finset.sum_const, nsmul_eq_mul,
            card_filter_lowQ_lowP hgrid ha₀ hbxlt]
          · simp
            ring
          · obtain ⟨hx1, hxP⟩ := mem_filter.mp hx
            obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx1
            rw [hphase x hxX hxP, hxQ]
            have hΔr : (c' + r - c) % r = 0 := by
              rw [← hcc]
              simp
            have hdR0 : d.2.2 = 0 := by rw [hdR, ← hcc, sub_self]
            rw [hΔr, hdR0]
            simp
        rw [hgram] at hslice
        exact mul_ne_zero
          (mul_ne_zero (stdAddChar_ne_zero _)
            (by exact_mod_cast hr.pos.ne'))
          (hsingle a ha a' ha' haa) hslice
      · -- Δa≠0, Δc≠0: hmixed
        have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
          rw [hlowP0]
          intro h0
          apply cast_sub_val_mod_ne_zero ha ha' haa
          rw [← hdP]
          exact h0.symm
        have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
          rw [hlowR0]
          intro h0
          apply cast_sub_val_mod_ne_zero hc hc' hcc
          rw [← hdR]
          exact h0.symm
        have hslice := gram_filter_lowR hp hq hr hpr hqr
          (gram_filter_lowP hp hq hr hpq hpr hzero hlowPne
            (a := a₀) ha₀) hlowRne (c := 0) hr.pos
        have hgram : Selector.gram productChar
              ((X.filter fun x => lowP x = a₀).filter
                fun x => lowR x = 0) 0 d =
            ZMod.stdAddChar (((a₀ : ℕ) : ZMod (p ^ 2)) * d.1) *
              ∑ bx ∈ range q,
                (ZMod.stdAddChar (1 : ZMod q)) ^
                    (((ψ a' % q) + q - (ψ a % q)) % q * bx) *
                  ((ZMod.stdAddChar (1 : ZMod p)) ^
                      ((a' + p - a) % p * α a₀ bx) *
                    (ZMod.stdAddChar (1 : ZMod r)) ^
                      ((c' + r - c) % r * β bx 0)) := by
          unfold Selector.gram
          rw [← sum_fiberwise_of_maps_to
            (s := (X.filter fun x => lowP x = a₀).filter
              fun x => lowR x = 0) (t := range q) (g := lowQ)
            (fun x _ => mem_range.mpr (lowQ_lt hq.pos x))
            (fun x => star (productChar x 0) * productChar x d),
            Finset.mul_sum]
          apply sum_congr rfl
          intro bx hbx
          have hbxlt : bx < q := mem_range.mp hbx
          have hset : ((X.filter fun x => lowP x = a₀).filter
                fun x => lowR x = 0).filter
                (fun x => lowQ x = bx) = cube X a₀ bx 0 := by
            ext x
            simp only [cube, mem_filter]
            tauto
          rw [hset]
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
            (hgrid a₀ ha₀ bx hbxlt 0 hr.pos)
          rw [hx, Finset.sum_singleton]
          have hxmem : x ∈ cube X a₀ bx 0 := by
            rw [hx]
            exact mem_singleton_self x
          obtain ⟨hxX, hxP, hxQ, hxR⟩ := mem_filter.mp hxmem
          rw [hphase x hxX hxP, hxQ, hxR]
          simp
        rw [hgram] at hslice
        exact mul_ne_zero (stdAddChar_ne_zero _)
          (hmixed a ha a' ha' haa c hc c' hc' hcc) hslice
  · -- Δb ≠ 0: 分离 lowQ=0 切片常相位
    have hlowQne : lowQ (0 : Sq p q r) ≠ lowQ d := by
      rw [hlowQ0]
      intro h0
      have hne : (φ t).2.1.val % q ≠ (φ t').2.1.val % q := by
        rw [hφQval, hφQval]
        exact hbb
      exact sub_val_mod_ne_zero hne h0.symm
    have hsliceQ := gram_filter_lowQ hp hq hr hpq hqr hzero
      hlowQne (b := 0) hq.pos
    -- 切片点相位常数形
    have htermQ : ∀ x ∈ X, lowQ x = 0 →
        star (productChar x 0) * productChar x d =
          (ZMod.stdAddChar (((lowP x : ℕ) : ZMod (p ^ 2)) * d.1) *
            (ZMod.stdAddChar (1 : ZMod p)) ^
              (α (lowP x) 0 * (d.1.val % p))) *
          ((ZMod.stdAddChar (1 : ZMod q)) ^
              (j 0 * (d.2.1.val % q)) *
            (ZMod.stdAddChar (((lowR x : ℕ) : ZMod (r ^ 2)) *
                d.2.2) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (β 0 (lowR x) * (d.2.2.val % r)))) := by
      intro x hxX hxQ
      have hxcube : x ∈ cube X (lowP x) 0 (lowR x) :=
        mem_filter.mpr ⟨hxX, rfl, hxQ, rfl⟩
      rw [phase_cube_point rfl hxQ rfl
        (hchar (lowP x) (lowP_lt hp.pos x) 0 hq.pos (lowR x)
          (lowR_lt hr.pos x) x hxcube).1
        (hj 0 hq.pos (lowP x) (lowP_lt hp.pos x) (lowR x)
          (lowR_lt hr.pos x) x hxcube)
        (hchar (lowP x) (lowP_lt hp.pos x) 0 hq.pos (lowR x)
          (lowR_lt hr.pos x) x hxcube).2]
      simp
    by_cases haa : a = a'
    · by_cases hcc : c = c'
      · -- 仅 Δb
        refine hconst_slice _
          ((ZMod.stdAddChar (1 : ZMod q)) ^
            (j 0 * (d.2.1.val % q))) ?_ ?_ ?_ hsliceQ
        · rw [card_filter_lowQ_of_grid hp hq hr hgrid hq.pos]
          simp [hp.pos.ne', hr.pos.ne']
        · exact pow_ne_zero _ (stdAddChar_ne_zero _)
        · intro x hx
          obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx
          rw [htermQ x hxX hxQ]
          have hdP0 : d.1 = 0 := by rw [hdP, ← haa, sub_self]
          have hdR0 : d.2.2 = 0 := by rw [hdR, ← hcc, sub_self]
          rw [hdP0, hdR0]
          simp
      · -- Δb, Δc
        have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
          rw [hlowR0]
          intro h0
          apply cast_sub_val_mod_ne_zero hc hc' hcc
          rw [← hdR]
          exact h0.symm
        have hslice := gram_filter_lowR hp hq hr hpr hqr
          hsliceQ hlowRne (c := 0) hr.pos
        refine hconst_slice _
          ((ZMod.stdAddChar (1 : ZMod q)) ^
              (j 0 * (d.2.1.val % q)) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (β 0 0 * (d.2.2.val % r))) ?_ ?_ ?_ hslice
        · rw [card_filter_lowQ_lowR hgrid hq.pos hr.pos]
          simp [hp.pos.ne']
        · exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
            (pow_ne_zero _ (stdAddChar_ne_zero _))
        · intro x hx
          obtain ⟨hx1, hxR⟩ := mem_filter.mp hx
          obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx1
          rw [htermQ x hxX hxQ, hxR]
          have hdP0 : d.1 = 0 := by rw [hdP, ← haa, sub_self]
          rw [hdP0]
          simp
    · by_cases hcc : c = c'
      · -- Δb, Δa
        have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
          rw [hlowP0]
          intro h0
          apply cast_sub_val_mod_ne_zero ha ha' haa
          rw [← hdP]
          exact h0.symm
        have hslice := gram_filter_lowP hp hq hr hpq hpr
          hsliceQ hlowPne (a := 0) hp.pos
        refine hconst_slice _
          ((ZMod.stdAddChar (1 : ZMod p)) ^
              (α 0 0 * (d.1.val % p)) *
            (ZMod.stdAddChar (1 : ZMod q)) ^
              (j 0 * (d.2.1.val % q))) ?_ ?_ ?_ hslice
        · rw [card_filter_lowQ_lowP hgrid hp.pos hq.pos]
          simp [hr.pos.ne']
        · exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
            (pow_ne_zero _ (stdAddChar_ne_zero _))
        · intro x hx
          obtain ⟨hx1, hxP⟩ := mem_filter.mp hx
          obtain ⟨hxX, hxQ⟩ := mem_filter.mp hx1
          rw [htermQ x hxX hxQ, hxP]
          have hdR0 : d.2.2 = 0 := by rw [hdR, ← hcc, sub_self]
          rw [hdR0]
          simp
      · -- Δa, Δb, Δc: 立方单点
        have hlowPne : lowP (0 : Sq p q r) ≠ lowP d := by
          rw [hlowP0]
          intro h0
          apply cast_sub_val_mod_ne_zero ha ha' haa
          rw [← hdP]
          exact h0.symm
        have hlowRne : lowR (0 : Sq p q r) ≠ lowR d := by
          rw [hlowR0]
          intro h0
          apply cast_sub_val_mod_ne_zero hc hc' hcc
          rw [← hdR]
          exact h0.symm
        have hslice := gram_filter_lowR hp hq hr hpr hqr
          (gram_filter_lowP hp hq hr hpq hpr hsliceQ hlowPne
            (a := 0) hp.pos) hlowRne (c := 0) hr.pos
        have hset : ((X.filter fun x => lowQ x = 0).filter
              fun x => lowP x = 0).filter
              (fun x => lowR x = 0) = cube X 0 0 0 := by
          ext x
          simp only [cube, mem_filter]
          tauto
        rw [hset] at hslice
        refine hconst_slice _
          ((ZMod.stdAddChar (((0 : ℕ) : ZMod (p ^ 2)) * d.1) *
              (ZMod.stdAddChar (1 : ZMod p)) ^
                (α 0 0 * (d.1.val % p))) *
            ((ZMod.stdAddChar (1 : ZMod q)) ^
                (j 0 * (d.2.1.val % q)) *
              (ZMod.stdAddChar (((0 : ℕ) : ZMod (r ^ 2)) * d.2.2) *
                (ZMod.stdAddChar (1 : ZMod r)) ^
                  (β 0 0 * (d.2.2.val % r))))) ?_ ?_ ?_ hslice
        · rw [hgrid 0 hp.pos 0 hq.pos 0 hr.pos]
          exact one_ne_zero
        · exact mul_ne_zero
            (mul_ne_zero (stdAddChar_ne_zero _)
              (pow_ne_zero _ (stdAddChar_ne_zero _)))
            (mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
              (mul_ne_zero (stdAddChar_ne_zero _)
                (pow_ne_zero _ (stdAddChar_ne_zero _))))
        · intro x hx
          obtain ⟨hxX, hxP, hxQ, hxR⟩ := mem_filter.mp hx
          rw [htermQ x hxX hxQ, hxP, hxR]


/-- `ζ_p^{Δ·α₁} = ζ_p^{Δ·α₂}`、`p∤Δ`、`αᵢ<p` ⇒ `α₁=α₂`。 -/
theorem alpha_eq_of_zeta_pow_eq (hp : p.Prime)
    {Δ α₁ α₂ : ℕ} (hΔ : ¬ p ∣ Δ) (hα₁ : α₁ < p) (hα₂ : α₂ < p)
    (h : (ZMod.stdAddChar (1 : ZMod p)) ^ (Δ * α₁) =
      (ZMod.stdAddChar (1 : ZMod p)) ^ (Δ * α₂)) :
    α₁ = α₂ := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p :=
    CoarseChar.prim p
  have hmod : Δ * α₁ ≡ Δ * α₂ [MOD p] := by
    have hord : orderOf (ZMod.stdAddChar (1 : ZMod p)) = p :=
      hprim.eq_orderOf.symm
    have := (hprim.isOfFinOrder hp.pos.ne').pow_eq_pow_iff_modEq.mp h
    rwa [hord] at this
  haveI : Fact p.Prime := ⟨hp⟩
  have hcast : ((Δ * α₁ : ℕ) : ZMod p) = ((Δ * α₂ : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hcast
  have hΔ0 : ((Δ : ℕ) : ZMod p) ≠ 0 := by
    simp only [Ne, ZMod.natCast_eq_zero_iff]
    exact hΔ
  have hα : ((α₁ : ℕ) : ZMod p) = ((α₂ : ℕ) : ZMod p) :=
    mul_left_cancel₀ hΔ0 hcast
  have hmodα : α₁ ≡ α₂ [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hα
  rw [Nat.ModEq, Nat.mod_eq_of_lt hα₁, Nat.mod_eq_of_lt hα₂]
    at hmodα
  exact hmodα

/-- **`k=1` α shear**：`α` 随 `b` 变且
（`β` 常 ∨ `p<q` ∨ `q=2`）⇒ `ψ=id` shear 补集。
`q∤Δa` 系数分离 + 跨素数消去；`q∣Δa` 时 `β` 常
根和 / `q=2` 平方消去。 -/
theorem tilesG_Y_of_k1_alpha
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {α β : ℕ → ℕ → ℕ} {j : ℕ → ℕ}
    (hchar : ∀ a < p, ∀ b < q, ∀ c < r, ∀ x ∈ cube X a b c,
      topP x = α a b ∧ topR x = β b c)
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1)
    (hYcard : Y.card = p * q * r)
    (hαbound : ∀ a < p, ∀ b < q, α a b < p)
    {a₀ b₁ b₂ : ℕ} (ha₀ : a₀ < p) (hb₁ : b₁ < q) (hb₂ : b₂ < q)
    (hαvar : α a₀ b₁ ≠ α a₀ b₂)
    (hcase : (∀ b < q, ∀ b' < q, ∀ c < r, β b c = β b' c) ∨
      p < q ∨ q = 2) :
    SquareMissing.TilesG Y := by
  classical
  apply tilesG_Y_of_k1_shear hp hq hr hpq hpr hqr hs hchar hj
    hgrid hYcard (ψ := id) ha₀
  · -- hsingle
    intro a ha a' ha' haa hz
    simp only [id_eq] at hz
    set Δψ : ℕ := ((a' % q) + q - (a % q)) % q with hΔψdef
    set Δp : ℕ := (a' + p - a) % p with hΔpdef
    have hΔp : ¬ p ∣ Δp := by
      apply not_dvd_of_mod_ne_zero hp.pos
      intro h0
      have hdvd : p ∣ a' + p - a :=
        Nat.dvd_iff_mod_eq_zero.mpr h0
      obtain ⟨m, hm⟩ := hdvd
      have hm2 : m < 2 := by
        by_contra hcon
        push Not at hcon
        have : p * 2 ≤ p * m := Nat.mul_le_mul_left p hcon
        omega
      interval_cases m
      · omega
      · exact haa (by omega)
    by_cases hΔψ : q ∣ Δψ
    · have hΔψ0 : Δψ = 0 :=
        Nat.eq_zero_of_dvd_of_lt hΔψ (Nat.mod_lt _ hq.pos)
      rw [Finset.sum_congr rfl (g := fun b =>
        (ZMod.stdAddChar (1 : ZMod p)) ^ (Δp * α a₀ b))
        (fun b _ => by simp [hΔψ0])] at hz
      exact sum_zeta_pow_ne_zero_finset hp (range q) _
        (by rw [card_range]
            intro hdvd
            exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
              hdvd)) hz
    · have hCeq := coeff_eq_of_prime_sum hq
        ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
        (fun b => (ZMod.stdAddChar (1 : ZMod p)) ^
          (Δp * α a₀ b))
        (fun b _ => zeta_pow_mem_adjoin (dvd_refl p) _)
        Δψ hΔψ (by
          rw [← hz]
          apply Finset.sum_congr rfl
          intro b _
          rw [pow_mul (ZMod.stdAddChar (1 : ZMod q)) Δψ b])
          hb₁ hb₂
      exact hαvar (alpha_eq_of_zeta_pow_eq hp hΔp
        (hαbound a₀ ha₀ b₁ hb₁) (hαbound a₀ ha₀ b₂ hb₂) hCeq)
  · -- hmixed
    intro a ha a' ha' haa c hc c' hc' hcc hz
    simp only [id_eq] at hz
    set Δψ : ℕ := ((a' % q) + q - (a % q)) % q with hΔψdef
    set Δp : ℕ := (a' + p - a) % p with hΔpdef
    set Δr : ℕ := (c' + r - c) % r with hΔrdef
    have hΔp : ¬ p ∣ Δp := by
      apply not_dvd_of_mod_ne_zero hp.pos
      intro h0
      have hdvd : p ∣ a' + p - a :=
        Nat.dvd_iff_mod_eq_zero.mpr h0
      obtain ⟨m, hm⟩ := hdvd
      have hm2 : m < 2 := by
        by_contra hcon
        push Not at hcon
        have : p * 2 ≤ p * m := Nat.mul_le_mul_left p hcon
        omega
      interval_cases m
      · omega
      · exact haa (by omega)
    by_cases hΔψ : q ∣ Δψ
    · have hΔψ0 : Δψ = 0 :=
        Nat.eq_zero_of_dvd_of_lt hΔψ (Nat.mod_lt _ hq.pos)
      rcases hcase with hβconst | hpq' | hq2
      · rw [Finset.sum_congr rfl (g := fun b =>
            (ZMod.stdAddChar (1 : ZMod r)) ^ (Δr * β 0 0) *
              (ZMod.stdAddChar (1 : ZMod p)) ^ (Δp * α a₀ b))
            (fun b hb => by
              have hbq : b < q := mem_range.mp hb
              rw [hβconst b hbq 0 hq.pos 0 hr.pos]
              simp only [hΔψ0, zero_mul, pow_zero, one_mul]
              ring),
          ← Finset.mul_sum] at hz
        exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
          (sum_zeta_pow_ne_zero_finset hp (range q) _
            (by rw [card_range]
                intro hdvd
                exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
                  hdvd))) hz
      · exfalso
        have hΔψne : Δψ ≠ 0 := by
          rw [hΔψdef, Nat.mod_eq_of_lt (ha.trans hpq'),
            Nat.mod_eq_of_lt (ha'.trans hpq')]
          intro h0
          have hdvd : q ∣ a' + q - a :=
            Nat.dvd_iff_mod_eq_zero.mpr h0
          obtain ⟨m, hm⟩ := hdvd
          have hm2 : m < 2 := by
            by_contra hcon
            push Not at hcon
            have : q * 2 ≤ q * m := Nat.mul_le_mul_left q hcon
            omega
          interval_cases m
          · omega
          · exact haa (by omega)
        exact hΔψne hΔψ0
      · -- q = 2 平方消去
        subst hq2
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hz
        simp only [hΔψ0, zero_mul, pow_zero, one_mul] at hz
        have hα01 : α a₀ 0 ≠ α a₀ 1 := by
          have hb₁' : b₁ = 0 ∨ b₁ = 1 := by omega
          have hb₂' : b₂ = 0 ∨ b₂ = 1 := by omega
          rcases hb₁' with rfl | rfl <;> rcases hb₂' with rfl | rfl
          · exact absurd rfl hαvar
          · exact hαvar
          · exact Ne.symm hαvar
          · exact absurd rfl hαvar
        have hsq : ((ZMod.stdAddChar (1 : ZMod p)) ^
                (Δp * α a₀ 0) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ (Δr * β 0 0)) ^ 2 =
            ((ZMod.stdAddChar (1 : ZMod p)) ^
                (Δp * α a₀ 1) *
              (ZMod.stdAddChar (1 : ZMod r)) ^ (Δr * β 1 0)) ^ 2 := by
          have hneg : (ZMod.stdAddChar (1 : ZMod p)) ^
                  (Δp * α a₀ 0) *
                (ZMod.stdAddChar (1 : ZMod r)) ^ (Δr * β 0 0) =
              -((ZMod.stdAddChar (1 : ZMod p)) ^
                  (Δp * α a₀ 1) *
                (ZMod.stdAddChar (1 : ZMod r)) ^ (Δr * β 1 0)) :=
            eq_neg_of_add_eq_zero_left hz
          rw [hneg]
          ring
        have hraise := congrArg (fun z : ℂ => z ^ r) hsq
        have hζr : (ZMod.stdAddChar (1 : ZMod r)) ^ r = 1 := by
          rw [← stdAddChar_natCast_pow]
          simp
        have hr0 : ((ZMod.stdAddChar (1 : ZMod r)) ^
            (Δr * β 0 0)) ^ (2 * r) = 1 := by
          rw [← pow_mul, mul_comm (Δr * β 0 0) (2 * r),
            show 2 * r * (Δr * β 0 0) = r * (2 * (Δr * β 0 0)) by
              ring, pow_mul, hζr, one_pow]
        have hr1 : ((ZMod.stdAddChar (1 : ZMod r)) ^
            (Δr * β 1 0)) ^ (2 * r) = 1 := by
          rw [← pow_mul, mul_comm (Δr * β 1 0) (2 * r),
            show 2 * r * (Δr * β 1 0) = r * (2 * (Δr * β 1 0)) by
              ring, pow_mul, hζr, one_pow]
        rw [← pow_mul, ← pow_mul, mul_pow, mul_pow, hr0, hr1,
          mul_one, mul_one,
          ← pow_mul (ZMod.stdAddChar (1 : ZMod p)) (Δp * α a₀ 0)
            (2 * r),
          ← pow_mul (ZMod.stdAddChar (1 : ZMod p)) (Δp * α a₀ 1)
            (2 * r)] at hraise
        have hΔ : ¬ p ∣ 2 * r * Δp := by
          intro hdvd
          rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · have : p ∣ 2 := h
              have := Nat.le_of_dvd (by norm_num) this
              have hp2 : p ≠ 2 := fun h2 => hpq (by rw [h2])
              omega
            · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
          · exact hΔp h
        have hform : (ZMod.stdAddChar (1 : ZMod p)) ^
              ((2 * r * Δp) * α a₀ 0) =
            (ZMod.stdAddChar (1 : ZMod p)) ^
              ((2 * r * Δp) * α a₀ 1) := by
          rw [show (2 * r * Δp) * α a₀ 0 = Δp * α a₀ 0 * (2 * r) by
              ring,
            show (2 * r * Δp) * α a₀ 1 = Δp * α a₀ 1 * (2 * r) by
              ring]
          exact hraise
        exact hα01 (alpha_eq_of_zeta_pow_eq hp hΔ
          (hαbound a₀ ha₀ 0 (by norm_num))
          (hαbound a₀ ha₀ 1 (by norm_num)) hform)
    · have hCeq := coeff_eq_of_prime_sum hq
        (Nat.coprime_mul_iff_right.mpr
          ⟨(Nat.coprime_primes hq hp).mpr (Ne.symm hpq),
           (Nat.coprime_primes hq hr).mpr hqr⟩)
        (fun b => (ZMod.stdAddChar (1 : ZMod p)) ^
            (Δp * α a₀ b) *
          (ZMod.stdAddChar (1 : ZMod r)) ^ (Δr * β b 0))
        (fun b _ => mul_mem
          (zeta_pow_mem_adjoin (dvd_mul_right p r) _)
          (zeta_pow_mem_adjoin (dvd_mul_left r p) _))
        Δψ hΔψ (by
          rw [← hz]
          apply Finset.sum_congr rfl
          intro b _
          rw [pow_mul (ZMod.stdAddChar (1 : ZMod q)) Δψ b])
          hb₁ hb₂
      have hraise := congrArg (fun z : ℂ => z ^ r) hCeq
      have hζr : (ZMod.stdAddChar (1 : ZMod r)) ^ r = 1 := by
        rw [← stdAddChar_natCast_pow]
        simp
      have hr1 : ((ZMod.stdAddChar (1 : ZMod r)) ^
          (Δr * β b₁ 0)) ^ r = 1 := by
        rw [← pow_mul, mul_comm (Δr * β b₁ 0) r, pow_mul, hζr,
          one_pow]
      have hr2 : ((ZMod.stdAddChar (1 : ZMod r)) ^
          (Δr * β b₂ 0)) ^ r = 1 := by
        rw [← pow_mul, mul_comm (Δr * β b₂ 0) r, pow_mul, hζr,
          one_pow]
      rw [mul_pow, mul_pow, hr1, hr2, mul_one, mul_one,
        ← pow_mul (ZMod.stdAddChar (1 : ZMod p)) (Δp * α a₀ b₁) r,
        ← pow_mul (ZMod.stdAddChar (1 : ZMod p)) (Δp * α a₀ b₂) r]
        at hraise
      have hΔ : ¬ p ∣ r * Δp := by
        intro hdvd
        rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
        · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
        · exact hΔp h
      have hform : (ZMod.stdAddChar (1 : ZMod p)) ^
            ((r * Δp) * α a₀ b₁) =
          (ZMod.stdAddChar (1 : ZMod p)) ^
            ((r * Δp) * α a₀ b₂) := by
        rw [show (r * Δp) * α a₀ b₁ = Δp * α a₀ b₁ * r by ring,
            show (r * Δp) * α a₀ b₂ = Δp * α a₀ b₂ * r by ring]
        exact hraise
      exact hαvar (alpha_eq_of_zeta_pow_eq hp hΔ
        (hαbound a₀ ha₀ b₁ hb₁) (hαbound a₀ ha₀ b₂ hb₂) hform)


/-- **`k=1` β shear**（`swap13` 搬运 α 版）。 -/
theorem tilesG_Y_of_k1_beta
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {α β : ℕ → ℕ → ℕ} {j : ℕ → ℕ}
    (hchar : ∀ a < p, ∀ b < q, ∀ c < r, ∀ x ∈ cube X a b c,
      topP x = α a b ∧ topR x = β b c)
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1)
    (hYcard : Y.card = p * q * r)
    (hβbound : ∀ b < q, ∀ c < r, β b c < r)
    {c₀ b₁ b₂ : ℕ} (hc₀ : c₀ < r) (hb₁ : b₁ < q) (hb₂ : b₂ < q)
    (hβvar : β b₁ c₀ ≠ β b₂ c₀)
    (hcase : (∀ a < p, ∀ b < q, ∀ b' < q, α a b = α a b') ∨
      r < q ∨ q = 2) :
    SquareMissing.TilesG Y := by
  classical
  apply tilesG_of_tilesG_image_swap13
  apply tilesG_Y_of_k1_alpha (p := r) (q := q) (r := p)
    hr hq hp (Ne.symm hqr) (Ne.symm hpr) (Ne.symm hpq)
    (SquareBatch75B10.spectralPair_swap13 hs)
    (α := fun c b => β b c) (β := fun b a => α a b) (j := j)
  · intro a' ha' b hb c' hc' x' hx'
    rw [SquareBatch75B10.cube_swap13] at hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    constructor
    · show topP (SquareBatch75B10.swap13 x) = β b a'
      rw [SquareBatch75B10.topP_swap13]
      exact (hchar c' hc' b hb a' ha' x hx).2
    · show topR (SquareBatch75B10.swap13 x) = α c' b
      rw [SquareBatch75B10.topR_swap13]
      exact (hchar c' hc' b hb a' ha' x hx).1
  · intro b hb a' ha' c' hc' x' hx'
    rw [SquareBatch75B10.cube_swap13] at hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    show topQ (SquareBatch75B10.swap13 x) = j b
    rw [SquareBatch75B10.topQ_swap13]
    exact hj b hb c' hc' a' ha' x hx
  · intro a' ha' b hb c' hc'
    rw [SquareBatch75B10.cube_swap13,
      card_image_of_injective _ SquareBatch75B10.swap13_injective]
    exact hgrid c' hc' b hb a' ha'
  · rw [card_image_of_injective _
      SquareBatch75B10.swap13_injective, hYcard]
    ring
  · intro a' ha' b hb
    exact hβbound b hb a' ha'
  · exact hc₀
  · exact hb₁
  · exact hb₂
  · exact hβvar
  · rcases hcase with hαconst | hrq | hq2
    · left
      intro b hb b' hb' a' ha'
      exact hαconst a' ha' b hb b' hb'
    · right; left; exact hrq
    · right; right; exact hq2

/-- **`k=1` free-low 补集**：两图常 ∨ `max p r > q`
（混合和空 bin 分离）。 -/
theorem tilesG_Y_of_k1_free
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    {α β : ℕ → ℕ → ℕ} {j : ℕ → ℕ}
    (hchar : ∀ a < p, ∀ b < q, ∀ c < r, ∀ x ∈ cube X a b c,
      topP x = α a b ∧ topR x = β b c)
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1)
    (hYcard : Y.card = p * q * r)
    (hαbound : ∀ a < p, ∀ b < q, α a b < p)
    (hβbound : ∀ b < q, ∀ c < r, β b c < r)
    (hcase : ((∀ a < p, ∀ b < q, ∀ b' < q, α a b = α a b') ∧
        (∀ b < q, ∀ b' < q, ∀ c < r, β b c = β b' c)) ∨
      q < p ∨ q < r) :
    SquareMissing.TilesG Y := by
  classical
  apply tilesG_Y_of_k1_shear hp hq hr hpq hpr hqr hs hchar hj
    hgrid hYcard (ψ := fun _ => 0) (a₀ := 0) hp.pos
  · intro a ha a' ha' haa hz
    rw [Finset.sum_congr rfl (g := fun b =>
      (ZMod.stdAddChar (1 : ZMod p)) ^
        ((a' + p - a) % p * α 0 b)) (fun b _ => by simp)] at hz
    exact sum_zeta_pow_ne_zero_finset hp (range q) _
      (by rw [card_range]
          intro hdvd
          exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd))
      hz
  · intro a ha a' ha' haa c hc c' hc' hcc hz
    rw [Finset.sum_congr rfl (g := fun b =>
        (ZMod.stdAddChar (1 : ZMod p)) ^
            ((a' + p - a) % p * α 0 b) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            ((c' + r - c) % r * β b 0)) (fun b _ => by simp)]
      at hz
    have hΔp : ¬ p ∣ (a' + p - a) % p := by
      apply not_dvd_of_mod_ne_zero hp.pos
      intro h0
      have hdvd : p ∣ a' + p - a :=
        Nat.dvd_iff_mod_eq_zero.mpr h0
      obtain ⟨m, hm⟩ := hdvd
      have hm2 : m < 2 := by
        by_contra hcon
        push Not at hcon
        have : p * 2 ≤ p * m := Nat.mul_le_mul_left p hcon
        omega
      interval_cases m
      · omega
      · exact haa (by omega)
    have hΔr : ¬ r ∣ (c' + r - c) % r := by
      apply not_dvd_of_mod_ne_zero hr.pos
      intro h0
      have hdvd : r ∣ c' + r - c :=
        Nat.dvd_iff_mod_eq_zero.mpr h0
      obtain ⟨m, hm⟩ := hdvd
      have hm2 : m < 2 := by
        by_contra hcon
        push Not at hcon
        have : r * 2 ≤ r * m := Nat.mul_le_mul_left r hcon
        omega
      interval_cases m
      · omega
      · exact hcc (by omega)
    rcases hcase with ⟨hαconst, hβconst⟩ | hqp | hqr'
    · rw [Finset.sum_congr rfl (g := fun _ : ℕ =>
          (ZMod.stdAddChar (1 : ZMod p)) ^
              ((a' + p - a) % p * α 0 0) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              ((c' + r - c) % r * β 0 0))
          (fun b hb => by
            have hbq : b < q := mem_range.mp hb
            rw [hαconst 0 hp.pos b hbq 0 hq.pos,
              hβconst b hbq 0 hq.pos 0 hr.pos]),
        Finset.sum_const, card_range, nsmul_eq_mul] at hz
      exact mul_ne_zero (by exact_mod_cast hq.pos.ne')
        (mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero _))
          (pow_ne_zero _ (stdAddChar_ne_zero _))) hz
    · exact mixed_root_sum_ne_zero hq hp hr hpr (Ne.symm hqr) hqp
        (f := fun b => α 0 b) (g := fun b => β b 0)
        (fun b hb => hαbound 0 hp.pos b hb) hΔp hz
    · have hz' : (∑ b ∈ range q,
          (ZMod.stdAddChar (1 : ZMod r)) ^
              ((c' + r - c) % r * β b 0) *
            (ZMod.stdAddChar (1 : ZMod p)) ^
              ((a' + p - a) % p * α 0 b)) = 0 := by
        rw [← hz]
        apply Finset.sum_congr rfl
        intro b _
        rw [mul_comm]
      exact mixed_root_sum_ne_zero hq hr hp (Ne.symm hpr)
        hpq hqr' (f := fun b => β b 0)
        (g := fun b => α 0 b)
        (fun b hb => hβbound b hb 0 hr.pos) hΔr hz'

/-- **`k=1` Y 铺砌全闭合**：product 图 + 变/常二分。 -/
theorem tilesG_Y_of_k1
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (Sq p q r)} (hs : IsSpectralPair X Y)
    (hY : FullLowStar Y)
    (hgrid : ∀ a < p, ∀ b < q, ∀ c < r, (cube X a b c).card = 1)
    (hinj : ∀ b < q, ∃ j₀ < q, ∀ a' < p, ∀ c < r,
      SquareBatch5C.tableW X b j₀ a' c = (cube X a' b c).card)
    {j : ℕ → ℕ}
    (hj : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b)
    (hYcard : Y.card = p * q * r) :
    SquareMissing.TilesG Y := by
  classical
  obtain ⟨α, β, hchar, hαbound, hβbound⟩ :=
    exists_product_graph_k1 hp hq hr hpq hpr hqr hs hY hgrid hinj
  by_cases hαvar : ∃ a₀ < p, ∃ b₁ < q, ∃ b₂ < q,
      α a₀ b₁ ≠ α a₀ b₂
  · obtain ⟨a₀, ha₀, b₁, hb₁, b₂, hb₂, hvar⟩ := hαvar
    by_cases hβvar : ∃ c₀ < r, ∃ b₁ < q, ∃ b₂ < q,
        β b₁ c₀ ≠ β b₂ c₀
    · obtain ⟨c₀, hc₀, b₁', hb₁', b₂', hb₂', hvar'⟩ := hβvar
      by_cases hpq' : p < q
      · exact tilesG_Y_of_k1_alpha hp hq hr hpq hpr hqr hs hchar
          hj hgrid hYcard hαbound ha₀ hb₁ hb₂ hvar
          (Or.inr (Or.inl hpq'))
      · by_cases hrq : r < q
        · exact tilesG_Y_of_k1_beta hp hq hr hpq hpr hqr hs hchar
            hj hgrid hYcard hβbound hc₀ hb₁' hb₂' hvar'
            (Or.inr (Or.inl hrq))
        · apply tilesG_Y_of_k1_free hp hq hr hpq hpr hqr hs
            hchar hj hgrid hYcard hαbound hβbound
          right
          left
          omega
    · have hβconst : ∀ b < q, ∀ b' < q, ∀ c < r,
          β b c = β b' c := by
        intro b hb b' hb' c hc
        by_contra hne
        exact hβvar ⟨c, hc, b, hb, b', hb', hne⟩
      exact tilesG_Y_of_k1_alpha hp hq hr hpq hpr hqr hs hchar
        hj hgrid hYcard hαbound ha₀ hb₁ hb₂ hvar (Or.inl hβconst)
  · have hαconst : ∀ a < p, ∀ b < q, ∀ b' < q,
        α a b = α a b' := by
      intro a ha b hb b' hb'
      by_contra hne
      exact hαvar ⟨a, ha, b, hb, b', hb', hne⟩
    by_cases hβvar : ∃ c₀ < r, ∃ b₁ < q, ∃ b₂ < q,
        β b₁ c₀ ≠ β b₂ c₀
    · obtain ⟨c₀, hc₀, b₁, hb₁, b₂, hb₂, hvar⟩ := hβvar
      exact tilesG_Y_of_k1_beta hp hq hr hpq hpr hqr hs hchar
        hj hgrid hYcard hβbound hc₀ hb₁ hb₂ hvar (Or.inl hαconst)
    · have hβconst : ∀ b < q, ∀ b' < q, ∀ c < r,
          β b c = β b' c := by
        intro b hb b' hb' c hc
        by_contra hne
        exact hβvar ⟨c, hc, b, hb, b', hb', hne⟩
      exact tilesG_Y_of_k1_free hp hq hr hpq hpr hqr hs hchar
        hj hgrid hYcard hαbound hβbound
        (Or.inl ⟨hαconst, hβconst⟩)


/-! ## 8. 主定理组装 -/

/-- **batch76 A2 主定理**：原核心
`GridTiles220InjectiveSmallCore11` 无条件闭合。
四案：`k=1` product 图 + shear/free 补集；
`k=p/r` X 侧 75B4 + Y 显式低位补集；
`2≤k<min p r` 比较器二分（表全同打包 /
mask+palette）矛盾。 -/
theorem gridTiles220InjectiveSmallCore11_76A2 :
    SquareBatch11C.GridTiles220InjectiveSmallCore11 := by
  intro p q r _ _ _ hp hq hr hpq hpr hqr X Y hs hX hY hnoP hnoQ
    hnoR hres k hk0 hgrid hd1 hd2 hd3 hinj hkmin hN hstruct
    hsurjP hsurjR hdata9 hextra
  obtain ⟨hresid, hcases, -⟩ := hdata9
  obtain ⟨-, -, -, -, hjexists, -, -⟩ := hextra
  choose j hj using hjexists
  have hj' : ∀ b < q, ∀ a < p, ∀ c < r, ∀ x ∈ cube X a b c,
      topQ x = j b :=
    fun b hb a ha c hc x hx => (hj b hb).2 a ha c hc x hx
  have hYcard : Y.card = k * (p * q * r) := by
    rw [← hs.card_eq, hN]
  have hj0 : ∃ j₀ : ℕ, ∀ x ∈ X, lowQ x = 0 → topQ x = j₀ :=
    ⟨j 0, fun x hx hxQ => hj' 0 hq.pos (lowP x)
      (lowP_lt hp.pos x) (lowR x) (lowR_lt hr.pos x) x
      (mem_filter.mpr ⟨hx, rfl, hxQ, rfl⟩)⟩
  constructor
  · intro hk1
    subst hk1
    simp only [one_mul] at hYcard
    exact tilesG_Y_of_k1 hp hq hr hpq hpr hqr hs hY hgrid hinj
      hj' hYcard
  · intro hk2
    rcases hcases with h | h | h | ⟨hk2', hkmin'⟩
    · omega
    · subst h
      exact ⟨SquareBatch75B4.tilesG_X_of_grid_inj hgrid hstruct
          (Or.inr (Or.inl rfl)),
        tilesG_Y_of_grid_k_eq_p hp hq hr hpq hpr hqr hs hgrid
          hj0 hYcard⟩
    · subst h
      exact ⟨SquareBatch75B4.tilesG_X_of_grid_inj hgrid hstruct
          (Or.inr (Or.inr rfl)),
        tilesG_Y_of_grid_k_eq_r hp hq hr hpq hpr hqr hs hgrid
          hj0 hYcard⟩
    · exfalso
      have hkp : k < p := lt_of_lt_of_le hkmin' (min_le_left p r)
      have hkr : k < r := lt_of_lt_of_le hkmin' (min_le_right p r)
      exact false_of_intermediate hp hq hr hpq hpr hqr hs hY
        hk2' hkp hkr hgrid hj'
        (fun a b c => ⟨(hstruct a b c).1, (hstruct a b c).2.1⟩)
        (hresid.1 (by omega)).1 (hresid.2.2 (by omega)).1
        hN hYcard

/-- 回归：主定理真调用推出 10C 核心。 -/
theorem regression_core10_76A2 :
    SquareBatch10C.GridTiles220InjectiveSmallCore10 :=
  SquareBatch11C.gridTiles220InjectiveSmallCore10_of_core11
    gridTiles220InjectiveSmallCore11_76A2

/-! ## 残余登记

核心 `GridTiles220InjectiveSmallCore11` 已无条件闭合
（主定理 `gridTiles220InjectiveSmallCore11_76A2`），
无残余、无新 supply Prop、无 sorry/admit/自定义公理。
-/

#check @gridTiles220InjectiveSmallCore11_76A2
#check @tilesG_Y_of_k1
#check @false_of_intermediate
#check @tilesG_Y_of_grid_k_eq_p
#check @tilesG_Y_of_grid_k_eq_r
#print axioms gridTiles220InjectiveSmallCore11_76A2
#print axioms regression_core10_76A2


end PaqBRC.SquareBatch76A2
