module

public import PaqBRC.SquareBatch78B2
public import PaqBRC.SquareBatch78B1
public import PaqBRC.SquareBatch77B1
public import PaqBRC.SquareBatch77B2

@[expose] public section

/-!
# 三平方 batch78 线 B4：hPQ 残余续攻（承接 78B2）

边写边编。序：(1) F-arm 同 τ0；(2) raw 块导出
（QMQ 形，见 §4 注：77B2 `hraw` 逐字形强于实际
几何，改证实际 QMQ + 修正后半）；(3) count/additive；
(6) q<p 镜像。无 sorry/自定义公理/新 supply Prop。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaqBRC.SquareBatch78B4

open Finset
open PaqBRC.SquareBranches

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 相对分圆系数分离 + 匹配矩非零 -/

/-- **素数根系数全等（相对版）**：`ω` 本原 `r` 根
（`r` 素）、系数在 `ℚ(η)`（`η` 本原 `H` 根，
`gcd(r,H)=1`），`∑_{c<r} C c·ω^c = 0` ⇒ 所有
`C c` 相等。`HeightSeparation.equal_top_digit_
coefficients` 的 `D=0` 形。 -/
theorem coeff_eq_of_coprime_root_sum78 {r H : ℕ} [NeZero H]
    (hr : r.Prime) (hcop : Nat.Coprime r H)
    {ω η : ℂ} (hω : IsPrimitiveRoot ω r)
    (hη : IsPrimitiveRoot η H)
    {C : Fin r → IntermediateField.adjoin ℚ ({η} : Set ℂ)}
    (hz : ∑ c : Fin r, (C c : ℂ) * ω ^ c.val = 0)
    (b b' : Fin r) : C b = C b' := by
  classical
  have h := PaqBRC.HeightSeparation.equal_top_digit_coefficients
    r 0 H hr hcop ω η (by simpa using hω) hη
    (fun c : Fin r => ⟨c.val, by simpa using c.isLt⟩) C hz
    0 b.val b'.val
    (by simp) b.isLt b'.isLt
  simp only [pow_zero, one_mul, zero_add] at h
  rw [Finset.sum_eq_single b] at h
  · rw [Finset.sum_eq_single b'] at h
    · simpa using h
    · intro i _ hi
      exact if_neg (fun he => hi (Fin.ext he))
    · simp
  · intro i _ hi
    exact if_neg (fun he => hi (Fin.ext he))
  · simp

/-- **匹配矩非零**（note-221 §2「primitive EF moment
nonzero」）：立方 `C` card `p`、`topP` 像满、`topQ`
单射、`0<s<p`、`0<t<q`、`p<q` ⇒
`μ = ∑_{x∈C} ζ_p^{s·topP x}·star(ζ_q^{t·topQ x}) ≠ 0`。
证：视作本原 `q` 根 `star(ζ_q^t)` 的多项式、系数在
`ℚ(ζ_p)`，系数全等 + 缺槽（`topQ` 像 card `p<q`）
⇒ 全零，与实际项非零矛盾。 -/
theorem matching_moment_ne_zero78 {C : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpq_lt : p < q)
    (hcard : C.card = p)
    (hinjQ : Set.InjOn topQ (↑C : Set (Sq p q r)))
    {s t : ℕ} (hs0 : 0 < s) (hs : s < p)
    (ht0 : 0 < t) (ht : t < q) :
    ∑ x ∈ C, (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
        star ((ZMod.stdAddChar (1 : ZMod q)) ^ (t * topQ x)) ≠
      0 := by
  classical
  intro hz
  -- ω = star(ζ_q^t) 本原 q 根
  have hζq : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q)) q :=
    PaqBRC.CoarseChar.prim q
  have hω : IsPrimitiveRoot
      (star ((ZMod.stdAddChar (1 : ZMod q)) ^ t)) q := by
    have h1 : IsPrimitiveRoot
        ((ZMod.stdAddChar (1 : ZMod q)) ^ t) q :=
      hζq.pow_of_coprime t
        (((hq.coprime_iff_not_dvd).mpr
          (fun hd => absurd (Nat.le_of_dvd ht0 hd)
            (by omega))).symm)
    have hstar : star ((ZMod.stdAddChar (1 : ZMod q)) ^ t) =
        ((ZMod.stdAddChar (1 : ZMod q)) ^ t)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        have h := star_stdAddChar_mul_self ((t : ℕ) : ZMod q)
        rwa [stdAddChar_natCast_pow] at h)
    rw [hstar]
    exact h1.inv
  -- 系数 c x ∈ ℚ(ζ_p)
  set c : C → IntermediateField.adjoin ℚ
      ({ZMod.stdAddChar (1 : ZMod p)} : Set ℂ) := fun x =>
    ⟨(ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x.val), by
      rw [← stdAddChar_natCast_pow]
      exact PaqBRC.CoarseChar.memField (dvd_refl p) _⟩ with hc
  have hz' : ∑ x : C, (c x : ℂ) *
        (star ((ZMod.stdAddChar (1 : ZMod q)) ^ t)) ^
          topQ x.val = 0 := by
    calc ∑ x : C, (c x : ℂ) *
            (star ((ZMod.stdAddChar (1 : ZMod q)) ^ t)) ^
              topQ x.val
        = ∑ x : C, (fun y =>
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP y) *
              star ((ZMod.stdAddChar (1 : ZMod q)) ^
                (t * topQ y))) x.val := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [hc]
          rw [← star_pow, ← pow_mul]
      _ = ∑ x ∈ C, (ZMod.stdAddChar (1 : ZMod p)) ^
              (s * topP x) *
            star ((ZMod.stdAddChar (1 : ZMod q)) ^
              (t * topQ x)) :=
          Finset.sum_coe_sort C (fun y =>
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP y) *
              star ((ZMod.stdAddChar (1 : ZMod q)) ^
                (t * topQ y)))
      _ = 0 := hz
  have heq := PaqBRC.HeightSeparation.equal_top_digit_coefficients
    q 0 p hq ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
    _ _ (by simpa using hω) (PaqBRC.CoarseChar.prim p)
    (fun x : C => ⟨topQ x.val, by
      simpa using topQ_lt hq.pos x.val⟩) c hz'
  -- 取 x0 ∈ C 与缺槽 b' ∉ topQ 像
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos, hcard]; exact hp.pos
  obtain ⟨x0, hx0⟩ := hCne
  have himg_card : (C.image topQ).card = p := by
    rw [Finset.card_image_of_injOn hinjQ, hcard]
  obtain ⟨b', hb'lt, hb'⟩ : ∃ b' : ℕ, b' < q ∧
      b' ∉ C.image topQ := by
    by_contra h
    push_neg at h
    have : Finset.range q ⊆ C.image topQ := fun b hb =>
      h b (Finset.mem_range.mp hb)
    have := Finset.card_le_card this
    rw [Finset.card_range, himg_card] at this
    omega
  have h := heq 0 (topQ x0) b' (by simp)
    (topQ_lt hq.pos x0) hb'lt
  simp only [pow_zero, one_mul, zero_add] at h
  -- 左边 = c ⟨x0,hx0⟩，右边 = 0
  have hleft : (∑ x : C, if topQ x.val = topQ x0
      then c x else 0) = c ⟨x0, hx0⟩ := by
    rw [Finset.sum_eq_single ⟨x0, hx0⟩]
    · simp
    · intro x _ hx
      apply if_neg
      intro he
      apply hx
      apply Subtype.ext
      exact hinjQ x.property hx0 he
    · simp
  have hright : (∑ x : C, if topQ x.val = b'
      then c x else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    intro he
    exact hb' (Finset.mem_image.mpr ⟨x.val, x.property, he⟩)
  rw [hleft, hright] at h
  have hne : (c ⟨x0, hx0⟩ : ℂ) ≠ 0 := by
    simp only [hc]
    exact pow_ne_zero _ (stdAddChar_ne_zero _)
  exact hne (by rw [h]; simp)

/-! ## §2 mode 线向量：`Q_P` 定点 + armQ 正交方程 -/

/-- **`modeCoeff` 在共同 `τ0` 下的显式值**：
`armP_s` 全部 `topR = τ0`、card `a₀`、迹
`m·(p·a₀) = N` ⇒ `modeCoeff s c' c =
(1/m)·(ζ_r^{c'}·star ζ_r^c)^{τ0}`。 -/
theorem modeCoeff_of_common_topR78 {X Y : Finset (Sq p q r)}
    {s c' c τ0 a0 m : ℕ}
    (hτ0 : ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0)
    (hcard : (SquareBatch77B1.armPs Y s).card = a0)
    (hm : 0 < m) (ha0 : 0 < a0)
    (htrace : m * (p * a0) = X.card) :
    SquareBatch77B1.modeCoeff X Y s c' c =
      (1 / m : ℂ) * ((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
        star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^ τ0 := by
  unfold SquareBatch77B1.modeCoeff
  rw [Finset.sum_congr rfl (g := fun _ =>
      ((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
        star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^ τ0)
    (fun y hy => by rw [hτ0 y hy]),
    Finset.sum_const, hcard, nsmul_eq_mul]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN : (X.card : ℂ) ≠ 0 := by
    have : 0 < X.card := by
      rw [← htrace]
      exact Nat.mul_pos hm (Nat.mul_pos (NeZero.pos p) ha0)
    exact_mod_cast this.ne'
  have htr : (m : ℂ) * (p * a0) = X.card := by
    exact_mod_cast htrace
  field_simp
  linear_combination
    (((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
      star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^ τ0) * htr

/-- **线 mode 向量被 `Q_P` 固定**（nonfull `d=1`）：
`v = ∑_{c∈line} ζ_r^{c·τ0}·u_{abc}`，`x ∈ X` 时
`proj X (absP Y cP) v x = v x`。线内用
`proj_armPs_modeVec_line` + §2 系数值（`m` 项各
`1/m`），线外用 off-line 消失。 -/
theorem proj_absP_lineVec_eq78 {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : SquareBatch62B4.CenterAbsorption Y cP cQ cR)
    (hcP0 : cP.card = 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (hplanar : ∀ a b c : ℕ, ∀ u ∈ cube X a b c,
      ∀ v ∈ cube X a b c, u ≠ v → topQ u ≠ topQ v)
    (hcube_card : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).card = p)
    (hcube_img : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      (cube X a b c).image topP = Finset.range p)
    (hpq_lt : p < q)
    {a b s τ0 a0 : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (ha0 : 0 < a0)
    (hline : (SquareBatch77B1.lineLabels X a b).Nonempty)
    (hτ0 : ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0)
    (hcard_armPs : (SquareBatch77B1.armPs Y s).card = a0)
    (htrace : (SquareBatch77B1.lineLabels X a b).card *
      (p * a0) = X.card)
    {x : Sq p q r} (hxX : x ∈ X) :
    SquareBatch2B.proj X (SquareBatch62B4.absP Y cP)
        (fun z => ∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch77B1.modeVec X a b c s z) x =
      ∑ c ∈ SquareBatch77B1.lineLabels X a b,
        (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
          SquareBatch77B1.modeVec X a b c s x := by
  classical
  set m := (SquareBatch77B1.lineLabels X a b).card with hm
  have hmpos : 0 < m := Finset.card_pos.mpr hline
  have hcube_ne : ∀ c ∈ SquareBatch77B1.lineLabels X a b,
      (cube X a b c).Nonempty := by
    intro c hc
    simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
      Finset.mem_range] at hc
    exact hc.2
  rw [SquareBatch77B1.proj_sum_vec]
  by_cases hline_x : lowP x = a ∧ lowQ x = b
  · -- 线内：x ∈ cube (a,b,lowR x)
    set c' := lowR x with hc'
    have hc'_mem : c' ∈ SquareBatch77B1.lineLabels X a b := by
      simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
        Finset.mem_range]
      exact ⟨lowR_lt hr.pos x, x, by
        simp only [cube, Finset.mem_filter]
        exact ⟨hxX, hline_x.1, hline_x.2, rfl⟩⟩
    have hx_cube : x ∈ cube X a b c' := by
      simp only [cube, Finset.mem_filter]
      exact ⟨hxX, hline_x.1, hline_x.2, rfl⟩
    have hterm : ∀ c ∈ SquareBatch77B1.lineLabels X a b,
        (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
          SquareBatch2B.proj X (SquareBatch62B4.absP Y cP)
            (SquareBatch77B1.modeVec X a b c s) x =
        (1 / m : ℂ) * ((ZMod.stdAddChar (1 : ZMod r)) ^
            (c' * τ0) *
          SquareBatch77B1.modeVec X a b c' s x) := by
      intro c hc
      rw [SquareBatch77B1.proj_absP_modeVec_eq hp hcP0 hs0
        hs_lt (hcube_img a b c (hcube_ne c hc))
        (hcube_card a b c (hcube_ne c hc)) x,
        SquareBatch77B1.proj_armPs_modeVec_line hp
          (hcube_card a b c (hcube_ne c hc)) hx_cube,
        modeCoeff_of_common_topR78 hτ0 hcard_armPs hmpos ha0
          htrace]
      have hcancel : (ZMod.stdAddChar (1 : ZMod r)) ^
            (c * τ0) *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0)) =
          1 := by
        rw [mul_comm]
        have h := star_stdAddChar_mul_self
          (((c * τ0 : ℕ)) : ZMod r)
        rwa [stdAddChar_natCast_pow] at h
      rw [mul_pow, ← star_pow, ← pow_mul, ← pow_mul]
      linear_combination
        (1 / m * ((ZMod.stdAddChar (1 : ZMod r)) ^ (c' * τ0) *
          SquareBatch77B1.modeVec X a b c' s x)) * hcancel
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hm,
      nsmul_eq_mul]
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
    rw [Finset.sum_eq_single c']
    · rw [← hm]
      field_simp
    · intro c _ hc
      have hnot : x ∉ cube X a b c := by
        intro hx'
        obtain ⟨-, -, -, hR⟩ :=
          SquareBatch62B4.lows_of_mem_cube hx'
        exact hc hR.symm
      have hmv : SquareBatch77B1.modeVec X a b c s x = 0 := by
        unfold SquareBatch77B1.modeVec
        rw [if_neg hnot]
      simp [hmv]
    · intro h; exact absurd hc'_mem h
  · -- 线外：逐项零
    have hL : (∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch2B.proj X (SquareBatch62B4.absP Y cP)
              (SquareBatch77B1.modeVec X a b c s) x) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [SquareBatch77B1.proj_absP_modeVec_eq hp hcP0 hs0
        hs_lt (hcube_img a b c (hcube_ne c hc))
        (hcube_card a b c (hcube_ne c hc)) x,
        SquareBatch77B1.proj_armPs_modeVec_off_line hp hq hr
          hpq hpr hqr hs hY habs hcP0 huni1 harmQ ha1
          hplanar hcube_card hpq_lt hs0 hs_lt
          (hcube_img a b c (hcube_ne c hc))
          (hcube_card a b c (hcube_ne c hc)) hxX hline_x,
        mul_zero]
    have hR : (∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch77B1.modeVec X a b c s x) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hnot : x ∉ cube X a b c := by
        intro hx'
        obtain ⟨-, hP, hQ, -⟩ :=
          SquareBatch62B4.lows_of_mem_cube hx'
        exact hline_x ⟨hP, hQ⟩
      have hmv : SquareBatch77B1.modeVec X a b c s x = 0 := by
        unfold SquareBatch77B1.modeVec
        rw [if_neg hnot]
      simp [hmv]
    rw [hL, hR]

/-- **armQ 列与线 mode 向量正交**：`v` 被 `Q_P` 固定
（§2）+ 谱正交（`armQ` 列 ⊥ `absP=armP` 列，`cP=∅`）
⇒ `∑_{x∈X} star(χ_x(y_F))·v(x) = 0`。 -/
theorem inner_armQ_lineVec_eq_zero78 {X Y cP : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hcP0 : cP.card = 0)
    {a b s τ0 : ℕ} {yF : Sq p q r} (hyF : yF ∈ armQ Y)
    (hfixed : ∀ x ∈ X,
      SquareBatch2B.proj X (SquareBatch62B4.absP Y cP)
          (fun z => ∑ c ∈ SquareBatch77B1.lineLabels X a b,
            (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
              SquareBatch77B1.modeVec X a b c s z) x =
        ∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch77B1.modeVec X a b c s x) :
    ∑ x ∈ X, star (productChar x yF) *
        (∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch77B1.modeVec X a b c s x) = 0 := by
  classical
  have hcP : cP = ∅ := Finset.card_eq_zero.mp hcP0
  have habsP : SquareBatch62B4.absP Y cP = armP Y := by
    unfold SquareBatch62B4.absP
    rw [hcP, Finset.union_empty]
  have hyFY : yF ∈ Y := SquareBatch62B4.armQ_subset hyF
  have htF : lowQ yF ≠ 0 := by
    simp only [armQ, Finset.mem_filter] at hyF
    exact hyF.2.2.2
  have hgram : ∀ y' ∈ SquareBatch62B4.absP Y cP,
      ∑ x ∈ X, star (productChar x yF) * productChar x y' =
        0 := by
    intro y' hy'
    rw [habsP] at hy'
    have hy'Y : y' ∈ Y := SquareBatch62B4.armP_subset hy'
    have hlowQ : lowQ y' = 0 := by
      simp only [armP, Finset.mem_filter] at hy'
      exact hy'.2.1
    have hne : yF ≠ y' := fun he =>
      htF (by rw [he]; exact hlowQ)
    have h := hs.orthogonal yF hyFY y' hy'Y hne
    exact h
  have hexp : ∑ x ∈ X, star (productChar x yF) *
        (∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch77B1.modeVec X a b c s x) =
      ∑ x ∈ X, ∑ y' ∈ SquareBatch62B4.absP Y cP,
        (X.card : ℂ)⁻¹ *
          ((∑ x' ∈ X, star (productChar x' y') *
            (∑ c ∈ SquareBatch77B1.lineLabels X a b,
              (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
                SquareBatch77B1.modeVec X a b c s x')) *
          (star (productChar x yF) * productChar x y')) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← hfixed x hx, SquareBatch2B.proj_eq, ← mul_assoc,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y' _
    ring
  rw [hexp, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y' hy'
  rw [← Finset.mul_sum, ← Finset.mul_sum, hgram y' hy',
    mul_zero, mul_zero]

/-- **相对本原相位分解**（root D / note-221 §2）：
`x ∈ cube(a,b,c)`、`y_F ∈ armQ` 时
`star(χ_x(y_F))·ζ_p^{s·topP x}` = 非零常数 ·
`star(ζ_r^{c·topR y_F})` · 匹配矩项
`ζ_p^{s·topP x}·star(ζ_q^{lowQ y_F·topQ x})`。 -/
theorem star_productChar_armQ_cube78 {X Y : Finset (Sq p q r)}
    {a b c s : ℕ} {x yF : Sq p q r}
    (hx : x ∈ cube X a b c) (hyF : yF ∈ armQ Y) :
    star (productChar x yF) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) =
      (star ((ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP yF)) *
        star (ZMod.stdAddChar
          (((b * lowQ yF : ℕ)) : ZMod (q ^ 2))) *
        star ((ZMod.stdAddChar (1 : ZMod q)) ^
          (b * topQ yF))) *
      (star ((ZMod.stdAddChar (1 : ZMod r)) ^ (c * topR yF)) *
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
          star ((ZMod.stdAddChar (1 : ZMod q)) ^
            (lowQ yF * topQ x)))) := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx
  simp only [armQ, Finset.mem_filter] at hyF
  obtain ⟨-, hyP, hyR, -⟩ := hyF
  have hA : ZMod.stdAddChar (x.1 * yF.1) =
      (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP yF) := by
    rw [SquareBatch77B1.stdAddChar_mul_digits]
    simp only [lowP, topP] at hxP hyP ⊢
    rw [hxP, hyP]
    simp
  have hB : ZMod.stdAddChar (x.2.1 * yF.2.1) =
      ZMod.stdAddChar (((b * lowQ yF : ℕ)) : ZMod (q ^ 2)) *
        (ZMod.stdAddChar (1 : ZMod q)) ^
          (b * topQ yF + topQ x * lowQ yF) := by
    rw [SquareBatch77B1.stdAddChar_mul_digits]
    simp only [lowQ, topQ] at hxQ ⊢
    rw [hxQ]
  have hC : ZMod.stdAddChar (x.2.2 * yF.2.2) =
      (ZMod.stdAddChar (1 : ZMod r)) ^ (c * topR yF) := by
    rw [SquareBatch77B1.stdAddChar_mul_digits]
    simp only [lowR, topR] at hxR hyR ⊢
    rw [hxR, hyR]
    simp
  unfold productChar
  rw [star_mul, star_mul, hA, hB, hC, pow_add, star_mul,
    star_mul, mul_comm (topQ x) (lowQ yF)]
  ring

/-- **线矩方程**：正交 + 相位分解 ⇒
`∑_{c∈line} ξ^c·μ_c = 0`，其中
`ξ = ζ_r^{τ0}·star(ζ_r^{topR y_F})`、
`μ_c` 为立方 `(a,b,c)` 的匹配矩。 -/
theorem line_moment_sum_eq_zero78 {X Y cP : Finset (Sq p q r)}
    (hs : IsSpectralPair X Y) (hcP0 : cP.card = 0)
    {a b s τ0 : ℕ} {yF : Sq p q r} (hyF : yF ∈ armQ Y)
    (hfixed : ∀ x ∈ X,
      SquareBatch2B.proj X (SquareBatch62B4.absP Y cP)
          (fun z => ∑ c ∈ SquareBatch77B1.lineLabels X a b,
            (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
              SquareBatch77B1.modeVec X a b c s z) x =
        ∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch77B1.modeVec X a b c s x) :
    ∑ c ∈ SquareBatch77B1.lineLabels X a b,
        ((ZMod.stdAddChar (1 : ZMod r)) ^ τ0 *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            topR yF)) ^ c *
        (∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
            star ((ZMod.stdAddChar (1 : ZMod q)) ^
              (lowQ yF * topQ x))) = 0 := by
  classical
  set K0 : ℂ := star ((ZMod.stdAddChar (1 : ZMod p)) ^
        (a * topP yF)) *
      star (ZMod.stdAddChar
        (((b * lowQ yF : ℕ)) : ZMod (q ^ 2))) *
      star ((ZMod.stdAddChar (1 : ZMod q)) ^
        (b * topQ yF)) with hK0
  have hK0ne : K0 ≠ 0 := by
    rw [hK0]
    apply mul_ne_zero (mul_ne_zero _ _) _
    · exact star_ne_zero.mpr (pow_ne_zero _
        (stdAddChar_ne_zero _))
    · exact star_ne_zero.mpr (stdAddChar_ne_zero _)
    · exact star_ne_zero.mpr (pow_ne_zero _
        (stdAddChar_ne_zero _))
  have hinner := inner_armQ_lineVec_eq_zero78 hs hcP0 hyF
    hfixed
  have hexpand : ∑ x ∈ X, star (productChar x yF) *
        (∑ c ∈ SquareBatch77B1.lineLabels X a b,
          (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
            SquareBatch77B1.modeVec X a b c s x) =
      K0 * ∑ c ∈ SquareBatch77B1.lineLabels X a b,
        ((ZMod.stdAddChar (1 : ZMod r)) ^ τ0 *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            topR yF)) ^ c *
        (∑ x ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
            star ((ZMod.stdAddChar (1 : ZMod q)) ^
              (lowQ yF * topQ x))) := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ X, star (productChar x yF) *
            (∑ c ∈ SquareBatch77B1.lineLabels X a b,
              (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
                SquareBatch77B1.modeVec X a b c s x)
        = ∑ c ∈ SquareBatch77B1.lineLabels X a b,
            ∑ x ∈ X, (ZMod.stdAddChar (1 : ZMod r)) ^
                (c * τ0) *
              (star (productChar x yF) *
                SquareBatch77B1.modeVec X a b c s x) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
      _ = ∑ c ∈ SquareBatch77B1.lineLabels X a b,
            K0 * (((ZMod.stdAddChar (1 : ZMod r)) ^ τ0 *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^
                topR yF)) ^ c *
            (∑ x ∈ cube X a b c,
              (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
                star ((ZMod.stdAddChar (1 : ZMod q)) ^
                  (lowQ yF * topQ x)))) := by
          apply Finset.sum_congr rfl
          intro c _
          have hcube_sum : ∑ x ∈ X,
                (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
                  (star (productChar x yF) *
                    SquareBatch77B1.modeVec X a b c s x) =
              (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
                ∑ x ∈ cube X a b c,
                  star (productChar x yF) *
                    (ZMod.stdAddChar (1 : ZMod p)) ^
                      (s * topP x) := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.filter_subset _ _)
              (s₁ := cube X a b c)
              (fun x _ hxC => by
                unfold SquareBatch77B1.modeVec
                simp [hxC])]
            apply Finset.sum_congr rfl
            intro x hx
            unfold SquareBatch77B1.modeVec
            rw [if_pos hx]
          rw [hcube_sum]
          have hphase : ∑ x ∈ cube X a b c,
                star (productChar x yF) *
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                    (s * topP x) =
              K0 * (star ((ZMod.stdAddChar (1 : ZMod r)) ^
                  (c * topR yF)) *
                ∑ x ∈ cube X a b c,
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                      (s * topP x) *
                    star ((ZMod.stdAddChar (1 : ZMod q)) ^
                      (lowQ yF * topQ x))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            rw [star_productChar_armQ_cube78 hx hyF]
          rw [hphase, mul_pow, ← star_pow, ← pow_mul,
            ← pow_mul, mul_comm τ0 c, mul_comm (topR yF) c]
          ring
  rw [hexpand] at hinner
  exact (mul_eq_zero.mp hinner).resolve_left hK0ne

/-! ## §3 item1：F-arm 同 `τ0`（nonfull） -/

/-- **F-arm 同 τ0**（78B2 残余 1，note-221 §2）：
PQ 支 `p<q`、nonfull（某真线长 `< r`）⇒ 每非中心
`s` 的 `armP_s` 共同 exact R-top `τ0` 也是全部
`armQ Y` 的共同 exact R-top。证：相对本原方程
（§2 线矩方程）+ 相对分圆系数全等（§1，系数在
`ℚ(ζ_{pq})`）+ 缺槽 + 匹配矩非零。 -/
theorem pq_nonfull_armQ_same_topR78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hmr : ∃ a b, (SquareBatch77B1.lineLabels X a b).Nonempty ∧
      (SquareBatch77B1.lineLabels X a b).card < r) :
    ∀ s, 0 < s → s < p → ∃ τ0 : ℕ, τ0 < r ∧
      (∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
      ∀ y ∈ armQ Y, topR y = τ0 := by
  classical
  obtain ⟨a, b, hline, hcard_lt⟩ := hmr
  obtain ⟨cP, cQ, cR, habs, hmask, hbranch⟩ :=
    SquareBatch75B6.oneType_pq_geometry75 hhyps h01 hstruct
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨huni0, huni1, -, harmQ, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  rcases hbranch with ⟨-, hcP0, hcube, -⟩ | ⟨hqp, -, -, -⟩
  · obtain ⟨a', b', m, d, -, hd_eq, hmpos, hdlt, hdich,
      hline_const, hd_all, htrace_int⟩ :=
      SquareBatch78B2.selector_pq_actual hhyps' h01 hstruct
        hpq_lt
    have hline_card : (SquareBatch77B1.lineLabels X a b).card
        = m := hline_const a b hline
    have hmr' : m < r := by rw [← hline_card]; exact hcard_lt
    have hd1 : d = 1 := by
      rcases hdich with h | h
      · omega
      · exact h
    obtain ⟨htrace, -⟩ := htrace_int hd1
    have htrace_line : (SquareBatch77B1.lineLabels X a b).card *
        (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) =
        X.card := by rw [hline_card]; exact htrace
    intro s hs0 hs_lt
    have hdOf1 : SquareBatch77B1.dOf Y s = 1 := by
      rw [hd_all s hs0 hs_lt]; exact hd1
    have hcard_armPs : (SquareBatch77B1.armPs Y s).card =
        SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
      SquareBatch77B1.armPs_card_eq_aCount huni0 hs0 hs_lt
    have hne_armPs : (SquareBatch77B1.armPs Y s).Nonempty := by
      rw [← Finset.card_pos, hcard_armPs]; exact ha0
    obtain ⟨τ0, hτ0lt, hτ0⟩ :=
      SquareBatch78B2.common_topR_of_dOf_eq_one hdOf1
        hne_armPs
    refine ⟨τ0, hτ0lt, hτ0, fun yF hyF => ?_⟩
    by_contra hne_top
    -- 线 mode 向量固定
    have hfixed : ∀ x ∈ X,
        SquareBatch2B.proj X (SquareBatch62B4.absP Y cP)
            (fun z => ∑ c ∈ SquareBatch77B1.lineLabels X a b,
              (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
                SquareBatch77B1.modeVec X a b c s z) x =
          ∑ c ∈ SquareBatch77B1.lineLabels X a b,
            (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
              SquareBatch77B1.modeVec X a b c s x :=
      fun x hxX => proj_absP_lineVec_eq78 hp hq hr hpq hpr
        hqr hs hY habs hcP0 huni1 harmQ ha1
        (fun a b c u hu v hv hne =>
          ((hstruct a b c).1 u hu v hv hne).2.1)
        (fun a b c hne => (hcube a b c hne).1)
        (fun a b c hne => (hcube a b c hne).2)
        hpq_lt hs0 hs_lt ha0 hline hτ0 hcard_armPs
        htrace_line hxX
    have hmoment := line_moment_sum_eq_zero78 hs hcP0 hyF
      hfixed
    -- ξ 本原 r 根
    set ξ : ℂ := (ZMod.stdAddChar (1 : ZMod r)) ^ τ0 *
      star ((ZMod.stdAddChar (1 : ZMod r)) ^ topR yF) with hξ
    have hτFlt : topR yF < r := SquareBatch77B1.topR_lt yF
    have hξprim : IsPrimitiveRoot ξ r := by
      have hc_ne : ((τ0 : ℕ) : ZMod r) -
          ((topR yF : ℕ) : ZMod r) ≠ 0 := by
        intro h
        apply hne_top
        have h2 : ((τ0 : ℕ) : ZMod r) =
            ((topR yF : ℕ) : ZMod r) := sub_eq_zero.mp h
        have h3 := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt hτ0lt,
          ZMod.val_natCast_of_lt hτFlt] at h3
        exact h3.symm
      have hξ_eq : ξ = ZMod.stdAddChar
          (((τ0 : ℕ) : ZMod r) - ((topR yF : ℕ) : ZMod r)) := by
        have hstar : star ((ZMod.stdAddChar (1 : ZMod r)) ^
              topR yF) =
            ZMod.stdAddChar (-((topR yF : ℕ) : ZMod r)) := by
          rw [← stdAddChar_natCast_pow, Complex.star_def,
            ← AddChar.map_neg_eq_conj]
        have hζ1 : (ZMod.stdAddChar (1 : ZMod r)) ^ τ0 =
            ZMod.stdAddChar ((τ0 : ℕ) : ZMod r) := by
          rw [← stdAddChar_natCast_pow]
        rw [hξ, hstar, hζ1, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [hξ_eq]
      set cc := ((τ0 : ℕ) : ZMod r) -
        ((topR yF : ℕ) : ZMod r) with hcc
      have hval : ZMod.stdAddChar cc =
          (ZMod.stdAddChar (1 : ZMod r)) ^ cc.val := by
        conv_lhs => rw [← ZMod.natCast_zmod_val cc]
        rw [stdAddChar_natCast_pow]
      rw [hval]
      apply IsPrimitiveRoot.pow_of_coprime
        (PaqBRC.CoarseChar.prim r)
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hr).mpr
      intro hdvd
      have hlt : cc.val < r := ZMod.val_lt cc
      have hpos : 0 < cc.val := ZMod.val_pos.mpr hc_ne
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    -- μ_c ∈ ℚ(ζ_{pq})，扩到 Fin r
    set μ : ℕ → ℂ := fun c =>
      ∑ x ∈ cube X a b c,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
          star ((ZMod.stdAddChar (1 : ZMod q)) ^
            (lowQ yF * topQ x)) with hμ
    have hμ_mem : ∀ c, μ c ∈ IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * q))} : Set ℂ) := by
      intro c
      apply sum_mem
      intro x _
      apply mul_mem
      · rw [← stdAddChar_natCast_pow]
        exact PaqBRC.CoarseChar.memField (dvd_mul_right p q) _
      · have hstar : star ((ZMod.stdAddChar (1 : ZMod q)) ^
              (lowQ yF * topQ x)) =
            ZMod.stdAddChar
              (-(((lowQ yF * topQ x : ℕ)) : ZMod q)) := by
          rw [← stdAddChar_natCast_pow, Complex.star_def,
            ← AddChar.map_neg_eq_conj]
        rw [hstar]
        exact PaqBRC.CoarseChar.memField (dvd_mul_left q p) _
    set C : Fin r → IntermediateField.adjoin ℚ
        ({ZMod.stdAddChar (1 : ZMod (p * q))} : Set ℂ) :=
      fun c => if hc : c.val ∈
          SquareBatch77B1.lineLabels X a b
        then ⟨μ c.val, hμ_mem c.val⟩ else 0 with hC
    have hCsum : ∑ c : Fin r, (C c : ℂ) * ξ ^ c.val = 0 := by
      have hform : ∑ c : Fin r, (C c : ℂ) * ξ ^ c.val =
          ∑ c : Fin r, (fun k =>
            (if k ∈ SquareBatch77B1.lineLabels X a b
              then μ k else 0) * ξ ^ k) c.val := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hcl : c.val ∈
            SquareBatch77B1.lineLabels X a b
        · simp [hC, hcl]
        · simp [hC, hcl]
      rw [hform]
      change ∑ c : Fin r,
          (if c.val ∈ SquareBatch77B1.lineLabels X a b
            then μ c.val else 0) * ξ ^ c.val = 0
      rw [Fin.sum_univ_eq_sum_range
        (fun k => (if k ∈ SquareBatch77B1.lineLabels X a b
          then μ k else 0) * ξ ^ k) r,
        ← Finset.sum_subset
          (s₁ := SquareBatch77B1.lineLabels X a b)
          (s₂ := Finset.range r)
          (fun c hc => by
            simp only [SquareBatch77B1.lineLabels,
              Finset.mem_filter, Finset.mem_range] at hc
            exact Finset.mem_range.mpr hc.1)
          (fun c _ hc => by simp [hc]),
        ← hmoment]
      apply Finset.sum_congr rfl
      intro c hc
      simp [hc, hμ, mul_comm]
    have hcop : Nat.Coprime r (p * q) :=
      Nat.Coprime.mul_right
        ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
        ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr))
    have hCeq := coeff_eq_of_coprime_root_sum78 hr hcop
      hξprim (PaqBRC.CoarseChar.prim (p * q)) hCsum
    -- 缺槽
    obtain ⟨c0, hc0lt, hc0⟩ : ∃ c0 : ℕ, c0 < r ∧
        c0 ∉ SquareBatch77B1.lineLabels X a b := by
      by_contra h
      push_neg at h
      have hsub : Finset.range r ⊆
          SquareBatch77B1.lineLabels X a b := fun c hc =>
        h c (Finset.mem_range.mp hc)
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    obtain ⟨c1, hc1⟩ := hline
    have hμ0 : μ c1 = 0 := by
      have h := hCeq ⟨c1, by
        simp only [SquareBatch77B1.lineLabels,
          Finset.mem_filter, Finset.mem_range] at hc1
        exact hc1.1⟩ ⟨c0, hc0lt⟩
      simp only [hC, hc1, hc0, dif_pos, dif_neg] at h
      have h2 := congrArg
        (IntermediateField.adjoin ℚ
          ({ZMod.stdAddChar (1 : ZMod (p * q))} : Set ℂ)).val h
      simpa using h2
    -- 与匹配矩非零矛盾
    have hcube_ne : (cube X a b c1).Nonempty := by
      simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
        Finset.mem_range] at hc1
      exact hc1.2
    have htF : 0 < lowQ yF := by
      simp only [armQ, Finset.mem_filter] at hyF
      exact Nat.pos_of_ne_zero hyF.2.2.2
    exact matching_moment_ne_zero78 hp hq hpq hpq_lt
      ((hcube a b c1 hcube_ne).1)
      (fun u hu v hv he => by
        by_contra hne
        exact ((hstruct a b c1).1 u hu v hv hne).2.1 he)
      hs0 hs_lt htF (lowQ_lt hq.pos yF) hμ0
  · omega

/-- **共同 τ0**（item1 推论）：nonfull 时存在单一
`τ0`，全部 `armP_s`（所有非中心 `s`）与全部
`armQ Y` 的 exact R-top 皆 `τ0`。 -/
theorem pq_nonfull_common_topR78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hmr : ∃ a b, (SquareBatch77B1.lineLabels X a b).Nonempty ∧
      (SquareBatch77B1.lineLabels X a b).card < r) :
    ∃ τ0 : ℕ, τ0 < r ∧
      (∀ s, 0 < s → s < p →
        ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
      ∀ y ∈ armQ Y, topR y = τ0 := by
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps'
  have hmain := pq_nonfull_armQ_same_topR78 hhyps h01
    hstruct hpq_lt hmr
  obtain ⟨τ0, hτ0lt, -, hτ0Q⟩ :=
    hmain 1 (by norm_num) hp.one_lt
  refine ⟨τ0, hτ0lt, fun s hs0 hs_lt => ?_, hτ0Q⟩
  obtain ⟨τs, -, hτsP, hτsQ⟩ := hmain s hs0 hs_lt
  -- armQ 非空，取一点定 τs = τ0
  obtain ⟨huni0, huni1, -, harmQ, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  have hne : (armQ Y).Nonempty := by
    rw [← Finset.card_pos, harmQ]
    exact Nat.mul_pos (by omega) ha1
  obtain ⟨yF, hyF⟩ := hne
  have hτs : τs = τ0 := by
    rw [← hτsQ yF hyF, hτ0Q yF hyF]
  rw [hτs] at hτsP
  exact hτsP


/-! ## §4 item2：raw 块导出（QMQ 形）

注：77B2/78B2 的 `hraw` 逐字形
`c·M_ij-c'=-(1/m)(δ_ij-1/E)` 强于实际几何
（它迫 `M_ij` 只依赖 `δ_ij`；如 `E=2,m=3` 的
部分置换 `M=[[0,1],[0,0]]` 满足 QMQ 但不满足
hraw）。实际导出的是 QMQ 入口形，本节证之并给
修正版 nonfull 后半（消费 75B6 QMQ 本体）。 -/

/-- 字符正交：`∑_{s<E} star(ζ_E^{si})ζ_E^{sj} =
E·δ_ij`（`E` 素）。 -/
theorem char_orth78 {E : ℕ} [NeZero E] (hE : E.Prime)
    (i j : Fin E) :
    ∑ s ∈ Finset.range E,
        star ((ZMod.stdAddChar (1 : ZMod E)) ^ (s * i.val)) *
        (ZMod.stdAddChar (1 : ZMod E)) ^ (s * j.val) =
      if i = j then (E : ℂ) else 0 := by
  classical
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod E) with hζdef
  have hterm : ∀ s : ℕ, star (ζ ^ (s * i.val)) *
        ζ ^ (s * j.val) =
      (ζ ^ j.val * star (ζ ^ i.val)) ^ s := by
    intro s
    rw [mul_pow, ← star_pow, ← pow_mul, ← pow_mul,
      mul_comm j.val s, mul_comm i.val s]
    ring
  rw [Finset.sum_congr rfl (fun s _ => hterm s)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hω : ζ ^ i.val * star (ζ ^ i.val) = 1 := by
      rw [mul_comm]
      have h := star_stdAddChar_mul_self
        (((i.val : ℕ)) : ZMod E)
      rwa [stdAddChar_natCast_pow] at h
    rw [hω]
    simp
  · rw [if_neg hij]
    set ω : ℂ := ζ ^ j.val * star (ζ ^ i.val) with hωdef
    have hωE : ω ^ E = 1 := by
      rw [hωdef, mul_pow, star_pow, ← pow_mul, ← pow_mul,
        mul_comm j.val E, mul_comm i.val E, pow_mul, pow_mul,
        (PaqBRC.CoarseChar.prim E).pow_eq_one, one_pow,
        ← star_pow, (PaqBRC.CoarseChar.prim E).pow_eq_one,
        star_one, one_pow, mul_one]
    have hω1 : ω ≠ 1 := by
      intro hω
      apply hij
      have heq : ζ ^ j.val = ζ ^ i.val := by
        have hcancel : star (ζ ^ i.val) * ζ ^ i.val = 1 := by
          have hh := star_stdAddChar_mul_self
            (((i.val : ℕ)) : ZMod E)
          rwa [stdAddChar_natCast_pow] at hh
        calc ζ ^ j.val = ζ ^ j.val *
                (star (ζ ^ i.val) * ζ ^ i.val) := by
              rw [hcancel, mul_one]
          _ = ζ ^ i.val := by
              have hring : ζ ^ j.val * (star (ζ ^ i.val) *
                    ζ ^ i.val) =
                  (ζ ^ j.val * star (ζ ^ i.val)) *
                    ζ ^ i.val := by ring
              rw [hring, ← hωdef, hω, one_mul]
      exact Fin.ext ((PaqBRC.CoarseChar.prim E).pow_inj
        j.isLt i.isLt heq).symm
    have hgeom := geom_sum_mul ω E
    rw [hωE] at hgeom
    have hsum : (∑ s ∈ Finset.range E, ω ^ s) * (ω - 1) =
        0 := by
      rw [hgeom]; simp
    exact (mul_eq_zero.mp hsum).resolve_right
      (sub_ne_zero.mpr hω1)

/-- **mode 方程 ⇒ QMQ 入口形**（DFT 抽取）：整数矩阵
`M` 满足每非中心 mode `∑_j M_ij ζ_E^{sj} =
-(1/(m-1))ζ_E^{si}`（`0<s<E`）⇒ 75B6 的 QMQ
逐字方程 `(m-1)(QMQ)_ij = -(δ_ij-1/E)`。 -/
theorem qmq_of_mode_eq78 {E m : ℕ} [NeZero E]
    (hE : E.Prime) (hm : 2 ≤ m)
    {M : Fin E → Fin E → ℤ}
    (hmode : ∀ s : ℕ, 0 < s → s < E → ∀ i : Fin E,
      ∑ j : Fin E, (M i j : ℂ) *
          (ZMod.stdAddChar (1 : ZMod E)) ^ (s * j.val) =
        -(1 / ((m : ℂ) - 1)) *
          (ZMod.stdAddChar (1 : ZMod E)) ^ (s * i.val)) :
    ∀ i j : Fin E, ((m : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / E -
          (∑ k, (M k j : ℚ)) / E +
          (∑ k, ∑ l, (M k l : ℚ)) / (E : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (E : ℚ)) := by
  classical
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod E) with hζdef
  have hEpos : 0 < E := hE.pos
  have hEC : (E : ℂ) ≠ 0 := by exact_mod_cast hEpos.ne'
  have hm1 : ((m : ℂ) - 1) ≠ 0 := by
    intro h
    have hm' : m = 1 := by
      have h2 : (m : ℂ) = 1 := by linear_combination h
      exact_mod_cast h2
    omega
  set C : Fin E → Fin E → ℂ := fun i j =>
    (M i j : ℂ) - (∑ k, (M i k : ℂ)) / E -
      (∑ k, (M k j : ℂ)) / E +
      (∑ k, ∑ l, (M k l : ℂ)) / (E : ℂ) ^ 2 with hCdef
  set D : Fin E → Fin E → ℂ := fun i j =>
    -(1 / ((m : ℂ) - 1)) *
      ((if i = j then 1 else 0) - 1 / E) with hDdef
  have hcharsum : ∀ s : ℕ, 0 < s → s < E →
      ∑ j : Fin E, ζ ^ (s * j.val) = 0 := by
    intro s hs0 hsE
    have hprim : IsPrimitiveRoot (ζ ^ s) E :=
      (PaqBRC.CoarseChar.prim E).pow_of_coprime s
        (((hE.coprime_iff_not_dvd).mpr
          (fun hd => absurd (Nat.le_of_dvd hs0 hd)
            (by omega))).symm)
    have h := hprim.geom_sum_eq_zero hE.one_lt
    rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ (s * j)) E,
      ← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_mul]
  have hmodeC : ∀ s : ℕ, s < E → ∀ i : Fin E,
      ∑ j : Fin E, C i j * ζ ^ (s * j.val) =
        if s = 0 then 0
        else -(1 / ((m : ℂ) - 1)) * ζ ^ (s * i.val) := by
    intro s hsE i
    by_cases hs0 : s = 0
    · subst hs0
      rw [if_pos rfl]
      simp only [hCdef, Nat.zero_mul, pow_zero, mul_one]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin E, (∑ k, (M i k : ℂ)) / E =
          ∑ k, (M i k : ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      have h2 : ∑ j : Fin E, (∑ k, (M k j : ℂ)) / E =
          (∑ k, ∑ l, (M k l : ℂ)) / E := by
        rw [← Finset.sum_div, Finset.sum_comm]
      have h3 : ∑ j : Fin E,
            (∑ k, ∑ l, (M k l : ℂ)) / (E : ℂ) ^ 2 =
          (∑ k, ∑ l, (M k l : ℂ)) / E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [h1, h2, h3]
      ring
    · rw [if_neg hs0]
      have hs0' : 0 < s := Nat.pos_of_ne_zero hs0
      have hsum0 := hcharsum s hs0' hsE
      have hexpand : ∑ j : Fin E, C i j * ζ ^ (s * j.val) =
          (∑ j : Fin E, (M i j : ℂ) * ζ ^ (s * j.val)) -
          ((∑ k, (M i k : ℂ)) / E) *
            (∑ j : Fin E, ζ ^ (s * j.val)) -
          (1 / E) * ∑ k : Fin E,
            (∑ j : Fin E, (M k j : ℂ) * ζ ^ (s * j.val)) +
          ((∑ k, ∑ l, (M k l : ℂ)) / (E : ℂ) ^ 2) *
            (∑ j : Fin E, ζ ^ (s * j.val)) := by
        have h1 : (∑ j : Fin E,
              ((∑ k, (M i k : ℂ)) / E) * ζ ^ (s * j.val)) =
            ((∑ k, (M i k : ℂ)) / E) *
              (∑ j : Fin E, ζ ^ (s * j.val)) := by
          rw [Finset.mul_sum]
        have h2 : (∑ j : Fin E,
              ((∑ k, ∑ l, (M k l : ℂ)) / (E : ℂ) ^ 2) *
                ζ ^ (s * j.val)) =
            ((∑ k, ∑ l, (M k l : ℂ)) / (E : ℂ) ^ 2) *
              (∑ j : Fin E, ζ ^ (s * j.val)) := by
          rw [Finset.mul_sum]
        have h3 : (∑ j : Fin E, (1 / E) *
              ∑ k : Fin E, (M k j : ℂ) * ζ ^ (s * j.val)) =
            (1 / E) * ∑ k : Fin E,
              ∑ j : Fin E, (M k j : ℂ) * ζ ^ (s * j.val) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
        rw [Finset.sum_congr rfl (g := fun j =>
            (M i j : ℂ) * ζ ^ (s * j.val) -
            ((∑ k, (M i k : ℂ)) / E) * ζ ^ (s * j.val) -
            (1 / E) * ∑ k : Fin E,
              (M k j : ℂ) * ζ ^ (s * j.val) +
            ((∑ k, ∑ l, (M k l : ℂ)) / (E : ℂ) ^ 2) *
              ζ ^ (s * j.val))
          (fun j _ => by
            have hcolj : (∑ k, (M k j : ℂ) * ζ ^ (s * j.val)) =
                (∑ k, (M k j : ℂ)) * ζ ^ (s * j.val) := by
              rw [Finset.sum_mul]
            simp only [hCdef]
            rw [hcolj]
            ring),
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, h1, h2, h3]
      rw [hexpand, hsum0, hmode s hs0' hsE i]
      have hcol : ∑ k : Fin E,
            (∑ j : Fin E, (M k j : ℂ) * ζ ^ (s * j.val)) = 0 := by
        rw [Finset.sum_congr rfl (g := fun k =>
            -(1 / ((m : ℂ) - 1)) * ζ ^ (s * k.val))
          (fun k _ => hmode s hs0' hsE k),
          ← Finset.mul_sum, hsum0, mul_zero]
      rw [hcol]
      ring
  have hmodeD : ∀ s : ℕ, s < E → ∀ i : Fin E,
      ∑ j : Fin E, D i j * ζ ^ (s * j.val) =
        if s = 0 then 0
        else -(1 / ((m : ℂ) - 1)) * ζ ^ (s * i.val) := by
    intro s hsE i
    by_cases hs0 : s = 0
    · subst hs0
      rw [if_pos rfl]
      have hfactor : ∑ j : Fin E, D i j * ζ ^ (0 * j.val) =
          -(1 / ((m : ℂ) - 1)) *
            ∑ j : Fin E, ((if i = j then (1 : ℂ) else 0) -
              1 / E) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [hDdef, Nat.zero_mul, pow_zero, mul_one]
      rw [hfactor]
      have hsum : ∑ j : Fin E,
            ((if i = j then (1 : ℂ) else 0) - 1 / E) = 0 := by
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ j : Fin E,
            (if i = j then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        rw [h1, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
        norm_num
      rw [hsum, mul_zero]
    · rw [if_neg hs0]
      have hs0' : 0 < s := Nat.pos_of_ne_zero hs0
      have hsum0 := hcharsum s hs0' hsE
      have hfactor : ∑ j : Fin E, D i j * ζ ^ (s * j.val) =
          -(1 / ((m : ℂ) - 1)) *
            ∑ j : Fin E, ((if i = j then (1 : ℂ) else 0) -
              1 / E) * ζ ^ (s * j.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [hDdef]
        ring
      rw [hfactor]
      congr 1
      rw [Finset.sum_congr rfl (g := fun j =>
          (if i = j then ζ ^ (s * i.val) else 0) -
            (1 / E) * ζ ^ (s * j.val))
        (fun j _ => by
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]),
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0,
        mul_zero, sub_zero, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
  have hinv : ∀ (F : Fin E → Fin E → ℂ) (i j : Fin E),
      (E : ℂ) * F i j =
        ∑ s ∈ Finset.range E, star (ζ ^ (s * j.val)) *
          (∑ j' : Fin E, F i j' * ζ ^ (s * j'.val)) := by
    intro F i j
    have hswap : ∑ s ∈ Finset.range E, star (ζ ^ (s * j.val)) *
          (∑ j' : Fin E, F i j' * ζ ^ (s * j'.val)) =
        ∑ j' : Fin E, F i j' *
          (∑ s ∈ Finset.range E, star (ζ ^ (s * j.val)) *
            ζ ^ (s * j'.val)) := by
      calc ∑ s ∈ Finset.range E, star (ζ ^ (s * j.val)) *
              (∑ j' : Fin E, F i j' * ζ ^ (s * j'.val))
          = ∑ s ∈ Finset.range E, ∑ j' : Fin E,
              F i j' * (star (ζ ^ (s * j.val)) *
                ζ ^ (s * j'.val)) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j' _
            ring
        _ = ∑ j' : Fin E, ∑ s ∈ Finset.range E,
              F i j' * (star (ζ ^ (s * j.val)) *
                ζ ^ (s * j'.val)) := Finset.sum_comm
        _ = ∑ j' : Fin E, F i j' *
              (∑ s ∈ Finset.range E, star (ζ ^ (s * j.val)) *
                ζ ^ (s * j'.val)) := by
            apply Finset.sum_congr rfl
            intro j' _
            rw [Finset.mul_sum]
    rw [hswap, Finset.sum_eq_single j]
    · rw [char_orth78 hE j j, if_pos rfl, mul_comm]
    · intro j' _ hj'
      rw [char_orth78 hE j j', if_neg (Ne.symm hj'), mul_zero]
    · simp
  intro i j
  have hCD : C i j = D i j := by
    apply mul_left_cancel₀ hEC
    rw [hinv C i j, hinv D i j]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    rw [hmodeC s hs i, hmodeD s hs i]
  have hCℂ : ((m : ℂ) - 1) * C i j =
      -((if i = j then (1 : ℂ) else 0) - 1 / E) := by
    rw [hCD]
    simp only [hDdef]
    field_simp
  simp only [hCdef] at hCℂ
  apply_fun (fun t : ℚ => (t : ℂ)) using Rat.cast_injective
  push_cast
  convert hCℂ using 1
  split_ifs <;> simp

/-- **raw F-arm 块入口公式**（root D）：线内两立方
`δ'≠δ`（或任意）间 `x∈cube(a,b,δ')`、`z∈cube(a,b,δ)`，
同 `τ0` + `armQ` 每标签均匀 `a₁` ⇒
`entry_absQ x z = N⁻¹[gauge^{τ0}·a₁(q·[topQ x=topQ z]-1)
+ 中心项]`，`gauge=ζ_r^{δ'}·star ζ_r^{δ}`。 -/
theorem entry_absQ_line_cubes78 {X Y cQ : Finset (Sq p q r)}
    (hq : q.Prime)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (hcQsub : cQ ⊆ centerCube Y)
    {a b δ δ' τ0 : ℕ}
    (hτ0Q : ∀ y ∈ armQ Y, topR y = τ0)
    {x z : Sq p q r} (hx : x ∈ cube X a b δ')
    (hz : z ∈ cube X a b δ) :
    SquareBatch58B2.entry X (SquareBatch62B4.absQ Y cQ) x z =
      (X.card : ℂ)⁻¹ *
        (((ZMod.stdAddChar (1 : ZMod r)) ^ δ' *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^ δ)) ^ τ0 *
          ((SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ) *
            (q * (if topQ x = topQ z then 1 else 0) - 1)) +
        ∑ y ∈ cQ, ((ZMod.stdAddChar (1 : ZMod r)) ^ δ' *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^ δ)) ^
          topR y) := by
  classical
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx
  obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hz
  set gauge : ℂ := (ZMod.stdAddChar (1 : ZMod r)) ^ δ' *
    star ((ZMod.stdAddChar (1 : ZMod r)) ^ δ) with hgauge
  set ω : ℂ := (ZMod.stdAddChar (1 : ZMod q)) ^ topQ x *
    star ((ZMod.stdAddChar (1 : ZMod q)) ^ topQ z) with hω
  -- armQ 相位
  have hphaseQ : ∀ y ∈ armQ Y,
      productChar x y * star (productChar z y) =
        gauge ^ τ0 * ω ^ lowQ y := by
    intro y hy
    simp only [armQ, Finset.mem_filter] at hy
    obtain ⟨hyY, hyP, hyR, hyQ⟩ := hy
    have htopR : topR y = τ0 := hτ0Q y (by
      simp only [armQ, Finset.mem_filter]
      exact ⟨hyY, hyP, hyR, hyQ⟩)
    have hAx : ZMod.stdAddChar (x.1 * y.1) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowP, topP] at hxP hyP ⊢
      rw [hxP, hyP]; simp
    have hAz : ZMod.stdAddChar (z.1 * y.1) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowP, topP] at hzP hyP ⊢
      rw [hzP, hyP]; simp
    have hBx : ZMod.stdAddChar (x.2.1 * y.2.1) =
        ZMod.stdAddChar (((b * lowQ y : ℕ)) : ZMod (q ^ 2)) *
          (ZMod.stdAddChar (1 : ZMod q)) ^
            (b * topQ y + topQ x * lowQ y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowQ, topQ] at hxQ ⊢
      rw [hxQ]
    have hBz : ZMod.stdAddChar (z.2.1 * y.2.1) =
        ZMod.stdAddChar (((b * lowQ y : ℕ)) : ZMod (q ^ 2)) *
          (ZMod.stdAddChar (1 : ZMod q)) ^
            (b * topQ y + topQ z * lowQ y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowQ, topQ] at hzQ ⊢
      rw [hzQ]
    have hCx : ZMod.stdAddChar (x.2.2 * y.2.2) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (δ' * τ0) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowR, topR] at hxR hyR ⊢
      rw [hxR, hyR, ← htopR]; simp [topR]
    have hCz : ZMod.stdAddChar (z.2.2 * y.2.2) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (δ * τ0) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowR, topR] at hzR hyR ⊢
      rw [hzR, hyR, ← htopR]; simp [topR]
    have e1 : (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) *
        star ((ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y)) =
        1 := by
      rw [mul_comm]
      have h := star_stdAddChar_mul_self
        (((a * topP y : ℕ)) : ZMod p)
      rwa [stdAddChar_natCast_pow] at h
    have e2 : ZMod.stdAddChar (((b * lowQ y : ℕ)) :
          ZMod (q ^ 2)) *
        star (ZMod.stdAddChar (((b * lowQ y : ℕ)) :
          ZMod (q ^ 2))) = 1 := by
      rw [mul_comm]
      exact star_stdAddChar_mul_self _
    have e3 : (ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) *
        star ((ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y)) =
        1 := by
      rw [mul_comm]
      have h := star_stdAddChar_mul_self
        (((b * topQ y : ℕ)) : ZMod q)
      rwa [stdAddChar_natCast_pow] at h
    have hexp : productChar x y * star (productChar z y) =
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^
            (a * topP y))) *
        (ZMod.stdAddChar (((b * lowQ y : ℕ)) : ZMod (q ^ 2)) *
          star (ZMod.stdAddChar (((b * lowQ y : ℕ)) :
            ZMod (q ^ 2)))) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) *
          star ((ZMod.stdAddChar (1 : ZMod q)) ^
            (b * topQ y))) *
        (gauge ^ τ0 * ω ^ lowQ y) := by
      unfold productChar
      rw [star_mul, star_mul, hAx, hBx, hCx, hAz, hBz, hCz,
        pow_add, pow_add, hgauge, hω, mul_pow, mul_pow,
        ← star_pow, ← star_pow, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_mul]
      simp only [star_mul, star_pow]
      ring
    rw [hexp, e1, e2, e3]
    ring
  -- 中心相位
  have hphaseC : ∀ y ∈ cQ,
      productChar x y * star (productChar z y) =
        gauge ^ topR y := by
    intro y hy
    have hyC : y ∈ centerCube Y := hcQsub hy
    obtain ⟨-, hyP, hyQ, hyR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hyC
    have hAx : ZMod.stdAddChar (x.1 * y.1) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowP, topP] at hxP hyP ⊢
      rw [hxP, hyP]; simp
    have hAz : ZMod.stdAddChar (z.1 * y.1) =
        (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowP, topP] at hzP hyP ⊢
      rw [hzP, hyP]; simp
    have hBx : ZMod.stdAddChar (x.2.1 * y.2.1) =
        (ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowQ, topQ] at hxQ hyQ ⊢
      rw [hxQ, hyQ]; simp
    have hBz : ZMod.stdAddChar (z.2.1 * y.2.1) =
        (ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowQ, topQ] at hzQ hyQ ⊢
      rw [hzQ, hyQ]; simp
    have hCx : ZMod.stdAddChar (x.2.2 * y.2.2) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (δ' * topR y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowR, topR] at hxR hyR ⊢
      rw [hxR, hyR]; simp [topR]
    have hCz : ZMod.stdAddChar (z.2.2 * y.2.2) =
        (ZMod.stdAddChar (1 : ZMod r)) ^ (δ * topR y) := by
      rw [SquareBatch77B1.stdAddChar_mul_digits]
      simp only [lowR, topR] at hzR hyR ⊢
      rw [hzR, hyR]; simp [topR]
    have e1 : (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) *
        star ((ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y)) =
        1 := by
      rw [mul_comm]
      have h := star_stdAddChar_mul_self
        (((a * topP y : ℕ)) : ZMod p)
      rwa [stdAddChar_natCast_pow] at h
    have e3 : (ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) *
        star ((ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y)) =
        1 := by
      rw [mul_comm]
      have h := star_stdAddChar_mul_self
        (((b * topQ y : ℕ)) : ZMod q)
      rwa [stdAddChar_natCast_pow] at h
    have hexp : productChar x y * star (productChar z y) =
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^
            (a * topP y))) *
        ((ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) *
          star ((ZMod.stdAddChar (1 : ZMod q)) ^
            (b * topQ y))) *
        gauge ^ topR y := by
      unfold productChar
      rw [star_mul, star_mul, hAx, hBx, hCx, hAz, hBz, hCz,
        hgauge, mul_pow, ← star_pow, ← pow_mul, ← pow_mul]
      simp only [star_mul, star_pow]
      ring
    rw [hexp, e1, e3]
    ring
  -- armQ 求和分组
  have hsplit : armQ Y =
      ((Finset.range q).erase 0).biUnion
        (SquareBatch77B1.armQs Y) := by
    ext y
    simp only [armQ, SquareBatch77B1.armQs, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨hyY, hyP, hyR, hyQ⟩
      exact ⟨lowQ y, ⟨hyQ, lowQ_lt hq.pos y⟩,
        ⟨hyY, hyP, hyR, hyQ⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, -⟩, ⟨hyY, hyP, hyR, -⟩, hlow⟩
      exact ⟨hyY, hyP, hyR, by rw [hlow]; exact ht0⟩
  have hdisj : (((Finset.range q).erase 0 : Finset ℕ) :
      Set ℕ).PairwiseDisjoint (SquareBatch77B1.armQs Y) := by
    intro s' _ t' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    simp only [SquareBatch77B1.armQs, Finset.mem_filter] at hy1 hy2
    exact hne (hy1.2.symm.trans hy2.2)
  have hsumQ : ∑ y ∈ armQ Y,
        productChar x y * star (productChar z y) =
      gauge ^ τ0 *
        ((SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ) *
          (q * (if topQ x = topQ z then 1 else 0) - 1)) := by
    rw [Finset.sum_congr rfl hphaseQ, hsplit,
      Finset.sum_biUnion hdisj]
    have hinner : ∀ t ∈ (Finset.range q).erase 0,
        ∑ y ∈ SquareBatch77B1.armQs Y t,
            gauge ^ τ0 * ω ^ lowQ y =
          gauge ^ τ0 *
            ((SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ) *
              ω ^ t) := by
      intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      rw [Finset.sum_congr rfl (g := fun _ =>
          gauge ^ τ0 * ω ^ t)
        (fun y hy => by
          simp only [SquareBatch77B1.armQs, Finset.mem_filter]
            at hy
          rw [hy.2]),
        Finset.sum_const,
        SquareBatch77B1.armQs_card_eq_aCount huni1
          (Nat.pos_of_ne_zero ht.1) ht.2, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    have hgeom : ∑ t ∈ Finset.range q, ω ^ t =
        if topQ x = topQ z then (q : ℂ) else 0 := by
      by_cases htop : topQ x = topQ z
      · rw [if_pos htop]
        have hω1 : ω = 1 := by
          rw [hω, htop, mul_comm]
          have h := star_stdAddChar_mul_self
            (((topQ z : ℕ)) : ZMod q)
          rwa [stdAddChar_natCast_pow] at h
        rw [hω1]
        simp
      · rw [if_neg htop]
        have hωq : ω ^ q = 1 := by
          rw [hω, mul_pow, star_pow, ← pow_mul, ← pow_mul,
            mul_comm (topQ x) q, mul_comm (topQ z) q,
            pow_mul, pow_mul, ← star_pow]
          simp only [(PaqBRC.CoarseChar.prim q).pow_eq_one,
            one_pow, star_one, mul_one]
        have hω1 : ω ≠ 1 := by
          intro hωeq
          apply htop
          have heq : (ZMod.stdAddChar (1 : ZMod q)) ^ topQ x =
              (ZMod.stdAddChar (1 : ZMod q)) ^ topQ z := by
            have hcancel : star ((ZMod.stdAddChar
                  (1 : ZMod q)) ^ topQ z) *
                (ZMod.stdAddChar (1 : ZMod q)) ^ topQ z = 1 := by
              have hh := star_stdAddChar_mul_self
                (((topQ z : ℕ)) : ZMod q)
              rwa [stdAddChar_natCast_pow] at hh
            calc (ZMod.stdAddChar (1 : ZMod q)) ^ topQ x =
                  (ZMod.stdAddChar (1 : ZMod q)) ^ topQ x *
                    (star ((ZMod.stdAddChar (1 : ZMod q)) ^
                      topQ z) *
                    (ZMod.stdAddChar (1 : ZMod q)) ^
                      topQ z) := by
                  rw [hcancel, mul_one]
              _ = (ZMod.stdAddChar (1 : ZMod q)) ^ topQ z := by
                  have hring : (ZMod.stdAddChar (1 : ZMod q)) ^
                        topQ x *
                      (star ((ZMod.stdAddChar (1 : ZMod q)) ^
                          topQ z) *
                        (ZMod.stdAddChar (1 : ZMod q)) ^
                          topQ z) =
                      ω * (ZMod.stdAddChar (1 : ZMod q)) ^
                        topQ z := by
                    rw [hω]; ring
                  rw [hring, hωeq, one_mul]
          exact (PaqBRC.CoarseChar.prim q).pow_inj
            (topQ_lt hq.pos x) (topQ_lt hq.pos z) heq
        have hgeom := geom_sum_mul ω q
        rw [hωq] at hgeom
        have hsum : (∑ t ∈ Finset.range q, ω ^ t) *
            (ω - 1) = 0 := by
          rw [hgeom]; simp
        exact (mul_eq_zero.mp hsum).resolve_right
          (sub_ne_zero.mpr hω1)
    have herase : ∑ t ∈ (Finset.range q).erase 0,
          (SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ) *
            ω ^ t =
        (SquareStar.aCount (Y.image SquareStar.ePt) 1 : ℂ) *
          (q * (if topQ x = topQ z then 1 else 0) - 1) := by
      rw [← Finset.mul_sum]
      congr 1
      have h0mem : 0 ∈ Finset.range q :=
        Finset.mem_range.mpr hq.pos
      have h := Finset.sum_erase_add (Finset.range q)
        (fun t => ω ^ t) h0mem
      rw [hgeom] at h
      simp only [pow_zero] at h
      by_cases htop : topQ x = topQ z
      · rw [if_pos htop] at h
        rw [if_pos htop]
        linear_combination h
      · rw [if_neg htop] at h
        rw [if_neg htop]
        linear_combination h
    exact herase
  -- 组装 entry
  have hdisjQC : Disjoint (armQ Y) cQ := by
    rw [Finset.disjoint_left]
    intro y hyQ hyC
    simp only [armQ, Finset.mem_filter] at hyQ
    have hyC' : y ∈ centerCube Y := hcQsub hyC
    obtain ⟨-, -, hyQ0, -⟩ :=
      SquareBatch62B4.lows_of_mem_cube hyC'
    exact hyQ.2.2.2 hyQ0
  rw [SquareBatch58B2.entry_formula hzX,
    SquareBatch62B4.absQ, Finset.sum_union hdisjQC, hsumQ,
    Finset.sum_congr rfl hphaseC]

/-- **`Q_R` 消灭 mode 向量**：`absR` 源 `lowP=lowQ=0`，
立方 `topR` 常数 ⇒ 内层和为常数乘 mode 字符和 `=0`。 -/
theorem proj_absR_modeVec_eq_zero78 {X Y cR : Finset (Sq p q r)}
    (hp : p.Prime) (hcRsub : cR ⊆ centerCube Y)
    {a b c s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    (hconstR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v)
    (x : Sq p q r) :
    SquareBatch2B.proj X (SquareBatch62B4.absR Y cR)
        (SquareBatch77B1.modeVec X a b c s) x = 0 := by
  classical
  have hcube_ne : (cube X a b c).Nonempty := by
    rw [← Finset.card_pos, hcard]; exact hp.pos
  obtain ⟨x0, hx0⟩ := hcube_ne
  have hinner : ∀ y ∈ SquareBatch62B4.absR Y cR,
      ∑ x' ∈ X, star (productChar x' y) *
        SquareBatch77B1.modeVec X a b c s x' = 0 := by
    intro y hy
    have hy_lows : lowP y = 0 ∧ lowQ y = 0 := by
      simp only [SquareBatch62B4.absR, Finset.mem_union] at hy
      rcases hy with hy | hy
      · simp only [armR, Finset.mem_filter] at hy
        exact ⟨hy.2.1, hy.2.2.1⟩
      · have hyC : y ∈ centerCube Y := hcRsub hy
        obtain ⟨-, hyP, hyQ, -⟩ :=
          SquareBatch62B4.lows_of_mem_cube hyC
        exact ⟨hyP, hyQ⟩
    have hphase : ∀ x' ∈ cube X a b c,
        star (productChar x' y) *
            SquareBatch77B1.modeVec X a b c s x' =
          (star ((ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y)) *
            star ((ZMod.stdAddChar (1 : ZMod q)) ^
              (b * topQ y)) *
            star (ZMod.stdAddChar
              (((c * lowR y : ℕ)) : ZMod (r ^ 2)) *
              (ZMod.stdAddChar (1 : ZMod r)) ^
                (c * topR y + topR x0 * lowR y))) *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x') := by
      intro x' hx'
      obtain ⟨hx'X, hx'P, hx'Q, hx'R⟩ :=
        SquareBatch62B4.lows_of_mem_cube hx'
      have htopR : topR x' = topR x0 := hconstR x' hx' x0 hx0
      have hA : ZMod.stdAddChar (x'.1 * y.1) =
          (ZMod.stdAddChar (1 : ZMod p)) ^ (a * topP y) := by
        rw [SquareBatch77B1.stdAddChar_mul_digits]
        simp only [lowP, topP] at hx'P hy_lows ⊢
        rw [hx'P, hy_lows.1]; simp
      have hB : ZMod.stdAddChar (x'.2.1 * y.2.1) =
          (ZMod.stdAddChar (1 : ZMod q)) ^ (b * topQ y) := by
        rw [SquareBatch77B1.stdAddChar_mul_digits]
        simp only [lowQ, topQ] at hx'Q hy_lows ⊢
        rw [hx'Q, hy_lows.2]; simp
      have hC : ZMod.stdAddChar (x'.2.2 * y.2.2) =
          ZMod.stdAddChar (((c * lowR y : ℕ)) : ZMod (r ^ 2)) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (c * topR y + topR x0 * lowR y) := by
        rw [SquareBatch77B1.stdAddChar_mul_digits]
        simp only [lowR, topR] at hx'R ⊢
        rw [hx'R]
        have htopR' : x'.2.2.val / r = x0.2.2.val / r := htopR
        rw [htopR']
      unfold productChar SquareBatch77B1.modeVec
      rw [if_pos hx', star_mul, star_mul, hA, hB, hC]
      ring
    rw [← Finset.sum_subset (Finset.filter_subset _ _)
      (s₁ := cube X a b c)
      (fun x' _ hx'C => by
        unfold SquareBatch77B1.modeVec
        simp [hx'C]),
      Finset.sum_congr rfl hphase, ← Finset.mul_sum]
    have hmode_sum : ∑ x' ∈ cube X a b c,
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x') = 0 := by
      have h := SquareBatch77B1.sum_cube_mode_char hp hs_lt
        hp.pos himg hcard (s := s) (s' := 0)
      simp only [Nat.zero_mul, pow_zero, star_one, mul_one,
        show s ≠ 0 from by omega, if_false] at h
      exact h
    rw [hmode_sum, mul_zero]
  rw [SquareBatch2B.proj_eq,
    Finset.sum_eq_zero (fun y hy => by
      rw [hinner y hy, mul_zero]), mul_zero]

/-- **nonfull QMQ 真导出**（残余 2 修正形）：PQ nonfull
任一真线、任两不同标签 `δ≠δ'`，立方匹配矩阵 `M`
（0-1、行列和 `≤1`）满足 75B6 的 QMQ 方程
`(m-1)·QMQ(M) = -(δ-1/p)`，`m=`线长。注：78B2
`pq_nonfull_package78` 的 raw 参数
`cM-c'=-(1/m)(δ-1/E)` 强于几何实际（它迫使 `M`
只依赖 `i=j`；反例 `E=2,m=3,M=[[0,1],[0,0]]` 满足
QMQ 不满足 raw），故此处导出 QMQ 形——正是 75B6
`nonfull_qmq_*` 的消费形。 -/
theorem pq_nonfull_qmq78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ a b, (SquareBatch77B1.lineLabels X a b).Nonempty →
      (SquareBatch77B1.lineLabels X a b).card < r →
      ∃ τ0 : ℕ, τ0 < r ∧
        (∀ s, 0 < s → s < p →
          ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
        (∀ y ∈ armQ Y, topR y = τ0) ∧
        2 ≤ (SquareBatch77B1.lineLabels X a b).card ∧
        ∀ δ δ' : ℕ,
          δ ∈ SquareBatch77B1.lineLabels X a b →
          δ' ∈ SquareBatch77B1.lineLabels X a b → δ ≠ δ' →
          ∃ M : Fin p → Fin p → ℤ,
            (∀ i j, M i j = 0 ∨ M i j = 1) ∧
            (∀ i, ∑ j, M i j ≤ 1) ∧
            (∀ j, ∑ i, M i j ≤ 1) ∧
            ∀ i j : Fin p,
              (((SquareBatch77B1.lineLabels X a b).card : ℚ) -
                  1) *
                ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / p -
                  (∑ k, (M k j : ℚ)) / p +
                  (∑ k, ∑ l, (M k l : ℚ)) / (p : ℚ) ^ 2) =
                -((if i = j then 1 else 0) - 1 / (p : ℚ)) := by
  classical
  intro a b hline hcard_lt
  obtain ⟨cP, cQ, cR, habs, hmask, hbranch⟩ :=
    SquareBatch75B6.oneType_pq_geometry75 hhyps h01 hstruct
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨huni0, huni1, -, harmQ, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  rcases hbranch with ⟨-, hcP0, hcube, -⟩ | ⟨hqp, -, -, -⟩
  · obtain ⟨a', b', m, d, -, -, hmpos, hdlt, hdich,
      hline_const, -, htrace_int⟩ :=
      SquareBatch78B2.selector_pq_actual hhyps' h01 hstruct
        hpq_lt
    have hline_card : (SquareBatch77B1.lineLabels X a b).card
        = m := hline_const a b hline
    have hmr' : m < r := by rw [← hline_card]; exact hcard_lt
    have hd1 : d = 1 := by
      rcases hdich with h | h
      · omega
      · exact h
    obtain ⟨htrace, -⟩ := htrace_int hd1
    have htrace_line : (SquareBatch77B1.lineLabels X a b).card *
        (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) =
        X.card := by rw [hline_card]; exact htrace
    obtain ⟨τ0, hτ0lt, hτ0P, hτ0Q⟩ :=
      pq_nonfull_common_topR78 hhyps' h01 hstruct hpq_lt
        ⟨a, b, hline, hcard_lt⟩
    have hcard2 : 2 ≤ (SquareBatch77B1.lineLabels X a b).card := by
      rw [hline_card]; omega
    refine ⟨τ0, hτ0lt, hτ0P, hτ0Q, hcard2,
      fun δ δ' hδ hδ' hne => ?_⟩
    have hcube_ne : ∀ c ∈ SquareBatch77B1.lineLabels X a b,
        (cube X a b c).Nonempty := by
      intro c hc
      simp only [SquareBatch77B1.lineLabels, Finset.mem_filter,
        Finset.mem_range] at hc
      exact hc.2
    obtain ⟨hcard_δ, himg_δ⟩ :=
      hcube a b δ (hcube_ne δ hδ)
    obtain ⟨hcard_δ', himg_δ'⟩ :=
      hcube a b δ' (hcube_ne δ' hδ')
    have hex : ∀ i : Fin p, ∃ x ∈ cube X a b δ',
        topP x = i.val := by
      intro i
      have hmem : i.val ∈ (cube X a b δ').image topP := by
        rw [himg_δ']
        exact Finset.mem_range.mpr i.isLt
      simpa using hmem
    choose xOf hxOf using hex
    have hez : ∀ j : Fin p, ∃ z ∈ cube X a b δ,
        topP z = j.val := by
      intro j
      have hmem : j.val ∈ (cube X a b δ).image topP := by
        rw [himg_δ]
        exact Finset.mem_range.mpr j.isLt
      simpa using hmem
    choose zOf hzOf using hez
    refine ⟨fun i j =>
      if topQ (xOf i) = topQ (zOf j) then 1 else 0,
      fun i j => by dsimp only; split_ifs <;> simp,
      ?_, ?_, ?_⟩
    · -- 行和 ≤ 1
      intro i
      have hsum : ∑ j, (if topQ (xOf i) = topQ (zOf j)
            then (1 : ℤ) else 0) =
          ((Finset.univ.filter (fun j =>
            topQ (xOf i) = topQ (zOf j))).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      rw [hsum]
      have hcard_le : (Finset.univ.filter (fun j =>
            topQ (xOf i) = topQ (zOf j))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j hj j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at hj hj'
        have hzz : zOf j = zOf j' := by
          by_contra hnezz
          exact ((hstruct a b δ).1 _ (hzOf j).1 _ (hzOf j').1
            hnezz).2.1 (hj.symm.trans hj')
        have htop : (j : ℕ) = j' := by
          rw [← (hzOf j).2, hzz, (hzOf j').2]
        exact Fin.ext htop
      exact_mod_cast hcard_le
    · -- 列和 ≤ 1
      intro j
      have hsum : ∑ i, (if topQ (xOf i) = topQ (zOf j)
            then (1 : ℤ) else 0) =
          ((Finset.univ.filter (fun i =>
            topQ (xOf i) = topQ (zOf j))).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      rw [hsum]
      have hcard_le : (Finset.univ.filter (fun i =>
            topQ (xOf i) = topQ (zOf j))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at hi hi'
        have hxx : xOf i = xOf i' := by
          by_contra hnexx
          exact ((hstruct a b δ').1 _ (hxOf i).1 _ (hxOf i').1
            hnexx).2.1 (hi.trans hi'.symm)
        have htop : (i : ℕ) = i' := by
          rw [← (hxOf i).2, hxx, (hxOf i').2]
        exact Fin.ext htop
      exact_mod_cast hcard_le
    · -- mode 方程 ⇒ QMQ
      apply qmq_of_mode_eq78 hp hcard2
      intro s hs0 hs_lt i
      set x := xOf i with hxdef
      have hx_cube : x ∈ cube X a b δ' := (hxOf i).1
      have hx_topP : topP x = i.val := (hxOf i).2
      obtain ⟨hxX, -, -, hxR⟩ :=
        SquareBatch62B4.lows_of_mem_cube hx_cube
      set gauge : ℂ := (ZMod.stdAddChar (1 : ZMod r)) ^ δ' *
        star ((ZMod.stdAddChar (1 : ZMod r)) ^ δ) with hgauge
      have hgauge_ne : gauge ^ τ0 ≠ 0 := by
        apply pow_ne_zero
        rw [hgauge]
        exact mul_ne_zero (pow_ne_zero _ (stdAddChar_ne_zero 1))
          (star_ne_zero.mpr (pow_ne_zero _ (stdAddChar_ne_zero 1)))
      set v : Sq p q r → ℂ :=
        SquareBatch77B1.modeVec X a b δ s with hv
      have hvx : v x = 0 := by
        rw [hv]
        unfold SquareBatch77B1.modeVec
        apply if_neg
        intro hxδ
        obtain ⟨-, -, -, hxR'⟩ :=
          SquareBatch62B4.lows_of_mem_cube hxδ
        exact hne (hxR'.symm.trans hxR)
      -- 三块划分
      have habsblocks :=
        SquareBatch62B4.absBlocks_of_centerAbsorption hp hq hr
          hpq hpr hqr hs hY.1 habs
      have hpart : SquareBatch2B.proj X
            (SquareBatch62B4.absP Y cP) v x +
          SquareBatch2B.proj X (SquareBatch62B4.absQ Y cQ) v x +
          SquareBatch2B.proj X (SquareBatch62B4.absR Y cR) v x =
          0 := by
        have hdisj1 : Disjoint
            (SquareBatch62B4.absP Y cP ∪
              SquareBatch62B4.absQ Y cQ)
            (SquareBatch62B4.absR Y cR) :=
          Finset.disjoint_union_left.mpr
            ⟨habsblocks.hdisjAC, habsblocks.hdisjBC⟩
        have h1 : SquareBatch2B.proj X
              (SquareBatch62B4.absP Y cP) v x +
            SquareBatch2B.proj X
              (SquareBatch62B4.absQ Y cQ) v x +
            SquareBatch2B.proj X
              (SquareBatch62B4.absR Y cR) v x =
            SquareBatch2B.proj X Y v x := by
          rw [← SquareBatch2B.proj_union habsblocks.hdisjAB,
            ← SquareBatch2B.proj_union hdisj1,
            habsblocks.hunion]
        rw [h1, SquareBatch2B.proj_Y hs v hxX, hvx]
      -- P 块值
      have hcard_armPs : (SquareBatch77B1.armPs Y s).card =
          SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
        SquareBatch77B1.armPs_card_eq_aCount huni0 hs0 hs_lt
      have hprojP : SquareBatch2B.proj X
            (SquareBatch62B4.absP Y cP) v x =
          (1 / (SquareBatch77B1.lineLabels X a b).card : ℂ) *
            gauge ^ τ0 *
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * i.val) := by
        rw [hv, SquareBatch77B1.proj_absP_modeVec_eq hp hcP0
            hs0 hs_lt himg_δ hcard_δ,
          SquareBatch77B1.proj_armPs_modeVec_line hp hcard_δ
            hx_cube,
          modeCoeff_of_common_topR78 (hτ0P s hs0 hs_lt)
            hcard_armPs (by omega) ha0 htrace_line]
        unfold SquareBatch77B1.modeVec
        rw [if_pos hx_cube, hx_topP]
      -- R 块值
      have hprojR : SquareBatch2B.proj X
            (SquareBatch62B4.absR Y cR) v x = 0 := by
        rw [hv]
        exact proj_absR_modeVec_eq_zero78 hp habs.hsubR hs0
          hs_lt himg_δ hcard_δ
          (fun u hu w hw =>
            if h : u = w then by rw [h]
            else ((hstruct a b δ).1 u hu w hw h).2.2) x
      have hprojQ_val : SquareBatch2B.proj X
            (SquareBatch62B4.absQ Y cQ) v x =
          -(1 / (SquareBatch77B1.lineLabels X a b).card : ℂ) *
            gauge ^ τ0 *
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * i.val) := by
        linear_combination hpart - hprojP - hprojR
      -- Q 块入口展开
      set S : ℂ := ∑ z ∈ cube X a b δ,
        (if topQ x = topQ z
          then (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP z)
          else 0) with hSdef
      set Sz : ℂ := ∑ z ∈ cube X a b δ,
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP z) with hSzdef
      have hSz : Sz = 0 := by
        rw [hSzdef]
        have h := SquareBatch77B1.sum_cube_mode_char hp hs_lt
          hp.pos himg_δ hcard_δ (s := s) (s' := 0)
        simp only [Nat.zero_mul, pow_zero, star_one, mul_one,
          show s ≠ 0 from by omega, if_false] at h
        exact h
      have hS : S = ∑ j : Fin p,
          ((if topQ (xOf i) = topQ (zOf j)
            then (1 : ℤ) else 0) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * j.val) := by
        rw [hSdef]
        apply Finset.sum_bij
          (fun z _ => ⟨topP z, topP_lt hp.pos z⟩)
        · intro z _
          exact Finset.mem_univ _
        · intro z1 hz1 z2 hz2 heq
          by_contra hne12
          have htop : topP z1 = topP z2 := by
            have h := congrArg Fin.val heq
            simpa using h
          exact ((hstruct a b δ).1 z1 hz1 z2 hz2 hne12).1 htop
        · intro j _
          refine ⟨zOf j, (hzOf j).1, ?_⟩
          apply Fin.ext
          simp [(hzOf j).2]
        · intro z hz
          have hzz : zOf ⟨topP z, topP_lt hp.pos z⟩ = z := by
            by_contra hnezz
            exact ((hstruct a b δ).1 _ (hzOf _).1 z hz
              hnezz).1 (hzOf _).2
          rw [hzz]
          by_cases htop : topQ x = topQ z
          · rw [if_pos htop, if_pos htop]
            simp
          · rw [if_neg htop, if_neg htop]
            simp
      have hprojQ_exp : SquareBatch2B.proj X
            (SquareBatch62B4.absQ Y cQ) v x =
          (X.card : ℂ)⁻¹ *
            (gauge ^ τ0 *
              ((SquareStar.aCount (Y.image SquareStar.ePt) 1 :
                  ℂ) *
                ((q : ℂ) * S - Sz)) +
              (∑ y ∈ cQ, gauge ^ topR y) * Sz) := by
        rw [hv, SquareBatch58B2.proj_expanded,
          ← Finset.sum_subset
            (s₁ := cube X a b δ)
            (fun z hz => by
              simp only [cube, Finset.mem_filter] at hz
              exact hz.1)
            (fun z _ hzC => by
              unfold SquareBatch77B1.modeVec
              simp [hzC])]
        rw [Finset.sum_congr rfl (g := fun z =>
            (X.card : ℂ)⁻¹ *
              (gauge ^ τ0 *
                ((SquareStar.aCount (Y.image SquareStar.ePt) 1 :
                    ℂ) *
                  ((q : ℂ) *
                    (if topQ x = topQ z then (1 : ℂ) else 0) -
                    1)) +
                ∑ y ∈ cQ, gauge ^ topR y) *
              (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP z))
          (fun z hz => by
            unfold SquareBatch77B1.modeVec
            rw [if_pos hz,
              entry_absQ_line_cubes78 hq huni1 habs.hsubQ
                hτ0Q hx_cube hz])]
        have hterm : ∀ z ∈ cube X a b δ,
            (X.card : ℂ)⁻¹ *
                (gauge ^ τ0 *
                  ((SquareStar.aCount
                      (Y.image SquareStar.ePt) 1 : ℂ) *
                    ((q : ℂ) *
                      (if topQ x = topQ z then (1 : ℂ)
                        else 0) - 1)) +
                  ∑ y ∈ cQ, gauge ^ topR y) *
                (ZMod.stdAddChar (1 : ZMod p)) ^
                  (s * topP z) =
              (X.card : ℂ)⁻¹ *
                (gauge ^ τ0 *
                    (SquareStar.aCount
                      (Y.image SquareStar.ePt) 1 : ℂ) *
                    (q : ℂ) *
                    (if topQ x = topQ z
                      then (ZMod.stdAddChar (1 : ZMod p)) ^
                        (s * topP z)
                      else 0) -
                  gauge ^ τ0 *
                    (SquareStar.aCount
                      (Y.image SquareStar.ePt) 1 : ℂ) *
                    (ZMod.stdAddChar (1 : ZMod p)) ^
                      (s * topP z) +
                  (∑ y ∈ cQ, gauge ^ topR y) *
                    (ZMod.stdAddChar (1 : ZMod p)) ^
                      (s * topP z)) := by
          intro z _
          by_cases htop : topQ x = topQ z <;>
            simp only [htop, if_true, if_false] <;> ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      -- 系数与消 gauge
      have hNpos : 0 < X.card :=
        Finset.card_pos.mpr ⟨x, hxX⟩
      have hcoeff : ((q : ℂ) * (SquareStar.aCount
              (Y.image SquareStar.ePt) 1 : ℂ)) / X.card =
          (((SquareBatch77B1.lineLabels X a b).card : ℂ) - 1) /
            (SquareBatch77B1.lineLabels X a b).card := by
        have h := SquareBatch78B2.coeff_FaF_div_N
          (E := p) (F := q)
          (aE := SquareStar.aCount (Y.image SquareStar.ePt) 0)
          (aF := SquareStar.aCount (Y.image SquareStar.ePt) 1)
          (N := X.card)
          (m := (SquareBatch77B1.lineLabels X a b).card)
          (by omega) hNpos hmask htrace_line
        have hC := congrArg (fun t : ℚ => (t : ℂ)) h
        push_cast at hC
        exact hC
      rw [hprojQ_exp, hSz, hS] at hprojQ_val
      have hcardC : ((SquareBatch77B1.lineLabels X a b).card :
          ℂ) ≠ 0 := by
        exact_mod_cast (by omega :
          (SquareBatch77B1.lineLabels X a b).card ≠ 0)
      have hcard1 : ((SquareBatch77B1.lineLabels X a b).card :
          ℂ) - 1 ≠ 0 := by
        intro hzero
        have h1 : ((SquareBatch77B1.lineLabels X a b).card :
            ℂ) = 1 := sub_eq_zero.mp hzero
        have h2 : (SquareBatch77B1.lineLabels X a b).card =
            1 := by exact_mod_cast h1
        omega
      simp only [Int.cast_one, Int.cast_zero] at hprojQ_val
      have heq2 : gauge ^ τ0 *
            (((q : ℂ) * (SquareStar.aCount
                (Y.image SquareStar.ePt) 1 : ℂ)) /
              X.card *
              ∑ j : Fin p,
                (if topQ (xOf i) = topQ (zOf j)
                  then (1 : ℂ) else 0) *
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                    (s * j.val)) =
          gauge ^ τ0 *
            (-(1 / (SquareBatch77B1.lineLabels X a b).card :
                ℂ) *
              (ZMod.stdAddChar (1 : ZMod p)) ^
                (s * i.val)) := by
        push_cast
        linear_combination hprojQ_val
      have heq3 := mul_left_cancel₀ hgauge_ne heq2
      rw [hcoeff] at heq3
      simp only [hxdef, apply_ite (fun t : ℤ => (t : ℂ)),
        Int.cast_one, Int.cast_zero]
      field_simp at heq3 ⊢
      linear_combination heq3
  · exact (Nat.lt_asymm hpq_lt hqp).elim

/-- **nonfull 后半（QMQ 修正形）**：77B2
`nonfull_back77` 的 raw 参数换成几何真导出的 QMQ
方程（75B6 消费形），其余 count/L/additive/删除谱对
参数不变。 -/
theorem nonfull_back78_qmq {E F D m L aF mm k B dd : ℕ}
    [NeZero D] [NeZero mm] [NeZero k]
    (hE : E.Prime) (hF : F.Prime) (hD : D.Prime)
    (hF2 : F ≠ 2) (hD2 : D ≠ 2) (hDF : D ≠ F)
    (hm : 2 ≤ m) (hmD : m < D)
    {M : Fin E → Fin E → ℤ}
    (hqmq : ∀ i j : Fin E, ((m : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / E -
          (∑ k, (M k j : ℚ)) / E +
          (∑ k, ∑ l, (M k l : ℚ)) / (E : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (E : ℚ)))
    {count : Fin F → ℕ}
    (hused : ∃ j, 0 < count j)
    (hdvd : ∀ j, E ∣ count j)
    (hle : ∀ j, count j ≤ m)
    (hLcases : L = 1 ∨ L = 2 ∨ L = F ∨ L = 2 * F)
    (heq : F * aF = 2 * (m - 1) * L)
    (heven : Even L)
    {A : Finset (Fin E × Fin F)} {u : Fin E → ℚ}
    {v : Fin F → ℚ}
    (hadd : ∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
      u i + v j)
    (hAne : A.Nonempty) (hAcard : A.card = aF)
    (hcop : Nat.Coprime D (mm * k)) (hd : dd ≤ B)
    {Xg Yg : Finset (PaqBRC.ZeroFamilySupply.G mm k D B)}
    (hs : IsSpectralPair Xg Yg)
    (hN : Xg.card = 4 * m * F) :
    E = 2 ∧ (m = 2 ∨ m = 3) ∧ L = 2 * F ∧ ¬ F ∣ aF ∧
    (∃ j, ∀ i, (i, j) ∈ A) ∧ ¬ D ∣ 4 * m * F ∧
    IsSpectralPair (Xg.image (PaqBRC.ReflectDigit.deleteAxis dd))
        (Yg.image (PaqBRC.ReflectDigit.deleteAxis (B - dd))) ∧
      (Xg.image (PaqBRC.ReflectDigit.deleteAxis dd)).card =
        Xg.card ∧
      (Yg.image (PaqBRC.ReflectDigit.deleteAxis (B - dd))).card =
        Yg.card ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis dd)
        (↑Xg : Set (PaqBRC.ZeroFamilySupply.G mm k D B)) ∧
      Set.InjOn (PaqBRC.ReflectDigit.deleteAxis (B - dd))
        (↑Yg : Set (PaqBRC.ZeroFamilySupply.G mm k D B)) := by
  have hmE : E ≤ m :=
    SquareBatch76B2.m_ge_E_of_counts hused hdvd hle
  have hE2 : E = 2 := by
    by_contra hne
    have hE3 : 3 ≤ E := by
      have := hE.two_le
      omega
    exact SquareBatch75B6.nonfull_qmq_E_ge_three_impossible
      hE3 (le_trans hE3 hmE) hqmq
  subst hE2
  have hm23 : m = 2 ∨ m = 3 :=
    SquareBatch75B6.nonfull_qmq_E_eq_two hm hqmq
  obtain ⟨hL, hndvd, hdel⟩ :=
    SquareBatch76B2.nonfull_deleted_package hD hF hD2 hF2 hDF
      hm23 hmD hLcases heq heven hcop hd hs hN
  have hfullcol : ∃ j, ∀ i, (i, j) ∈ A :=
    SquareBatch76B2.exists_full_col_of_additive hadd hAne
      (by rw [hAcard]; exact hndvd)
  have hspec : ¬ D ∣ 4 * m * F :=
    (SquareBatch75B6.nonfull_spectator_input hD hF hD2 hDF
      hm23 hmD hL (N := 4 * m * F) (by rw [hL]; ring)).1
  exact ⟨rfl, hm23, hL, hndvd, hfullcol, hspec, hdel⟩

/-- **nonfull package（QMQ 修正形）**：同 `τ0` + QMQ
已真导出（`pq_nonfull_qmq78`），raw 参数消去；
剩余显式参数仅 count/L/additive/删除基数
（残余 3/4 的输入）。 -/
theorem pq_nonfull_package78_qmq {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ a b, (SquareBatch77B1.lineLabels X a b).Nonempty →
      (SquareBatch77B1.lineLabels X a b).card < r →
      ∃ τ0 : ℕ, τ0 < r ∧
        (∀ s, 0 < s → s < p →
          ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
        (∀ y ∈ armQ Y, topR y = τ0) ∧
        2 ≤ (SquareBatch77B1.lineLabels X a b).card ∧
        ∀ {L : ℕ} {count : Fin q → ℕ}
          {A : Finset (Fin p × Fin q)} {u : Fin p → ℚ}
          {v : Fin q → ℚ} {dd : ℕ},
          (∃ j, 0 < count j) → (∀ j, p ∣ count j) →
          (∀ j, count j ≤
            (SquareBatch77B1.lineLabels X a b).card) →
          (L = 1 ∨ L = 2 ∨ L = q ∨ L = 2 * q) →
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
            2 * ((SquareBatch77B1.lineLabels X a b).card - 1) *
              L →
          Even L →
          (∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
            u i + v j) →
          A.Nonempty →
          A.card = SquareStar.aCount (Y.image
            SquareStar.ePt) 1 →
          dd ≤ 1 →
          X.card = 4 * (SquareBatch77B1.lineLabels X a b).card *
            q →
          p = 2 ∧
          ((SquareBatch77B1.lineLabels X a b).card = 2 ∨
            (SquareBatch77B1.lineLabels X a b).card = 3) ∧
          L = 2 * q ∧
          ¬ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
          (∃ j, ∀ i, (i, j) ∈ A) ∧
          ¬ r ∣ 4 * (SquareBatch77B1.lineLabels X a b).card *
            q ∧
          IsSpectralPair
            (X.image (PaqBRC.ReflectDigit.deleteAxis dd))
            (Y.image (PaqBRC.ReflectDigit.deleteAxis
              (1 - dd))) ∧
          (X.image (PaqBRC.ReflectDigit.deleteAxis dd)).card =
            X.card ∧
          (Y.image (PaqBRC.ReflectDigit.deleteAxis
              (1 - dd))).card = Y.card ∧
          Set.InjOn (PaqBRC.ReflectDigit.deleteAxis dd)
            (↑X : Set (Sq p q r)) ∧
          Set.InjOn (PaqBRC.ReflectDigit.deleteAxis (1 - dd))
            (↑Y : Set (Sq p q r)) := by
  classical
  intro a b hline hcard_lt
  obtain ⟨τ0, hτ0lt, hτ0P, hτ0Q, hcard2, hqmq_all⟩ :=
    pq_nonfull_qmq78 hhyps h01 hstruct hpq_lt a b hline
      hcard_lt
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨δ, hδ, δ', hδ', hne⟩ :=
    Finset.one_lt_card.mp hcard2
  obtain ⟨M, -, -, -, hqmq⟩ := hqmq_all δ δ' hδ hδ' hne
  refine ⟨τ0, hτ0lt, hτ0P, hτ0Q, hcard2,
    fun hused hdvd hle hLcases heq heven hadd hAne hAcard
      hd hN => ?_⟩
  have hq2 : q ≠ 2 := by
    have := hp.two_le
    omega
  have hr2 : r ≠ 2 := by omega
  have hrq : r ≠ q := Ne.symm hqr
  exact nonfull_back78_qmq (mm := p ^ 2) (k := q ^ 2)
    (B := 1) (Xg := X) (Yg := Y) hp hq hr hq2 hr2 hrq
    hcard2
    hcard_lt hqmq hused hdvd hle hLcases heq heven hadd
    hAne hAcard
    ((((Nat.coprime_primes hr hp).mpr
        (Ne.symm hpr)).pow_right 2).mul_right
      (((Nat.coprime_primes hr hq).mpr hrq).pow_right 2))
    hd hs hN

/-- **nonfull count 真导出**（残余 3 的 count 部分）：
线匹配表 `A(i,j)=#{c∈线: φ_c(i)=j}` 由同 `τ0` 线矩
方程（`ξ=1`）的二维 DFT 与 `i` 无关；`count j =
p·A(0,j)` 满足 back 的三条 count 输入（某处正、
`p∣count`、`count≤m`）。 -/
theorem pq_nonfull_count78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ a b, (SquareBatch77B1.lineLabels X a b).Nonempty →
      (SquareBatch77B1.lineLabels X a b).card < r →
      ∃ τ0 : ℕ, ∃ count : Fin q → ℕ, τ0 < r ∧
        (∀ s, 0 < s → s < p →
          ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
        (∀ y ∈ armQ Y, topR y = τ0) ∧
        2 ≤ (SquareBatch77B1.lineLabels X a b).card ∧
        (∃ j, 0 < count j) ∧ (∀ j, p ∣ count j) ∧
        ∀ j, count j ≤
          (SquareBatch77B1.lineLabels X a b).card := by
  classical
  intro a b hline hcard_lt
  obtain ⟨cP, cQ, cR, habs, hmask, hbranch⟩ :=
    SquareBatch75B6.oneType_pq_geometry75 hhyps h01 hstruct
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨huni0, huni1, -, harmQ, -⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  have ha0 := SquareBatch2B.aCount_pos_sq hp hq hr hY 0
  have ha1 := SquareBatch2B.aCount_pos_sq hp hq hr hY 1
  rcases hbranch with ⟨-, hcP0, hcube, -⟩ | ⟨hqp, -, -, -⟩
  · obtain ⟨a', b', m, d, -, -, hmpos, hdlt, hdich,
      hline_const, -, htrace_int⟩ :=
      SquareBatch78B2.selector_pq_actual hhyps' h01 hstruct
        hpq_lt
    have hline_card : (SquareBatch77B1.lineLabels X a b).card
        = m := hline_const a b hline
    have hd1 : d = 1 := by
      rcases hdich with h | h
      · omega
      · exact h
    obtain ⟨htrace, -⟩ := htrace_int hd1
    have htrace_line : (SquareBatch77B1.lineLabels X a b).card *
        (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) =
        X.card := by rw [hline_card]; exact htrace
    obtain ⟨τ0, hτ0lt, hτ0P, hτ0Q⟩ :=
      pq_nonfull_common_topR78 hhyps' h01 hstruct hpq_lt
        ⟨a, b, hline, hcard_lt⟩
    have hcard2 : 2 ≤ (SquareBatch77B1.lineLabels X a b).card := by
      rw [hline_card]; omega
    set line := SquareBatch77B1.lineLabels X a b with hline_def
    have hcube_ne : ∀ c ∈ line, (cube X a b c).Nonempty := by
      intro c hc
      simp only [hline_def, SquareBatch77B1.lineLabels,
        Finset.mem_filter, Finset.mem_range] at hc
      exact hc.2
    -- 匹配表 A 与选点 pt
    set A : Fin p → Fin q → ℕ := fun i j =>
      (line.filter (fun c => ∃ x ∈ cube X a b c,
        topP x = i.val ∧ topQ x = j.val)).card with hAdef
    have hex : ∀ c : ℕ, ∀ i : Fin p, ∃ x : Sq p q r,
        c ∈ line → x ∈ cube X a b c ∧ topP x = i.val := by
      intro c i
      by_cases hc : c ∈ line
      · obtain ⟨hcard_c, himg_c⟩ := hcube a b c (hcube_ne c hc)
        have hmem : i.val ∈ (cube X a b c).image topP := by
          rw [himg_c]
          exact Finset.mem_range.mpr i.isLt
        obtain ⟨x, hx, htop⟩ := Finset.mem_image.mp hmem
        exact ⟨x, fun _ => ⟨hx, htop⟩⟩
      · exact ⟨0, fun h => absurd h hc⟩
    choose pt hpt using hex
    have hA_eq : ∀ i j, A i j =
        (line.filter (fun c => topQ (pt c i) = j.val)).card := by
      intro i j
      rw [hAdef]
      dsimp only
      congr 1
      apply Finset.filter_congr
      intro c hc
      obtain ⟨hpt_mem, hpt_top⟩ := hpt c i hc
      constructor
      · rintro ⟨x, hx, htopP, htopQ⟩
        have hxx : x = pt c i := by
          by_contra hne
          exact ((hstruct a b c).1 x hx _ hpt_mem hne).1
            (htopP.trans hpt_top.symm)
        rw [← htopQ, hxx]
      · intro htopQ
        exact ⟨pt c i, hpt_mem, hpt_top, htopQ⟩
    -- F t i 与 mode 方程
    set F : ℕ → Fin p → ℂ := fun t i =>
      ∑ j ∈ Finset.range q,
        ((line.filter (fun c => topQ (pt c i) = j)).card : ℂ) *
        star ((ZMod.stdAddChar (1 : ZMod q)) ^ (t * j))
      with hFdef
    have hmode : ∀ s t : ℕ, 0 < s → s < p → 0 < t → t < q →
        ∑ i : Fin p, (ZMod.stdAddChar (1 : ZMod p)) ^
            (s * i.val) * F t i = 0 := by
      intro s t hs0 hs_lt ht0 ht_lt
      have harmQs_ne : (SquareBatch77B1.armQs Y t).Nonempty := by
        rw [← Finset.card_pos,
          SquareBatch77B1.armQs_card_eq_aCount huni1 ht0
            ht_lt]
        exact ha1
      obtain ⟨yF, hyF⟩ := harmQs_ne
      have hyF2 := hyF
      simp only [SquareBatch77B1.armQs, Finset.mem_filter]
        at hyF2
      obtain ⟨hyF_armQ, hlowF⟩ := hyF2
      have hcard_armPs : (SquareBatch77B1.armPs Y s).card =
          SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
        SquareBatch77B1.armPs_card_eq_aCount huni0 hs0 hs_lt
      have hfixed : ∀ x ∈ X,
          SquareBatch2B.proj X (SquareBatch62B4.absP Y cP)
              (fun z => ∑ c ∈ line,
                (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
                  SquareBatch77B1.modeVec X a b c s z) x =
            ∑ c ∈ line,
              (ZMod.stdAddChar (1 : ZMod r)) ^ (c * τ0) *
                SquareBatch77B1.modeVec X a b c s x :=
        fun x hxX => proj_absP_lineVec_eq78 hp hq hr hpq hpr
          hqr hs hY habs hcP0 huni1 harmQ ha1
          (fun a b c u hu v hv hne =>
            ((hstruct a b c).1 u hu v hv hne).2.1)
          (fun a b c hne => (hcube a b c hne).1)
          (fun a b c hne => (hcube a b c hne).2)
          hpq_lt hs0 hs_lt ha0 hline (hτ0P s hs0 hs_lt)
          hcard_armPs htrace_line hxX
      have hmoment := line_moment_sum_eq_zero78 hs hcP0
        hyF_armQ hfixed
      rw [hτ0Q yF hyF_armQ] at hmoment
      have hξ1 : (ZMod.stdAddChar (1 : ZMod r)) ^ τ0 *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^ τ0) = 1 := by
        rw [mul_comm]
        have h := star_stdAddChar_mul_self
          (((τ0 : ℕ)) : ZMod r)
        rwa [stdAddChar_natCast_pow] at h
      rw [hlowF] at hmoment
      simp only [hξ1, one_pow, one_mul] at hmoment
      -- μ_c 展开
      have hμ : ∀ c ∈ line,
          (∑ x ∈ cube X a b c,
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) *
              star ((ZMod.stdAddChar (1 : ZMod q)) ^
                (t * topQ x))) =
          ∑ i : Fin p, (ZMod.stdAddChar (1 : ZMod p)) ^
              (s * i.val) *
            star ((ZMod.stdAddChar (1 : ZMod q)) ^
              (t * topQ (pt c i))) := by
        intro c hc
        apply Finset.sum_bij
          (fun x _ => ⟨topP x, topP_lt hp.pos x⟩)
        · intro x _
          exact Finset.mem_univ _
        · intro x1 hx1 x2 hx2 heq
          by_contra hne12
          have htop : topP x1 = topP x2 := by
            have h := congrArg Fin.val heq
            simpa using h
          exact ((hstruct a b c).1 x1 hx1 x2 hx2 hne12).1 htop
        · intro i _
          obtain ⟨hpt_mem, hpt_top⟩ := hpt c i hc
          refine ⟨pt c i, hpt_mem, ?_⟩
          apply Fin.ext
          simp [hpt_top]
        · intro x hx
          have hptx : pt c ⟨topP x, topP_lt hp.pos x⟩ = x := by
            obtain ⟨hpt_mem, hpt_top⟩ :=
              hpt c ⟨topP x, topP_lt hp.pos x⟩ hc
            by_contra hne
            exact ((hstruct a b c).1 _ hpt_mem x hx hne).1
              hpt_top
          rw [hptx]
      rw [Finset.sum_congr rfl hμ, Finset.sum_comm] at hmoment
      rw [← hmoment]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      congr 1
      -- 内层纤维和 = F t i
      rw [hFdef]
      dsimp only
      have hmaps : ∀ c ∈ line, topQ (pt c i) ∈
          Finset.range q :=
        fun c _ => Finset.mem_range.mpr (topQ_lt hq.pos _)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (f := fun c => star ((ZMod.stdAddChar
          (1 : ZMod q)) ^ (t * topQ (pt c i))))]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_congr rfl (g := fun _ =>
          star ((ZMod.stdAddChar (1 : ZMod q)) ^ (t * j)))
        (fun c hc => by
          rw [(Finset.mem_filter.mp hc).2]),
        Finset.sum_const, nsmul_eq_mul]
    -- F t 与 i 无关（t≠0）：一维 DFT 反演
    have hFconst : ∀ t : ℕ, 0 < t → t < q →
        ∀ i i' : Fin p, F t i = F t i' := by
      intro t ht0 ht_lt i i'
      have hinv : ∀ i0 : Fin p, (p : ℂ) * F t i0 =
          ∑ i1 : Fin p, F t i1 := by
        intro i0
        have horth : (p : ℂ) * F t i0 =
            ∑ s ∈ Finset.range p,
              star ((ZMod.stdAddChar (1 : ZMod p)) ^
                (s * i0.val)) *
              (∑ i1 : Fin p, F t i1 *
                (ZMod.stdAddChar (1 : ZMod p)) ^
                  (s * i1.val)) := by
          rw [Finset.sum_congr rfl (g := fun s =>
              ∑ i1 : Fin p, F t i1 *
                (star ((ZMod.stdAddChar (1 : ZMod p)) ^
                    (s * i0.val)) *
                  (ZMod.stdAddChar (1 : ZMod p)) ^
                    (s * i1.val)))
            (fun s _ => by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i1 _
              ring), Finset.sum_comm,
            Finset.sum_congr rfl (g := fun i1 =>
              F t i1 * (if i0 = i1 then (p : ℂ) else 0))
            (fun i1 _ => by
              rw [← Finset.mul_sum, char_orth78 hp i0 i1]),
            Finset.sum_eq_single i0]
          · rw [if_pos rfl]; ring
          · intro i1 _ hne
            simp [Ne.symm hne]
          · intro h
            simp at h
        have hmode' : ∀ s : ℕ, 0 < s → s < p →
            (∑ i1 : Fin p, F t i1 *
              (ZMod.stdAddChar (1 : ZMod p)) ^
                (s * i1.val)) = 0 := by
          intro s hs0 hs_lt
          have h := hmode s t hs0 hs_lt ht0 ht_lt
          rw [← h]
          apply Finset.sum_congr rfl
          intro i1 _
          ring
        rw [horth, Finset.sum_eq_single 0]
        · simp
        · intro s hs_range hs_ne
          rw [hmode' s (Nat.pos_of_ne_zero hs_ne)
            (Finset.mem_range.mp hs_range), mul_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr hp.pos) h
      have hpC : (p : ℂ) ≠ 0 := by
        exact_mod_cast hp.pos.ne'
      have h2 := hinv i
      have h3 := hinv i'
      rw [← h3] at h2
      exact mul_left_cancel₀ hpC h2
    -- F 0 i = 线长
    have hF0 : ∀ i : Fin p, F 0 i = (line.card : ℂ) := by
      intro i
      rw [hFdef]
      dsimp only
      simp only [Nat.zero_mul, pow_zero, star_one, mul_one]
      have hmaps : ∀ c ∈ line, topQ (pt c i) ∈
          Finset.range q :=
        fun c _ => Finset.mem_range.mpr (topQ_lt hq.pos _)
      have h := Finset.card_eq_sum_card_fiberwise hmaps
      rw [← Nat.cast_sum, ← h]
    -- A 与 i 无关
    have hA_indep : ∀ i i' : Fin p, ∀ j : Fin q,
        A i j = A i' j := by
      intro i i' j
      have hqA : ∀ i0 : Fin p, (q : ℂ) * (A i0 j : ℂ) =
          ∑ t ∈ Finset.range q, F t i0 *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (t * j.val) := by
        intro i0
        rw [hA_eq i0 j]
        have h1 : ∑ t ∈ Finset.range q, F t i0 *
              (ZMod.stdAddChar (1 : ZMod q)) ^ (t * j.val) =
            ∑ j' ∈ Finset.range q,
              ((line.filter (fun c =>
                topQ (pt c i0) = j')).card : ℂ) *
              (∑ t ∈ Finset.range q,
                star ((ZMod.stdAddChar (1 : ZMod q)) ^
                  (t * j')) *
                (ZMod.stdAddChar (1 : ZMod q)) ^
                  (t * j.val)) := by
          rw [Finset.sum_congr rfl (g := fun t =>
              ∑ j' ∈ Finset.range q,
                ((line.filter (fun c =>
                  topQ (pt c i0) = j')).card : ℂ) *
                (star ((ZMod.stdAddChar (1 : ZMod q)) ^
                    (t * j')) *
                  (ZMod.stdAddChar (1 : ZMod q)) ^
                    (t * j.val)))
            (fun t _ => by
              rw [hFdef]
              dsimp only
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j' _
              ring), Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j' _
          rw [Finset.mul_sum]
        rw [h1, Finset.sum_eq_single j.val]
        · have horth := char_orth78 hq ⟨j.val, j.isLt⟩ j
          simp only [Fin.mk.injEq, ↓reduceIte] at horth
          rw [horth]
          ring
        · intro j' hj' hne
          have horth := char_orth78 hq
            ⟨j', Finset.mem_range.mp hj'⟩ j
          rw [if_neg] at horth
          · rw [horth, mul_zero]
          · intro heq
            apply hne
            have h := congrArg Fin.val heq
            simpa using h
        · intro h
          exact absurd (Finset.mem_range.mpr j.isLt) h
      have hsum_eq : ∑ t ∈ Finset.range q, F t i *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (t * j.val) =
          ∑ t ∈ Finset.range q, F t i' *
            (ZMod.stdAddChar (1 : ZMod q)) ^ (t * j.val) := by
        apply Finset.sum_congr rfl
        intro t ht
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · rw [hF0 i, hF0 i']
        · rw [hFconst t ht0 (Finset.mem_range.mp ht) i i']
      have hqC : (q : ℂ) ≠ 0 := by
        exact_mod_cast hq.pos.ne'
      have hcast : (A i j : ℂ) = (A i' j : ℂ) :=
        mul_left_cancel₀ hqC (by
          rw [hqA i, hqA i', hsum_eq])
      exact_mod_cast hcast
    -- count 组装
    refine ⟨τ0, fun j => p * A ⟨0, hp.pos⟩ j, hτ0lt, hτ0P,
      hτ0Q, hcard2, ?_, fun j => Dvd.intro _ rfl, ?_⟩
    · obtain ⟨c0, hc0⟩ := hline
      refine ⟨⟨topQ (pt c0 ⟨0, hp.pos⟩), topQ_lt hq.pos _⟩,
        ?_⟩
      have hApos : 0 < A ⟨0, hp.pos⟩
          ⟨topQ (pt c0 ⟨0, hp.pos⟩), topQ_lt hq.pos _⟩ := by
        rw [hA_eq]
        apply Finset.card_pos.mpr
        exact ⟨c0, Finset.mem_filter.mpr ⟨hc0, rfl⟩⟩
      exact Nat.mul_pos hp.pos hApos
    · intro j
      have hsumA : ∑ i : Fin p, A i j =
          p * A ⟨0, hp.pos⟩ j := by
        rw [Finset.sum_congr rfl
          (g := fun _ => A ⟨0, hp.pos⟩ j)
          (fun i _ => hA_indep i ⟨0, hp.pos⟩ j),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      dsimp only
      rw [← hsumA]
      have hpair : ∑ i : Fin p, A i j =
          ((Finset.univ ×ˢ line).filter
            (fun ic : Fin p × ℕ => ∃ x ∈ cube X a b ic.2,
              topP x = ic.1.val ∧ topQ x = j.val)).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (t := Finset.univ) (f := Prod.fst)
          (fun ic _ => Finset.mem_univ ic.1)]
        apply Finset.sum_congr rfl
        intro i _
        rw [hAdef]
        dsimp only
        apply Finset.card_bij (fun c _ => (i, c))
        · intro c hc
          obtain ⟨hc_line, hP⟩ := Finset.mem_filter.mp hc
          apply Finset.mem_filter.mpr
          constructor
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_product.mpr
              ⟨Finset.mem_univ i, hc_line⟩, hP⟩
          · rfl
        · intro c1 _ c2 _ heq
          exact congrArg Prod.snd heq
        · intro ic hic
          obtain ⟨hicP, hfst⟩ := Finset.mem_filter.mp hic
          obtain ⟨hic_prod, hP⟩ := Finset.mem_filter.mp hicP
          obtain ⟨-, hc_line⟩ :=
            Finset.mem_product.mp hic_prod
          refine ⟨ic.2, Finset.mem_filter.mpr ⟨hc_line, ?_⟩,
            ?_⟩
          · obtain ⟨x, hx, htopP, htopQ⟩ := hP
            exact ⟨x, hx, by rw [htopP, hfst], htopQ⟩
          · exact Prod.ext_iff.mpr ⟨hfst.symm, rfl⟩
      rw [hpair]
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro ic hic
        exact (Finset.mem_product.mp
          (Finset.mem_filter.mp hic).1).2
      · intro ic1 hic1 ic2 hic2 heq
        obtain ⟨-, x1, hx1, htopP1, htopQ1⟩ :=
          Finset.mem_filter.mp hic1
        obtain ⟨-, x2, hx2, htopP2, htopQ2⟩ :=
          Finset.mem_filter.mp hic2
        have hxx : x1 = x2 := by
          by_contra hne
          rw [← heq] at hx2
          exact ((hstruct a b ic1.2).1 x1 hx1 x2 hx2 hne).2.1
            (htopQ1.trans htopQ2.symm)
        apply Prod.ext_iff.mpr
        constructor
        · apply Fin.ext
          rw [← htopP1, hxx, htopP2]
        · exact heq

  · exact (Nat.lt_asymm hpq_lt hqp).elim

/-- **nonfull `p=2`、线长 `2∨3` 无条件**（QMQ+count）：
count 给 `p≤m`，`p≥3` 时 75B6 QMQ 不可能。 -/
theorem pq_nonfull_p_eq_two78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ a b, (SquareBatch77B1.lineLabels X a b).Nonempty →
      (SquareBatch77B1.lineLabels X a b).card < r →
      p = 2 ∧ ((SquareBatch77B1.lineLabels X a b).card = 2 ∨
        (SquareBatch77B1.lineLabels X a b).card = 3) := by
  classical
  intro a b hline hcard_lt
  obtain ⟨-, -, -, -, hcard2, hqmq_all⟩ :=
    pq_nonfull_qmq78 hhyps h01 hstruct hpq_lt a b hline
      hcard_lt
  obtain ⟨-, count, -, -, -, -, hused, hdvd, hle⟩ :=
    pq_nonfull_count78 hhyps h01 hstruct hpq_lt a b hline
      hcard_lt
  have hhyps' := hhyps
  obtain ⟨hp, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hhyps
  obtain ⟨δ, hδ, δ', hδ', hne⟩ :=
    Finset.one_lt_card.mp hcard2
  obtain ⟨M, -, -, -, hqmq⟩ := hqmq_all δ δ' hδ hδ' hne
  have hmE : p ≤ (SquareBatch77B1.lineLabels X a b).card :=
    SquareBatch76B2.m_ge_E_of_counts hused hdvd hle
  have hp2 : p = 2 := by
    by_contra hne2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact SquareBatch75B6.nonfull_qmq_E_ge_three_impossible
      hp3 (le_trans hp3 hmE) hqmq
  subst hp2
  exact ⟨rfl, SquareBatch75B6.nonfull_qmq_E_eq_two hcard2
    hqmq⟩

/-- **nonfull package v2**：同 `τ0`、QMQ、count、
`p=2`、线长 `2∨3` 全部真导出消参；剩余显式参数
仅 `L` 四情形、`q·a₁=2(m-1)L`、`Even L`、armQ
additive 表、删除基数（残余 3 后半/4 输入）。 -/
theorem pq_nonfull_package78_v2 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) :
    ∀ a b, (SquareBatch77B1.lineLabels X a b).Nonempty →
      (SquareBatch77B1.lineLabels X a b).card < r →
      ∃ τ0 : ℕ, τ0 < r ∧
        (∀ s, 0 < s → s < p →
          ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
        (∀ y ∈ armQ Y, topR y = τ0) ∧
        p = 2 ∧
        ((SquareBatch77B1.lineLabels X a b).card = 2 ∨
          (SquareBatch77B1.lineLabels X a b).card = 3) ∧
        ∀ {L : ℕ} {A : Finset (Fin p × Fin q)}
          {u : Fin p → ℚ} {v : Fin q → ℚ} {dd : ℕ},
          (L = 1 ∨ L = 2 ∨ L = q ∨ L = 2 * q) →
          q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
            2 * ((SquareBatch77B1.lineLabels X a b).card - 1) *
              L →
          Even L →
          (∀ i j, (if (i, j) ∈ A then (1 : ℚ) else 0) =
            u i + v j) →
          A.Nonempty →
          A.card = SquareStar.aCount (Y.image
            SquareStar.ePt) 1 →
          dd ≤ 1 →
          X.card = 4 * (SquareBatch77B1.lineLabels X a b).card *
            q →
          L = 2 * q ∧
          ¬ q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
          (∃ j, ∀ i, (i, j) ∈ A) ∧
          ¬ r ∣ 4 * (SquareBatch77B1.lineLabels X a b).card *
            q ∧
          IsSpectralPair
            (X.image (PaqBRC.ReflectDigit.deleteAxis dd))
            (Y.image (PaqBRC.ReflectDigit.deleteAxis
              (1 - dd))) ∧
          (X.image (PaqBRC.ReflectDigit.deleteAxis dd)).card =
            X.card ∧
          (Y.image (PaqBRC.ReflectDigit.deleteAxis
              (1 - dd))).card = Y.card ∧
          Set.InjOn (PaqBRC.ReflectDigit.deleteAxis dd)
            (↑X : Set (Sq p q r)) ∧
          Set.InjOn (PaqBRC.ReflectDigit.deleteAxis (1 - dd))
            (↑Y : Set (Sq p q r)) := by
  classical
  intro a b hline hcard_lt
  obtain ⟨τ0, hτ0lt, hτ0P, hτ0Q, hcard2, hrest⟩ :=
    pq_nonfull_package78_qmq hhyps h01 hstruct hpq_lt a b
      hline hcard_lt
  obtain ⟨-, count, -, -, -, -, hused, hdvd, hle⟩ :=
    pq_nonfull_count78 hhyps h01 hstruct hpq_lt a b hline
      hcard_lt
  obtain ⟨hp2, hm23⟩ :=
    pq_nonfull_p_eq_two78 hhyps h01 hstruct hpq_lt a b hline
      hcard_lt
  refine ⟨τ0, hτ0lt, hτ0P, hτ0Q, hp2, hm23,
    fun hLcases heq heven hadd hAne hAcard hd hN => ?_⟩
  obtain ⟨-, -, hL, hndvd, hfullcol, hspec, hdel⟩ :=
    hrest hused hdvd hle hLcases heq heven hadd hAne hAcard
      hd hN
  exact ⟨hL, hndvd, hfullcol, hspec, hdel⟩

/-! ## 回归与公理审计 -/

/-- 回归：item1 同 `τ0` 真调用。 -/
theorem example78b4_common_topR {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q)
    (hmr : ∃ a b, (SquareBatch77B1.lineLabels X a b).Nonempty ∧
      (SquareBatch77B1.lineLabels X a b).card < r) :
    ∃ τ0 : ℕ, τ0 < r ∧
      (∀ s, 0 < s → s < p →
        ∀ y ∈ SquareBatch77B1.armPs Y s, topR y = τ0) ∧
      ∀ y ∈ armQ Y, topR y = τ0 :=
  pq_nonfull_common_topR78 hhyps h01 hstruct hpq_lt hmr

/-- 回归：QMQ 抽象提取真调用（`E=2,m=3` 形）。 -/
theorem example78b4_qmq_extract {M : Fin 2 → Fin 2 → ℤ}
    (hmode : ∀ s : ℕ, 0 < s → s < 2 → ∀ i : Fin 2,
      ∑ j : Fin 2, (M i j : ℂ) *
          (ZMod.stdAddChar (1 : ZMod 2)) ^ (s * j.val) =
        -(1 / ((3 : ℂ) - 1)) *
          (ZMod.stdAddChar (1 : ZMod 2)) ^ (s * i.val)) :
    ∀ i j : Fin 2, ((3 : ℚ) - 1) *
        ((M i j : ℚ) - (∑ k, (M i k : ℚ)) / 2 -
          (∑ k, (M k j : ℚ)) / 2 +
          (∑ k, ∑ l, (M k l : ℚ)) / (2 : ℚ) ^ 2) =
      -((if i = j then 1 else 0) - 1 / (2 : ℚ)) :=
  qmq_of_mode_eq78 (by norm_num) (by norm_num) hmode

/-- 回归：package v2 真调用（结论投影）。 -/
theorem example78b4_package_v2 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (hstruct : ∀ a b c : ℕ,
      (∀ x ∈ cube X a b c, ∀ x' ∈ cube X a b c, x ≠ x' →
        topP x ≠ topP x' ∧ topQ x ≠ topQ x' ∧
          topR x = topR x') ∧
      (cube X a b c).card ≤ min p q)
    (hpq_lt : p < q) {a b : ℕ}
    (hline : (SquareBatch77B1.lineLabels X a b).Nonempty)
    (hcard_lt : (SquareBatch77B1.lineLabels X a b).card < r) :
    p = 2 ∧ ((SquareBatch77B1.lineLabels X a b).card = 2 ∨
      (SquareBatch77B1.lineLabels X a b).card = 3) := by
  obtain ⟨-, -, -, -, hp2, hm23, -⟩ :=
    pq_nonfull_package78_v2 hhyps h01 hstruct hpq_lt a b
      hline hcard_lt
  exact ⟨hp2, hm23⟩

#check @pq_nonfull_common_topR78
#check @pq_nonfull_qmq78
#check @pq_nonfull_count78
#check @pq_nonfull_package78_v2
#print axioms pq_nonfull_common_topR78
#print axioms pq_nonfull_qmq78
#print axioms pq_nonfull_count78
#print axioms pq_nonfull_package78_v2
#print axioms example78b4_qmq_extract

/-! ## 残余登记（78B4 后）

已闭：残余 1（F-arm 同 `τ0`，`pq_nonfull_common_topR78`）；
残余 2 修正形（QMQ 真导出 `pq_nonfull_qmq78` +
`nonfull_back78_qmq`/`pq_nonfull_package78_qmq`；
78B2 raw 参数强于几何、不可证，反例见
`pq_nonfull_qmq78` 文档）；残余 3 的 count 部分
（`pq_nonfull_count78`）与由此的 `p=2`、线长 `2∨3`
（`pq_nonfull_p_eq_two78`，package v2 消参）。

`hPQ` 本体未闭。剩余 exact 卡点：
3'. `L=|S|` 识别与四情形 `L∈{1,2,q,2q}`、
    `q·a₁=2(m-1)L`、`Even L`、armQ additive 表
    `A⊆Fin p×Fin q`（`|A|=a₁`、指示 additive）的
    真识别——`S` ordinary spectral from saturated
    true slots 未接线。
4. 删除谱对（`deleteAxis` 像，package v2 结论内）
   ⇒ 原 `TilesG X ∧ TilesG Y` 回搬未证；
   且 `X.card=4mq` 输入本身待由 3' 推出
   （现仅 `X.card=m·p·a₀`、mask）。
5. full 支（线长 `=r`）：`S` 真识别、`S×C_r` 坐标、
   Y shear Fourier 完整避零、`L=pq` 范数、
   `L∈{1,p}` 回搬，全未动（78B2 full package
   参数原样）。
6. `q<p` 镜像组装未做（77B1 `swap12` 运输件在，
   armP/armQ 互换的陈述翻译待写）。 -/

end PaqBRC.SquareBatch78B4
