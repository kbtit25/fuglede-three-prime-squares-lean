module

public import PaqBRC.SquareBatch78C1
public import PaqBRC.SquareBatch78B1
public import PaqBRC.SquareBatch77B3

@[expose] public section

/-!
# 三平方 batch78 线 C4：hB3P 残余攻坚（承接 78C1）

派单 batch78 C4：78C1 残余三项——
1. `hsmall`/`hlargeQ`/`hlargeR` 三包真导；
2. middle 线立方 card（palette 线型不变）线内型
   一致性组装（线矩阵标签集子集版）；
3. `hoffP` 余情形：同 `(a',b')` 异 `c'` 对端 PR 型
   incoming `λ_R` 镜像 + 对端 PQ 型跨型聚合块反向。
目标 hB3P 本体真闭（77B3 参数逐字）。

路线（note221 §3-5 + root B/C，边写边编）：
§1 incoming `λ_R` 镜像（63B4 缺向，64C2 absR 局部形
   + 62B4 incoming_annihilation_R_P 直写）；
§2 跨型反向：聚合块伴随常数性（零和测试向量
   `δ_x-δ_x'` + Hermitian）+ 单模式 dest 形
   `K·ζ_p^{s·topP x}`（topP 单射、card≥2 杀常数）；
§3 子集线矩阵 rank=trace+selector（P-mode，标签集
   `S ⊆ range r` 任意子集，型一致性由此组装）；
§4 Q-mode 子集线 / P-mode 变 Q 子集线 / R-mode
   子集线（轴置换搬运）；
§5 各支 off-line 全闭 + 线方程组装
   （small 矛盾 / large 整除包 / middle 数值包）；
§6 hB3P 本体（77B3 签名逐字）。

无 sorry/admit/自定义公理/新 supply Prop；不改旧签名、
不改根。残余登记见文末。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch78C4

open Finset
open PaqBRC.SquareBranches
open PaqBRC.SquareBatch62B4 (absP absQ absR CenterAbsorption)
open PaqBRC.SquareBatch63B4 (applyVec)
open PaqBRC.SquareBatch77B1 (armPs armQs modeVec dOf dOfQ
  lineLabels lineMatrix lineEnum srcEnum srcWeight
  modeFactor modeCoeff)
open PaqBRC.SquareBatch78C1 (modeVecQ lineLabelsQ dOfPQ)

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

/-! ## §1 incoming `λ_R` 镜像（63B4 缺向）

目标立方 `(a,b,c)` 顶 R 单射、常数行和分子
`((r-k)a₂ + k·|cR|) ≠ 0` 时，沿 R 边 incoming 的
`Q_P` 入口在目标立方上逐点为零。63B4
`incoming_P_eq_zero_of_lambdaQ_ne` 的 Q↔R 镜像：
局部块换 64C2 `entry_absR_cube_form`，湮灭换 62B4
`incoming_annihilation_R_P`。 -/

/-- **incoming P 逐点消失（R 边，63B4 缺向镜像）**。 -/
theorem incoming_P_eq_zero_of_lambdaR_ne
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harm : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c : ℕ} {z : Sq p q r} (hz : z ∈ X)
    (hzP : lowP z = a) (hzQ : lowQ z = b) (hzR : lowR z ≠ c)
    (hinj : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hlam : ((r : ℂ) - (cube X a b c).card) *
        SquareStar.aCount (Y.image SquareStar.ePt) 2 +
      (cube X a b c).card * cR.card ≠ 0) :
    ∀ w ∈ cube X a b c,
      SquareBatch58B2.entry X (absP Y cP) w z = 0 := by
  classical
  by_cases hcube : (cube X a b c).Nonempty
  · obtain ⟨x0, hx0⟩ := hcube
    obtain ⟨hx0X, -, -, -⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx0
    have hN : (X.card : ℂ) ≠ 0 :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨x0, hx0X⟩).ne'
    apply SquareBatch63B4.eq_zero_of_annihilated_local
      (E := SquareBatch58B2.entry X (absR Y cR))
      (v := fun w => SquareBatch58B2.entry X (absP Y cP) w z)
      (a := (r : ℂ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 2 / X.card)
      (b := ((cR.card : ℂ) -
        SquareStar.aCount (Y.image SquareStar.ePt) 2) / X.card)
    · intro x hx w hw
      exact SquareBatch64C2.entry_absR_cube_form hp hq hr hpq
        hpr hqr hs hY habs.hsubR huni harm hx hw hinj
    · apply div_ne_zero _ hN
      exact mul_ne_zero (by exact_mod_cast hr.pos.ne')
        (by exact_mod_cast ha2.ne')
    · have hcalc : (r : ℂ) *
            SquareStar.aCount (Y.image SquareStar.ePt) 2 /
            (X.card : ℂ) +
          (cube X a b c).card *
            (((cR.card : ℂ) -
              SquareStar.aCount (Y.image SquareStar.ePt) 2) /
              (X.card : ℂ)) =
          (((r : ℂ) - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 2 +
            (cube X a b c).card * cR.card) / (X.card : ℂ) := by
        field_simp
        ring
      rw [hcalc]
      exact div_ne_zero hlam hN
    · intro x hx
      obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
        SquareBatch62B4.lows_of_mem_cube hx
      have h := SquareBatch62B4.incoming_annihilation_R_P hp hq
        hr hpq hpr hqr hs hY.1 habs hxX hz
        (by rw [hxR]; exact Ne.symm hzR)
        (by rw [hxP, hzP]) (by rw [hxQ, hzQ])
      rwa [hxP, hxQ, hxR] at h
  · intro w hw
    exact absurd ⟨w, hw⟩ hcube

/-! ## §2 跨型聚合块反向：伴随常数性 + 单模式 dest 形

76B3 cross 两向只闭 PQ→PR（R 边）与 PR→PQ（Q 边）。
反向（PR→PQ R 边、PQ→PR Q 边）由伴随得：聚合块
`M_{C,D}` 湮灭 `D` 零和子空间 ⇒ `M_{D,C} w`（`w`
支在 `C`）在 `D` 上为常数向量（测试向量
`δ_x-δ_x'` + entry Hermitian）。单模式投影在 dest
立方上形如 `K·ζ_p^{s·topP x}`，dest topP 单射且
card≥2、`0<s<p` 时非常数除非 `K=0`，故反向消失。
root C（78C1 §1）把聚合消失传到单模式。 -/

/-- **伴随常数性**：`applyVec A` 把 `D` 上零和支向量
在 `C` 上全杀 ⇒ 任意支在 `C` 的 `w` 的 `applyVec A w`
在 `D` 上常数。 -/
theorem applyVec_const_of_cross_zero
    {X A C D : Finset (Sq p q r)} {w : Sq p q r → ℂ}
    (hcross : ∀ v : Sq p q r → ℂ,
      (∀ t ∈ X, t ∉ D → v t = 0) →
      (∑ t ∈ D, v t = 0) →
      ∀ t ∈ C, applyVec X A v t = 0)
    (hCsub : C ⊆ X) (hDsub : D ⊆ X)
    (hsupp : ∀ t ∈ X, t ∉ C → w t = 0)
    {x x' : Sq p q r} (hx : x ∈ D) (hx' : x' ∈ D) :
    applyVec X A w x = applyVec X A w x' := by
  classical
  -- 测试向量 δ_x - δ_x' 给 entry A t x = entry A t x'（t ∈ C）
  have hentry : ∀ t ∈ C,
      SquareBatch58B2.entry X A t x =
        SquareBatch58B2.entry X A t x' := by
    intro t ht
    by_cases hxx' : x = x'
    · rw [hxx']
    · have hv := hcross
        (fun u => (if u = x then (1 : ℂ) else 0) -
          (if u = x' then 1 else 0))
        (by
          intro u _ huD
          have h1 : u ≠ x := fun e => huD (e ▸ hx)
          have h2 : u ≠ x' := fun e => huD (e ▸ hx')
          simp [h1, h2])
        (by
          rw [Finset.sum_sub_distrib,
            Finset.sum_ite_eq' D x (fun _ => (1 : ℂ)),
            Finset.sum_ite_eq' D x' (fun _ => (1 : ℂ)),
            if_pos hx, if_pos hx']
          ring)
        t ht
      unfold applyVec at hv
      rw [← Finset.sum_subset hDsub
        (fun u huX huD => by
          have h1 : u ≠ x := fun e => huD (e ▸ hx)
          have h2 : u ≠ x' := fun e => huD (e ▸ hx')
          simp [h1, h2])] at hv
      rw [Finset.sum_congr rfl (g := fun u =>
          SquareBatch58B2.entry X A t u *
            ((if u = x then (1 : ℂ) else 0) -
              (if u = x' then 1 else 0)))
        (fun u _ => rfl)] at hv
      have hsum : ∑ u ∈ D, SquareBatch58B2.entry X A t u *
            ((if u = x then (1 : ℂ) else 0) -
              (if u = x' then 1 else 0)) =
          SquareBatch58B2.entry X A t x -
            SquareBatch58B2.entry X A t x' := by
        rw [Finset.sum_congr rfl (g := fun u =>
            (if u = x then SquareBatch58B2.entry X A t u else 0) -
              (if u = x' then
                SquareBatch58B2.entry X A t u else 0))
          (fun u _ => by
            by_cases h1 : u = x <;> by_cases h2 : u = x' <;>
              simp [h1, h2, hxx', Ne.symm hxx']),
          Finset.sum_sub_distrib,
          Finset.sum_ite_eq' D x
            (fun u => SquareBatch58B2.entry X A t u),
          Finset.sum_ite_eq' D x'
            (fun u => SquareBatch58B2.entry X A t u),
          if_pos hx, if_pos hx']
      rw [hsum] at hv
      exact sub_eq_zero.mp hv
  unfold applyVec
  rw [← Finset.sum_subset hCsub
      (fun t htX htC => by rw [hsupp t htX htC, mul_zero]),
    ← Finset.sum_subset hCsub
      (fun t htX htC => by rw [hsupp t htX htC, mul_zero])]
  apply Finset.sum_congr rfl
  intro t ht
  have htX : t ∈ X := hCsub ht
  have hxX : x ∈ X := hDsub hx
  have hx'X : x' ∈ X := hDsub hx'
  have h1 := SquareBatch58B2.entry_hermitian
    (A := A) hxX htX
  have h2 := SquareBatch58B2.entry_hermitian
    (A := A) hx'X htX
  rw [hentry t ht] at h1
  rw [← h2] at h1
  rw [show SquareBatch58B2.entry X A x t =
      SquareBatch58B2.entry X A x' t from
    star_injective h1]

/-- `ζ_p^{s·u} ≠ ζ_p^{s·v}`（`0<s<p`、`u≠v<p`）。 -/
theorem zeta_pow_ne_of_ne (hp : p.Prime) {s u v : ℕ}
    (hs0 : 0 < s) (hs : s < p) (hu : u < p) (hv : v < p)
    (hne : u ≠ v) :
    (ZMod.stdAddChar (1 : ZMod p)) ^ (s * u) ≠
      (ZMod.stdAddChar (1 : ZMod p)) ^ (s * v) := by
  intro heq
  have h1 : (ZMod.stdAddChar (1 : ZMod p)) ^
        (s * (u + p - v)) = 1 := by
    have hmul := congrArg
      (fun t => t * (ZMod.stdAddChar (1 : ZMod p)) ^
        (s * (p - v))) heq
    rw [← pow_add, ← pow_add] at hmul
    have e1 : s * u + s * (p - v) = s * (u + p - v) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_add]
      have hle1 : s * v ≤ s * p :=
        Nat.mul_le_mul_left s hv.le
      omega
    have e2 : s * v + s * (p - v) = s * p := by
      rw [Nat.mul_sub]
      have : s * v ≤ s * p :=
        Nat.mul_le_mul_left s hv.le
      omega
    rw [e1, e2] at hmul
    have hζp : (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
      rw [← stdAddChar_natCast_pow]
      simp
    have hsp : (ZMod.stdAddChar (1 : ZMod p)) ^ (s * p) = 1 := by
      rw [mul_comm s p, pow_mul, hζp, one_pow]
    rw [hsp] at hmul
    exact hmul
  have hdvd : p ∣ s * (u + p - v) :=
    ((CoarseChar.prim p).pow_eq_one_iff_dvd _).mp h1
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
  · exact absurd (Nat.le_of_dvd hs0 h) (by omega)
  · have hpos : 0 < u + p - v := by omega
    have hle := Nat.le_of_dvd hpos h
    obtain ⟨k, hk⟩ := h
    have hk1 : k = 1 := by
      by_contra hk1
      have : 2 * p ≤ u + p - v := by
        rw [hk]
        have hk2 : 2 ≤ k := by
          by_contra hk2
          push_neg at hk2
          interval_cases k <;> simp_all
        have h2pk : p * 2 ≤ p * k :=
          Nat.mul_le_mul_left p hk2
        omega
      omega
    rw [hk1, mul_one] at hk
    exact hne (by omega)

/-- **单模式 dest 形**：源立方 `(a,b,c)`、dest 立方
同 `lowP` 且同 `lowQ` 或同 `lowR` 时，单模式投影在
dest 上 `= K·ζ_p^{s·topP x}`（`K` 只依赖两立方）。 -/
theorem proj_armPs_modeVec_dest_form
    {X Y : Finset (Sq p q r)} {a b c b' c' s : ℕ}
    (hbc : b' = b ∨ c' = c) :
    ∃ K : ℂ, ∀ x ∈ cube X a b' c',
      SquareBatch2B.proj X (armPs Y s)
          (modeVec X a b c s) x =
        K * (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) := by
  classical
  rcases hbc with rfl | rfl
  · -- 同 (a,b)：76B1 入口公式
    refine ⟨∑ z ∈ cube X a b' c,
      (star ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP z * s)) *
        ((X.card : ℂ)⁻¹ *
          ∑ y ∈ (armP Y).filter (fun y => lowP y = s),
            ((ZMod.stdAddChar (1 : ZMod r)) ^ c' *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^ c)) ^
              topR y)) * modeVec X a b' c s z, fun x hx => ?_⟩
    obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    rw [SquareBatch58B2.proj_expanded,
      ← Finset.sum_subset (Finset.filter_subset _ _)
        (s₁ := cube X a b' c)
        (fun z _ hzC => by
          unfold modeVec; simp [hzC]),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hz
    have hentry := SquareBatch76B1.entry_armP_filter_lowP76
      (X := X) (Y := Y) hzX s (hxP.trans hzP.symm)
      (hxQ.trans hzQ.symm)
    rw [hxR, hzR] at hentry
    show SquareBatch58B2.entry X (armPs Y s) x z *
        modeVec X a b' c s z = _
    rw [show armPs Y s =
        (armP Y).filter (fun y => lowP y = s) from rfl,
      hentry, mul_comm s (topP x)]
    ring
  · -- 同 (a,c)：入口公式 Q↔R 镜像（逐项相位）
    refine ⟨∑ z ∈ cube X a b c',
      (star ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP z * s)) *
        ((X.card : ℂ)⁻¹ *
          ∑ y ∈ (armP Y).filter (fun y => lowP y = s),
            ((ZMod.stdAddChar (1 : ZMod q)) ^ b' *
              star ((ZMod.stdAddChar (1 : ZMod q)) ^ b)) ^
              topQ y)) * modeVec X a b c' s z, fun x hx => ?_⟩
    obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    rw [SquareBatch58B2.proj_expanded,
      ← Finset.sum_subset (Finset.filter_subset _ _)
        (s₁ := cube X a b c')
        (fun z _ hzC => by
          unfold modeVec; simp [hzC]),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hzX, hzP, hzQ, hzR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hz
    have hentry : SquareBatch58B2.entry X
          ((armP Y).filter fun y => lowP y = s) x z =
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^
            (topP z * s))) *
        ((X.card : ℂ)⁻¹ *
          ∑ y ∈ (armP Y).filter (fun y => lowP y = s),
            ((ZMod.stdAddChar (1 : ZMod q)) ^ lowQ x *
              star ((ZMod.stdAddChar (1 : ZMod q)) ^
                lowQ z)) ^ topQ y) := by
      rw [SquareBatch58B2.entry_formula hzX, Finset.mul_sum]
      rw [Finset.sum_congr rfl (g := fun y =>
        ((ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) *
          star ((ZMod.stdAddChar (1 : ZMod p)) ^
            (topP z * s))) *
        ((X.card : ℂ)⁻¹ *
          ((ZMod.stdAddChar (1 : ZMod q)) ^ lowQ x *
            star ((ZMod.stdAddChar (1 : ZMod q)) ^
              lowQ z)) ^ topQ y))]
      · rw [← Finset.mul_sum, ← Finset.mul_sum]
      · intro y hy
        obtain ⟨hyarm, hys⟩ := Finset.mem_filter.mp hy
        obtain ⟨hyY, hyQ, hyR, hyP⟩ :=
          Finset.mem_filter.mp hyarm
        have hratio : productChar x y *
            star (productChar z y) =
            productChar (x - z) y := by
          rw [mul_comm]
          exact star_productChar_mul z x y
        rw [hratio]
        unfold productChar
        have hp_axis : ZMod.stdAddChar ((x - z).1 * y.1) =
            (ZMod.stdAddChar (1 : ZMod p)) ^ (topP x * s) *
              star ((ZMod.stdAddChar (1 : ZMod p)) ^
                (topP z * s)) := by
          have h := stdAddChar_mul_cube
            (x.1 - z.1) y.1 (a := s) hys
          have hlow : (x.1 - z.1).val % p = 0 :=
            SquareBatch76B1.sub_val_mod_eq_zero76
              (hxP.trans hzP.symm)
          rw [show (x - z).1 = x.1 - z.1 from rfl, h, hlow]
          simp only [pow_zero, one_pow, mul_one]
          exact SquareBatch76B1.stdAddChar_sub_mul_low76
            x.1 z.1 s (hxP.trans hzP.symm)
        have hq_axis : ZMod.stdAddChar
              ((x - z).2.1 * y.2.1) =
            ((ZMod.stdAddChar (1 : ZMod q)) ^ lowQ x *
              star ((ZMod.stdAddChar (1 : ZMod q)) ^
                lowQ z)) ^ topQ y := by
          have h := stdAddChar_mul_cube
            (x.2.1 - z.2.1) y.2.1 (a := 0) hyQ
          rw [show (x - z).2.1 = x.2.1 - z.2.1 from rfl, h]
          simp only [Nat.cast_zero, mul_zero,
            AddChar.map_zero_eq_one, one_mul]
          rw [SquareBatch76B1.zeta_pow_sub_val_mod76]
          rfl
        have hr_axis : ZMod.stdAddChar
              ((x - z).2.2 * y.2.2) = 1 := by
          have h := stdAddChar_mul_cube
            (x.2.2 - z.2.2) y.2.2 (a := 0) hyR
          have hlow : (x.2.2 - z.2.2).val % r = 0 :=
            SquareBatch76B1.sub_val_mod_eq_zero76
              (hxR.trans hzR.symm)
          rw [show (x - z).2.2 = x.2.2 - z.2.2 from rfl,
            h, hlow]
          simp
        rw [hp_axis, hq_axis, hr_axis]
        ring
    rw [hxQ, hzQ] at hentry
    show SquareBatch58B2.entry X (armPs Y s) x z *
        modeVec X a b c' s z = _
    rw [show armPs Y s =
        (armP Y).filter (fun y => lowP y = s) from rfl,
      hentry, mul_comm s (topP x)]
    ring

/-- 常数 + dest 形 + topP 单射 card≥2 ⇒ 投影在 dest
逐点零（`K = 0`）。 -/
theorem proj_eq_zero_of_const_dest_form
    {X Y : Finset (Sq p q r)} (hp : p.Prime)
    {a b c b' c' s : ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hbc : b' = b ∨ c' = c)
    (hdst_injP : ∀ u ∈ cube X a b' c',
      ∀ v ∈ cube X a b' c', topP u = topP v → u = v)
    (hdst_card : 2 ≤ (cube X a b' c').card)
    (hconst : ∀ x ∈ cube X a b' c',
      ∀ x' ∈ cube X a b' c',
      SquareBatch2B.proj X (armPs Y s)
          (modeVec X a b c s) x =
        SquareBatch2B.proj X (armPs Y s)
          (modeVec X a b c s) x')
    {x : Sq p q r} (hx : x ∈ cube X a b' c') :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  obtain ⟨K, hK⟩ := proj_armPs_modeVec_dest_form
    (X := X) (Y := Y) (a := a) (b := b) (c := c)
    (b' := b') (c' := c') (s := s) hbc
  obtain ⟨x', hx', htop'⟩ :=
    SquareBatch76B3.exists_ne_of_card_ge_two hdst_card
      hdst_injP (topP x)
  have heq := hconst x hx x' hx'
  rw [hK x hx, hK x' hx'] at heq
  have hK0 : K = 0 := by
    by_contra hKne
    exact zeta_pow_ne_of_ne hp hs0 hs_lt
      (topP_lt hp.pos x)
      (topP_lt hp.pos x')
      (Ne.symm htop')
      (mul_left_cancel₀ hKne heq)
  rw [hK x hx, hK0, zero_mul]

set_option maxHeartbeats 800000 in
/-- **跨型 R 边反向单模式消失**：PR full-p 源
modeVec 在 PQ 邻立方（同 `a,b`、异 `c`）处零。
76B3 cross_Redge 伴随 + dest 形 + root C。 -/
theorem proj_armPs_modeVec_eq_zero_cross_Redge_rev
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    {a b c c' s : ℕ} (hc' : c' ≠ c) (hs0 : 0 < s)
    (hs_lt : s < p)
    (hsrc_img : (cube X a b c).image topP = Finset.range p)
    (hsrc_card : (cube X a b c).card = p)
    (hsrc_injP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hsrc_injR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hdst_injP : ∀ u ∈ cube X a b c', ∀ v ∈ cube X a b c',
      topP u = topP v → u = v)
    (hdst_constR : ∀ u ∈ cube X a b c',
      ∀ v ∈ cube X a b c', topR u = topR v)
    (hdst_card : 2 ≤ (cube X a b c').card)
    {x : Sq p q r} (hx : x ∈ cube X a b c') :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  refine proj_eq_zero_of_const_dest_form hp hs0 hs_lt
    (Or.inl rfl) hdst_injP hdst_card ?_ hx
  intro u hu v hv
  rw [SquareBatch78C1.proj_armPs_modeVec_eq_applyVec_absP
      hp hcP0 hs0 hs_lt hsrc_img hsrc_card u,
    SquareBatch78C1.proj_armPs_modeVec_eq_applyVec_absP
      hp hcP0 hs0 hs_lt hsrc_img hsrc_card v]
  refine applyVec_const_of_cross_zero
    (C := cube X a b c) (D := cube X a b c')
    ?_ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun t ht htC => SquareBatch78C1.modeVec_supp ht htC)
    hu hv
  intro w hsupp hsum t ht
  exact (SquareBatch76B3.cross_Redge_applyVec_eq_zero
    hp hq hr hpq hpr hqr hs hY habs huni2 harmR ha2
    hc' hsrc_injP hsrc_injR
    (by rw [hsrc_card]; exact hp.two_le)
    hdst_injP hdst_card hdst_constR hsupp hsum ht).1

set_option maxHeartbeats 800000 in
/-- **跨型 Q 边反向单模式消失**：PQ full-p 源
modeVec 在 PR 邻立方（同 `a,c`、异 `b`）处零。
76B3 cross_Qedge 伴随 + dest 形 + root C。 -/
theorem proj_armPs_modeVec_eq_zero_cross_Qedge_rev
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (harmQ : (armQ Y).card =
      (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1)
    (ha1 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 1)
    {a b b' c s : ℕ} (hb' : b' ≠ b) (hs0 : 0 < s)
    (hs_lt : s < p)
    (hsrc_img : (cube X a b c).image topP = Finset.range p)
    (hsrc_card : (cube X a b c).card = p)
    (hsrc_injP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hsrc_injQ : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topQ u = topQ v → u = v)
    (hdst_injP : ∀ u ∈ cube X a b' c, ∀ v ∈ cube X a b' c,
      topP u = topP v → u = v)
    (hdst_constQ : ∀ u ∈ cube X a b' c,
      ∀ v ∈ cube X a b' c, topQ u = topQ v)
    (hdst_card : 2 ≤ (cube X a b' c).card)
    {x : Sq p q r} (hx : x ∈ cube X a b' c) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  refine proj_eq_zero_of_const_dest_form hp hs0 hs_lt
    (Or.inr rfl) hdst_injP hdst_card ?_ hx
  intro u hu v hv
  rw [SquareBatch78C1.proj_armPs_modeVec_eq_applyVec_absP
      hp hcP0 hs0 hs_lt hsrc_img hsrc_card u,
    SquareBatch78C1.proj_armPs_modeVec_eq_applyVec_absP
      hp hcP0 hs0 hs_lt hsrc_img hsrc_card v]
  refine applyVec_const_of_cross_zero
    (C := cube X a b c) (D := cube X a b' c)
    ?_ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun t ht htC => SquareBatch78C1.modeVec_supp ht htC)
    hu hv
  intro w hsupp hsum t ht
  exact (SquareBatch76B3.cross_Qedge_applyVec_eq_zero
    hp hq hr hpq hpr hqr hs hY habs huni1 harmQ ha1
    hb' hsrc_injP hsrc_injQ
    (by rw [hsrc_card]; exact hp.two_le)
    hdst_injP hdst_card hdst_constQ hsupp hsum ht).1

/-! ## §3 子集线矩阵：rank=trace + selector（型一致性组装）

78C1 §3 线矩阵用全 `lineLabels`，要求线立方全同型
card。palette 线型不变的实际内容是：单模式耦合只
在同型子集线内（跨型消失 §2 + incoming/entry），
异型线立方耦合为零。故把线矩阵标签集换成任意
子集 `S ⊆ range r`（同型立方标签集），rank/trace/
selector 逐字同 77B1/C1，只是枚举换 `S.orderEmbOfFin`。
线内型一致性由此组装，不需先证 palette 分组。 -/

/-- 子集线 mode 压缩矩阵 `C_{ij} = modeCoeff s (δ_i)
(δ_j)`，`δ = S.orderEmbOfFin`。 -/
noncomputable def subLineMatrix (X Y : Finset (Sq p q r))
    (s : ℕ) (S : Finset ℕ) :
    Matrix (Fin S.card) (Fin S.card) ℂ :=
  Matrix.of fun i j =>
    modeCoeff X Y s (S.orderEmbOfFin rfl i)
      (S.orderEmbOfFin rfl j)

/-- 子集线 mode 因子矩阵 `B_{ij} = √(p·w_j/N)·
ζ_r^{δ_i·τ_j}`。 -/
noncomputable def subModeFactor (X Y : Finset (Sq p q r))
    (s : ℕ) (S : Finset ℕ) :
    Matrix (Fin S.card) (Fin (dOf Y s)) ℂ :=
  Matrix.of fun i j =>
    (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
      (ZMod.stdAddChar (1 : ZMod r)) ^
        (S.orderEmbOfFin rfl i * srcEnum Y s j)

theorem subLineMatrix_isHermitian {X Y : Finset (Sq p q r)}
    {s : ℕ} {S : Finset ℕ} :
    (subLineMatrix X Y s S).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose, Matrix.transpose_apply,
    Matrix.map_apply, subLineMatrix, Matrix.of_apply]
  exact SquareBatch77B1.modeCoeff_star

/-- **子集线矩阵 rank/trace**：`rank = min |S| d_s`，
`trace = (p/N)·|S|·a₀`（77B1 证明换枚举）。 -/
theorem subLineMatrix_rank_trace {X Y : Finset (Sq p q r)}
    (hr : r.Prime) (hp : p.Prime)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    {s : ℕ} (hs0 : 0 < s) (hs : s < p)
    (hX : X.Nonempty) {S : Finset ℕ}
    (hSlt : ∀ c ∈ S, c < r) :
    (subLineMatrix X Y s S).rank = min S.card (dOf Y s) ∧
      (subLineMatrix X Y s S).trace =
        ((p : ℂ) / (X.card : ℂ)) * S.card *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
  classical
  have hc : ((p : ℂ) / (X.card : ℂ)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hp.pos.ne')
      (by exact_mod_cast (Finset.card_pos.mpr hX).ne')
  have hδlt : ∀ i : Fin S.card,
      S.orderEmbOfFin rfl i < r :=
    fun i => hSlt _ (Finset.orderEmbOfFin_mem S rfl i)
  have hmat : subLineMatrix X Y s S =
      Matrix.of fun i j => ((p : ℂ) / (X.card : ℂ)) *
        ∑ l, (srcWeight Y s l : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^
              (⟨S.orderEmbOfFin rfl i, hδlt i⟩ : Fin r).val *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              (⟨S.orderEmbOfFin rfl j, hδlt j⟩ : Fin r).val)) ^
            (⟨srcEnum Y s l,
              SquareBatch77B1.srcEnum_lt l⟩ : Fin r).val := by
    ext i j
    simp only [subLineMatrix, Matrix.of_apply, modeCoeff]
    congr 1
    rw [SquareBatch76B1.armP_source_sum_grouped76 (armPs Y s)
      (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)]
    have hreindex : (∑ l, (srcWeight Y s l : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^
              S.orderEmbOfFin rfl i *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              S.orderEmbOfFin rfl j)) ^ srcEnum Y s l) =
        ∑ τ ∈ (armPs Y s).image topR,
          (((armPs Y s).filter fun y => topR y = τ).card : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod r)) ^
                S.orderEmbOfFin rfl i *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^
                S.orderEmbOfFin rfl j)) ^ τ := by
      unfold srcWeight srcEnum dOf
      refine (SquareBatch77B1.sum_orderEmbOfFin
        (s := (armPs Y s).image topR)
        (f := fun τ =>
          ((((armPs Y s).filter fun y => topR y = τ).card :
            ℝ) : ℂ) *
            ((ZMod.stdAddChar (1 : ZMod r)) ^
                S.orderEmbOfFin rfl i *
              star ((ZMod.stdAddChar (1 : ZMod r)) ^
                S.orderEmbOfFin rfl j)) ^ τ)).trans ?_
      apply Finset.sum_congr rfl
      intro τ _
      push_cast
      ring
    rw [hreindex]
  have h := SquareBatch76B1.mode_matrix_rank_trace76 hr
    (δ := fun i => (⟨S.orderEmbOfFin rfl i, hδlt i⟩ : Fin r))
    (τ := fun j => (⟨srcEnum Y s j,
      SquareBatch77B1.srcEnum_lt j⟩ : Fin r))
    (fun i j hij => (S.orderEmbOfFin rfl).injective
      (by exact Fin.mk.injEq .. |>.mp hij))
    (fun i j hij => SquareBatch77B1.srcEnum_injective
      (by exact Fin.mk.injEq .. |>.mp hij))
    (fun j => SquareBatch77B1.srcWeight_pos j) hc
  rw [hmat]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hsum : (∑ l, (srcWeight Y s l : ℂ)) =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
    rw [← Complex.ofReal_sum, SquareBatch77B1.sum_srcWeight,
      SquareBatch77B1.armPs_card_eq_aCount huni0 hs0 hs]
    simp
  rw [hsum]

/-- **`C = B·Bᴴ`**（子集版，77B1 证明换枚举）。 -/
theorem subLineMatrix_eq_factor_mul {X Y : Finset (Sq p q r)}
    {s : ℕ} {S : Finset ℕ} :
    subLineMatrix X Y s S =
      subModeFactor X Y s S *
        (subModeFactor X Y s S).conjTranspose := by
  classical
  ext i i'
  rw [Matrix.mul_apply]
  simp only [subLineMatrix, subModeFactor, Matrix.of_apply,
    Matrix.conjTranspose, Matrix.transpose_apply,
    Matrix.map_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  unfold modeCoeff
  rw [SquareBatch76B1.armP_source_sum_grouped76 (armPs Y s)
    (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl i')]
  have hreindex : (∑ τ ∈ (armPs Y s).image topR,
        (((armPs Y s).filter fun y => topR y = τ).card : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^
              S.orderEmbOfFin rfl i *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              S.orderEmbOfFin rfl i')) ^ τ) =
      ∑ j, (srcWeight Y s j : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^
            S.orderEmbOfFin rfl i *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            S.orderEmbOfFin rfl i')) ^ srcEnum Y s j := by
    unfold srcWeight srcEnum dOf
    refine (SquareBatch77B1.sum_orderEmbOfFin
      (s := (armPs Y s).image topR)
      (f := fun τ =>
        ((((armPs Y s).filter fun y => topR y = τ).card :
          ℝ) : ℂ) *
          ((ZMod.stdAddChar (1 : ZMod r)) ^
              S.orderEmbOfFin rfl i *
            star ((ZMod.stdAddChar (1 : ZMod r)) ^
              S.orderEmbOfFin rfl i')) ^ τ)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro τ _
    push_cast
    ring
  rw [hreindex, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hw : (0 : ℝ) ≤ (p : ℝ) * srcWeight Y s j / X.card := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by positivity)
      (SquareBatch77B1.srcWeight_pos j).le
  have hsqrt : (Real.sqrt ((p : ℝ) * srcWeight Y s j /
        X.card) : ℂ) *
        (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) =
      ((p : ℂ) / (X.card : ℂ)) * (srcWeight Y s j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]
    push_cast
    ring
  have hphase : star ((ZMod.stdAddChar (1 : ZMod r)) ^
        (S.orderEmbOfFin rfl i' * srcEnum Y s j)) =
      (star ((ZMod.stdAddChar (1 : ZMod r)) ^
        S.orderEmbOfFin rfl i')) ^ srcEnum Y s j := by
    simp only [star_pow]
    rw [← pow_mul, mul_comm]
  rw [Complex.star_def] at hphase
  calc ((p : ℂ) / (X.card : ℂ)) * ((srcWeight Y s j : ℂ) *
        ((ZMod.stdAddChar (1 : ZMod r)) ^
            S.orderEmbOfFin rfl i *
          star ((ZMod.stdAddChar (1 : ZMod r)) ^
            S.orderEmbOfFin rfl i')) ^ srcEnum Y s j)
      = ((Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
          (Real.sqrt ((p : ℝ) * srcWeight Y s j /
            X.card) : ℂ)) *
        (((ZMod.stdAddChar (1 : ZMod r)) ^
            S.orderEmbOfFin rfl i) ^ srcEnum Y s j *
          (star ((ZMod.stdAddChar (1 : ZMod r)) ^
            S.orderEmbOfFin rfl i')) ^ srcEnum Y s j) := by
        rw [hsqrt, mul_pow]
        ring
    _ = (Real.sqrt ((p : ℝ) * srcWeight Y s j / X.card) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod r)) ^
            (S.orderEmbOfFin rfl i * srcEnum Y s j) *
        starRingEnd ℂ
          ((Real.sqrt ((p : ℝ) * srcWeight Y s j /
              X.card) : ℂ) *
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (S.orderEmbOfFin rfl i' * srcEnum Y s j)) := by
        simp only [Complex.star_def, map_mul,
          Complex.conj_ofReal]
        rw [← hphase, ← pow_mul,
          mul_comm (S.orderEmbOfFin rfl i) (srcEnum Y s j)]
        ring


/-- **mode 空间不变展开（子集线）**：线立方 full `p`
+ 单模式 off-line 消失 ⇒ `P_s u_{δ_j}` 为线 mode
向量的 `C` 列组合。 -/
theorem proj_modeVec_expand_of_offline_sub
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) {a b s : ℕ} {S : Finset ℕ}
    (hs0 : 0 < s) (hs_lt : s < p)
    (hcube_card_S : ∀ c ∈ S,
      (cube X a b c).card = p)
    (hoff : ∀ c ∈ S, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ∈ S) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    (j : Fin S.card)
    {x : Sq p q r} (hxX : x ∈ X) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b (S.orderEmbOfFin rfl j) s) x =
      ∑ i, subLineMatrix X Y s S i j *
        modeVec X a b (S.orderEmbOfFin rfl i) s x := by
  classical
  have hj_mem := Finset.orderEmbOfFin_mem S rfl j
  by_cases hline : (lowP x = a ∧ lowQ x = b ∧ lowR x ∈ S)
  · have hmem : lowR x ∈ S := hline.2.2
    obtain ⟨i, hi⟩ : ∃ i, S.orderEmbOfFin rfl i = lowR x := by
      have h := Finset.range_orderEmbOfFin
        (S) rfl
      have h2 : lowR x ∈ Set.range
          ((S).orderEmbOfFin rfl) := by
        rw [h]
        exact hmem
      obtain ⟨i, hi⟩ := h2
      exact ⟨i, hi⟩
    have hx_cube : x ∈ cube X a b (S.orderEmbOfFin rfl i) := by
      simp only [cube, Finset.mem_filter]
      exact ⟨hxX, hline.1, hline.2.1, hi.symm⟩
    rw [SquareBatch77B1.proj_armPs_modeVec_line hp
      (hcube_card_S _ hj_mem) hx_cube]
    rw [Finset.sum_eq_single i]
    · rfl
    · intro i' _ hne
      have hnot : x ∉ cube X a b (S.orderEmbOfFin rfl i') := by
        intro hx'
        obtain ⟨-, -, -, hR⟩ :=
          SquareBatch62B4.lows_of_mem_cube hx'
        apply hne
        apply (S.orderEmbOfFin rfl).injective
        rw [hi, hR]
      unfold modeVec
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [hoff _ hj_mem x hxX hline]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hnot : x ∉ cube X a b (S.orderEmbOfFin rfl i) := by
      intro hx'
      obtain ⟨-, hP, hQ, hR⟩ :=
        SquareBatch62B4.lows_of_mem_cube hx'
      exact hline ⟨hP, hQ, hR ▸
        Finset.orderEmbOfFin_mem S rfl i⟩
    unfold modeVec
    simp [hnot]

/-- **子集压缩矩阵幂等**：实际投影幂等
`P_s² = P_s` + §3 展开 + 立方点抽系数。 -/
theorem subLineMatrix_mul_self_of_offline
    {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hs : IsSpectralPair X Y)
    {a b s : ℕ} {S : Finset ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hcube_ne : ∀ c ∈ S, (cube X a b c).Nonempty)
    (hcube_card_S : ∀ c ∈ S,
      (cube X a b c).card = p)
    (hoff : ∀ c ∈ S, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ∈ S) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0) :
    subLineMatrix X Y s S * subLineMatrix X Y s S =
      subLineMatrix X Y s S := by
  classical
  ext k j
  obtain ⟨x, hx_cube⟩ :=
    hcube_ne _ (Finset.orderEmbOfFin_mem S rfl k)
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx_cube
  have hX : X.Nonempty := ⟨x, hxX⟩
  have hexpand : ∀ (j' : Fin (S).card)
      (z : Sq p q r), z ∈ X →
      SquareBatch2B.proj X (armPs Y s)
          (modeVec X a b (S.orderEmbOfFin rfl j') s) z =
        ∑ i, subLineMatrix X Y s S i j' *
          modeVec X a b (S.orderEmbOfFin rfl i) s z :=
    fun j' z hz => proj_modeVec_expand_of_offline_sub hp hs0
      hs_lt hcube_card_S hoff j' hz
  have harmPs_sub : armPs Y s ⊆ Y :=
    Finset.Subset.trans (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have hidem : SquareBatch2B.proj X (armPs Y s)
        (SquareBatch2B.proj X (armPs Y s)
          (modeVec X a b (S.orderEmbOfFin rfl j) s)) x =
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b (S.orderEmbOfFin rfl j) s) x := by
    rw [SquareBatch2B.proj_proj_inter hs hX harmPs_sub
      harmPs_sub, Finset.inter_self]
  rw [SquareBatch77B1.proj_congr_on_X
      (fun z hz => hexpand j z hz) x,
    SquareBatch77B1.proj_sum_vec] at hidem
  rw [Finset.sum_congr rfl (g := fun i =>
      subLineMatrix X Y s S i j *
        ∑ i', subLineMatrix X Y s S i' i *
          modeVec X a b (S.orderEmbOfFin rfl i') s x)
    (fun i _ => by rw [hexpand i x hxX])] at hidem
  rw [hexpand j x hxX] at hidem
  have hmode : ∀ i' : Fin (S).card,
      modeVec X a b (S.orderEmbOfFin rfl i') s x =
        if i' = k then
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x)
        else 0 := by
    intro i'
    by_cases hik : i' = k
    · subst hik
      unfold modeVec
      simp [hx_cube]
    · have hnot : x ∉ cube X a b (S.orderEmbOfFin rfl i') := by
        intro hx'
        obtain ⟨-, -, -, hR⟩ :=
          SquareBatch62B4.lows_of_mem_cube hx'
        apply hik
        apply (S.orderEmbOfFin rfl).injective
        rw [← hR, ← hxR]
      unfold modeVec
      simp [hnot, hik]
  rw [Finset.sum_congr rfl (g := fun i =>
      subLineMatrix X Y s S i j *
        (subLineMatrix X Y s S k i *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x)))
    (fun i _ => by
      congr 1
      rw [Finset.sum_eq_single k]
      · rw [hmode k]
        simp
      · intro i' _ hik
        rw [hmode i']
        simp [hik]
      · intro h
        exact absurd (Finset.mem_univ k) h)] at hidem
  have hRHS : (∑ i, subLineMatrix X Y s S i j *
        modeVec X a b (S.orderEmbOfFin rfl i) s x) =
      subLineMatrix X Y s S k j *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) := by
    rw [Finset.sum_eq_single k]
    · rw [hmode k]
      simp
    · intro i _ hik
      rw [hmode i]
      simp [hik]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [hRHS] at hidem
  have hζ : ((ZMod.stdAddChar (1 : ZMod p)) ^
      (s * topP x)) ≠ 0 := by
    intro h
    have h1 := star_stdAddChar_mul_self
      (((s * topP x : ℕ)) : ZMod p)
    rw [stdAddChar_natCast_pow, h,
      mul_zero] at h1
    exact one_ne_zero h1.symm
  have hfactor : (∑ i, subLineMatrix X Y s S i j *
        (subLineMatrix X Y s S k i *
          (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x))) =
      (∑ i, subLineMatrix X Y s S k i *
        subLineMatrix X Y s S i j) *
        (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hfactor] at hidem
  have hcancel := mul_right_cancel₀ hζ hidem
  rw [Matrix.mul_apply]
  exact hcancel


/-- **P-mode 子集线模式方程（rank=trace）**：
`m·α = d_s`、`d_s < m`、`2 ≤ d_s → m = r`
（selector），`α = p·a₀/N ∈ (0,1)` 显式输入，
`d_s = dOf Y s` 实际 `topR` 标签数。77B1
`oneType_pq_mode_line` 的二型版：全局 planar/
incoming 换 §3 `hoff` + 线立方 full。 -/
theorem p_mode_line_of_offline_sub {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (hα0 : 0 < (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
    (hα1 : (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card < 1)
    {a b s : ℕ} {S : Finset ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hSlt : ∀ c ∈ S, c < r)
    (hcube_ne : ∀ c ∈ S, (cube X a b c).Nonempty)
    (hcube_card_S : ∀ c ∈ S,
      (cube X a b c).card = p)
    (hoff : ∀ c ∈ S, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ∈ S) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    (hline : S.Nonempty) :
    ((S).card : ℚ) *
        ((p : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          X.card) = dOf Y s ∧
      dOf Y s < (S).card ∧
      (2 ≤ dOf Y s → (S).card = r) := by
  classical
  set m := (S).card with hm
  set d := dOf Y s with hd
  set α : ℚ := (p : ℚ) *
    SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card with hα
  have hmpos : 0 < m := Finset.card_pos.mpr hline
  obtain ⟨c0, hc0⟩ := hline
  obtain ⟨x0, hx0⟩ := hcube_ne c0 hc0
  have hx0X : x0 ∈ X :=
    (SquareBatch62B4.lows_of_mem_cube hx0).1
  have hX : X.Nonempty := ⟨x0, hx0X⟩
  have hNpos : 0 < X.card := Finset.card_pos.mpr hX
  obtain ⟨hrank, htrace⟩ := subLineMatrix_rank_trace
    hr hp huni0 hs0 hs_lt hX hSlt
  have hidem := subLineMatrix_mul_self_of_offline (a := a)
    (b := b) hp hs hs0 hs_lt hcube_ne hcube_card_S hoff
  have hδlt : ∀ i : Fin S.card,
      S.orderEmbOfFin rfl i < r :=
    fun i => hSlt _ (Finset.orderEmbOfFin_mem S rfl i)
  have htr_rank := (SquareBatch77B1.trace_re_eq_rank_of_idempotent
    subLineMatrix_isHermitian hidem).1
  have hmin_eq : ((min m d : ℕ) : ℚ) = (m : ℚ) * α := by
    have htrace_re : (subLineMatrix X Y s S).trace.re =
        (m : ℝ) * (α : ℝ) := by
      have hcast : (subLineMatrix X Y s S).trace =
          (((m : ℚ) * α : ℚ) : ℂ) := by
        rw [htrace, hα]
        push_cast
        field_simp
        ring
      rw [hcast]
      simp [Complex.ofReal_re]
    rw [htr_rank, hrank] at htrace_re
    have h2 : ((min m d : ℕ) : ℝ) = (m : ℝ) * (α : ℝ) := by
      exact_mod_cast htrace_re
    exact_mod_cast h2
  have hmain := SquareBatch76B1.common_line_of_rank_trace76
    (m := fun _ : Unit => m) (d := d) (α := α)
    hα0 hα1 (fun _ => hmpos) (fun _ => hmin_eq) ()
  refine ⟨hmain.1, hmain.2, fun hd2 => ?_⟩
  -- selector: BᴴB = I
  have hrank_d : (subLineMatrix X Y s S).rank = d := by
    rw [hrank, min_eq_right hmain.2.le]
  have htrace_d : (subLineMatrix X Y s S).trace = d := by
    rw [htrace]
    have hq_eq : ((p : ℚ) / X.card) * m *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 = d := by
      have heq : ((p : ℚ) / X.card) * m *
            SquareStar.aCount (Y.image SquareStar.ePt) 0 =
          (m : ℚ) * α := by
        rw [hα]
        ring
      rw [heq]
      exact hmain.1
    have hcast : (((p : ℚ) / X.card) * m *
        SquareStar.aCount (Y.image SquareStar.ePt) 0 : ℚ) =
        ((d : ℕ) : ℚ) := by exact_mod_cast hq_eq
    have h2 := congrArg (fun t : ℚ => (t : ℂ)) hcast
    push_cast at h2
    convert h2 using 1
  have hBB := SquareBatch77B1.conjTranspose_mul_self_eq_one_of_factor
    subLineMatrix_isHermitian hidem
    subLineMatrix_eq_factor_mul hrank_d htrace_d
  -- 两源标签正交 ⇒ Δ 上素数根和为零 ⇒ m = r
  set j0 : Fin d := ⟨0, by omega⟩ with hj0
  set j1 : Fin d := ⟨1, by omega⟩ with hj1
  have hj01 : j0 ≠ j1 := by
    intro h
    have h2 := congrArg Fin.val h
    change (0 : ℕ) = 1 at h2
    omega
  have hentry : ((subModeFactor X Y s S).conjTranspose *
      subModeFactor X Y s S) j0 j1 = 0 := by
    rw [hBB]
    exact Matrix.one_apply_ne hj01
  rw [Matrix.mul_apply] at hentry
  have hτ01 : srcEnum Y s j0 ≠ srcEnum Y s j1 :=
    fun h => hj01 (SquareBatch77B1.srcEnum_injective h)
  set ω : ℂ := star ((ZMod.stdAddChar (1 : ZMod r)) ^
      srcEnum Y s j0) *
    (ZMod.stdAddChar (1 : ZMod r)) ^ srcEnum Y s j1 with hω
  have hK : (0 : ℝ) < Real.sqrt
        ((p : ℝ) * srcWeight Y s j0 / X.card) *
      Real.sqrt ((p : ℝ) * srcWeight Y s j1 / X.card) := by
    apply mul_pos <;> apply Real.sqrt_pos.mpr
    · exact div_pos (mul_pos (by exact_mod_cast hp.pos)
        (SquareBatch77B1.srcWeight_pos j0)) (by exact_mod_cast hNpos)
    · exact div_pos (mul_pos (by exact_mod_cast hp.pos)
        (SquareBatch77B1.srcWeight_pos j1)) (by exact_mod_cast hNpos)
  have hsum_ω : ∑ i, ω ^ S.orderEmbOfFin rfl i = 0 := by
    have hterm : ∀ i : Fin m,
        (subModeFactor X Y s S).conjTranspose j0 i *
            subModeFactor X Y s S i j1 =
          ((Real.sqrt ((p : ℝ) * srcWeight Y s j0 / X.card) *
            Real.sqrt ((p : ℝ) * srcWeight Y s j1 / X.card) :
            ℝ) : ℂ) * ω ^ S.orderEmbOfFin rfl i := by
      intro i
      simp only [subModeFactor, Matrix.of_apply,
        Matrix.conjTranspose, Matrix.transpose_apply,
        Matrix.map_apply, Complex.star_def, map_mul,
        Complex.conj_ofReal]
      rw [hω, mul_pow]
      have h1 : starRingEnd ℂ
            ((ZMod.stdAddChar (1 : ZMod r)) ^
              (S.orderEmbOfFin rfl i * srcEnum Y s j0)) =
          (star ((ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j0)) ^ S.orderEmbOfFin rfl i := by
        simp only [Complex.star_def, map_pow]
        rw [← pow_mul, mul_comm (srcEnum Y s j0)
          (S.orderEmbOfFin rfl i), pow_mul]
      have h2 : (ZMod.stdAddChar (1 : ZMod r)) ^
            (S.orderEmbOfFin rfl i * srcEnum Y s j1) =
          ((ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j1) ^ S.orderEmbOfFin rfl i := by
        rw [← pow_mul, mul_comm]
      rw [h1, h2]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      ← Finset.mul_sum] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left
      (by exact_mod_cast hK.ne')
  -- ω 本原
  have hωprim : IsPrimitiveRoot ω r := by
    have hc_ne : ((srcEnum Y s j1 : ℕ) : ZMod r) -
        ((srcEnum Y s j0 : ℕ) : ZMod r) ≠ 0 := by
      intro h
      apply hτ01
      have h2 : ((srcEnum Y s j1 : ℕ) : ZMod r) =
          ((srcEnum Y s j0 : ℕ) : ZMod r) := sub_eq_zero.mp h
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (SquareBatch77B1.srcEnum_lt j1),
        ZMod.val_natCast_of_lt (SquareBatch77B1.srcEnum_lt j0)] at h3
      exact h3.symm
    have hω_eq : ω = ZMod.stdAddChar
        (((srcEnum Y s j1 : ℕ) : ZMod r) -
          ((srcEnum Y s j0 : ℕ) : ZMod r)) := by
      have hstar : star ((ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j0) =
          ZMod.stdAddChar (-((srcEnum Y s j0 : ℕ) : ZMod r)) := by
        rw [← stdAddChar_natCast_pow, Complex.star_def,
          ← AddChar.map_neg_eq_conj]
      have hζ1 : (ZMod.stdAddChar (1 : ZMod r)) ^
            srcEnum Y s j1 =
          ZMod.stdAddChar ((srcEnum Y s j1 : ℕ) : ZMod r) := by
        rw [← stdAddChar_natCast_pow]
      rw [hω, hstar, hζ1, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hω_eq]
    set c := ((srcEnum Y s j1 : ℕ) : ZMod r) -
      ((srcEnum Y s j0 : ℕ) : ZMod r) with hc
    have hval : ZMod.stdAddChar c =
        (ZMod.stdAddChar (1 : ZMod r)) ^ c.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      rw [stdAddChar_natCast_pow]
    rw [hval]
    apply IsPrimitiveRoot.pow_of_coprime (CoarseChar.prim r)
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hr).mpr
    intro hdvd
    have hlt : c.val < r := ZMod.val_lt c
    have hpos : 0 < c.val := ZMod.val_pos.mpr hc_ne
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  -- Δfin = univ
  set Δfin : Finset (Fin r) := Finset.univ.image
    (fun i : Fin m => (⟨S.orderEmbOfFin rfl i, hδlt i⟩ :
      Fin r)) with hΔ
  have hsum_Δ : ∑ c ∈ Δfin, ω ^ c.val = 0 := by
    rw [hΔ, Finset.sum_image]
    · exact hsum_ω
    · intro i _ i' _ h
      apply (S.orderEmbOfFin rfl).injective
      exact Fin.mk.injEq .. |>.mp h
  have hΔ_univ : Δfin = Finset.univ := by
    by_contra hproper
    have hne : Δfin.Nonempty := by
      refine ⟨⟨S.orderEmbOfFin rfl ⟨0, hmpos⟩,
        hδlt ⟨0, hmpos⟩⟩, ?_⟩
      rw [hΔ]
      exact Finset.mem_image.mpr
        ⟨⟨0, hmpos⟩, Finset.mem_univ _, rfl⟩
    exact SquareBatch76B2.prime_root_subset_sum_ne_zero
      hr hωprim hne hproper hsum_Δ
  have hcard : Δfin.card = r := by
    rw [hΔ_univ, Finset.card_univ, Fintype.card_fin]
  have hcard_m : Δfin.card = m := by
    rw [hΔ, Finset.card_image_of_injective]
    · simp
    · intro i i' h
      apply (S.orderEmbOfFin rfl).injective
      exact Fin.mk.injEq .. |>.mp h
  rw [hcard_m] at hcard
  exact hcard


/-! ## §4 轴置换搬运：Q-mode / P-mode 变 Q 子集线 -/

/-- **Q-mode 子集线模式方程**（§3 经 `swap12`）：
`m·(q·a₁/N) = dOfQ Y s`、`d < m`、
`2 ≤ d → m = r`。线立方 full `q`（B1：PQ 型
smaller 轴 `q` 时），`hoff` 为 Q 单模式 off-line
实际消失。 -/
theorem q_mode_line_of_offline_sub {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y)
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (hα0 : 0 < (q : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card)
    (hα1 : (q : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card < 1)
    {a b s : ℕ} {S : Finset ℕ} (hs0 : 0 < s) (hs_lt : s < q)
    (hSlt : ∀ c ∈ S, c < r)
    (hcube_ne : ∀ c ∈ S, (cube X a b c).Nonempty)
    (hcube_card_S : ∀ c ∈ S,
      (cube X a b c).card = q)
    (hoff : ∀ c ∈ S, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ∈ S) →
      SquareBatch2B.proj X (armQs Y s)
        (modeVecQ X a b c s) x = 0)
    (hline : S.Nonempty) :
    (S.card : ℚ) *
        ((q : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 1 /
          X.card) = dOfQ Y s ∧
      dOfQ Y s < S.card ∧
      (2 ≤ dOfQ Y s → S.card = r) := by
  classical
  -- aCount 沿 swap12：新 a₀ = 旧 a₁
  have haCount : SquareStar.aCount
        ((Y.image SquareBatch77B1.swap12).image
          SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    have h1 : (armPs (Y.image SquareBatch77B1.swap12) 1).card =
        (armQs Y 1).card := by
      rw [SquareBatch77B1.armPs_image_swap12,
        Finset.card_image_of_injective _
          SquareBatch77B1.swap12_injective]
    calc SquareStar.aCount
          ((Y.image SquareBatch77B1.swap12).image
            SquareStar.ePt) 0
        = (armPs (Y.image SquareBatch77B1.swap12) 1).card := by
          unfold SquareStar.aCount
          have hcell :=
            SquareBatch77B1.cellCount_zero_eq_armPs_card
              (p := q) (q := p) (r := r)
              (Y := Y.image SquareBatch77B1.swap12) (s := 1)
              (by norm_num) hq.one_lt
          rw [show ((1 : ℕ) : ZMod q) = 1 by simp] at hcell
          exact hcell
      _ = (armQs Y 1).card := h1
      _ = SquareStar.aCount (Y.image SquareStar.ePt) 1 :=
          SquareBatch77B1.armQs_card_eq_aCount huni1
            (by norm_num) hq.one_lt
  have huni_sw : SquareStar.Uniform
      ((Y.image SquareBatch77B1.swap12).image
        SquareStar.ePt) 0 := by
    intro t ht
    have htval : 0 < t.val := ZMod.val_pos.mpr ht
    have htlt : t.val < q := ZMod.val_lt t
    have hcell : SquareStar.cellCount
        ((Y.image SquareBatch77B1.swap12).image
          SquareStar.ePt) 0 t =
        (armQs Y t.val).card := by
      have h := SquareBatch77B1.cellCount_zero_eq_armPs_card
        (Y := Y.image SquareBatch77B1.swap12) htval htlt
      rw [SquareBatch77B1.armPs_image_swap12,
        Finset.card_image_of_injective _
          SquareBatch77B1.swap12_injective] at h
      rw [← h]
      congr 2
      exact (ZMod.natCast_zmod_val t).symm
    rw [hcell, SquareBatch77B1.armQs_card_eq_aCount huni1
      htval htlt, haCount]
  have hcardX : (X.image SquareBatch77B1.swap12).card =
      X.card :=
    Finset.card_image_of_injective _
      SquareBatch77B1.swap12_injective
  have h := p_mode_line_of_offline_sub (p := q) (q := p) (r := r)
    (X := X.image SquareBatch77B1.swap12)
    (Y := Y.image SquareBatch77B1.swap12)
    (a := b) (b := a) (s := s)
    hq hr (SquareBatch77B1.spectralPair_swap12 hs) huni_sw
    (by rw [haCount, hcardX]; exact hα0)
    (by rw [haCount, hcardX]; exact hα1)
    hs0 hs_lt hSlt
    (by
      intro c hc
      obtain ⟨x, hx⟩ := hcube_ne c hc
      refine ⟨SquareBatch77B1.swap12 x, ?_⟩
      rw [SquareBatch77B1.cube_image_swap12]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (by
      intro c hc
      rw [SquareBatch77B1.cube_image_swap12,
        Finset.card_image_of_injective _
          SquareBatch77B1.swap12_injective]
      exact hcube_card_S c hc)
    (by
      intro c hc x' hx' hline'
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hx'
      have hmode : modeVec (X.image SquareBatch77B1.swap12)
            b a c s =
          fun y => modeVecQ X a b c s
            (SquareBatch77B1.swap12 y) := by
        funext y
        obtain ⟨x0, rfl⟩ : ∃ x0, y =
            SquareBatch77B1.swap12 x0 :=
          ⟨SquareBatch77B1.swap12 y, rfl⟩
        unfold modeVec modeVecQ
        show (if SquareBatch77B1.swap12 x0 ∈
              cube (X.image SquareBatch77B1.swap12) b a c then
            (ZMod.stdAddChar (1 : ZMod q)) ^
              (s * topP (SquareBatch77B1.swap12 x0)) else 0) =
          if x0 ∈ cube X a b c then
            (ZMod.stdAddChar (1 : ZMod q)) ^ (s * topQ x0)
          else 0
        rw [SquareBatch77B1.cube_image_swap12]
        by_cases hx0 : x0 ∈ cube X a b c
        · rw [if_pos (Finset.mem_image.mpr ⟨x0, hx0, rfl⟩),
            if_pos hx0, SquareBatch77B1.topP_swap12]
        · have hnot : SquareBatch77B1.swap12 x0 ∉
              (cube X a b c).image SquareBatch77B1.swap12 := by
            intro hmem
            obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
            exact hx0
              (SquareBatch77B1.swap12_injective hEq ▸ hx1)
          rw [if_neg hnot, if_neg hx0]
      rw [hmode, SquareBatch77B1.armPs_image_swap12,
        SquareBatch78C1.proj_image_swap12]
      apply hoff c hc x hxX
      intro hcon
      apply hline'
      rw [SquareBatch77B1.lowP_swap12,
        SquareBatch77B1.lowQ_swap12,
        SquareBatch77B1.lowR_swap12]
      exact ⟨hcon.2.1, hcon.1, hcon.2.2⟩)
    hline
  rw [SquareBatch77B1.dOf_image_swap12, haCount, hcardX] at h
  exact h

/-- **P-mode 变 Q 子集线模式方程**（§3 经 `swap23`，
common-middle `mB/dB` 支）：`mB·(p·a₀/N) = dOfPQ
Y s`、`dB < mB`、`2 ≤ dB → mB = q`。线立方
（固定 `(a,c)` 变 `b`）full `p`（B1：PR 型
smaller 轴 `p` 时），`hoff` 为 P 单模式 off-line
（`¬(lowP = a ∧ lowR = c)`）实际消失。 -/
theorem p_mode_qline_of_offline_sub {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime)
    (hs : IsSpectralPair X Y)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (hα0 : 0 < (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card)
    (hα1 : (p : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 0 / X.card < 1)
    {a c s : ℕ} {S : Finset ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (hSlt : ∀ b ∈ S, b < q)
    (hcube_ne : ∀ b ∈ S, (cube X a b c).Nonempty)
    (hcube_card_S : ∀ b ∈ S,
      (cube X a b c).card = p)
    (hoff : ∀ b ∈ S, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowR x = c ∧ lowQ x ∈ S) →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    (hline : S.Nonempty) :
    (S.card : ℚ) *
        ((p : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 0 /
          X.card) = dOfPQ Y s ∧
      dOfPQ Y s < S.card ∧
      (2 ≤ dOfPQ Y s → S.card = q) := by
  classical
  have harmPs_sw : armPs (Y.image swap23) s =
      (armPs Y s).image swap23 := by
    ext y
    constructor
    · intro hy
      simp only [armPs, armP, Finset.mem_filter] at hy
      obtain ⟨⟨hyY, hyQ, hyR, hyP⟩, hys⟩ := hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyY
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      simp only [armPs, armP, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23] at hyQ hyR hyP hys ⊢
      exact ⟨⟨hx, hyR, hyQ, hyP⟩, hys⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simp only [armPs, armP, Finset.mem_filter] at hx
      obtain ⟨⟨hxY, hxQ, hxR, hxP⟩, hxs⟩ := hx
      simp only [armPs, armP, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23]
      exact ⟨⟨Finset.mem_image.mpr ⟨x, hxY, rfl⟩,
        hxR, hxQ, hxP⟩, hxs⟩
  have hdOf : dOf (Y.image swap23) s = dOfPQ Y s := by
    unfold dOf dOfPQ
    have hcomp : (topR : Sq p r q → ℕ) ∘
          (swap23 : Sq p q r → Sq p r q) = topQ :=
      funext fun x => SquareBatch76B1.topR_swap23 x
    rw [harmPs_sw, Finset.image_image, hcomp]
  have hcardX : (X.image swap23).card = X.card :=
    Finset.card_image_of_injective _ swap23_injective
  have haCount : SquareStar.aCount
        ((Y.image swap23).image SquareStar.ePt) 0 =
      SquareStar.aCount (Y.image SquareStar.ePt) 0 :=
    SquareBatch77B3.aCount_image_swap23_zero hp.one_lt Y
  have h := p_mode_line_of_offline_sub (p := p) (q := r) (r := q)
    (X := X.image swap23) (Y := Y.image swap23)
    (a := a) (b := c) (s := s)
    hp hq (spectralPair_swap23 hs)
    (SquareBatch77B3.uniform_image_swap23_zero hp.one_lt
      huni0)
    (by rw [haCount, hcardX]; exact hα0)
    (by rw [haCount, hcardX]; exact hα1)
    hs0 hs_lt hSlt
    (by
      intro b hb
      obtain ⟨x, hx⟩ := hcube_ne b hb
      refine ⟨swap23 x, ?_⟩
      rw [SquareBatch76B1.cube_image_swap23]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (by
      intro b hb
      rw [SquareBatch76B1.cube_image_swap23,
        Finset.card_image_of_injective _ swap23_injective]
      exact hcube_card_S b hb)
    (by
      intro b hb x' hx' hline'
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hx'
      have hmode : modeVec (X.image swap23) a c b s =
          fun y => modeVec X a b c s (swap23 y) := by
        funext y
        obtain ⟨x0, rfl⟩ : ∃ x0, y = swap23 x0 :=
          ⟨swap23 y, rfl⟩
        unfold modeVec
        show (if swap23 x0 ∈ cube (X.image swap23) a c b then
            (ZMod.stdAddChar (1 : ZMod p)) ^
              (s * topP (swap23 x0)) else 0) =
          if x0 ∈ cube X a b c then
            (ZMod.stdAddChar (1 : ZMod p)) ^ (s * topP x0)
          else 0
        rw [SquareBatch76B1.cube_image_swap23]
        by_cases hx0 : x0 ∈ cube X a b c
        · rw [if_pos (Finset.mem_image.mpr ⟨x0, hx0, rfl⟩),
            if_pos hx0, SquareBatch76B1.topP_swap23]
        · have hnot : swap23 x0 ∉
              (cube X a b c).image swap23 := by
            intro hmem
            obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
            exact hx0 (swap23_injective hEq ▸ hx1)
          rw [if_neg hnot, if_neg hx0]
      rw [hmode, harmPs_sw, SquareBatch78C1.proj_image_swap23]
      apply hoff b hb x hxX
      intro hcon
      apply hline'
      rw [SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23]
      exact ⟨hcon.1, hcon.2.1, hcon.2.2⟩)
    hline
  rw [hdOf, haCount, hcardX] at h
  exact h



/-- 源 `R` 臂的非中心低位标签 `s` 块。 -/
def armRs (Y : Finset (Sq p q r)) (s : ℕ) :
    Finset (Sq p q r) :=
  (armR Y).filter fun y => lowR y = s

/-- R 轴 mode 向量：支在立方上，值 `ζ_r^{s·topR x}`。 -/
noncomputable def modeVecR (X : Finset (Sq p q r))
    (a b c s : ℕ) : Sq p q r → ℂ :=
  fun x => if x ∈ cube X a b c then
    (ZMod.stdAddChar (1 : ZMod r)) ^ (s * topR x) else 0

/-- R-mode 线的源标签数 `d = |(armR_s).image topQ|`。 -/
def dOfR (Y : Finset (Sq p q r)) (s : ℕ) : ℕ :=
  ((armRs Y s).image topQ).card

/-- **R-mode 子集线模式方程**（Q-mode 子集线经
`swap23`）：`m·(r·a₂/N) = dOfR Y s`、`d < m`、
`2 ≤ d → m = q`。线立方（固定 `(a,c)` 变 `b∈S`）
full `r`，`hoff` 为 R 单模式 off-line 实际消失。 -/
theorem r_mode_line_of_offline_sub {X Y : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : IsSpectralPair X Y)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (hα0 : 0 < (r : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 2 / X.card)
    (hα1 : (r : ℚ) *
      SquareStar.aCount (Y.image SquareStar.ePt) 2 / X.card < 1)
    {a c s : ℕ} {S : Finset ℕ} (hs0 : 0 < s) (hs_lt : s < r)
    (hSlt : ∀ b ∈ S, b < q)
    (hcube_ne : ∀ b ∈ S, (cube X a b c).Nonempty)
    (hcube_card_S : ∀ b ∈ S,
      (cube X a b c).card = r)
    (hoff : ∀ b ∈ S, ∀ x ∈ X,
      ¬ (lowP x = a ∧ lowR x = c ∧ lowQ x ∈ S) →
      SquareBatch2B.proj X (armRs Y s)
        (modeVecR X a b c s) x = 0)
    (hline : S.Nonempty) :
    (S.card : ℚ) *
        ((r : ℚ) * SquareStar.aCount (Y.image SquareStar.ePt) 2 /
          X.card) = dOfR Y s ∧
      dOfR Y s < S.card ∧
      (2 ≤ dOfR Y s → S.card = q) := by
  classical
  have harmQs_sw : armQs (Y.image swap23) s =
      (armRs Y s).image swap23 := by
    ext y
    constructor
    · intro hy
      simp only [armQs, armQ, Finset.mem_filter] at hy
      obtain ⟨⟨hyY, hyP, hyR, hyQ⟩, hys⟩ := hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyY
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      simp only [armRs, armR, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23] at hyP hyR hyQ hys ⊢
      exact ⟨⟨hx, hyP, hyR, hyQ⟩, hys⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simp only [armRs, armR, Finset.mem_filter] at hx
      obtain ⟨⟨hxY, hxP, hxQ, hxR⟩, hxs⟩ := hx
      simp only [armQs, armQ, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23]
      exact ⟨⟨Finset.mem_image.mpr ⟨x, hxY, rfl⟩,
        hxP, hxQ, hxR⟩, hxs⟩
  have hdOf : dOfQ (Y.image swap23) s = dOfR Y s := by
    unfold dOfQ dOfR
    have hcomp : (topR : Sq p r q → ℕ) ∘
          (swap23 : Sq p q r → Sq p r q) = topQ :=
      funext fun x => SquareBatch76B1.topR_swap23 x
    rw [harmQs_sw, Finset.image_image, hcomp]
  have hcardX : (X.image swap23).card = X.card :=
    Finset.card_image_of_injective _ swap23_injective
  have haCount : SquareStar.aCount
        ((Y.image swap23).image SquareStar.ePt) 1 =
      SquareStar.aCount (Y.image SquareStar.ePt) 2 :=
    SquareBatch77B3.aCount_image_swap23_one hr.one_lt Y
  have h := q_mode_line_of_offline_sub (p := p) (q := r)
    (r := q) (X := X.image swap23) (Y := Y.image swap23)
    (a := a) (b := c) (s := s) (S := S)
    hp hr hq (spectralPair_swap23 hs)
    (SquareBatch77B3.uniform_image_swap23_one hr.one_lt
      huni2)
    (by rw [haCount, hcardX]; exact hα0)
    (by rw [haCount, hcardX]; exact hα1)
    hs0 hs_lt hSlt
    (by
      intro b hb
      obtain ⟨x, hx⟩ := hcube_ne b hb
      refine ⟨swap23 x, ?_⟩
      rw [SquareBatch76B1.cube_image_swap23]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (by
      intro b hb
      rw [SquareBatch76B1.cube_image_swap23,
        Finset.card_image_of_injective _ swap23_injective]
      exact hcube_card_S b hb)
    (by
      intro b hb x' hx' hline'
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hx'
      have hmode : modeVecQ (X.image swap23) a c b s =
          fun y => modeVecR X a b c s (swap23 y) := by
        funext y
        obtain ⟨x0, rfl⟩ : ∃ x0, y = swap23 x0 :=
          ⟨swap23 y, rfl⟩
        unfold modeVecQ modeVecR
        show (if swap23 x0 ∈ cube (X.image swap23) a c b then
            (ZMod.stdAddChar (1 : ZMod r)) ^
              (s * topQ (swap23 x0)) else 0) =
          if x0 ∈ cube X a b c then
            (ZMod.stdAddChar (1 : ZMod r)) ^ (s * topR x0)
          else 0
        rw [SquareBatch76B1.cube_image_swap23]
        by_cases hx0 : x0 ∈ cube X a b c
        · rw [if_pos (Finset.mem_image.mpr ⟨x0, hx0, rfl⟩),
            if_pos hx0, SquareBatch76B1.topQ_swap23]
        · have hnot : swap23 x0 ∉
              (cube X a b c).image swap23 := by
            intro hmem
            obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
            exact hx0 (swap23_injective hEq ▸ hx1)
          rw [if_neg hnot, if_neg hx0]
      rw [hmode, harmQs_sw,
        SquareBatch78C1.proj_image_swap23]
      apply hoff b hb x hxX
      intro hcon
      apply hline'
      rw [SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23]
      exact ⟨hcon.1, hcon.2.1, hcon.2.2⟩)
    hline
  rw [hdOf, haCount, hcardX] at h
  exact h



/-! ## §5 off-line 全闭组装（neighbor 情形 + entry） -/

/-- `applyVec` 沿 `swap23` 搬运。 -/
theorem applyVec_image_swap23 {X A : Finset (Sq p q r)}
    (v : Sq p q r → ℂ) (x : Sq p q r) :
    applyVec (X.image swap23) (A.image swap23)
        (fun y => v (swap23 y)) (swap23 x) =
      applyVec X A v x := by
  classical
  have hchar : ∀ x y : Sq p q r,
      productChar (swap23 x) (swap23 y) =
        productChar x y := by
    intro x y
    unfold productChar swap23
    ring
  unfold applyVec
  rw [Finset.sum_image (fun z _ z' _ hEq =>
    swap23_injective hEq)]
  apply Finset.sum_congr rfl
  intro z _
  have hentry : SquareBatch58B2.entry (X.image swap23)
        (A.image swap23) (swap23 x) (swap23 z) =
      SquareBatch58B2.entry X A x z := by
    by_cases hzX : z ∈ X
    · rw [SquareBatch58B2.entry_formula
          (Finset.mem_image.mpr ⟨z, hzX, rfl⟩),
        SquareBatch58B2.entry_formula hzX,
        Finset.sum_image (fun y _ y' _ hEq =>
          swap23_injective hEq),
        Finset.card_image_of_injective _ swap23_injective]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [hchar, hchar]
    · have hzX' : swap23 z ∉ X.image swap23 := by
        intro hmem
        obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
        exact hzX (swap23_injective hEq ▸ hx1)
      unfold SquareBatch58B2.entry SquareBatch2B.proj
        SquareBatch2B.ind
      simp [hzX, hzX']
  rw [hentry]
  rfl

/-- **R-mode root C**：`cR = 0`、源立方 full `r` 时
R 单模式投影 = 聚合 `absR` 投影逐点相等（Q root C
经 `swap23`）。 -/
theorem proj_armRs_modeVecR_eq_applyVec_absR
    {X Y cR : Finset (Sq p q r)}
    (hr : r.Prime) (hcR0 : cR.card = 0)
    {a b c s : ℕ} (hs0 : 0 < s) (hs : s < r)
    (himg : (cube X a b c).image topR = Finset.range r)
    (hcard : (cube X a b c).card = r) (x : Sq p q r) :
    SquareBatch2B.proj X (armRs Y s) (modeVecR X a b c s) x =
      applyVec X (absR Y cR) (modeVecR X a b c s) x := by
  classical
  have himg' : (cube (X.image swap23) a c b).image topQ =
      Finset.range r := by
    rw [SquareBatch76B1.cube_image_swap23, Finset.image_image]
    have hcomp : (topQ : Sq p r q → ℕ) ∘
          (swap23 : Sq p q r → Sq p r q) = topR :=
      funext fun y => SquareBatch76B1.topQ_swap23 y
    rw [hcomp]
    exact himg
  have hcard' : (cube (X.image swap23) a c b).card = r := by
    rw [SquareBatch76B1.cube_image_swap23,
      Finset.card_image_of_injective _ swap23_injective]
    exact hcard
  have hmode : modeVecQ (X.image swap23) a c b s =
      fun y => modeVecR X a b c s (swap23 y) := by
    funext y
    obtain ⟨x0, rfl⟩ : ∃ x0, y = swap23 x0 :=
      ⟨swap23 y, rfl⟩
    unfold modeVecQ modeVecR
    show (if swap23 x0 ∈ cube (X.image swap23) a c b then
        (ZMod.stdAddChar (1 : ZMod r)) ^
          (s * topQ (swap23 x0)) else 0) =
      if x0 ∈ cube X a b c then
        (ZMod.stdAddChar (1 : ZMod r)) ^ (s * topR x0)
      else 0
    rw [SquareBatch76B1.cube_image_swap23]
    by_cases hx0 : x0 ∈ cube X a b c
    · rw [if_pos (Finset.mem_image.mpr ⟨x0, hx0, rfl⟩),
        if_pos hx0, SquareBatch76B1.topQ_swap23]
    · have hnot : swap23 x0 ∉
          (cube X a b c).image swap23 := by
        intro hmem
        obtain ⟨x1, hx1, hEq⟩ := Finset.mem_image.mp hmem
        exact hx0 (swap23_injective hEq ▸ hx1)
      rw [if_neg hnot, if_neg hx0]
  have harmRs : armQs (Y.image swap23) s =
      (armRs Y s).image swap23 := by
    ext y
    constructor
    · intro hy
      simp only [armQs, armQ, Finset.mem_filter] at hy
      obtain ⟨⟨hyY, hyP, hyR, hyQ⟩, hys⟩ := hy
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hyY
      refine Finset.mem_image.mpr ⟨x0, ?_, rfl⟩
      simp only [armRs, armR, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23] at hyP hyR hyQ hys ⊢
      exact ⟨⟨hx0, hyP, hyR, hyQ⟩, hys⟩
    · intro hy
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hy
      simp only [armRs, armR, Finset.mem_filter] at hx0
      obtain ⟨⟨hxY, hxP, hxQ, hxR⟩, hxs⟩ := hx0
      simp only [armQs, armQ, Finset.mem_filter,
        SquareBatch76B1.lowP_swap23,
        SquareBatch76B1.lowQ_swap23,
        SquareBatch76B1.lowR_swap23]
      exact ⟨⟨Finset.mem_image.mpr ⟨x0, hxY, rfl⟩,
        hxP, hxQ, hxR⟩, hxs⟩
  have hcR0' : (cR.image swap23).card = 0 := by
    rw [Finset.card_image_of_injective _ swap23_injective]
    exact hcR0
  have h := SquareBatch78C1.proj_armQs_modeVecQ_eq_applyVec_absQ
    (p := p) (q := r) (r := q)
    (X := X.image swap23) (Y := Y.image swap23)
    (cQ := cR.image swap23)
    hr hcR0' hs0 hs himg' hcard' (swap23 x)
  rw [hmode, harmRs, SquareBatch78C1.proj_image_swap23,
    SquareBatch77B3.absQ_image_swap23,
    applyVec_image_swap23] at h
  exact h

/-- **P-mode 同型 R 边邻立方消失（incoming λ_R）**：
源立方 full `p`、topR 单射，对端同 `(a,b)` 异 `c`
且 `p < r` ⇒ 单模式投影在对端任一点零。 -/
theorem proj_armPs_modeVec_eq_zero_incoming_Redge
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    (huni2 : SquareStar.Uniform (Y.image SquareStar.ePt) 2)
    (harmR : (armR Y).card =
      (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (ha2 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 2)
    (hpr_lt : p < r)
    {a b c c' s : ℕ} (hc' : c' ≠ c) (hs0 : 0 < s)
    (hs_lt : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    (hsrc_injR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    {x : Sq p q r} (hx : x ∈ cube X a b c') :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  obtain ⟨hxX, hxP, hxQ, hxR⟩ :=
    SquareBatch62B4.lows_of_mem_cube hx
  have hlam : ((r : ℂ) - (cube X a b c).card) *
        SquareStar.aCount (Y.image SquareStar.ePt) 2 +
      (cube X a b c).card * cR.card ≠ 0 := by
    rw [hcard]
    have hpos : 0 < (r - p) *
          SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        p * cR.card :=
      Nat.add_pos_left
        (Nat.mul_pos (Nat.sub_pos_of_lt hpr_lt) ha2) _
    have hcast : ((r : ℂ) - p) *
          SquareStar.aCount (Y.image SquareStar.ePt) 2 +
        p * cR.card =
        (((r - p) *
            SquareStar.aCount (Y.image SquareStar.ePt) 2 +
          p * cR.card : ℕ) : ℂ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hpr_lt.le]
    rw [hcast]
    exact_mod_cast hpos.ne'
  have hentry := incoming_P_eq_zero_of_lambdaR_ne
    hp hq hr hpq hpr hqr hs hY habs huni2 harmR ha2
    hxX hxP hxQ (by rw [hxR]; exact hc')
    hsrc_injR hlam
  apply SquareBatch78C1.proj_armPs_modeVec_eq_zero_of_aggregate
    hp hcP0 hs0 hs_lt himg hcard
  classical
  unfold applyVec
  rw [← Finset.sum_subset (Finset.filter_subset _ _)
    (s₁ := cube X a b c)
    (fun z hzX hzC => by
      rw [SquareBatch78C1.modeVec_supp hzX hzC, mul_zero])]
  apply Finset.sum_eq_zero
  intro z hz
  have hzX : z ∈ X := (SquareBatch62B4.lows_of_mem_cube hz).1
  have hxz : SquareBatch58B2.entry X (absP Y cP) x z = 0 := by
    have h := SquareBatch58B2.entry_hermitian
      (A := absP Y cP) hxX hzX
    rw [hentry z hz] at h
    simpa using h
  rw [hxz, zero_mul]

/-- **P-mode C 线 off-line 组装**（固定 `(a,b)` 变
`c∈S`）：entry + Q 边 neighbor（同 `a,c` 异 `b`）+
R 边 neighbor（同 `a,b`、`lowR∉S`）⇒ `hoff`。 -/
theorem proj_armPs_hoff_cline_of_neighbors
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    {a b c s : ℕ} {S : Finset ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    (hQedge : ∀ x ∈ X, lowP x = a → lowR x = c →
      lowQ x ≠ b →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    (hRedge : ∀ x ∈ X, lowP x = a → lowQ x = b →
      lowR x ∉ S →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    {x : Sq p q r} (hxX : x ∈ X)
    (hoff : ¬ (lowP x = a ∧ lowQ x = b ∧ lowR x ∈ S)) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  by_cases hP : lowP x = a
  · by_cases hQ : lowQ x = b
    · by_cases hRS : lowR x ∈ S
      · exact absurd ⟨hP, hQ, hRS⟩ hoff
      · exact hRedge x hxX hP hQ hRS
    · by_cases hR : lowR x = c
      · exact hQedge x hxX hP hR hQ
      · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_offline_entry
          hp hq hr hpq hpr hqr hs hY habs hcP0 hs0 hs_lt
          himg hcard hxX (Or.inr ⟨hQ, hR⟩)
  · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_offline_entry
      hp hq hr hpq hpr hqr hs hY habs hcP0 hs0 hs_lt
      himg hcard hxX (Or.inl hP)

/-- **P-mode Q 线 off-line 组装**（固定 `(a,c)` 变
`b∈S`，即 `hoffP` 本体）：entry + Q 边 neighbor
（同 `a,c`、`lowQ∉S`）+ R 边 neighbor（同 `a,b`
异 `c`）⇒ `hoff`。 -/
theorem proj_armPs_hoff_qline_of_neighbors
    {X Y cP cQ cR : Finset (Sq p q r)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR) (hcP0 : cP.card = 0)
    {a b c s : ℕ} {S : Finset ℕ} (hs0 : 0 < s) (hs_lt : s < p)
    (himg : (cube X a b c).image topP = Finset.range p)
    (hcard : (cube X a b c).card = p)
    (hQedge : ∀ x ∈ X, lowP x = a → lowR x = c →
      lowQ x ∉ S →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    (hRedge : ∀ x ∈ X, lowP x = a → lowQ x = b →
      lowR x ≠ c →
      SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0)
    {x : Sq p q r} (hxX : x ∈ X)
    (hoff : ¬ (lowP x = a ∧ lowR x = c ∧ lowQ x ∈ S)) :
    SquareBatch2B.proj X (armPs Y s)
        (modeVec X a b c s) x = 0 := by
  by_cases hP : lowP x = a
  · by_cases hR : lowR x = c
    · by_cases hQS : lowQ x ∈ S
      · exact absurd ⟨hP, hR, hQS⟩ hoff
      · exact hQedge x hxX hP hR hQS
    · by_cases hQ : lowQ x = b
      · exact hRedge x hxX hP hQ hR
      · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_offline_entry
          hp hq hr hpq hpr hqr hs hY habs hcP0 hs0 hs_lt
          himg hcard hxX (Or.inr ⟨hQ, hR⟩)
  · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_offline_entry
      hp hq hr hpq hpr hqr hs hY habs hcP0 hs0 hs_lt
      himg hcard hxX (Or.inl hP)



/-! ## §6 分支组装：公共 setup 与算术核 -/

/-- 公共 P setup：78B1 全立方包 + 两 mask 包 +
三臂均匀/基数/aCount 正。 -/
theorem commonP_setup78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) :
    ∃ cP cQ cR : Finset (Sq p q r),
      CenterAbsorption Y cP cQ cR ∧
      (∀ a b c : ℕ, (cube X a b c).Nonempty →
        2 ≤ (cube X a b c).card ∧
        (((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topP u = topP v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topQ u = topQ v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topR u = topR v) ∧
          (cube X a b c).card = min p q ∧
          (p < q → cP.card = 0) ∧ (q < p → cQ.card = 0)) ∨
         ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topP u = topP v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topR u = topR v → u = v) ∧
          (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
            topQ u = topQ v) ∧
          (cube X a b c).card = min p r ∧
          (p < r → cP.card = 0) ∧ (r < p → cR.card = 0)))) ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 0 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 1 ∧
      SquareStar.Uniform (Y.image SquareStar.ePt) 2 ∧
      (armP Y).card =
        (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      (armQ Y).card =
        (q - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      (armR Y).card =
        (r - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      X.card = p * SquareStar.aCount (Y.image SquareStar.ePt) 0 +
        r * SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 0 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      0 < SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
  have hhyps' := hhyps
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨cP, cQ, cR, habs, hcube⟩ :=
    SquareBatch78B1.commonP_cubes_full78 hhyps' h01 h02 hnot12
  obtain ⟨huni0, huni1, harmP, harmQ, hmask01⟩ :=
    SquareBatch65C2.pair01_mask_package hp hq hr hpq hpr hqr
      hs hY h01
  obtain ⟨-, huni2, -, harmR, hmask02⟩ :=
    SquareBatch76B4.pair02_mask_package76 hp hq hr hpq hpr
      hqr hs hY h02
  exact ⟨cP, cQ, cR, habs, hcube, huni0, huni1, huni2,
    harmP, harmQ, harmR, hmask01, hmask02,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 0,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 1,
    SquareBatch2B.aCount_pos_sq hp hq hr hY 2⟩

/-- 单射 + card = n + 值域 `< n` ⇒ 像 = `range n`。 -/
theorem image_eq_range_of_inj_card {S : Finset (Sq p q r)}
    {f : Sq p q r → ℕ} {n : ℕ}
    (hbound : ∀ x, f x < n)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, f u = f v → u = v)
    (hcard : S.card = n) :
    S.image f = Finset.range n := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (hbound z)
  · rw [Finset.card_range,
      Finset.card_image_of_injOn
        (fun u hu v hv h => hinj u hu v hv h), hcard]

/-- mask ⇒ `α = E·aE/N ∈ (0,1)`（ℚ）。 -/
theorem alpha_mem_Ioo_of_mask {E F aE aF N : ℕ}
    (hE : 0 < E) (hF : 0 < F) (haE : 0 < aE) (haF : 0 < aF)
    (hmask : N = E * aE + F * aF) :
    0 < (E : ℚ) * aE / N ∧ (E : ℚ) * aE / N < 1 := by
  have hN : 0 < N := by
    rw [hmask]
    exact Nat.add_pos_left (Nat.mul_pos hE haE) _
  constructor
  · exact div_pos (mul_pos (by exact_mod_cast hE)
      (by exact_mod_cast haE)) (by exact_mod_cast hN)
  · rw [div_lt_one (by exact_mod_cast hN)]
    have hlt : E * aE < N := by
      rw [hmask]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hF haF)
    exact_mod_cast hlt

/-- **两线方程算术核**（note221 §3-5）：同一
`α∈(0,1)`、两线 `m₁α=d₁`、`m₂α=d₂`、`dᵢ<mᵢ`、
selector `2≤d₁→m₁=R`、`2≤d₂→m₂=Q`（`Q≠R` 素数）
⇒ `d₁=d₂=1 ∧ m₁=m₂`。 -/
theorem line_pair_d_eq_one {α : ℚ} {m₁ m₂ d₁ d₂ Q R : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hQ : Q.Prime) (hR : R.Prime) (hQR : Q ≠ R)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (heq₁ : (m₁ : ℚ) * α = d₁) (heq₂ : (m₂ : ℚ) * α = d₂)
    (hlt₁ : d₁ < m₁) (hlt₂ : d₂ < m₂)
    (hsel₁ : 2 ≤ d₁ → m₁ = R) (hsel₂ : 2 ≤ d₂ → m₂ = Q) :
    d₁ = 1 ∧ d₂ = 1 ∧ m₁ = m₂ := by
  have hd₁ : 0 < d₁ := by
    by_contra h
    push Not at h
    interval_cases d₁
    have hpos : 0 < (m₁ : ℚ) * α :=
      mul_pos (by exact_mod_cast hm₁) hα0
    rw [heq₁] at hpos
    simp at hpos
  have hd₂ : 0 < d₂ := by
    by_contra h
    push Not at h
    interval_cases d₂
    have hpos : 0 < (m₂ : ℚ) * α :=
      mul_pos (by exact_mod_cast hm₂) hα0
    rw [heq₂] at hpos
    simp at hpos
  have hαeq : (d₁ : ℚ) / m₁ = d₂ / m₂ := by
    rw [← heq₁, ← heq₂]
    field_simp
  have hcross : d₁ * m₂ = d₂ * m₁ := by
    have h : (d₁ : ℚ) * m₂ = d₂ * m₁ := by
      have hm₁' : (m₁ : ℚ) ≠ 0 := by exact_mod_cast hm₁.ne'
      have hm₂' : (m₂ : ℚ) ≠ 0 := by exact_mod_cast hm₂.ne'
      field_simp at hαeq
      linarith [hαeq]
    exact_mod_cast h
  by_cases hd₁2 : 2 ≤ d₁
  · by_cases hd₂2 : 2 ≤ d₂
    · -- m₁=R, m₂=Q, d₁Q=d₂R ⇒ R∣d₁, d₁<R 矛盾
      rw [hsel₁ hd₁2, hsel₂ hd₂2] at hcross
      rw [hsel₁ hd₁2] at hlt₁
      have hdvd : R ∣ d₁ * Q := ⟨d₂, by rw [hcross]; ring⟩
      rcases (Nat.Prime.dvd_mul hR).mp hdvd with h | h
      · exact absurd (Nat.le_of_dvd hd₁ h) (by omega)
      · have : R ∣ Q := h
        rcases (Nat.dvd_prime hQ).mp this with h1 | h1
        · omega
        · exact absurd h1.symm hQR
    · interval_cases d₂
      · -- m₁=R, m₂·d₁=R 素数, m₂≥2, d₁≥2 矛盾
        rw [hsel₁ hd₁2] at hcross
        have hm₂2 : 2 ≤ m₂ := by omega
        have hdvd : m₂ ∣ R := ⟨d₁, by
          have h := hcross; simp at h
          rw [mul_comm] at h; exact h.symm⟩
        rcases (Nat.dvd_prime hR).mp
            (by exact hdvd) with h1 | h1
        · omega
        · rw [← h1] at hcross
          have : d₁ = 1 := by
            have hpos : 0 < m₂ := hm₂
            nlinarith [hcross, hd₁2, hm₂2]
          omega
  · interval_cases d₁
    · by_cases hd₂2 : 2 ≤ d₂
      · rw [hsel₂ hd₂2] at hcross
        have hm₁2 : 2 ≤ m₁ := by omega
        have hdvd : m₁ ∣ Q := ⟨d₂, by
          have h := hcross; simp at h
          rw [mul_comm] at h; exact h⟩
        rcases (Nat.dvd_prime hQ).mp hdvd with h1 | h1
        · omega
        · rw [← h1] at hcross
          have : d₂ = 1 := by
            nlinarith [hcross, hd₂2, hm₁2]
          omega
      · interval_cases d₂
        · refine ⟨rfl, rfl, ?_⟩
          simp at hcross
          exact hcross.symm

/-- 像 card = 1 ⇒ 像中两值相等。 -/
theorem eq_of_image_card_eq_one {S : Finset (Sq p q r)}
    {f : Sq p q r → ℕ} (h : (S.image f).card = 1)
    {y y' : Sq p q r} (hy : y ∈ S) (hy' : y' ∈ S) :
    f y = f y' := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h
  have h1 : f y ∈ S.image f :=
    Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have h2 : f y' ∈ S.image f :=
    Finset.mem_image.mpr ⟨y', hy', rfl⟩
  rw [ht] at h1 h2
  simp at h1 h2
  rw [h1, h2]

/-- `dOf Y 1 = dOfPQ Y 1 = 1 ⇒ a₀ ≤ p`
（armP₁ 的 topQ/topR 固定、topP 单射）。 -/
theorem aCount_zero_le_of_d_eq_one {Y : Finset (Sq p q r)}
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (hp1 : 1 < p)
    (hdC : dOf Y 1 = 1) (hdB : dOfPQ Y 1 = 1) :
    SquareStar.aCount (Y.image SquareStar.ePt) 0 ≤ p := by
  classical
  have hinj : ∀ y ∈ armPs Y 1, ∀ y' ∈ armPs Y 1,
      topP y = topP y' → y = y' := by
    intro y hy y' hy' htopP
    have hy0 := hy
    have hy0' := hy'
    simp only [armPs, armP, Finset.mem_filter] at hy hy'
    obtain ⟨⟨-, hyQ, hyR, -⟩, hyP⟩ := hy
    obtain ⟨⟨-, hyQ', hyR', -⟩, hyP'⟩ := hy'
    have htopQ : topQ y = topQ y' :=
      eq_of_image_card_eq_one hdB hy0 hy0'
    have htopR : topR y = topR y' :=
      eq_of_image_card_eq_one hdC hy0 hy0'
    exact eq_of_low_top (by rw [hyP, hyP']) htopP
      (by rw [hyQ, hyQ']) htopQ (by rw [hyR, hyR']) htopR
  have hcard : (armPs Y 1).card ≤ p := by
    calc (armPs Y 1).card
        = ((armPs Y 1).image topP).card :=
          (Finset.card_image_of_injOn
            (fun u hu v hv h => hinj u hu v hv h)).symm
      _ ≤ (Finset.range p).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_range.mpr
            (topP_lt (Nat.pos_of_ne_zero (NeZero.ne p)) z)
      _ = p := Finset.card_range p
  rwa [SquareBatch77B1.armPs_card_eq_aCount huni0
    (by norm_num) hp1] at hcard

/-- `dOfQ Y 1 = 1 ⇒ a₁ ≤ p*q`
（armQ₁ 的 topR 固定、(topP,topQ) 单射）。 -/
theorem aCount_one_le_of_d_eq_one {Y : Finset (Sq p q r)}
    (huni1 : SquareStar.Uniform (Y.image SquareStar.ePt) 1)
    (hq1 : 1 < q)
    (hdC : dOfQ Y 1 = 1) :
    SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q := by
  classical
  have hinj : ∀ y ∈ armQs Y 1, ∀ y' ∈ armQs Y 1,
      (topP y, topQ y) = (topP y', topQ y') → y = y' := by
    intro y hy y' hy' htop
    have hy0 := hy
    have hy0' := hy'
    simp only [armQs, armQ, Finset.mem_filter] at hy hy'
    obtain ⟨⟨-, hyP, hyR, -⟩, hyQ⟩ := hy
    obtain ⟨⟨-, hyP', hyR', -⟩, hyQ'⟩ := hy'
    have htopR : topR y = topR y' :=
      eq_of_image_card_eq_one hdC hy0 hy0'
    exact eq_of_low_top (by rw [hyP, hyP'])
      (Prod.mk.injEq .. |>.mp htop).1
      (by rw [hyQ, hyQ']) (Prod.mk.injEq .. |>.mp htop).2
      (by rw [hyR, hyR']) htopR
  have hcard : (armQs Y 1).card ≤ p * q := by
    calc (armQs Y 1).card
        = ((armQs Y 1).image
            (fun y => (topP y, topQ y))).card :=
          (Finset.card_image_of_injOn
            (fun u hu v hv h => hinj u hu v hv h)).symm
      _ ≤ ((Finset.range p) ×ˢ (Finset.range q)).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp ht
          simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨topP_lt (Nat.pos_of_ne_zero (NeZero.ne p)) z,
            topQ_lt (Nat.pos_of_ne_zero (NeZero.ne q)) z⟩
      _ = p * q := by
          rw [Finset.card_product, Finset.card_range,
            Finset.card_range]
  rwa [SquareBatch77B1.armQs_card_eq_aCount huni1
    (by norm_num) hq1] at hcard



/-- PQ 型立方存在（01 见证立方必 PQ 型）。 -/
theorem exists_PQ_cube78 {X Y : Finset (Sq p q r)}
    {cP cQ cR : Finset (Sq p q r)}
    (hcube : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      2 ≤ (cube X a b c).card ∧
      (((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topP u = topP v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topQ u = topQ v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v) ∧
        (cube X a b c).card = min p q ∧
        (p < q → cP.card = 0) ∧ (q < p → cQ.card = 0)) ∨
       ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topP u = topP v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topQ u = topQ v) ∧
        (cube X a b c).card = min p r ∧
        (p < r → cP.card = 0) ∧ (r < p → cR.card = 0))))
    (h01 : SquareBatch4C.PairType01 X) :
    ∃ a b c : ℕ, (cube X a b c).Nonempty ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (cube X a b c).card = min p q ∧
      (p < q → cP.card = 0) ∧ (q < p → cQ.card = 0) := by
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, -, hQ, -⟩ :=
    SquareBatch76B4.pair01_top_facts h01
  obtain ⟨hx_cube, hx'_cube⟩ :=
    SquareBatch76B4.mem_cube_of_lows hx hx' h1 h2 h3
  obtain ⟨-, hshape⟩ := hcube _ _ _ ⟨x, hx_cube⟩
  rcases hshape with h | h
  · exact ⟨lowP x, lowQ x, lowR x, ⟨x, hx_cube⟩, h⟩
  · exact absurd (h.2.2.1 x hx_cube x' hx'_cube) hQ

/-- PR 型立方存在（02 见证立方必 PR 型）。 -/
theorem exists_PR_cube78 {X Y : Finset (Sq p q r)}
    {cP cQ cR : Finset (Sq p q r)}
    (hcube : ∀ a b c : ℕ, (cube X a b c).Nonempty →
      2 ≤ (cube X a b c).card ∧
      (((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topP u = topP v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topQ u = topQ v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v) ∧
        (cube X a b c).card = min p q ∧
        (p < q → cP.card = 0) ∧ (q < p → cQ.card = 0)) ∨
       ((∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topP u = topP v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topR u = topR v → u = v) ∧
        (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
          topQ u = topQ v) ∧
        (cube X a b c).card = min p r ∧
        (p < r → cP.card = 0) ∧ (r < p → cR.card = 0))))
    (h02 : SquareBatch4C.PairType02 X) :
    ∃ a b c : ℕ, (cube X a b c).Nonempty ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v) ∧
      (cube X a b c).card = min p r ∧
      (p < r → cP.card = 0) ∧ (r < p → cR.card = 0) := by
  obtain ⟨x, hx, x', hx', -, h1, h2, h3, -, -, hR⟩ :=
    SquareBatch76B4.pair02_top_facts h02
  obtain ⟨hx_cube, hx'_cube⟩ :=
    SquareBatch76B4.mem_cube_of_lows hx hx' h1 h2 h3
  obtain ⟨-, hshape⟩ := hcube _ _ _ ⟨x, hx_cube⟩
  rcases hshape with h | h
  · exact absurd (h.2.2.1 x hx_cube x' hx'_cube) hR
  · exact ⟨lowP x, lowQ x, lowR x, ⟨x, hx_cube⟩, h⟩


set_option maxHeartbeats 1600000 in
/-- **common-smallest 支真闭**（`p<q`、`p<r` ⇒ False）：
P-mode 两子集线方程（PQ C 线 / PR Q 线，跨型反向 +
incoming 全闭）⇒ `dOf=dOfPQ=1`、线长相等 `m`、
`a₀≤p`，mask 给 `q∣(m-1)pa₀` 与 `m≤q` 矛盾。
即 78C1 `hsmall` 包的实际源（更强：直接矛盾）。 -/
theorem small_branch_false78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    (hpq_lt : p < q) (hpr_lt : p < r) : False := by
  classical
  obtain ⟨cP, cQ, cR, habs, hcube, huni0, huni1, huni2,
    harmP, harmQ, harmR, hmask01, hmask02, ha0, ha1, ha2⟩ :=
    commonP_setup78 hhyps h01 h02 hnot12
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨a, b, c0, hne0, hinjP0, hinjQ0, hconstR0, hcard0,
    hcP, -⟩ := exists_PQ_cube78 (Y := Y) hcube h01
  have hcP0 : cP.card = 0 := hcP hpq_lt
  obtain ⟨a', b0, c', hne0', hinjP0', hinjR0', hconstQ0',
    hcard0', -, -⟩ := exists_PR_cube78 (Y := Y) hcube h02
  -- PQ C 线子集
  set SC : Finset ℕ := (Finset.range r).filter fun c =>
    (cube X a b c).Nonempty ∧
      ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v with hSC
  have hSC_shape : ∀ c ∈ SC,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (cube X a b c).card = p := by
    intro c hc
    simp only [hSC, Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨hge2, hshape⟩ := hcube a b c hc.2.1
    rcases hshape with h | h
    · exact ⟨h.1, h.2.1, h.2.2.1, by
        rw [h.2.2.2.1, min_eq_left hpq_lt.le]⟩
    · exfalso
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hge2
      exact huv (h.2.1 u hu v hv (hc.2.2 u hu v hv))
  have hc0SC : c0 ∈ SC := by
    simp only [hSC, Finset.mem_filter, Finset.mem_range]
    have hne0c := hne0
    obtain ⟨x, hx⟩ := hne0
    obtain ⟨-, -, -, hxR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    refine ⟨?_, hne0c, hconstR0⟩
    rw [← hxR]
    exact lowR_lt hr.pos x
  have hα := alpha_mem_Ioo_of_mask hp.pos hq.pos ha0 ha1
    hmask01
  have heqC := p_mode_line_of_offline_sub hp hr hs huni0
    hα.1 hα.2 (by norm_num) hp.one_lt
    (fun c hc => by
      simp only [hSC, Finset.mem_filter, Finset.mem_range]
        at hc
      exact hc.1)
    (fun c hc => by
      simp only [hSC, Finset.mem_filter] at hc
      exact hc.2.1)
    (fun c hc => (hSC_shape c hc).2.2.2)
    (by
      intro c hc x hxX hoff
      obtain ⟨hsinjP, hsinjQ, hsconstR, hscard⟩ :=
        hSC_shape c hc
      have hsimg : (cube X a b c).image topP =
          Finset.range p :=
        image_eq_range_of_inj_card (topP_lt hp.pos)
          hsinjP hscard
      refine proj_armPs_hoff_cline_of_neighbors hp hq hr
        hpq hpr hqr hs hY habs hcP0 (by norm_num) hp.one_lt
        hsimg hscard ?_ ?_ hxX hoff
      · intro x hxX hP hR hQ
        have hx_cube : x ∈ cube X a (lowQ x) c := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hP, trivial, hR⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a (lowQ x) c ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_incoming_Qedge
            hp hq hr hpq hpr hqr hs hY habs hcP0 huni1
            harmQ ha1 hpq_lt hQ (by norm_num) hp.one_lt
            hsimg hscard hsinjQ hx_cube
        · exact proj_armPs_modeVec_eq_zero_cross_Qedge_rev
            hp hq hr hpq hpr hqr hs hY habs hcP0 huni1
            harmQ ha1 hQ (by norm_num) hp.one_lt
            hsimg hscard hsinjP hsinjQ h.1 h.2.2.1 hge2
            hx_cube
      · intro x hxX hP hQ hRS
        have hx_cube : x ∈ cube X a b (lowR x) := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hP, hQ, trivial⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a b (lowR x) ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exfalso
          apply hRS
          simp only [hSC, Finset.mem_filter,
            Finset.mem_range]
          exact ⟨lowR_lt hr.pos x, ⟨x, hx_cube⟩, h.2.2.1⟩
        · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_cross_Redge
            hp hq hr hpq hpr hqr hs hY habs hcP0 huni2
            harmR ha2 (fun he => hRS (by rw [← he]; exact hc))
            (by norm_num) hp.one_lt hsimg hscard
            hsconstR hsinjP h.1 h.2.1 hge2 hx_cube)
    ⟨c0, hc0SC⟩
  -- PR Q 线子集
  set SB : Finset ℕ := (Finset.range q).filter fun b' =>
    (cube X a' b' c').Nonempty ∧
      ∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topQ u = topQ v with hSB
  have hSB_shape : ∀ b' ∈ SB,
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topR u = topR v → u = v) ∧
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topQ u = topQ v) ∧
      (cube X a' b' c').card = p := by
    intro b' hb'
    simp only [hSB, Finset.mem_filter, Finset.mem_range]
      at hb'
    obtain ⟨hge2, hshape⟩ := hcube a' b' c' hb'.2.1
    rcases hshape with h | h
    · exfalso
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hge2
      exact huv (h.2.1 u hu v hv (hb'.2.2 u hu v hv))
    · exact ⟨h.1, h.2.1, h.2.2.1, by
        rw [h.2.2.2.1, min_eq_left hpr_lt.le]⟩
  have hb0SB : b0 ∈ SB := by
    simp only [hSB, Finset.mem_filter, Finset.mem_range]
    have hne0c := hne0'
    obtain ⟨x, hx⟩ := hne0'
    obtain ⟨-, -, hxQ, -⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    refine ⟨?_, hne0c, hconstQ0'⟩
    rw [← hxQ]
    exact lowQ_lt hq.pos x
  have heqB := p_mode_qline_of_offline_sub hp hq hs huni0
    hα.1 hα.2 (by norm_num) hp.one_lt
    (fun b' hb' => by
      simp only [hSB, Finset.mem_filter, Finset.mem_range]
        at hb'
      exact hb'.1)
    (fun b' hb' => by
      simp only [hSB, Finset.mem_filter] at hb'
      exact hb'.2.1)
    (fun b' hb' => (hSB_shape b' hb').2.2.2)
    (by
      intro b' hb' x hxX hoff
      obtain ⟨hsinjP, hsinjR, hsconstQ, hscard⟩ :=
        hSB_shape b' hb'
      have hsimg : (cube X a' b' c').image topP =
          Finset.range p :=
        image_eq_range_of_inj_card (topP_lt hp.pos)
          hsinjP hscard
      refine proj_armPs_hoff_qline_of_neighbors hp hq hr
        hpq hpr hqr hs hY habs hcP0 (by norm_num) hp.one_lt
        hsimg hscard ?_ ?_ hxX hoff
      · intro x hxX hP hR hQS
        have hx_cube : x ∈ cube X a' (lowQ x) c' := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hP, trivial, hR⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a' (lowQ x) c' ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_cross_Qedge
            hp hq hr hpq hpr hqr hs hY habs hcP0 huni1
            harmQ ha1 (fun he => hQS (by rw [← he]; exact hb'))
            (by norm_num) hp.one_lt hsimg hscard
            hsconstQ hsinjP h.1 h.2.1 hge2 hx_cube
        · exfalso
          apply hQS
          simp only [hSB, Finset.mem_filter,
            Finset.mem_range]
          exact ⟨lowQ_lt hq.pos x, ⟨x, hx_cube⟩, h.2.2.1⟩
      · intro x hxX hP hQ hR
        have hx_cube : x ∈ cube X a' b' (lowR x) := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hP, hQ, trivial⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a' b' (lowR x) ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exact proj_armPs_modeVec_eq_zero_cross_Redge_rev
            hp hq hr hpq hpr hqr hs hY habs hcP0 huni2
            harmR ha2 hR (by norm_num) hp.one_lt
            hsimg hscard hsinjP hsinjR h.1 h.2.2.1 hge2
            hx_cube
        · exact proj_armPs_modeVec_eq_zero_incoming_Redge
            hp hq hr hpq hpr hqr hs hY habs hcP0 huni2
            harmR ha2 hpr_lt hR (by norm_num) hp.one_lt
            hsimg hscard hsinjR hx_cube)
    ⟨b0, hb0SB⟩
  -- 算术收尾
  obtain ⟨hdC, hdB, hm_eq⟩ := line_pair_d_eq_one
    hα.1 hα.2 hq hr hqr
    (Finset.card_pos.mpr ⟨c0, hc0SC⟩)
    (Finset.card_pos.mpr ⟨b0, hb0SB⟩)
    heqC.1 heqB.1 heqC.2.1 heqB.2.1 heqC.2.2 heqB.2.2
  have ha0_le : SquareStar.aCount (Y.image SquareStar.ePt) 0
      ≤ p :=
    aCount_zero_le_of_d_eq_one huni0 hp.one_lt hdC hdB
  have hm_le : SB.card ≤ q := by
    calc SB.card ≤ (Finset.range q).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = q := Finset.card_range q
  have hm_ge : 2 ≤ SB.card := by
    have h := heqB.2.1
    rw [hdB] at h
    omega
  have hNpos : 0 < X.card := by
    rw [hmask01]
    exact Nat.add_pos_left (Nat.mul_pos hp.pos ha0) _
  have hmul : SB.card * (p *
        SquareStar.aCount (Y.image SquareStar.ePt) 0) =
      X.card := by
    have hq_eq : ((SB.card * (p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0) :
          ℕ) : ℚ) = (X.card : ℚ) := by
      have h1 := heqB.1
      rw [hdB] at h1
      field_simp at h1
      push_cast
      linear_combination h1
    exact_mod_cast hq_eq
  have hdvd : q ∣ (SB.card - 1) * (p *
        SquareStar.aCount (Y.image SquareStar.ePt) 0) := by
    refine ⟨SquareStar.aCount (Y.image SquareStar.ePt) 1, ?_⟩
    have h1 : q * SquareStar.aCount (Y.image SquareStar.ePt) 1
        = X.card - p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0 := by
      rw [hmask01]
      omega
    rw [← hmul] at h1
    have h2 : SB.card * (p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0) -
        p * SquareStar.aCount (Y.image SquareStar.ePt) 0 =
        (SB.card - 1) * (p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0) := by
      rw [Nat.sub_mul, one_mul]
    omega
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · rcases (Nat.dvd_prime hp).mp h1 with h2 | h2
      · omega
      · exact absurd h2.symm hpq
    · exact absurd (Nat.le_of_dvd ha0 h1) (by omega)


set_option maxHeartbeats 1600000 in
/-- **common-middle branch4 真闭**（`q<p<r`）：
Q-mode 子集线（PQ 立方 card `q` 子集，off-line 全闭）
+ P-mode 变 Q 子集线（PR 立方 card `p` 子集，
`hoffP` 两余情形 §2/§5 全闭）⇒ branch4 数值包逐字。
线立方 card 不再是输入：子集由 card 筛选、型一致性
由跨型消失组装。 -/
theorem middle_branch78_sub {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    (hqp : q < p) (hpr : p < r) :
    ∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
      0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
      0 < dB ∧ 0 < dC ∧
      X.card * dC = mC *
        (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
      X.card * dB = mB *
        (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
      (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
      r ≤ (centerCube Y).card := by
  classical
  have hcenter : 0 < (centerCube Y).card := hhyps.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨cP, cQ, cR, habs, hcube, huni0, huni1, huni2,
    harmP, harmQ, harmR, hmask01, hmask02, ha0, ha1, ha2⟩ :=
    commonP_setup78 hhyps h01 h02 hnot12
  obtain ⟨hp, hq, hr, hpq, hpr_ne, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  obtain ⟨a, b, c0, hne0, hinjP0, hinjQ0, hconstR0, hcard0,
    -, hcQ⟩ := exists_PQ_cube78 (Y := Y) hcube h01
  have hcQ0 : cQ.card = 0 := hcQ hqp
  obtain ⟨a', b0, c', hne0', hinjP0', hinjR0', hconstQ0',
    hcard0', hcP, -⟩ := exists_PR_cube78 (Y := Y) hcube h02
  have hcP0 : cP.card = 0 := hcP hpr
  -- Q 线子集：card = q 的立方（恰 PQ 型）
  set SC : Finset ℕ := (Finset.range r).filter fun c =>
    (cube X a b c).card = q with hSC
  have hSC_shape : ∀ c ∈ SC,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (cube X a b c).card = q := by
    intro c hc
    simp only [hSC, Finset.mem_filter, Finset.mem_range] at hc
    have hne : (cube X a b c).Nonempty := by
      rw [← Finset.card_pos, hc.2]
      exact hq.pos
    obtain ⟨-, hshape⟩ := hcube a b c hne
    rcases hshape with h | h
    · exact ⟨h.1, h.2.1, h.2.2.1, hc.2⟩
    · exfalso
      rw [h.2.2.2.1, min_eq_left hpr.le] at hc
      omega
  have hc0SC : c0 ∈ SC := by
    simp only [hSC, Finset.mem_filter, Finset.mem_range]
    obtain ⟨x, hx⟩ := hne0
    obtain ⟨-, -, -, hxR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    refine ⟨?_, by rw [hcard0, min_eq_right hqp.le]⟩
    rw [← hxR]
    exact lowR_lt hr.pos x
  have hαQ := alpha_mem_Ioo_of_mask (N := X.card) hq.pos
    hp.pos ha1 ha0 (by rw [hmask01]; ring)
  have heqC := q_mode_line_of_offline_sub hp hq hr hs huni1
    hαQ.1 hαQ.2 (by norm_num) hq.one_lt
    (fun c hc => by
      simp only [hSC, Finset.mem_filter, Finset.mem_range]
        at hc
      exact hc.1)
    (fun c hc => by
      rw [← Finset.card_pos, (hSC_shape c hc).2.2.2]
      exact hq.pos)
    (fun c hc => (hSC_shape c hc).2.2.2)
    (by
      intro c hc x hxX hoff
      obtain ⟨hsinjP, hsinjQ, hsconstR, hscard⟩ :=
        hSC_shape c hc
      by_cases hline : (lowP x = a ∧ lowQ x = b)
      · have hRS : lowR x ∉ SC :=
          fun h => hoff ⟨hline.1, hline.2, h⟩
        have hx_cube : x ∈ cube X a b (lowR x) := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hline.1, hline.2, trivial⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a b (lowR x) ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exfalso
          apply hRS
          simp only [hSC, Finset.mem_filter,
            Finset.mem_range]
          refine ⟨lowR_lt hr.pos x, ?_⟩
          rw [h.2.2.2.1, min_eq_right hqp.le]
        · have hsimg : (cube X a b c).image topQ =
              Finset.range q :=
            image_eq_range_of_inj_card (topQ_lt hq.pos)
              hsinjQ hscard
          exact SquareBatch78C1.proj_armQs_modeVecQ_eq_zero_cross_Redge
            hp hq hr hpq hpr_ne hqr hs hY habs hcQ0 huni2
            harmR ha2 (fun he => hRS (by rw [← he]; exact hc))
            (by norm_num) hq.one_lt hsimg hscard
            hsconstR hsinjP h.1 h.2.1 hge2 hx_cube
      · exact SquareBatch78C1.proj_armQs_modeVecQ_eq_zero_offline
          hp hq hr hpq hpr_ne hqr hs hY habs hcQ0 huni0
          harmP ha0 hqp (by norm_num) hq.one_lt hscard
          hsinjP hsinjQ hxX hline)
    ⟨c0, hc0SC⟩
  -- P 变 Q 线子集：card = p 的立方（恰 PR 型）
  set SB : Finset ℕ := (Finset.range q).filter fun b' =>
    (cube X a' b' c').card = p with hSB
  have hSB_shape : ∀ b' ∈ SB,
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topR u = topR v → u = v) ∧
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topQ u = topQ v) ∧
      (cube X a' b' c').card = p := by
    intro b' hb'
    simp only [hSB, Finset.mem_filter, Finset.mem_range]
      at hb'
    have hne : (cube X a' b' c').Nonempty := by
      rw [← Finset.card_pos, hb'.2]
      exact hp.pos
    obtain ⟨-, hshape⟩ := hcube a' b' c' hne
    rcases hshape with h | h
    · exfalso
      rw [h.2.2.2.1, min_eq_right hqp.le] at hb'
      omega
    · exact ⟨h.1, h.2.1, h.2.2.1, hb'.2⟩
  have hb0SB : b0 ∈ SB := by
    simp only [hSB, Finset.mem_filter, Finset.mem_range]
    obtain ⟨x, hx⟩ := hne0'
    obtain ⟨-, -, hxQ, -⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    refine ⟨?_, by rw [hcard0', min_eq_left hpr.le]⟩
    rw [← hxQ]
    exact lowQ_lt hq.pos x
  have hαP := alpha_mem_Ioo_of_mask hp.pos hq.pos ha0 ha1
    hmask01
  have heqB := p_mode_qline_of_offline_sub hp hq hs huni0
    hαP.1 hαP.2 (by norm_num) hp.one_lt
    (fun b' hb' => by
      simp only [hSB, Finset.mem_filter, Finset.mem_range]
        at hb'
      exact hb'.1)
    (fun b' hb' => by
      rw [← Finset.card_pos, (hSB_shape b' hb').2.2.2]
      exact hp.pos)
    (fun b' hb' => (hSB_shape b' hb').2.2.2)
    (by
      intro b' hb' x hxX hoff
      obtain ⟨hsinjP, hsinjR, hsconstQ, hscard⟩ :=
        hSB_shape b' hb'
      have hsimg : (cube X a' b' c').image topP =
          Finset.range p :=
        image_eq_range_of_inj_card (topP_lt hp.pos)
          hsinjP hscard
      refine proj_armPs_hoff_qline_of_neighbors hp hq hr
        hpq hpr_ne hqr hs hY habs hcP0 (by norm_num)
        hp.one_lt hsimg hscard ?_ ?_ hxX hoff
      · intro x hxX hP hR hQS
        have hx_cube : x ∈ cube X a' (lowQ x) c' := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hP, trivial, hR⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a' (lowQ x) c' ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exact SquareBatch78C1.proj_armPs_modeVec_eq_zero_cross_Qedge
            hp hq hr hpq hpr_ne hqr hs hY habs hcP0 huni1
            harmQ ha1 (fun he => hQS (by rw [← he]; exact hb'))
            (by norm_num) hp.one_lt hsimg hscard
            hsconstQ hsinjP h.1 h.2.1 hge2 hx_cube
        · exfalso
          apply hQS
          simp only [hSB, Finset.mem_filter,
            Finset.mem_range]
          refine ⟨lowQ_lt hq.pos x, ?_⟩
          rw [h.2.2.2.1, min_eq_left hpr.le]
      · intro x hxX hP hQ hR
        have hx_cube : x ∈ cube X a' b' (lowR x) := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hP, hQ, trivial⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a' b' (lowR x) ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exact proj_armPs_modeVec_eq_zero_cross_Redge_rev
            hp hq hr hpq hpr_ne hqr hs hY habs hcP0 huni2
            harmR ha2 hR (by norm_num) hp.one_lt
            hsimg hscard hsinjP hsinjR h.1 h.2.2.1 hge2
            hx_cube
        · exact proj_armPs_modeVec_eq_zero_incoming_Redge
            hp hq hr hpq hpr_ne hqr hs hY habs hcP0 huni2
            harmR ha2 hpr hR (by norm_num) hp.one_lt
            hsimg hscard hsinjR hx_cube)
    ⟨b0, hb0SB⟩
  -- 数值包组装
  have hNpos : 0 < X.card := by
    rw [hmask01]
    exact Nat.add_pos_left (Nat.mul_pos hp.pos ha0) _
  refine ⟨SB.card, SC.card, dOfPQ Y 1, dOfQ Y 1, hqp, hpr,
    Finset.card_pos.mpr ⟨b0, hb0SB⟩,
    Finset.card_pos.mpr ⟨c0, hc0SC⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    heqC.2.2, heqB.2.2, ?_⟩
  · calc SB.card ≤ (Finset.range q).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = q := Finset.card_range q
  · calc SC.card ≤ (Finset.range r).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := Finset.card_range r
  · have hpos : (0 : ℚ) < dOfPQ Y 1 := by
      rw [← heqB.1]
      exact mul_pos (by exact_mod_cast
        Finset.card_pos.mpr ⟨b0, hb0SB⟩) hαP.1
    exact_mod_cast hpos
  · have hpos : (0 : ℚ) < dOfQ Y 1 := by
      rw [← heqC.1]
      exact mul_pos (by exact_mod_cast
        Finset.card_pos.mpr ⟨c0, hc0SC⟩) hαQ.1
    exact_mod_cast hpos
  · have hq_eq : ((X.card * dOfQ Y 1 : ℕ) : ℚ) =
        ((SC.card * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1) :
          ℕ) : ℚ) := by
      have h1 := heqC.1
      have hX : (X.card : ℚ) ≠ 0 := by
        exact_mod_cast hNpos.ne'
      field_simp at h1
      push_cast
      linear_combination -h1
    exact_mod_cast hq_eq
  · have hq_eq : ((X.card * dOfPQ Y 1 : ℕ) : ℚ) =
        ((SB.card * (p *
          SquareStar.aCount (Y.image SquareStar.ePt) 0) :
          ℕ) : ℚ) := by
      have h1 := heqB.1
      have hX : (X.card : ℚ) ≠ 0 := by
        exact_mod_cast hNpos.ne'
      field_simp at h1
      push_cast
      linear_combination -h1
    exact_mod_cast hq_eq
  · exact SquareBatch76B4.le_center_card_of_absR_only hr habs
      (Finset.card_eq_zero.mp hcP0)
      (Finset.card_eq_zero.mp hcQ0) hcenter


/-- applyVec 入口级消失（支撑立方版，任意向量）。 -/
theorem applyVec_eq_zero_of_entry_supp {X A : Finset (Sq p q r)}
    {a b c : ℕ} {w : Sq p q r → ℂ} {x : Sq p q r}
    (hsupp : ∀ t ∈ X, t ∉ cube X a b c → w t = 0)
    (hentry : ∀ z ∈ cube X a b c,
      SquareBatch58B2.entry X A x z = 0) :
    applyVec X A w x = 0 := by
  classical
  unfold applyVec
  apply Finset.sum_eq_zero
  intro z hzX
  by_cases hzC : z ∈ cube X a b c
  · rw [hentry z hzC, zero_mul]
  · rw [hsupp z hzX hzC, mul_zero]

set_option maxHeartbeats 800000 in
/-- **R-mode hoff 组装**（large 支用）：源 PR 立方
`(a,b,c)` card `r`；`x` 不在 `(a, SB, c)` 线上时
R 单模式投影消失。四情形：`lowR≠c` absR hoffC；
`lowP≠a∧lowQ≠b` entry_C fg；同 `(b,c)` 异 `a`
incoming λ_P（`(p-r)a₀+r|cP|>0`，`r<p`）；
同 `(a,c)` `lowQ∉SB` 交回调（dest PQ 型跨型）。 -/
theorem proj_armRs_hoff_of_neighbors {X Y cP cQ cR :
    Finset (Sq p q r)} {a b c s : ℕ} {SB : Finset ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsSpectralPair X Y) (hY : FullLowStar Y)
    (habs : CenterAbsorption Y cP cQ cR)
    (huni0 : SquareStar.Uniform (Y.image SquareStar.ePt) 0)
    (harmP : (armP Y).card =
      (p - 1) * SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (ha0 : 0 < SquareStar.aCount (Y.image SquareStar.ePt) 0)
    (hrp : r < p) (hcR0 : cR.card = 0)
    (hs0 : 0 < s) (hs_lt : s < r)
    (hsinjP : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topP u = topP v → u = v)
    (hsinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hscard : (cube X a b c).card = r)
    (hQedge : ∀ x ∈ X, lowP x = a → lowR x = c →
      lowQ x ∉ SB →
      SquareBatch2B.proj X (armRs Y s)
        (modeVecR X a b c s) x = 0)
    {x : Sq p q r} (hxX : x ∈ X)
    (hoff : ¬ (lowP x = a ∧ lowR x = c ∧ lowQ x ∈ SB)) :
    SquareBatch2B.proj X (armRs Y s)
      (modeVecR X a b c s) x = 0 := by
  classical
  have hblocks :=
    SquareBatch62B4.absBlocks_of_centerAbsorption
      hp hq hr hpq hpr hqr hs hY.1 habs
  have himg : (cube X a b c).image topR = Finset.range r :=
    image_eq_range_of_inj_card (topR_lt hr.pos) hsinjR hscard
  have hsupp : ∀ t ∈ X, t ∉ cube X a b c →
      modeVecR X a b c s t = 0 := by
    intro t htX htC
    simp [modeVecR, htC]
  by_cases hR : lowR x = c
  · by_cases hP : lowP x = a
    · exact hQedge x hxX hP hR
        (fun h => hoff ⟨hP, hR, h⟩)
    · by_cases hQ : lowQ x = b
      · -- incoming λ_P
        rw [proj_armRs_modeVecR_eq_applyVec_absR hr hcR0
          hs0 hs_lt himg hscard x]
        have hlam : ((p : ℂ) - (cube X a b c).card) *
              SquareStar.aCount (Y.image SquareStar.ePt) 0 +
            (cube X a b c).card * cP.card ≠ 0 := by
          rw [hscard]
          have hnat : 0 < (p - r) *
                SquareStar.aCount (Y.image SquareStar.ePt) 0 +
              r * cP.card :=
            Nat.add_pos_left
              (Nat.mul_pos (by omega) ha0) _
          have hcast : (((p - r) *
                SquareStar.aCount (Y.image SquareStar.ePt) 0 +
              r * cP.card : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast hnat.ne'
          push_cast [Nat.cast_sub hrp.le] at hcast
          convert hcast using 1
        have hentry := SquareBatch63B4.incoming_R_eq_zero_of_lambdaP_ne
          hp hq hr hpq hpr hqr hs hY habs huni0 harmP ha0
          hxX hQ hR hP hsinjP hlam
        refine applyVec_eq_zero_of_entry_supp hsupp ?_
        intro z hz
        obtain ⟨hzX, -, -, -⟩ :=
          SquareBatch62B4.lows_of_mem_cube hz
        have h := hentry z hz
        have hh := SquareBatch58B2.entry_hermitian (A := absR Y cR) hxX hzX
        rw [h] at hh
        simp at hh
        exact hh
      · rw [proj_armRs_modeVecR_eq_applyVec_absR hr hcR0
          hs0 hs_lt himg hscard x]
        refine applyVec_eq_zero_of_entry_supp hsupp ?_
        intro z hz
        obtain ⟨hzX, hzP, hzQ, -⟩ :=
          SquareBatch62B4.lows_of_mem_cube hz
        exact SquareBatch63B4.entry_C_eq_zero_of_fg_ne hs
          hblocks hxX hzX (by rw [hzP]; exact hP)
          (by rw [hzQ]; exact hQ)
  · rw [proj_armRs_modeVecR_eq_applyVec_absR hr hcR0
      hs0 hs_lt himg hscard x]
    refine applyVec_eq_zero_of_entry_supp hsupp ?_
    intro z hz
    obtain ⟨hzX, -, -, hzR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hz
    exact hblocks.hoffC x hxX z hzX (by rw [hzR]; exact hR)


/-- full PR 立方上 R-mode 向量零和。 -/
theorem modeVecR_sum_eq_zero {X : Finset (Sq p q r)}
    (hr : r.Prime) {a b c s : ℕ} (hs0 : 0 < s) (hs : s < r)
    (hinjR : ∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
      topR u = topR v → u = v)
    (hcard : (cube X a b c).card = r) :
    ∑ z ∈ cube X a b c, modeVecR X a b c s z = 0 := by
  classical
  have himg : (cube X a b c).image topR = Finset.range r :=
    image_eq_range_of_inj_card (topR_lt hr.pos) hinjR hcard
  have hinj : Set.InjOn topR
      ((cube X a b c : Finset (Sq p q r)) : Set (Sq p q r)) :=
    Finset.injOn_of_card_image_eq (by
      rw [himg, Finset.card_range, hcard])
  have h1 : ∑ z ∈ cube X a b c, modeVecR X a b c s z =
      ∑ t ∈ Finset.range r,
        (ZMod.stdAddChar (1 : ZMod r)) ^ (s * t) := by
    rw [← himg]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    simp [modeVecR, hz]
  rw [h1]
  have hterm : ∀ t : ℕ,
      (ZMod.stdAddChar (1 : ZMod r)) ^ (s * t) =
        ZMod.stdAddChar ((s : ZMod r) * ((t : ℕ) : ZMod r)) := by
    intro t
    rw [← stdAddChar_natCast_pow]
    congr 1
    rw [Nat.cast_mul]
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  have hbij : ∑ t ∈ Finset.range r,
        ZMod.stdAddChar ((s : ZMod r) * ((t : ℕ) : ZMod r)) =
      ∑ t : ZMod r, ZMod.stdAddChar ((s : ZMod r) * t) := by
    apply Finset.sum_bij (fun t _ => ((t : ℕ) : ZMod r))
    · intro t _
      exact Finset.mem_univ _
    · intro t ht t' ht' h
      rw [Finset.mem_range] at ht ht'
      have h2 := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt ht,
        ZMod.val_natCast_of_lt ht'] at h2
    · intro t _
      exact ⟨t.val, Finset.mem_range.mpr (ZMod.val_lt t),
        ZMod.natCast_zmod_val t⟩
    · intro t _
      rfl
  rw [hbij]
  have hc : (s : ZMod r) ≠ 0 := by
    intro h
    have h3 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hs] at h3
    simp at h3
    omega
  have hsum := AddChar.sum_mulShift (s : ZMod r)
    (ZMod.isPrimitive_stdAddChar r)
  rw [Finset.sum_congr rfl (g := fun t : ZMod r =>
    ZMod.stdAddChar (t * (s : ZMod r)))
    (fun t _ => by rw [mul_comm])]
  simpa [hc] using hsum


set_option maxHeartbeats 1600000 in
/-- **common-largest hlargeQ 包真导**（`q<r<p`）：
Q-mode 子集线（PQ card `q`）+ R-mode 子集线
（PR card `r`，hoff 四情形组装）同 `β=q·a₁/N=r·a₂/N`
⇒ `dOfQ=dOfR=1`、线长相等 `m≤r<p`，mask 给
`p∣a₁`，`qa₁=ra₂` 给 `r∣a₁`，纤维界 `a₁≤pq`。 -/
theorem largeQ_branch78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X)
    (hqr_lt : q < r) (hrp : r < p) :
    q < r ∧
      p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q := by
  classical
  obtain ⟨cP, cQ, cR, habs, hcube, huni0, huni1, huni2,
    harmP, harmQ, harmR, hmask01, hmask02, ha0, ha1, ha2⟩ :=
    commonP_setup78 hhyps h01 h02 hnot12
  obtain ⟨hp, hq, hr, hpq, hpr_ne, hqr, hs, -, hY, -, -, -,
    -, -⟩ := hhyps
  have hqp : q < p := hqr_lt.trans hrp
  obtain ⟨a, b, c0, hne0, hinjP0, hinjQ0, hconstR0, hcard0,
    -, hcQ⟩ := exists_PQ_cube78 (Y := Y) hcube h01
  have hcQ0 : cQ.card = 0 := hcQ hqp
  obtain ⟨a', b0, c', hne0', hinjP0', hinjR0', hconstQ0',
    hcard0', -, hcR⟩ := exists_PR_cube78 (Y := Y) hcube h02
  have hcR0 : cR.card = 0 := hcR hrp
  -- Q 线子集 card = q
  set SC : Finset ℕ := (Finset.range r).filter fun c =>
    (cube X a b c).card = q with hSC
  have hSC_shape : ∀ c ∈ SC,
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topQ u = topQ v → u = v) ∧
      (∀ u ∈ cube X a b c, ∀ v ∈ cube X a b c,
        topR u = topR v) ∧
      (cube X a b c).card = q := by
    intro c hc
    simp only [hSC, Finset.mem_filter, Finset.mem_range] at hc
    have hne : (cube X a b c).Nonempty := by
      rw [← Finset.card_pos, hc.2]
      exact hq.pos
    obtain ⟨-, hshape⟩ := hcube a b c hne
    rcases hshape with h | h
    · exact ⟨h.1, h.2.1, h.2.2.1, hc.2⟩
    · exfalso
      rw [h.2.2.2.1, min_eq_right hrp.le] at hc
      omega
  have hc0SC : c0 ∈ SC := by
    simp only [hSC, Finset.mem_filter, Finset.mem_range]
    obtain ⟨x, hx⟩ := hne0
    obtain ⟨-, -, -, hxR⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    refine ⟨?_, by rw [hcard0, min_eq_right hqp.le]⟩
    rw [← hxR]
    exact lowR_lt hr.pos x
  have hαQ := alpha_mem_Ioo_of_mask (N := X.card) hq.pos
    hp.pos ha1 ha0 (by rw [hmask01]; ring)
  have heqC := q_mode_line_of_offline_sub hp hq hr hs huni1
    hαQ.1 hαQ.2 (by norm_num) hq.one_lt
    (fun c hc => by
      simp only [hSC, Finset.mem_filter, Finset.mem_range]
        at hc
      exact hc.1)
    (fun c hc => by
      rw [← Finset.card_pos, (hSC_shape c hc).2.2.2]
      exact hq.pos)
    (fun c hc => (hSC_shape c hc).2.2.2)
    (by
      intro c hc x hxX hoff
      obtain ⟨hsinjP, hsinjQ, hsconstR, hscard⟩ :=
        hSC_shape c hc
      by_cases hline : (lowP x = a ∧ lowQ x = b)
      · have hRS : lowR x ∉ SC :=
          fun h => hoff ⟨hline.1, hline.2, h⟩
        have hx_cube : x ∈ cube X a b (lowR x) := by
          simp only [cube, Finset.mem_filter]
          exact ⟨hxX, hline.1, hline.2, trivial⟩
        obtain ⟨hge2, hshape⟩ :=
          hcube a b (lowR x) ⟨x, hx_cube⟩
        rcases hshape with h | h
        · exfalso
          apply hRS
          simp only [hSC, Finset.mem_filter,
            Finset.mem_range]
          refine ⟨lowR_lt hr.pos x, ?_⟩
          rw [h.2.2.2.1, min_eq_right hqp.le]
        · have hsimg : (cube X a b c).image topQ =
              Finset.range q :=
            image_eq_range_of_inj_card (topQ_lt hq.pos)
              hsinjQ hscard
          exact SquareBatch78C1.proj_armQs_modeVecQ_eq_zero_cross_Redge
            hp hq hr hpq hpr_ne hqr hs hY habs hcQ0 huni2
            harmR ha2 (fun he => hRS (by rw [← he]; exact hc))
            (by norm_num) hq.one_lt hsimg hscard
            hsconstR hsinjP h.1 h.2.1 hge2 hx_cube
      · exact SquareBatch78C1.proj_armQs_modeVecQ_eq_zero_offline
          hp hq hr hpq hpr_ne hqr hs hY habs hcQ0 huni0
          harmP ha0 hqp (by norm_num) hq.one_lt hscard
          hsinjP hsinjQ hxX hline)
    ⟨c0, hc0SC⟩
  -- R 线子集 card = r
  set SB : Finset ℕ := (Finset.range q).filter fun b' =>
    (cube X a' b' c').card = r with hSB
  have hSB_shape : ∀ b' ∈ SB,
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topP u = topP v → u = v) ∧
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topR u = topR v → u = v) ∧
      (∀ u ∈ cube X a' b' c', ∀ v ∈ cube X a' b' c',
        topQ u = topQ v) ∧
      (cube X a' b' c').card = r := by
    intro b' hb'
    simp only [hSB, Finset.mem_filter, Finset.mem_range]
      at hb'
    have hne : (cube X a' b' c').Nonempty := by
      rw [← Finset.card_pos, hb'.2]
      exact hr.pos
    obtain ⟨-, hshape⟩ := hcube a' b' c' hne
    rcases hshape with h | h
    · exfalso
      rw [h.2.2.2.1, min_eq_right hqp.le] at hb'
      omega
    · exact ⟨h.1, h.2.1, h.2.2.1, hb'.2⟩
  have hb0SB : b0 ∈ SB := by
    simp only [hSB, Finset.mem_filter, Finset.mem_range]
    obtain ⟨x, hx⟩ := hne0'
    obtain ⟨-, -, hxQ, -⟩ :=
      SquareBatch62B4.lows_of_mem_cube hx
    refine ⟨?_, by rw [hcard0', min_eq_right hrp.le]⟩
    rw [← hxQ]
    exact lowQ_lt hq.pos x
  have hαR := alpha_mem_Ioo_of_mask (N := X.card) hr.pos
    hp.pos ha2 ha0 (by rw [hmask02]; ring)
  have heqB := r_mode_line_of_offline_sub hp hq hr hs huni2
    hαR.1 hαR.2 (by norm_num) hr.one_lt
    (fun b' hb' => by
      simp only [hSB, Finset.mem_filter, Finset.mem_range]
        at hb'
      exact hb'.1)
    (fun b' hb' => by
      rw [← Finset.card_pos, (hSB_shape b' hb').2.2.2]
      exact hr.pos)
    (fun b' hb' => (hSB_shape b' hb').2.2.2)
    (by
      intro b' hb' x hxX hoff
      obtain ⟨hsinjP, hsinjR, hsconstQ, hscard⟩ :=
        hSB_shape b' hb'
      refine proj_armRs_hoff_of_neighbors hp hq hr
        hpq hpr_ne hqr hs hY habs huni0 harmP ha0 hrp
        hcR0 (by norm_num) hr.one_lt hsinjP hsinjR hscard
        ?_ hxX hoff
      intro x hxX hP hR hQS
      have hx_cube : x ∈ cube X a' (lowQ x) c' := by
        simp only [cube, Finset.mem_filter]
        exact ⟨hxX, hP, trivial, hR⟩
      obtain ⟨hge2, hshape⟩ :=
        hcube a' (lowQ x) c' ⟨x, hx_cube⟩
      rcases hshape with h | h
      · -- dest PQ 型：76B3 cross_Qedge absR 分量 + root C
        have himgR : (cube X a' b' c').image topR =
            Finset.range r :=
          image_eq_range_of_inj_card (topR_lt hr.pos)
            hsinjR hscard
        rw [proj_armRs_modeVecR_eq_applyVec_absR hr hcR0
          (by norm_num) hr.one_lt himgR hscard x]
        have hagg := (SquareBatch76B3.cross_Qedge_applyVec_eq_zero
          hp hq hr hpq hpr_ne hqr hs hY habs huni1 harmQ ha1
          (fun he => hQS (by rw [← he]; exact hb'))
          h.1 h.2.1 (by
            rw [h.2.2.2.1, min_eq_right hqp.le]
            exact hq.two_le)
          hsinjP (by rw [hscard]; exact hr.two_le) hsconstQ
          (w := modeVecR X a' b' c' 1)
          (fun t htX htC => by simp [modeVecR, htC])
          (modeVecR_sum_eq_zero hr (by norm_num) hr.one_lt
            hsinjR hscard)
          hx_cube).2
        exact hagg
      · exfalso
        apply hQS
        simp only [hSB, Finset.mem_filter,
          Finset.mem_range]
        refine ⟨lowQ_lt hq.pos x, ?_⟩
        rw [h.2.2.2.1, min_eq_right hrp.le])
    ⟨b0, hb0SB⟩
  -- β 相等 + 算术收尾
  have hqa : q * SquareStar.aCount (Y.image SquareStar.ePt) 1
      = r * SquareStar.aCount (Y.image SquareStar.ePt) 2 := by
    have h1 := hmask01
    have h2 := hmask02
    omega
  have hβ : (q : ℚ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 / X.card =
      (r : ℚ) *
        SquareStar.aCount (Y.image SquareStar.ePt) 2 / X.card := by
    congr 1
    exact_mod_cast hqa
  rw [← hβ] at heqB
  obtain ⟨hdC, hdB, hm_eq⟩ := line_pair_d_eq_one
    hαQ.1 hαQ.2 hq hr hqr
    (Finset.card_pos.mpr ⟨c0, hc0SC⟩)
    (Finset.card_pos.mpr ⟨b0, hb0SB⟩)
    heqC.1 heqB.1 heqC.2.1 heqB.2.1 heqC.2.2 heqB.2.2
  have ha1_le : SquareStar.aCount (Y.image SquareStar.ePt) 1
      ≤ p * q :=
    aCount_one_le_of_d_eq_one huni1 hq.one_lt hdC
  have hm_le : SC.card ≤ r := by
    calc SC.card ≤ (Finset.range r).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := Finset.card_range r
  have hm_ge : 2 ≤ SC.card := by
    have h := heqC.2.1
    rw [hdC] at h
    omega
  have hmul : SC.card * (q *
        SquareStar.aCount (Y.image SquareStar.ePt) 1) =
      X.card := by
    have hq_eq : ((SC.card * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1) :
          ℕ) : ℚ) = (X.card : ℚ) := by
      have h1 := heqC.1
      rw [hdC] at h1
      have hX : (X.card : ℚ) ≠ 0 := by
        have : 0 < X.card := by
          rw [hmask01]
          exact Nat.add_pos_left (Nat.mul_pos hp.pos ha0) _
        exact_mod_cast this.ne'
      rw [← mul_div_assoc, div_eq_iff hX] at h1
      push_cast
      linear_combination h1
    exact_mod_cast hq_eq
  have hdvd_p : p ∣ (SC.card - 1) * (q *
        SquareStar.aCount (Y.image SquareStar.ePt) 1) := by
    refine ⟨SquareStar.aCount (Y.image SquareStar.ePt) 0, ?_⟩
    have h1 : p * SquareStar.aCount (Y.image SquareStar.ePt) 0
        = X.card - q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
      rw [hmask01]
      omega
    rw [← hmul] at h1
    have h2 : SC.card * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1) -
        q * SquareStar.aCount (Y.image SquareStar.ePt) 1 =
        (SC.card - 1) * (q *
          SquareStar.aCount (Y.image SquareStar.ePt) 1) := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hp_dvd : p ∣
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    rcases (Nat.Prime.dvd_mul hp).mp hdvd_p with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
      · rcases (Nat.dvd_prime hq).mp h1 with h2 | h2
        · omega
        · exact absurd h2 hpq
      · exact h1
  have hr_dvd : r ∣
      SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
    have hdvd : r ∣ q *
        SquareStar.aCount (Y.image SquareStar.ePt) 1 := by
      rw [hqa]
      exact Dvd.intro _ rfl
    rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
    · rcases (Nat.dvd_prime hq).mp h with h2 | h2
      · omega
      · omega
    · exact h
  exact ⟨hqr_lt, hp_dvd, hr_dvd, ha1_le⟩


/-- swap23 后 ¬PairType12 保持。 -/
theorem not_pairType12_image_swap23 {X : Finset (Sq p q r)}
    (hnot12 : ¬ SquareBatch4C.PairType12 X) :
    ¬ SquareBatch4C.PairType12 (X.image swap23) := by
  intro hbad
  apply hnot12
  have h := SquareBatch78C1.pairType12_image_swap23_of_pair12
    (X := X.image swap23) hbad
  rw [Finset.image_image] at h
  have hid : (swap23 : Sq p r q → Sq p q r) ∘
      (swap23 : Sq p q r → Sq p r q) = id :=
    funext fun y => by
      obtain ⟨u, v, w⟩ := y
      rfl
  rwa [hid, Finset.image_id] at h

set_option maxHeartbeats 800000 in
/-- **hB3P 本体真闭**（batch78 C4）：五支 disjunction
逐字同 77B3/78C1 `hB3P_of_inputs78` 结论。smallest
支实际为 False（更强，`small_branch_false78`，故
第一支空真导出）；largeQ 真导、largeR 经 swap23
镜像；middle branch4 子集线真导、branch5 镜像。
无输入包、无 supply Prop。 -/
theorem hB3P78 {X Y : Finset (Sq p q r)}
    (hhyps : SquareBatch6C.Peeled221Hyps p q r X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) :
    (∃ m : ℕ, p < q ∧ p < r ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 0 = p ∧
  X.card = p ^ 2 * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
(q < r ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  r ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ p * q) ∨
(r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
  SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r) ∨
(∃ mB mC dB dC : ℕ, q < p ∧ p < r ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ q ∧ mC ≤ r ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (q * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = r) ∧ (2 ≤ dB → mB = q) ∧
  r ≤ (centerCube Y).card) ∨
(∃ mB mC dB dC : ℕ, r < p ∧ p < q ∧
  0 < mB ∧ 0 < mC ∧ mB ≤ r ∧ mC ≤ q ∧
  0 < dB ∧ 0 < dC ∧
  X.card * dC = mC *
    (r * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
  X.card * dB = mB *
    (p * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
  (2 ≤ dC → mC = q) ∧ (2 ≤ dB → mB = r) ∧
  q ≤ (centerCube Y).card) := by
  have hpq : p ≠ q := hhyps.2.2.2.1
  have hpr : p ≠ r := hhyps.2.2.2.2.1
  have hqr : q ≠ r := hhyps.2.2.2.2.2.1
  have hlargeR : r < q → q < p →
      r < q ∧ p ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        q ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
        SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ p * r := by
    intro hrq hqp
    have h := largeQ_branch78 (p := p) (q := r) (r := q)
      (X := X.image swap23) (Y := Y.image swap23)
      (SquareBatch76B1.peeled221Hyps_image_swap23 hhyps)
      (SquareBatch76B1.pairType01_image_swap23_of_pair02 h02)
      (SquareBatch78C1.pairType02_image_swap23_of_pair01 h01)
      (not_pairType12_image_swap23 hnot12) hrq hqp
    rw [SquareBatch77B3.aCount_image_swap23_one
      hhyps.2.2.1.one_lt] at h
    exact h
  by_cases h1 : p < q
  · by_cases h2 : p < r
    · exact (small_branch_false78 hhyps h01 h02 hnot12
        h1 h2).elim
    · have hrp : r < p := by omega
      have h := middle_branch78_sub (p := p) (q := r) (r := q)
        (X := X.image swap23) (Y := Y.image swap23)
        (SquareBatch76B1.peeled221Hyps_image_swap23 hhyps)
        (SquareBatch76B1.pairType01_image_swap23_of_pair02 h02)
        (SquareBatch78C1.pairType02_image_swap23_of_pair01 h01)
        (not_pairType12_image_swap23 hnot12) hrp h1
      rw [Finset.card_image_of_injective _ swap23_injective,
        SquareBatch77B3.aCount_image_swap23_one
          hhyps.2.2.1.one_lt,
        SquareBatch77B3.aCount_image_swap23_zero
          hhyps.1.one_lt,
        SquareBatch76B1.centerCube_image_swap23,
        Finset.card_image_of_injective _ swap23_injective] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · by_cases h2 : q < p
    · by_cases h3 : p < r
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (middle_branch78_sub hhyps h01 h02 hnot12 h2 h3))))
      · have hrp : r < p :=
          lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm hpr)
        by_cases hqr' : q < r
        · exact Or.inr (Or.inl
            (largeQ_branch78 hhyps h01 h02 hnot12 hqr' hrp))
        · have hrq : r < q :=
            lt_of_le_of_ne (le_of_not_gt hqr') (Ne.symm hqr)
          exact Or.inr (Or.inr (Or.inl (hlargeR hrq h2)))
    · have hqp : q < p :=
        lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hpq)
      by_cases h3 : r < q
      · exact Or.inr (Or.inr (Or.inl (hlargeR h3 hqp)))
      · have hqr' : q < r := by omega
        have hrp : r < p := by omega
        exact Or.inr (Or.inl
          (largeQ_branch78 hhyps h01 h02 hnot12 hqr' hrp))

/-! ## 回归（真调用）与验收 -/

/-- 回归：hB3P78 在 `(2,3,5)` 真调用（五支型）。 -/
example {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) :
    (∃ m : ℕ, 2 < 3 ∧ 2 < 5 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 0 = 2 ∧
      X.card = 2 ^ 2 * m ∧ 2 ≤ m ∧ m ≤ 3 ∧ m ≤ 5) ∨
    (3 < 5 ∧ 2 ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      5 ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ 2 * 3) ∨
    (5 < 3 ∧ 2 ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      3 ∣ SquareStar.aCount (Y.image SquareStar.ePt) 2 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 2 ≤ 2 * 5) ∨
    (∃ mB mC dB dC : ℕ, 3 < 2 ∧ 2 < 5 ∧
      0 < mB ∧ 0 < mC ∧ mB ≤ 3 ∧ mC ≤ 5 ∧
      0 < dB ∧ 0 < dC ∧
      X.card * dC = mC *
        (3 * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
      X.card * dB = mB *
        (2 * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
      (2 ≤ dC → mC = 5) ∧ (2 ≤ dB → mB = 3) ∧
      5 ≤ (centerCube Y).card) ∨
    (∃ mB mC dB dC : ℕ, 5 < 2 ∧ 2 < 3 ∧
      0 < mB ∧ 0 < mC ∧ mB ≤ 5 ∧ mC ≤ 3 ∧
      0 < dB ∧ 0 < dC ∧
      X.card * dC = mC *
        (5 * SquareStar.aCount (Y.image SquareStar.ePt) 2) ∧
      X.card * dB = mB *
        (2 * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
      (2 ≤ dC → mC = 3) ∧ (2 ≤ dB → mB = 5) ∧
      3 ≤ (centerCube Y).card) :=
  hB3P78 hhyps h01 h02 hnot12

/-- 回归：small 支真调用（`p` 最小矛盾）。 -/
example {X Y : Finset (Sq 2 3 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 2 3 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) : False :=
  small_branch_false78 hhyps h01 h02 hnot12
    (by norm_num) (by norm_num)

/-- 回归：middle branch4 真调用 `(3,2,5)`。 -/
example {X Y : Finset (Sq 3 2 5)}
    (hhyps : SquareBatch6C.Peeled221Hyps 3 2 5 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) :
    ∃ mB mC dB dC : ℕ, 2 < 3 ∧ 3 < 5 ∧
      0 < mB ∧ 0 < mC ∧ mB ≤ 2 ∧ mC ≤ 5 ∧
      0 < dB ∧ 0 < dC ∧
      X.card * dC = mC *
        (2 * SquareStar.aCount (Y.image SquareStar.ePt) 1) ∧
      X.card * dB = mB *
        (3 * SquareStar.aCount (Y.image SquareStar.ePt) 0) ∧
      (2 ≤ dC → mC = 5) ∧ (2 ≤ dB → mB = 2) ∧
      5 ≤ (centerCube Y).card :=
  middle_branch78_sub hhyps h01 h02 hnot12
    (by norm_num) (by norm_num)

/-- 回归：largeQ 真调用 `(5,2,3)`。 -/
example {X Y : Finset (Sq 5 2 3)}
    (hhyps : SquareBatch6C.Peeled221Hyps 5 2 3 X Y)
    (h01 : SquareBatch4C.PairType01 X)
    (h02 : SquareBatch4C.PairType02 X)
    (hnot12 : ¬ SquareBatch4C.PairType12 X) :
    2 < 3 ∧ 5 ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      3 ∣ SquareStar.aCount (Y.image SquareStar.ePt) 1 ∧
      SquareStar.aCount (Y.image SquareStar.ePt) 1 ≤ 5 * 2 :=
  largeQ_branch78 hhyps h01 h02 hnot12
    (by norm_num) (by norm_num)

#check @hB3P78
#check @small_branch_false78
#check @middle_branch78_sub
#check @largeQ_branch78
#check @incoming_P_eq_zero_of_lambdaR_ne
#check @proj_armPs_modeVec_eq_zero_cross_Redge_rev
#check @proj_armPs_modeVec_eq_zero_cross_Qedge_rev
#check @proj_armPs_modeVec_eq_zero_incoming_Redge
#check @proj_armRs_hoff_of_neighbors

#print axioms hB3P78
#print axioms small_branch_false78
#print axioms middle_branch78_sub
#print axioms largeQ_branch78
#print axioms incoming_P_eq_zero_of_lambdaR_ne
#print axioms proj_armPs_modeVec_eq_zero_cross_Redge_rev
#print axioms proj_armPs_modeVec_eq_zero_cross_Qedge_rev
#print axioms proj_armPs_modeVec_eq_zero_incoming_Redge
#print axioms proj_armRs_hoff_of_neighbors

/-! ## 残余登记（batch78 C4 收尾）

**hB3P 本体真闭，无残余。** 78C1 三项残余全闭：
1. `hsmall`：更强地证为 False（`small_branch_false78`，
   P-mode 两子集线 + mask 算术），第一支空真；
   `hlargeQ` 真导（`largeQ_branch78`），`hlargeR`
   swap23 镜像。
2. Middle 线立方 card：子集线矩阵（§3）+ card 筛选
   子集，型一致性由跨型消失组装，`middle_branch78_sub`
   无线输入；branch5 镜像。
3. `hoffP` 余情形：incoming λ_R 镜像
   （`incoming_P_eq_zero_of_lambdaR_ne` +
   `proj_armPs_modeVec_eq_zero_incoming_Redge`）、
   跨型聚合块两反向（伴随常数性，
   `..._cross_Redge_rev` / `..._cross_Qedge_rev`）全闭。
-/


end PaqBRC.SquareBatch78C4
