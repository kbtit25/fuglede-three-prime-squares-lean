module

public import PaqBRC.SquareBatch71A2
public import PaqBRC.SquareBatch71A1
public import PaqBRC.SquareBatch72B2

@[expose] public section

/-!
# 三平方 batch72 项 B3：h45 直接证明 §2 T1 + §3 T2 的 μ/F 方程与几何核

派单 batch72 B3 线（唯一负责 §2/§3）。纸面
`weighted-common-family-qr-direct.md`（bdb66d1）§2/§3，
square 具体化：`H = ZMod(q^2) × ZMod(r^2)`，`q r` 不同
素数（含 2），`WeightedFamily45 m (q*r) Fam`，径向
`μ i j = mu71 (radial71 m) i j`（71A2 的 `p:=q, q:=r,
a=c=2`），member 非零差深度 `(dp,dq) ∈ 1..3 × 1..3`
给出 `F71 m dp dq = 0`。

分工：§1（支持 shell ⇒ 至少一侧纯 mark、每轴至多一
纯 mark、混合 shell 的 q-lines/r-lines orientation
计数等式）由并行 B2 线证明；本文件把 §1 结论逐条写成
显式假设参数（非新 supply Prop 定义），协调者集成时喂
B2 输出。【集成点 B2】假设形见主定理
`t1_t2_of_section1_72b3` 的 `hshell`（支持 shell 纯
mark 对应）、`huniqQ/huniqR`（每轴至多一 mark）、
`horient`（混合支持 shell 的 orientation 计数等式 +
对应纯 mark）。

本文件真证（square `f,g,L ∈ {1,2}` 分案，`q,r` 任意
不同素数）：
* §A F71 九项展开表、kernel71 值表、Depth71 三深度
  digit 刻画（d=1 low digit 不同、d=2 low 同 high
  不同、d=3 差为零）、差深度存在性、μ 非负/总和
  `qr`/`μ00=1`。
* §B 纯 mark（sel65 嵌入形）⇔ digit 计数常值
  （level1: low digit 等计数；level2: 每 low 类内
  high digit 等计数），经 axisMask 分圆整除。
* §C §2 T1 核：只有 q^f mark 无 r mark 时支持全在
  `i=f` 行，`F = 1 + K_q(f,dp)·ŵ(dq)`，q 前缀
  through f-1 全同、q-tag 组各 r 点、r 坐标全异；
  L=2（一切对 dq=2）within/cross 给 ŵ 两值矛盾；
  L=1 cross 对给 ŵ(1)=q-1、within 对给 ŵ(2)=-1
  迫 μ(f,2)>0，orientation q-lines 迫同 r 坐标的
  异 tag 点，矛盾。镜像只有 r mark。
* §D §3 T2 核：marks f,g 下 μ(f,g)>0 时 Bessel 给
  混合零；额外 shell μ(f,h),h>g / μ(k,g),k>f 时
  orientation lines 计数常值给混合零；余下支持分
  Q（i=f,j<g）/R（j=g,i<f）两族，joint lower prefix
  rook（两轴 lower prefix 皆异的对给 F=1），故一轴
  lower prefix 全同；native table rook（同 r parent
  内异 tag 对给 `1-MQ/(q-1)-MR/(r-1)<0`）+ 纯 r^g
  等列 ⇒ q-tag 由 r parent 决定 ⇒ tensor contrast
  零 ⇒ 一切阶 (q^f,r^g) 频率 fourierH70 为零。
  镜像情形对称。

batch73 续接（§E）：import B2，orientation 消费 +
T1/T2 组装 `member_profile73`（每 member sel 单点、
混合零、支持含于 selected 并集），喂 B4 h45 组装。
无 sorry/admit/custom axiom/unsafe。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PaqBRC.SquareBatch72B3

open Finset
open PaqBRC.SquareBatch65A1
open PaqBRC.SquareBatch70B1
open PaqBRC.SquareBatch71A1
open PaqBRC.SquareBatch71A2
open PaqBRC.ReverseT1
open Polynomial

variable {q r : ℕ} [NeZero q] [NeZero r]

/-! ## §A 记号：μ、digit、mark、计数 -/

/-- 径向 shell 质量 `μ i j`（71A2 `mu71` 的 square 形，
第一轴素数 `q`、第二轴素数 `r`）。 -/
noncomputable def muB3 (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
    (i j : ℕ) : ℚ :=
  mu71 (p := q) (q := r) (a := 2) (c := 2) (radial71 m) i j

/-- 一轴 low digit。 -/
def lowD (s : ℕ) (x : ZMod (s ^ 2)) : ℕ := x.val % s

/-- 一轴 high digit。 -/
def highD (s : ℕ) (x : ZMod (s ^ 2)) : ℕ := x.val / s

/-- level `f ∈ {1,2}` 的 native tag digit
（f=1: low，f=2: high）。 -/
def tagD (s f : ℕ) (x : ZMod (s ^ 2)) : ℕ :=
  if f = 1 then lowD s x else highD s x

/-- level `f ∈ {1,2}` 的 lower prefix
（f=1: 平凡 0，f=2: low digit）。 -/
def prefD (s f : ℕ) (x : ZMod (s ^ 2)) : ℕ :=
  if f = 1 then 0 else lowD s x

/-- q 轴纯 mark（sel65 嵌入形）：`f ∈ sel65 (A.image
embedH70) 0`。 -/
def markQ (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (f : ℕ) : Prop :=
  f ∈ sel65 (A.image embedH70) 0

/-- r 轴纯 mark（sel65 嵌入形）。 -/
def markR (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (g : ℕ) : Prop :=
  g ∈ sel65 (A.image embedH70) 1

/-- orientation 计数（q-lines 形）：q lower prefix `a`、
q tag `α`、r prefix through `j` 为 `β` 的点数。 -/
def cntQ (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (i j a α β : ℕ) : ℕ :=
  (A.filter (fun x => prefD q i x.1 = a ∧ tagD q i x.1 = α
    ∧ x.2.val % r ^ j = β)).card

/-- orientation 计数（r-lines 形）：r lower prefix `b`、
r tag `β`、q prefix through `i` 为 `α` 的点数。 -/
def cntR (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (i j b β α : ℕ) : ℕ :=
  (A.filter (fun x => prefD r j x.2 = b ∧ tagD r j x.2 = β
    ∧ x.1.val % q ^ i = α)).card

theorem lowD_lt {s : ℕ} (hs : 0 < s) (x : ZMod (s ^ 2)) :
    lowD s x < s :=
  Nat.mod_lt _ hs

theorem highD_lt {s : ℕ} (hs : 0 < s) [NeZero (s ^ 2)]
    (x : ZMod (s ^ 2)) : highD s x < s := by
  unfold highD
  rw [Nat.div_lt_iff_lt_mul hs]
  calc x.val < s ^ 2 := ZMod.val_lt x
    _ = s * s := by ring

theorem val_eq_low_add {s : ℕ} (x : ZMod (s ^ 2)) :
    x.val = lowD s x + s * highD s x := by
  unfold lowD highD
  rw [Nat.mod_add_div]

theorem tagD_lt {s f : ℕ} (hs : 0 < s) [NeZero (s ^ 2)]
    (hf : f = 1 ∨ f = 2) (x : ZMod (s ^ 2)) :
    tagD s f x < s := by
  unfold tagD
  rcases hf with rfl | rfl
  · simp [lowD_lt hs]
  · simp [highD_lt hs]

theorem prefD_lt {s f : ℕ} (hs : 0 < s)
    (hf : f = 1 ∨ f = 2) (x : ZMod (s ^ 2)) :
    prefD s f x < s ^ (f - 1) := by
  unfold prefD
  rcases hf with rfl | rfl
  · simp
  · simp [lowD_lt hs]

/-! ## §A F71 展开表与 kernel 值表 -/

/-- **F71 square 九项展开**：`F71 m dp dq` 用 `μ i j`
与 kernel71 值展开（`i,j ∈ 0..2`）。 -/
theorem F71_expand72b3 (m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ)
    (dp dq : ℕ) :
    F71 (p := q) (q := r) (a := 2) (c := 2) m dp dq
      = ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
          muB3 m i j * kernel71 q i dp * kernel71 r j dq := by
  unfold F71 muB3
  rfl

/-- kernel71 值表（`i ∈ 0..2`，`d ∈ 1..3`）。 -/
theorem kernel71_table72b3 (s : ℕ) :
    kernel71 s 0 1 = 1 ∧ kernel71 s 0 2 = 1
      ∧ kernel71 s 0 3 = 1
      ∧ kernel71 s 1 1 = -1 / (s - 1)
      ∧ kernel71 s 1 2 = 1 ∧ kernel71 s 1 3 = 1
      ∧ kernel71 s 2 1 = 0
      ∧ kernel71 s 2 2 = -1 / (s - 1)
      ∧ kernel71 s 2 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [kernel71]

/-- μ 非负（径向权非负）。 -/
theorem muB3_nonneg {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    (hm : ∀ ξ, 0 ≤ m ξ) (i j : ℕ) : 0 ≤ muB3 m i j := by
  unfold muB3 mu71
  apply Finset.sum_nonneg
  intro ξ _
  exact radial71_nonneg hm ξ

/-- `μ 0 0 = 1`。 -/
theorem muB3_zero_zero {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    (hm0 : m 0 = 1) : muB3 m 0 0 = 1 := by
  unfold muB3
  rw [mu71_zero_zero, radial71_zero hm0]

/-- μ 九项总和 `= q * r`。 -/
theorem muB3_total {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    (hq : q.Prime) (hr : r.Prime)
    (htot : (∑ ξ, m ξ) = q * r) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      muB3 m i j = q * r := by
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  unfold muB3
  have htot' : (∑ ξ, m ξ) = ((q * r : ℕ) : ℚ) := by
    push_cast
    exact htot
  have h := mu71_total hq hr (radial71_total htot')
  push_cast at h
  exact h

/-! ## §A Depth71 digit 刻画 -/

theorem depth71_one_iff {s : ℕ} [NeZero (s ^ 2)]
    {x : ZMod (s ^ 2)} :
    Depth71 s 2 1 x ↔ lowD s x ≠ 0 := by
  unfold Depth71 lowD
  constructor
  · rintro ⟨-, -, -, h | h⟩
    · omega
    · simp only [pow_one] at h
      exact fun hmod => h (Nat.dvd_of_mod_eq_zero hmod)
  · intro h
    refine ⟨le_refl 1, by omega, by simp, Or.inr ?_⟩
    simp only [pow_one]
    exact fun hdvd => h (Nat.mod_eq_zero_of_dvd hdvd)

theorem depth71_two_iff {s : ℕ} (hs : 0 < s) [NeZero (s ^ 2)]
    {x : ZMod (s ^ 2)} :
    Depth71 s 2 2 x ↔ lowD s x = 0 ∧ x ≠ 0 := by
  unfold Depth71 lowD
  constructor
  · rintro ⟨-, -, hdvd, h | h⟩
    · omega
    · refine ⟨Nat.mod_eq_zero_of_dvd (by simpa using hdvd), ?_⟩
      · intro hx
        apply h
        rw [hx]
        simp
  · rintro ⟨hlow, hx⟩
    refine ⟨by omega, by omega, ?_, Or.inr ?_⟩
    · simpa using Nat.dvd_of_mod_eq_zero hlow
    · intro hdvd
      have hval : x.val ≠ 0 := by
        intro hv
        apply hx
        have h := ZMod.natCast_zmod_val x
        rw [hv] at h
        simpa using h.symm
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hval) hdvd
      have hlt := ZMod.val_lt x
      omega

theorem depth71_three_iff {s : ℕ} [NeZero (s ^ 2)]
    {x : ZMod (s ^ 2)} :
    Depth71 s 2 3 x ↔ x = 0 := by
  constructor
  · intro h
    exact depth71_eq_top_iff h rfl
  · intro hx
    refine ⟨by omega, le_refl 3, ?_, Or.inl rfl⟩
    rw [hx]
    simp

/-- 差深度存在性：任意两点差在两轴各有深度
`dp, dq ∈ 1..3`。 -/
theorem exists_depth_pair72b3 (hq : q.Prime) (hr : r.Prime)
    (x y : ZMod (q ^ 2) × ZMod (r ^ 2)) :
    ∃ dp dq, 1 ≤ dp ∧ dp ≤ 3 ∧ 1 ≤ dq ∧ dq ≤ 3
      ∧ Depth71 q 2 dp (x - y).1
      ∧ Depth71 r 2 dq (x - y).2 := by
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  obtain ⟨dp, hdp⟩ := depth71_exists hq (x - y).1
  obtain ⟨dq, hdq⟩ := depth71_exists hr (x - y).2
  exact ⟨dp, dq, hdp.1, hdp.2.1, hdq.1, hdq.2.1, hdp, hdq⟩

/-- low digit 差为零 ⟺ low digit 相等。 -/
theorem lowD_sub_eq_zero_iff {s : ℕ} (hs : 0 < s)
    [NeZero (s ^ 2)] {x y : ZMod (s ^ 2)} :
    lowD s (x - y) = 0 ↔ lowD s x = lowD s y := by
  haveI : NeZero s := ⟨hs.ne'⟩
  have hcast : ∀ z : ZMod (s ^ 2),
      ZMod.castHom (dvd_pow_self s (by norm_num : 2 ≠ 0))
          (ZMod s) z = ((lowD s z : ℕ) : ZMod s) := by
    intro z
    rw [CRTBridge.castHom_apply_val]
    unfold lowD
    exact (ZMod.natCast_mod z.val s).symm
  constructor
  · intro h
    have h0 : ZMod.castHom (dvd_pow_self s (by norm_num : 2 ≠ 0))
        (ZMod s) (x - y) = 0 := by
      rw [hcast, h]
      simp
    rw [map_sub, sub_eq_zero, hcast, hcast] at h0
    have hmod : lowD s x ≡ lowD s y [MOD s] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp h0
    unfold Nat.ModEq at hmod
    rwa [Nat.mod_eq_of_lt (lowD_lt hs x),
      Nat.mod_eq_of_lt (lowD_lt hs y)] at hmod
  · intro h
    have h0 : ZMod.castHom (dvd_pow_self s (by norm_num : 2 ≠ 0))
        (ZMod s) (x - y) = 0 := by
      rw [map_sub, hcast, hcast, h, sub_self]
    rw [hcast] at h0
    have hdvd : s ∣ lowD s (x - y) :=
      (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact Nat.eq_zero_of_dvd_of_lt hdvd
      (lowD_lt hs (x - y))

/-! ## §B fiber 常值求和与 character 分解 -/

/-- **fiber 常值求和零**：按 `κ` 分组、组内按 digit
`δ ∈ range s` 分组且各 digit 计数相等，character 在
组内为 `C(κ)·ω^δ`、`Σ_{d<s} ω^d = 0`，则总和零。
§B 纯 mark 逆向与 §D tensor contrast 共用。 -/
theorem sum_eq_zero_of_fiber_const72b3 {ι K : Type*}
    [Fintype K] [DecidableEq K] {A : Finset ι} {κ : ι → K} {δ : ι → ℕ}
    {s : ℕ} (hs : 0 < s) (hδ : ∀ x ∈ A, δ x < s)
    (hcnt : ∀ (k : K) (d d' : ℕ), d < s → d' < s →
      (A.filter (fun x => κ x = k ∧ δ x = d)).card
        = (A.filter (fun x => κ x = k ∧ δ x = d')).card)
    {χ : ι → ℂ} {C : K → ℂ} {ω : ℂ}
    (hω : ∑ d ∈ Finset.range s, ω ^ d = 0)
    (hχ : ∀ x ∈ A, χ x = C (κ x) * ω ^ (δ x)) :
    ∑ x ∈ A, χ x = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := κ) (fun x _ => Finset.mem_univ (κ x))]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := δ) (s := A.filter (fun x => κ x = k))
    (t := Finset.range s)
    (fun x hx => Finset.mem_range.mpr
      (hδ x (Finset.mem_filter.mp hx).1))]
  have hinner : ∀ d ∈ Finset.range s,
      ∑ x ∈ (A.filter (fun x => κ x = k)).filter
          (fun x => δ x = d), χ x
        = ((A.filter (fun x => κ x = k ∧ δ x = 0)).card : ℂ)
            * (C k * ω ^ d) := by
    intro d hd
    have hfilter : (A.filter (fun x => κ x = k)).filter
          (fun x => δ x = d)
        = A.filter (fun x => κ x = k ∧ δ x = d) := by
      ext x
      simp [and_assoc]
    rw [hfilter, Finset.sum_congr rfl
      (g := fun _ => C k * ω ^ d) (fun x hx => ?_)]
    · rw [Finset.sum_const, nsmul_eq_mul,
        hcnt k d 0 (Finset.mem_range.mp hd) hs]
    · obtain ⟨hxA, hκ, hδx⟩ := Finset.mem_filter.mp hx
      rw [hχ x hxA, hκ, hδx]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hsum : (∑ i ∈ Finset.range s, C k * ω ^ i)
      = C k * ∑ i ∈ Finset.range s, ω ^ i := by
    rw [Finset.mul_sum]
  rw [hsum, hω, mul_zero, mul_zero]

/-- 一轴分解 `x = low + s·high`（`ZMod (s^2)` 内）。 -/
theorem eq_low_add_high72b3 {s : ℕ} [NeZero (s ^ 2)]
    (x : ZMod (s ^ 2)) :
    x = ((lowD s x : ℕ) : ZMod (s ^ 2))
      + ((s : ℕ) : ZMod (s ^ 2))
        * ((highD s x : ℕ) : ZMod (s ^ 2)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, val_eq_low_add x]
  push_cast
  ring

/-- **character digit 分解**：`ξ` 阶 `s^f`（`f ∈ {1,2}`）
时 `stdAddChar (x·ξ) = C(pref)·ω^(tag)`，`ω` 本原
`s` 次根。 -/
theorem char_factor72b3 {s f : ℕ} [NeZero (s ^ 2)]
    (hs : s.Prime)
    (hf : f = 1 ∨ f = 2) {ξ : ZMod (s ^ 2)}
    (hξ : addOrderOf ξ = s ^ f) :
    ∃ (ω : ℂ) (C : ℕ → ℂ), IsPrimitiveRoot ω s
      ∧ ∀ x : ZMod (s ^ 2),
          ZMod.stdAddChar (x * ξ)
            = C (prefD s f x) * ω ^ (tagD s f x) := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  have hmul : ∀ x : ZMod (s ^ 2),
      x * ξ = (lowD s x) • ξ + (highD s x) • (s • ξ) := by
    intro x
    conv_lhs => rw [eq_low_add_high72b3 x]
    rw [add_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rcases hf with rfl | rfl
  · refine ⟨ZMod.stdAddChar ξ, fun _ => 1, ?_, fun x => ?_⟩
    · have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder ξ
      rwa [hξ, pow_one] at h
    · have hsξ : s • ξ = 0 := by
        apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
        rw [hξ, pow_one]
      rw [hmul x, hsξ, smul_zero, add_zero,
        AddChar.map_nsmul_eq_pow]
      simp [prefD, tagD]
  · have hord : addOrderOf (s • ξ) = s := by
      have hdvd : addOrderOf (s • ξ) ∣ s := by
        apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        rw [← mul_smul, ← pow_two]
        have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (dvd_refl (addOrderOf ξ))
        rwa [hξ] at h0
      rcases (Nat.dvd_prime hs).mp hdvd with h1 | h1
      · exfalso
        have h0 : s • ξ = 0 :=
          AddMonoid.addOrderOf_eq_one_iff.mp h1
        have hξ0 : ξ = 0 := by
          by_contra hne
          have hdvd2 : addOrderOf ξ ∣ s ^ 2 := by
            rw [hξ]
          have hnot : ¬ addOrderOf ξ ∣ s := by
            rw [hξ]
            intro hd
            have := Nat.le_of_dvd hs.pos hd
            have hs2 : s ^ 2 = s * s := by ring
            nlinarith [hs.two_le]
          exact hnot (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
        rw [hξ0, addOrderOf_zero] at hξ
        have : s ^ 2 = 1 := hξ.symm
        nlinarith [hs.two_le]
      · exact h1
    refine ⟨ZMod.stdAddChar (s • ξ),
      fun a => ZMod.stdAddChar (a • ξ), ?_, fun x => ?_⟩
    · have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
        (s • ξ)
      rwa [hord] at h
    · rw [hmul x, AddChar.map_add_eq_mul,
        AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow,
        show prefD s 2 x = lowD s x from by simp [prefD],
        show tagD s 2 x = highD s x from by simp [tagD]]
      dsimp only
      simp only [AddChar.map_nsmul_eq_pow]

/-- markQ 的 PureZero 和形。 -/
theorem markQ_iff_sum72b3 {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {f : ℕ} :
    markQ A f ↔ 1 ≤ f ∧ f ≤ 2
      ∧ ∑ x ∈ A, ZMod.stdAddChar
          (((x.1.val : ℕ)) : ZMod (q ^ f)) = 0 := by
  classical
  unfold markQ
  rw [mem_sel65]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [CRTBox.axes] using h2, ?_⟩
    rw [CRTBox.pureZero_iff] at h3
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at h3
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [CRTBox.axes] using h2, ?_⟩
    rw [CRTBox.pureZero_iff,
      Finset.sum_image
        (fun x _ y _ h => embedH70_injective h)]
    exact h3

/-- markR 的 PureZero 和形。 -/
theorem markR_iff_sum72b3 {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {g : ℕ} :
    markR A g ↔ 1 ≤ g ∧ g ≤ 2
      ∧ ∑ x ∈ A, ZMod.stdAddChar
          (((x.2.val : ℕ)) : ZMod (r ^ g)) = 0 := by
  classical
  unfold markR
  rw [mem_sel65]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [CRTBox.axes] using h2, ?_⟩
    rw [CRTBox.pureZero_iff] at h3
    rw [Finset.sum_image
      (fun x _ y _ h => embedH70_injective h)] at h3
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [CRTBox.axes] using h2, ?_⟩
    rw [CRTBox.pureZero_iff,
      Finset.sum_image
        (fun x _ y _ h => embedH70_injective h)]
    exact h3


/-! ## §B 纯 mark ⇔ digit 计数常值（通用一轴） -/

/-- **分圆整除 block 系数**：`Φ_{s^(D+1)} ∣ P`、
`deg P < s^(D+1)` 时 `P.coeff (a + s^D·b)` 与
`b < s` 无关（`a < s^D`）。D=0 给 level1 折叠表，
D=1 给 level2 digit 表。 -/
theorem coeff_block72b3 {s D : ℕ} (hs : s.Prime)
    {P : ℤ[X]} (hP : P.natDegree < s ^ (D + 1))
    (hdvd : cyclotomic (s ^ (D + 1)) ℤ ∣ P)
    {a b b' : ℕ} (ha : a < s ^ D) (hb : b < s)
    (hb' : b' < s) :
    P.coeff (a + s ^ D * b) = P.coeff (a + s ^ D * b') := by
  obtain ⟨Q, hQ⟩ := hdvd
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp [hQ]
  have hdegQ : Q.natDegree < s ^ D := by
    have hmul := Polynomial.natDegree_mul
      (cyclotomic.monic (s ^ (D + 1)) ℤ).ne_zero hQ0
    rw [← hQ, natDegree_cyclotomic,
      Nat.totient_prime_pow_succ hs] at hmul
    have hsplit : s ^ D * (s - 1) + s ^ D = s ^ (D + 1) := by
      rw [pow_succ']
      have h1 : s ^ D * (s - 1) + s ^ D
          = s ^ D * ((s - 1) + 1) := by ring
      rw [h1, Nat.sub_add_cancel hs.one_le]
      ring
    omega
  have hblock : ∀ b : ℕ, b < s →
      P.coeff (a + s ^ D * b) = Q.coeff a := by
    intro b hb
    rw [hQ, cyclotomic_prime_pow_eq_geom_sum hs,
      Finset.sum_mul, finsetSum_coeff,
      Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)]
    · rw [← pow_mul, coeff_X_pow_mul]
    · intro j _ hj
      rw [← pow_mul, coeff_X_pow_mul']
      rcases lt_or_gt_of_ne hj with hl | hl
      · have hle : s ^ D * j ≤ a + s ^ D * b := by
          have h1 : s ^ D * (j + 1) ≤ s ^ D * b :=
            Nat.mul_le_mul_left _ hl
          have h2 : s ^ D * (j + 1) = s ^ D * j + s ^ D := by
            ring
          omega
        rw [if_pos hle]
        apply coeff_eq_zero_of_natDegree_lt
        have h1 : s ^ D ≤ a + s ^ D * b - s ^ D * j := by
          have h2 : s ^ D * (j + 1) ≤ s ^ D * b :=
            Nat.mul_le_mul_left _ hl
          have h3 : s ^ D * (j + 1) = s ^ D * j + s ^ D := by
            ring
          omega
        omega
      · have hgt : a + s ^ D * b < s ^ D * j := by
          have h1 : s ^ D * (b + 1) ≤ s ^ D * j :=
            Nat.mul_le_mul_left _ hl
          have h2 : s ^ D * (b + 1) = s ^ D * b + s ^ D := by
            ring
          omega
        rw [if_neg (by omega)]
  rw [hblock b hb, hblock b' hb']

/-- mask 多项式系数 = val 纤维计数。 -/
theorem coeff_sum_X_pow72b3 {ι : Type*} {A : Finset ι}
    {π : ι → ℕ} (t : ℕ) :
    (∑ x ∈ A, (X : ℤ[X]) ^ (π x)).coeff t
      = ((A.filter (fun x => π x = t)).card : ℤ) := by
  classical
  rw [finsetSum_coeff, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : π x = t
  · simp [coeff_X_pow, h]
  · simp [coeff_X_pow, h, Ne.symm h]

/-- level2 pref/tag 纤维 = val 纤维。 -/
theorem filter_pref_tag_two72b3 {s : ℕ} (hs : 0 < s)
    {ι : Type*} {A : Finset ι} {π : ι → ZMod (s ^ 2)}
    {a α : ℕ} (ha : a < s) (hα : α < s) :
    A.filter (fun x => prefD s 2 (π x) = a
        ∧ tagD s 2 (π x) = α)
      = A.filter (fun x => (π x).val = a + s * α) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  unfold prefD tagD lowD highD
  simp only [show ¬ (2 = 1) by norm_num, ite_false]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_⟩
    have hval := val_eq_low_add (π x)
    unfold lowD highD at hval
    rw [h1, h2] at hval
    exact hval
  · rintro ⟨hx, hval⟩
    refine ⟨hx, ?_, ?_⟩
    · rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [hval, Nat.add_mul_div_left _ _ hs,
        Nat.div_eq_of_lt ha, zero_add]

/-- **mark ⇒ digit 计数常值**（通用一轴）：level1 用
折叠多项式 + PureZero 和，level2 用 mask 分圆整除。 -/
theorem cnt_const_of_mark72b3 {s f : ℕ} [NeZero s] (hs : s.Prime)
    (hf : f = 1 ∨ f = 2)
    {ι : Type*} {A : Finset ι} {π : ι → ZMod (s ^ 2)}
    (hsum : f = 1 → ∑ x ∈ A, ZMod.stdAddChar
      (((π x).val : ℕ) : ZMod s) = 0)
    (hdvd : f = 2 → cyclotomic (s ^ 2) ℤ
      ∣ ∑ x ∈ A, (X : ℤ[X]) ^ ((π x).val))
    (a α α' : ℕ) (hα : α < s) (hα' : α' < s) :
    (A.filter (fun x => prefD s f (π x) = a
        ∧ tagD s f (π x) = α)).card
      = (A.filter (fun x => prefD s f (π x) = a
          ∧ tagD s f (π x) = α')).card := by
  classical
  haveI : NeZero s := ⟨hs.ne_zero⟩
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  rcases hf with rfl | rfl
  · -- level 1
    by_cases ha : a = 0
    · subst ha
      set c : ℕ → ℕ := fun α =>
        (A.filter (fun x => lowD s (π x) = α)).card with hc
      have hfilter : ∀ α : ℕ,
          A.filter (fun x => prefD s 1 (π x) = 0
              ∧ tagD s 1 (π x) = α)
            = A.filter (fun x => lowD s (π x) = α) := by
        intro α
        ext x
        simp [prefD, tagD]
      rw [hfilter α, hfilter α']
      -- 折叠多项式
      set P1 : ℤ[X] := ∑ α ∈ Finset.range s,
        C (c α : ℤ) * X ^ α with hP1
      have hcoeff : ∀ α : ℕ, α < s →
          P1.coeff α = (c α : ℤ) := by
        intro α hα
        rw [hP1, finsetSum_coeff,
          Finset.sum_eq_single_of_mem α
            (Finset.mem_range.mpr hα)]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro β _ hβα
          simp only [coeff_C_mul, coeff_X_pow,
          if_neg (fun h : α = β => hβα h.symm), mul_zero]
      have hdeg : P1.natDegree < s ^ (0 + 1) := by
        rw [pow_one]
        have hle : P1.natDegree ≤ s - 1 := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro β hβ
          rw [Finset.mem_range] at hβ
          calc (C (c β : ℤ) * X ^ β).natDegree ≤ β :=
                Polynomial.natDegree_C_mul_X_pow_le _ _
            _ ≤ s - 1 := by omega
        omega
      have hdvd1 : cyclotomic (s ^ (0 + 1)) ℤ ∣ P1 := by
        rw [pow_one]
        set ω : ℂ := ZMod.stdAddChar (1 : ZMod s) with hωdef
        have hω : IsPrimitiveRoot ω s := by
          have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
            (1 : ZMod s)
          rwa [ZMod.addOrderOf_one] at h
        rw [cyclotomic_eq_minpoly hω hs.pos,
          ← minpoly.isIntegrallyClosed_dvd_iff
            (hω.isIntegral hs.pos)]
        -- aeval ω P1 = PureZero 和
        have haeval : aeval ω P1
            = ∑ α ∈ Finset.range s, (c α : ℂ) * ω ^ α := by
          rw [hP1, map_sum]
          apply Finset.sum_congr rfl
          intro α _
          simp [map_mul, aeval_C, aeval_X]
        have hgroup : (∑ x ∈ A, ZMod.stdAddChar
              (((π x).val : ℕ) : ZMod s))
            = ∑ α ∈ Finset.range s, (c α : ℂ) * ω ^ α := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun x => lowD s (π x))
            (t := Finset.range s)
            (fun x _ => Finset.mem_range.mpr
              (lowD_lt hs.pos (π x)))]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.sum_congr rfl
            (g := fun _ => ω ^ α) (fun x hx => ?_)]
          · rw [Finset.sum_const, nsmul_eq_mul]
          · obtain ⟨hxA, hlow⟩ := Finset.mem_filter.mp hx
            have h1 : ZMod.stdAddChar
                  (((π x).val : ℕ) : ZMod s)
                = ω ^ ((π x).val) := by
              have hcast : (((π x).val : ℕ) : ZMod s)
                  = (π x).val • (1 : ZMod s) := by
                simp [nsmul_eq_mul]
              rw [hcast, AddChar.map_nsmul_eq_pow]
            rw [h1, val_eq_low_add (π x), hlow, pow_add,
              pow_mul, hω.pow_eq_one, one_pow, mul_one]
        rw [haeval, ← hgroup]
        exact hsum rfl
      have hblock := coeff_block72b3 hs hdeg hdvd1
        (a := 0) (b := α) (b' := α') (by simp) hα hα'
      simp only [pow_zero, one_mul, zero_add] at hblock
      rw [hcoeff α hα, hcoeff α' hα'] at hblock
      exact_mod_cast hblock
    · have hempty : ∀ α : ℕ,
          A.filter (fun x => prefD s 1 (π x) = a
              ∧ tagD s 1 (π x) = α) = ∅ := by
        intro α
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp hx
        simp [prefD] at h1
        exact ha h1.symm
      rw [hempty α, hempty α']
  · -- level 2
    by_cases ha : a < s
    · rw [filter_pref_tag_two72b3 hs.pos ha hα,
        filter_pref_tag_two72b3 hs.pos ha hα']
      set P : ℤ[X] := ∑ x ∈ A, (X : ℤ[X]) ^ ((π x).val)
        with hPdef
      have hdeg : P.natDegree < s ^ (1 + 1) := by
        show P.natDegree < s ^ 2
        have hle : P.natDegree ≤ s ^ 2 - 1 := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro x _
          calc ((X : ℤ[X]) ^ ((π x).val)).natDegree
              = (π x).val := by
                rw [natDegree_pow, natDegree_X, mul_one]
            _ ≤ s ^ 2 - 1 := by
                have h := ZMod.val_lt (π x)
                omega
        have hs2 : 2 ≤ s ^ 2 := by
          nlinarith [hs.two_le]
        omega
      have hdvd2 : cyclotomic (s ^ (1 + 1)) ℤ ∣ P := by
        have h := hdvd rfl
        rwa [show (1 + 1 : ℕ) = 2 from rfl]
      have hblock := coeff_block72b3 hs hdeg hdvd2
        (a := a) (b := α) (b' := α')
        (by simpa using ha) hα hα'
      simp only [pow_one] at hblock
      rw [hPdef, coeff_sum_X_pow72b3, coeff_sum_X_pow72b3]
        at hblock
      exact_mod_cast hblock
    · have hempty : ∀ α : ℕ,
          A.filter (fun x => prefD s 2 (π x) = a
              ∧ tagD s 2 (π x) = α) = ∅ := by
        intro α
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp hx
        have hlt : prefD s 2 (π x) < s := by
          simp [prefD, lowD_lt hs.pos]
        omega
      rw [hempty α, hempty α']

/-- **digit 计数常值 ⇒ PureZero 和**（通用一轴，
fiber 常值求和）。 -/
theorem sum_eq_zero_of_cnt_const72b3 {s f : ℕ} [NeZero s]
    (hs : s.Prime) (hf : f = 1 ∨ f = 2)
    {ι : Type*} {A : Finset ι} {π : ι → ZMod (s ^ 2)}
    (hcnt : ∀ (a α α' : ℕ), α < s → α' < s →
      (A.filter (fun x => prefD s f (π x) = a
          ∧ tagD s f (π x) = α)).card
        = (A.filter (fun x => prefD s f (π x) = a
            ∧ tagD s f (π x) = α')).card) :
    ∑ x ∈ A, ZMod.stdAddChar
      (((π x).val : ℕ) : ZMod (s ^ f)) = 0 := by
  classical
  haveI : NeZero s := ⟨hs.ne_zero⟩
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  rcases hf with rfl | rfl
  · have key : ∀ {n : ℕ} [NeZero n], s = n →
        ∑ x ∈ A, ZMod.stdAddChar
          (((π x).val : ℕ) : ZMod n) = 0 := by
      intro n _ hn
      subst hn
      set ω : ℂ := ZMod.stdAddChar (1 : ZMod s) with hωdef
      have hω : IsPrimitiveRoot ω s := by
        have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
          (1 : ZMod s)
        rwa [ZMod.addOrderOf_one] at h
      apply sum_eq_zero_of_fiber_const72b3 hs.pos
        (χ := fun x => ZMod.stdAddChar
          (((π x).val : ℕ) : ZMod s))
        (κ := fun _ : ι => ())
        (δ := fun x => lowD s (π x))
        (C := fun _ => 1) (ω := ω)
      · intro x _
        exact lowD_lt hs.pos (π x)
      · intro k d d' hd hd'
        have h := hcnt 0 d d' hd hd'
        have hfilter : ∀ d : ℕ,
            A.filter (fun x => (fun _ : ι => ()) x = k
                ∧ lowD s (π x) = d)
              = A.filter (fun x => prefD s 1 (π x) = 0
                  ∧ tagD s 1 (π x) = d) := by
          intro d
          ext x
          simp [prefD, tagD]
        rw [hfilter d, hfilter d']
        exact h
      · exact hω.geom_sum_eq_zero hs.one_lt
      · intro x _
        have hcast : (((π x).val : ℕ) : ZMod s)
            = (π x).val • (1 : ZMod s) := by
          simp [nsmul_eq_mul]
        rw [hcast, AddChar.map_nsmul_eq_pow, val_eq_low_add (π x),
          pow_add, pow_mul, hω.pow_eq_one, one_pow, mul_one,
          one_mul]
    exact key (pow_one s).symm
  · set ζ : ℂ := ZMod.stdAddChar (1 : ZMod (s ^ 2)) with hζdef
    have hζ : IsPrimitiveRoot ζ (s ^ 2) := by
      have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
        (1 : ZMod (s ^ 2))
      rwa [ZMod.addOrderOf_one] at h
    have hω : IsPrimitiveRoot (ζ ^ s) s := by
      have h1 : ζ ^ s = ZMod.stdAddChar
          (((s : ℕ)) : ZMod (s ^ 2)) := by
        have hcast : (((s : ℕ)) : ZMod (s ^ 2))
            = s • (1 : ZMod (s ^ 2)) := by
          simp [nsmul_eq_mul]
        rw [hcast, AddChar.map_nsmul_eq_pow]
      rw [h1]
      have h := SupportTiling.stdAddChar_isPrimitiveRoot_addOrder
        (((s : ℕ)) : ZMod (s ^ 2))
      have hord : addOrderOf (((s : ℕ)) : ZMod (s ^ 2)) = s := by
        rw [ZMod.addOrderOf_coe _ (pow_ne_zero 2 hs.ne_zero)]
        have hgcd : Nat.gcd (s ^ 2) s = s :=
          Nat.gcd_eq_right (dvd_pow_self s (by norm_num))
        rw [hgcd, pow_two, Nat.mul_div_cancel_left _ hs.pos]
      rwa [hord] at h
    apply sum_eq_zero_of_fiber_const72b3 hs.pos
      (χ := fun x => ZMod.stdAddChar
        (((π x).val : ℕ) : ZMod (s ^ 2)))
      (κ := fun x => (⟨lowD s (π x),
        lowD_lt hs.pos (π x)⟩ : Fin s))
      (δ := fun x => highD s (π x))
      (C := fun a : Fin s => ζ ^ (a : ℕ)) (ω := ζ ^ s)
    · intro x _
      exact highD_lt hs.pos (π x)
    · intro k d d' hd hd'
      have h := hcnt k.val d d' hd hd'
      have hfilter : ∀ d : ℕ,
          A.filter (fun x => (⟨lowD s (π x),
                lowD_lt hs.pos (π x)⟩ : Fin s) = k
              ∧ highD s (π x) = d)
            = A.filter (fun x => prefD s 2 (π x) = k.val
                ∧ tagD s 2 (π x) = d) := by
        intro d
        ext x
        simp only [Finset.mem_filter, prefD, tagD,
          show ¬ (2 = 1) by norm_num, ite_false]
        constructor
        · rintro ⟨hx, h1, h2⟩
          exact ⟨hx, congrArg Fin.val h1, h2⟩
        · rintro ⟨hx, h1, h2⟩
          exact ⟨hx, Fin.ext h1, h2⟩
      rw [hfilter d, hfilter d']
      exact h
    · exact hω.geom_sum_eq_zero hs.one_lt
    · intro x _
      have hcast : (((π x).val : ℕ) : ZMod (s ^ 2))
          = (π x).val • (1 : ZMod (s ^ 2)) := by
        simp [nsmul_eq_mul]
      rw [hcast, AddChar.map_nsmul_eq_pow, val_eq_low_add (π x),
        pow_add, pow_mul]


/-- axisMask 嵌入 q 轴形。 -/
theorem axisMaskQ_eq72b3
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    axisMask (A.image embedH70) 0
      = ∑ x ∈ A, (X : ℤ[X]) ^ (x.1.val) := by
  classical
  unfold axisMask
  rw [Finset.sum_image
    (fun x _ y _ h => embedH70_injective h)]
  apply Finset.sum_congr rfl
  intro x _
  rfl

/-- axisMask 嵌入 r 轴形。 -/
theorem axisMaskR_eq72b3
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    axisMask (A.image embedH70) 1
      = ∑ x ∈ A, (X : ℤ[X]) ^ (x.2.val) := by
  classical
  unfold axisMask
  rw [Finset.sum_image
    (fun x _ y _ h => embedH70_injective h)]
  apply Finset.sum_congr rfl
  intro x _
  rfl

theorem cntQ_zero_eq_filter72b3
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (f a α : ℕ) :
    cntQ A f 0 a α 0
      = (A.filter (fun x => prefD q f x.1 = a
          ∧ tagD q f x.1 = α)).card := by
  unfold cntQ
  congr 1
  ext x
  simp only [Finset.mem_filter, pow_zero, Nat.mod_one, and_true]

theorem cntR_zero_eq_filter72b3
    (A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (g b β : ℕ) :
    cntR A 0 g b β 0
      = (A.filter (fun x => prefD r g x.2 = b
          ∧ tagD r g x.2 = β)).card := by
  unfold cntR
  congr 1
  ext x
  simp only [Finset.mem_filter, pow_zero, Nat.mod_one, and_true]

/-- **markQ ⇒ q digit 计数常值**。 -/
theorem cntQ_const_of_markQ72b3 (hq : q.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {f : ℕ}
    (hf : f = 1 ∨ f = 2) (hmark : markQ A f)
    (a α α' : ℕ) (hα : α < q) (hα' : α' < q) :
    cntQ A f 0 a α 0 = cntQ A f 0 a α' 0 := by
  rw [cntQ_zero_eq_filter72b3, cntQ_zero_eq_filter72b3]
  apply cnt_const_of_mark72b3 hq hf (π := Prod.fst)
    _ _ a α α' hα hα'
  · intro hf1
    subst hf1
    have h := (markQ_iff_sum72b3.mp hmark).2.2
    have key : ∀ {n : ℕ} [NeZero n], n = q ^ 1 →
        ∑ x ∈ A, ZMod.stdAddChar
          (((x.1.val : ℕ)) : ZMod n) = 0 := by
      intro n _ hn
      subst hn
      exact h
    exact key (pow_one q).symm
  · intro hf2
    subst hf2
    rw [← axisMaskQ_eq72b3]
    apply (cyclotomic_dvd_axisMask_iff_pureZero
      (X := A.image embedH70) (i := 0) (k := 2)
      (by norm_num)).mpr
    exact (mem_sel65.mp hmark).2.2

/-- **markR ⇒ r digit 计数常值**。 -/
theorem cntR_const_of_markR72b3 (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {g : ℕ}
    (hg : g = 1 ∨ g = 2) (hmark : markR A g)
    (b β β' : ℕ) (hβ : β < r) (hβ' : β' < r) :
    cntR A 0 g b β 0 = cntR A 0 g b β' 0 := by
  rw [cntR_zero_eq_filter72b3, cntR_zero_eq_filter72b3]
  apply cnt_const_of_mark72b3 hr hg (π := Prod.snd)
    _ _ b β β' hβ hβ'
  · intro hg1
    subst hg1
    have h := (markR_iff_sum72b3.mp hmark).2.2
    have key : ∀ {n : ℕ} [NeZero n], n = r ^ 1 →
        ∑ x ∈ A, ZMod.stdAddChar
          (((x.2.val : ℕ)) : ZMod n) = 0 := by
      intro n _ hn
      subst hn
      exact h
    exact key (pow_one r).symm
  · intro hg2
    subst hg2
    rw [← axisMaskR_eq72b3]
    apply (cyclotomic_dvd_axisMask_iff_pureZero
      (X := A.image embedH70) (i := 1) (k := 2)
      (by norm_num)).mpr
    exact (mem_sel65.mp hmark).2.2

/-- **q digit 计数常值 ⇒ markQ**。 -/
theorem markQ_of_cntQ_const72b3 (hq : q.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {f : ℕ}
    (hf : f = 1 ∨ f = 2)
    (hcnt : ∀ (a α α' : ℕ), α < q → α' < q →
      cntQ A f 0 a α 0 = cntQ A f 0 a α' 0) :
    markQ A f := by
  apply markQ_iff_sum72b3.mpr
  refine ⟨by rcases hf with rfl | rfl <;> norm_num,
    by rcases hf with rfl | rfl <;> norm_num, ?_⟩
  apply sum_eq_zero_of_cnt_const72b3 hq hf (π := Prod.fst)
  intro a α α' hα hα'
  rw [← cntQ_zero_eq_filter72b3, ← cntQ_zero_eq_filter72b3]
  exact hcnt a α α' hα hα'

/-- **r digit 计数常值 ⇒ markR**。 -/
theorem markR_of_cntR_const72b3 (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {g : ℕ}
    (hg : g = 1 ∨ g = 2)
    (hcnt : ∀ (b β β' : ℕ), β < r → β' < r →
      cntR A 0 g b β 0 = cntR A 0 g b β' 0) :
    markR A g := by
  apply markR_iff_sum72b3.mpr
  refine ⟨by rcases hg with rfl | rfl <;> norm_num,
    by rcases hg with rfl | rfl <;> norm_num, ?_⟩
  apply sum_eq_zero_of_cnt_const72b3 hr hg (π := Prod.snd)
  intro b β β' hβ hβ'
  rw [← cntR_zero_eq_filter72b3, ← cntR_zero_eq_filter72b3]
  exact hcnt b β β' hβ hβ'


/-! ## §C §2 T1 核（通用一轴 one-sided） -/

/-- μ 的 simultaneous 方程形 `F(dp,dq)`（抽象 μ 版，
主定理由 `F71_expand72b3` 供给）。 -/
def Fmu72b3 {s t : ℕ} (μ : ℕ → ℕ → ℚ) (dp dq : ℕ) : ℚ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
    μ i j * kernel71 s i dp * kernel71 t j dq

/-- 支持全在 `i=f` 行时 `F = 1 + K_s(f,dp)·ŵ(dq)`，
`ŵ(dq) = Σ_j μ f j K_t(j,dq)`。 -/
theorem Fmu_row72b3 {s t f : ℕ} (hf : f = 1 ∨ f = 2)
    {μ : ℕ → ℕ → ℚ} (hμ00 : μ 0 0 = 1)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ f →
      ¬ (i = 0 ∧ j = 0) → μ i j = 0)
    {dp dq : ℕ} (hdp : 1 ≤ dp) (hdq : 1 ≤ dq) :
    Fmu72b3 (s := s) (t := t) μ dp dq
      = 1 + kernel71 s f dp
          * ∑ j ∈ Finset.range 3,
              μ f j * kernel71 t j dq := by
  have hk0 : kernel71 s 0 dp = 1 := by
    unfold kernel71
    rw [if_pos (show 0 < dp by omega)]
  have hk0t : kernel71 t 0 dq = 1 := by
    unfold kernel71
    rw [if_pos (show 0 < dq by omega)]
  have hμ01 : μ 0 1 = 0 :=
    hsupport 0 1 (by norm_num) (by norm_num)
      (by rcases hf with rfl | rfl <;> norm_num)
      (by norm_num)
  have hμ02 : μ 0 2 = 0 :=
    hsupport 0 2 (by norm_num) (by norm_num)
      (by rcases hf with rfl | rfl <;> norm_num)
      (by norm_num)
  unfold Fmu72b3
  simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, add_zero]
  rcases hf with rfl | rfl
  · have h2 : ∀ j : ℕ, j < 3 → μ 2 j = 0 := fun j hj =>
      hsupport 2 j (by norm_num) hj (by norm_num)
        (by norm_num)
    rw [hμ00, hμ01, hμ02, h2 0 (by norm_num),
      h2 1 (by norm_num), h2 2 (by norm_num), hk0, hk0t]
    ring
  · have h1 : ∀ j : ℕ, j < 3 → μ 1 j = 0 := fun j hj =>
      hsupport 1 j (by norm_num) hj (by norm_num)
        (by norm_num)
    rw [hμ00, hμ01, hμ02, h1 0 (by norm_num),
      h1 1 (by norm_num), h1 2 (by norm_num), hk0, hk0t]
    ring

/-- 支持分 Q/R 两族时
`F = 1 + K_s(f,dp)·WQ(dq) + K_t(g,dq)·WR(dp)`。 -/
theorem Fmu_split72b3 {s t f g : ℕ}
    (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    {μ : ℕ → ℕ → ℚ} (hμ00 : μ 0 0 = 1)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 →
      ¬ ((i = f ∧ j < g) ∨ (j = g ∧ i < f)
        ∨ (i = 0 ∧ j = 0)) → μ i j = 0)
    {dp dq : ℕ} (hdp : 1 ≤ dp) (hdq : 1 ≤ dq) :
    Fmu72b3 (s := s) (t := t) μ dp dq
      = 1 + kernel71 s f dp
            * ∑ j ∈ Finset.range g,
                μ f j * kernel71 t j dq
          + kernel71 t g dq
            * ∑ i ∈ Finset.range f,
                μ i g * kernel71 s i dp := by
  have hk0s : kernel71 s 0 dp = 1 := by
    unfold kernel71
    rw [if_pos (show 0 < dp by omega)]
  have hk0t : kernel71 t 0 dq = 1 := by
    unfold kernel71
    rw [if_pos (show 0 < dq by omega)]
  have hzero : ∀ i j : ℕ, i < 3 → j < 3 →
      ¬ ((i = f ∧ j < g) ∨ (j = g ∧ i < f)
        ∨ (i = 0 ∧ j = 0)) → μ i j = 0 := hsupport
  unfold Fmu72b3
  simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, add_zero]
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · rw [hμ00, hk0s, hk0t,
      hzero 0 2 (by norm_num) (by norm_num) (by norm_num),
      hzero 1 1 (by norm_num) (by norm_num) (by norm_num),
      hzero 1 2 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 0 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 1 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 2 (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [hk0s, hk0t]
    ring
  · rw [hμ00, hk0s, hk0t,
      hzero 0 1 (by norm_num) (by norm_num) (by norm_num),
      hzero 1 2 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 0 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 1 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 2 (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [hk0s, hk0t]
    ring
  · rw [hμ00, hk0s, hk0t,
      hzero 0 2 (by norm_num) (by norm_num) (by norm_num),
      hzero 1 0 (by norm_num) (by norm_num) (by norm_num),
      hzero 1 2 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 1 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 2 (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [hk0s, hk0t]
    ring
  · rw [hμ00, hk0s, hk0t,
      hzero 0 1 (by norm_num) (by norm_num) (by norm_num),
      hzero 1 0 (by norm_num) (by norm_num) (by norm_num),
      hzero 1 1 (by norm_num) (by norm_num) (by norm_num),
      hzero 2 2 (by norm_num) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [hk0s, hk0t]
    ring


/-- pref 同、tag 异 ⇒ 差深度恰 `f`。 -/
theorem depth_of_pref_eq_tag_ne72b3 {s f : ℕ}
    (hs : s.Prime) (hf : f = 1 ∨ f = 2)
    {x y : ZMod (s ^ 2)}
    (hpref : prefD s f x = prefD s f y)
    (htag : tagD s f x ≠ tagD s f y) :
    Depth71 s 2 f (x - y) := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  rcases hf with rfl | rfl
  · rw [depth71_one_iff]
    intro hlow
    apply htag
    have h := (lowD_sub_eq_zero_iff hs.pos).mp hlow
    simp [tagD, h]
  · rw [depth71_two_iff hs.pos]
    constructor
    · apply (lowD_sub_eq_zero_iff hs.pos).mpr
      simpa [prefD] using hpref
    · intro hxy
      apply htag
      have h : x = y := sub_eq_zero.mp hxy
      rw [h]

/-- pref 异 ⇒ 差深度 1（必 f=2）。 -/
theorem depth_one_of_pref_ne72b3 {s f : ℕ}
    (hs : s.Prime) (hf : f = 1 ∨ f = 2)
    {x y : ZMod (s ^ 2)}
    (hpref : prefD s f x ≠ prefD s f y) :
    Depth71 s 2 1 (x - y) := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  rcases hf with rfl | rfl
  · simp [prefD] at hpref
  · rw [depth71_one_iff]
    intro hlow
    apply hpref
    have h := (lowD_sub_eq_zero_iff hs.pos).mp hlow
    simp [prefD, h]

/-- pref、tag 皆同 ⇒ kernel 因子 1。 -/
theorem kernel_eq_one_of_pref_tag_eq72b3 {s f dp : ℕ}
    (hs : s.Prime) (hf : f = 1 ∨ f = 2)
    {x y : ZMod (s ^ 2)}
    (hpref : prefD s f x = prefD s f y)
    (htag : tagD s f x = tagD s f y)
    (hdp : Depth71 s 2 dp (x - y)) :
    kernel71 s f dp = 1 := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  have hdp1 : 1 ≤ dp := hdp.1
  have hdp3 : dp ≤ 3 := hdp.2.1
  rcases hf with rfl | rfl
  · have hlow : lowD s x = lowD s y := by
      simpa [tagD] using htag
    have hdpne : dp ≠ 1 := by
      intro h
      subst h
      rw [depth71_one_iff] at hdp
      apply hdp
      exact (lowD_sub_eq_zero_iff hs.pos).mpr hlow
    have hdp23 : dp = 2 ∨ dp = 3 := by omega
    rcases hdp23 with rfl | rfl <;> simp [kernel71]
  · have hxy : x = y := by
      apply ZMod.val_injective (s ^ 2)
      rw [val_eq_low_add x, val_eq_low_add y]
      have h1 : lowD s x = lowD s y := by
        simpa [prefD] using hpref
      have h2 : highD s x = highD s y := by
        simpa [tagD] using htag
      rw [h1, h2]
    have hdp3' : dp = 3 := by
      have hdp123 : dp = 1 ∨ dp = 2 ∨ dp = 3 := by omega
      rcases hdp123 with rfl | rfl | rfl
      · rw [depth71_one_iff] at hdp
        exfalso
        apply hdp
        simp [hxy, lowD]
      · rw [depth71_two_iff hs.pos] at hdp
        exfalso
        exact hdp.2 (by simp [hxy])
      · rfl
    subst hdp3'
    simp [kernel71]

/-- **§2 one-sided 核**：支持全在 `i=f` 行、s 轴 digit
计数常值、orientation q-lines（μ(f,2)>0 时）与 F 方程
⇒ 矛盾。即只有一侧 mark 不可能（镜像由交换轴供给）。 -/
theorem false_of_only_fst72b3 {s t : ℕ}
    (hs : s.Prime) (ht : t.Prime)
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    (hcard : A.card = s * t)
    {μ : ℕ → ℕ → ℚ} (hμnn : ∀ i j : ℕ, 0 ≤ μ i j)
    (hμ00 : μ 0 0 = 1)
    (hμtot : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j = s * t)
    {f : ℕ} (hf : f = 1 ∨ f = 2)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ f →
      ¬ (i = 0 ∧ j = 0) → μ i j = 0)
    (hdigit : ∀ (a α α' : ℕ), α < s → α' < s →
      (A.filter (fun x => prefD s f x.1 = a
          ∧ tagD s f x.1 = α)).card
        = (A.filter (fun x => prefD s f x.1 = a
            ∧ tagD s f x.1 = α')).card)
    (horient : 0 < μ f 2 → ∀ (a α α' β : ℕ),
      a < s ^ (f - 1) → α < s → α' < s → β < t ^ 2 →
      (A.filter (fun x => prefD s f x.1 = a
          ∧ tagD s f x.1 = α
          ∧ x.2.val % t ^ 2 = β)).card
        = (A.filter (fun x => prefD s f x.1 = a
            ∧ tagD s f x.1 = α'
            ∧ x.2.val % t ^ 2 = β)).card)
    (hF : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ dp dq : ℕ,
      Depth71 s 2 dp (x - y).1 →
      Depth71 t 2 dq (x - y).2 →
      Fmu72b3 (s := s) (t := t) μ dp dq = 0) :
    False := by
  classical
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  haveI : NeZero (t ^ 2) := ⟨pow_ne_zero 2 ht.ne_zero⟩
  have hs2 : 2 ≤ s := hs.two_le
  have ht2 : 2 ≤ t := ht.two_le
  -- ŵ 与行方程
  set w : ℕ → ℚ := fun dq =>
    ∑ j ∈ Finset.range 3, μ f j * kernel71 t j dq with hw
  have hrow : ∀ dp dq : ℕ, 1 ≤ dp → 1 ≤ dq →
      Fmu72b3 (s := s) (t := t) μ dp dq
        = 1 + kernel71 s f dp * w dq :=
    fun dp dq h1 h2 =>
      Fmu_row72b3 hf hμ00 hsupport h1 h2
  -- A 非空与 pref 全同
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos, hcard]
    positivity
  obtain ⟨x0, hx0⟩ := hAne
  have hpref_all : ∀ x ∈ A, ∀ y ∈ A,
      prefD s f x.1 = prefD s f y.1 := by
    intro x hx y hy
    by_contra hne
    have hxy : x ≠ y := fun h => hne (by rw [h])
    obtain ⟨dq, hdq⟩ := depth71_exists ht (x - y).2
    have h1 := hF x hx y hy hxy 1 dq
      (depth_one_of_pref_ne72b3 hs hf hne) hdq
    rw [hrow 1 dq (le_refl 1) hdq.1] at h1
    have hk : kernel71 s f 1 = 0 := by
      rcases hf with rfl | rfl
      · simp [prefD] at hne
      · simp [kernel71]
    rw [hk] at h1
    norm_num at h1
  -- pair 方程：cross / within
  have hcross : ∀ x ∈ A, ∀ y ∈ A,
      tagD s f x.1 ≠ tagD s f y.1 →
      ∃ dq, 1 ≤ dq ∧ dq ≤ 3
        ∧ Depth71 t 2 dq (x - y).2 ∧ w dq = s - 1 := by
    intro x hx y hy htag
    have hxy : x ≠ y := fun h => htag (by rw [h])
    obtain ⟨dq, hdq⟩ := depth71_exists ht (x - y).2
    have h1 := hF x hx y hy hxy f dq
      (depth_of_pref_eq_tag_ne72b3 hs hf
        (hpref_all x hx y hy) htag) hdq
    rw [hrow f dq (by rcases hf with rfl | rfl <;> norm_num)
      hdq.1] at h1
    have hk : kernel71 s f f = -1 / (s - 1) := by
      rcases hf with rfl | rfl <;> simp [kernel71]
    rw [hk] at h1
    refine ⟨dq, hdq.1, hdq.2.1, hdq, ?_⟩
    have hs1 : ((s : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      intro hcon
      linarith
    field_simp at h1
    linarith
  have hwithin : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      tagD s f x.1 = tagD s f y.1 →
      ∃ dq, 1 ≤ dq ∧ dq ≤ 3
        ∧ Depth71 t 2 dq (x - y).2 ∧ w dq = -1 := by
    intro x hx y hy hxy htag
    obtain ⟨dp, hdp⟩ := depth71_exists hs (x - y).1
    obtain ⟨dq, hdq⟩ := depth71_exists ht (x - y).2
    have h1 := hF x hx y hy hxy dp dq hdp hdq
    rw [hrow dp dq hdp.1 hdq.1,
      kernel_eq_one_of_pref_tag_eq72b3 hs hf
        (hpref_all x hx y hy) htag hdp] at h1
    exact ⟨dq, hdq.1, hdq.2.1, hdq, by linarith⟩
  -- ŵ(3) 与行和
  have hrowsum : μ f 0 + μ f 1 + μ f 2 = s * t - 1 := by
    have h := hμtot
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero] at h
    rw [hμ00] at h
    rcases hf with rfl | rfl
    · have h2 : ∀ j : ℕ, j < 3 → μ 2 j = 0 := fun j hj =>
        hsupport 2 j (by norm_num) hj (by norm_num)
          (by norm_num)
      have h01 : μ 0 1 = 0 := hsupport 0 1 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      have h02 : μ 0 2 = 0 := hsupport 0 2 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      rw [h01, h02, h2 0 (by norm_num), h2 1 (by norm_num),
        h2 2 (by norm_num)] at h
      have hcast : ((s * t : ℕ) : ℚ) = s * t := by push_cast; ring
      linarith
    · have h1 : ∀ j : ℕ, j < 3 → μ 1 j = 0 := fun j hj =>
        hsupport 1 j (by norm_num) hj (by norm_num)
          (by norm_num)
      have h01 : μ 0 1 = 0 := hsupport 0 1 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      have h02 : μ 0 2 = 0 := hsupport 0 2 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      rw [h01, h02, h1 0 (by norm_num), h1 1 (by norm_num),
        h1 2 (by norm_num)] at h
      have hcast : ((s * t : ℕ) : ℚ) = s * t := by push_cast; ring
      linarith
  have hw3 : w 3 = s * t - 1 := by
    rw [hw]
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have hk : ∀ j : ℕ, j < 3 → kernel71 t j 3 = 1 := by
      intro j hj
      interval_cases j <;> simp [kernel71]
    rw [hk 0 (by norm_num), hk 1 (by norm_num),
      hk 2 (by norm_num)]
    linarith [hrowsum]
  have hw2 : w 2 = μ f 0 + μ f 1 - μ f 2 / (t - 1) := by
    rw [hw]
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have h0 : kernel71 t 0 2 = 1 := by simp [kernel71]
    have h1 : kernel71 t 1 2 = 1 := by simp [kernel71]
    have h2 : kernel71 t 2 2 = -1 / (t - 1) := by
      simp [kernel71]
    rw [h0, h1, h2]
    ring
  -- r 坐标全异
  have hr_inj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x.2 ≠ y.2 := by
    intro x hx y hy hxy h2eq
    have hdq3 : ∀ dq : ℕ, Depth71 t 2 dq (x - y).2 →
        dq = 3 := by
      intro dq hdq
      have hdiff : (x - y).2 = 0 := by
        simp [Prod.snd_sub, h2eq]
      have hdq1 : 1 ≤ dq := hdq.1
      have hdq3 : dq ≤ 3 := hdq.2.1
      interval_cases dq
      · rw [depth71_one_iff, hdiff] at hdq
        simp [lowD] at hdq
      · rw [depth71_two_iff ht.pos, hdiff] at hdq
        exact absurd rfl hdq.2
      · rfl
    by_cases htag : tagD s f x.1 = tagD s f y.1
    · obtain ⟨dq, -, -, hdq, hwq⟩ := hwithin x hx y hy hxy htag
      rw [hdq3 dq hdq, hw3] at hwq
      have hst : (2 : ℚ) ≤ s * t := by
        have h1 : (2 : ℚ) ≤ s := by exact_mod_cast hs2
        have h2 : (2 : ℚ) ≤ t := by exact_mod_cast ht2
        nlinarith
      linarith
    · obtain ⟨dq, -, -, hdq, hwq⟩ := hcross x hx y hy htag
      rw [hdq3 dq hdq, hw3] at hwq
      have h1 : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      have h2 : (2 : ℚ) ≤ t := by exact_mod_cast ht2
      nlinarith [hwq]
  -- tag 组各 t 点
  set a0 : ℕ := prefD s f x0.1 with ha0
  have hpref_eq : ∀ x ∈ A, prefD s f x.1 = a0 :=
    fun x hx => hpref_all x hx x0 hx0
  have hgroup : ∀ α : ℕ, α < s →
      (A.filter (fun x => tagD s f x.1 = α)).card = t := by
    intro α hα
    have hfilter : ∀ α : ℕ,
        A.filter (fun x => tagD s f x.1 = α)
          = A.filter (fun x => prefD s f x.1 = a0
              ∧ tagD s f x.1 = α) := by
      intro α
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, htag⟩
        exact ⟨hx, hpref_eq x hx, htag⟩
      · rintro ⟨hx, -, htag⟩
        exact ⟨hx, htag⟩
    have hconst : ∀ α : ℕ, α < s →
        (A.filter (fun x => tagD s f x.1 = α)).card
          = (A.filter (fun x => tagD s f x.1 = 0)).card := by
      intro α hα
      rw [hfilter α, hfilter 0]
      exact hdigit a0 α 0 hα hs.pos
    have hsum : ∑ α ∈ Finset.range s,
        (A.filter (fun x => tagD s f x.1 = α)).card
        = A.card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x => tagD s f x.1)
        (t := Finset.range s)
        (fun x _ => Finset.mem_range.mpr
          (tagD_lt hs.pos hf x.1))]
    rw [Finset.sum_congr rfl
      (g := fun _ => (A.filter
        (fun x => tagD s f x.1 = 0)).card)
      (fun α hα => hconst α (Finset.mem_range.mp hα)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hcard] at hsum
    have hc : (A.filter (fun x => tagD s f x.1 = 0)).card
        = t := by
      have h := hsum
      exact Nat.eq_of_mul_eq_mul_left hs.pos h
    rw [hconst α hα, hc]
  -- cross 对与 within 对
  set α0 : ℕ := tagD s f x0.1 with hα0
  have hα0lt : α0 < s := tagD_lt hs.pos hf x0.1
  obtain ⟨α1, hα1lt, hα1ne⟩ : ∃ α1, α1 < s ∧ α1 ≠ α0 := by
    by_cases h : α0 = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, hs.pos, fun h1 => h h1.symm⟩
  have hgroup1 : (A.filter
      (fun x => tagD s f x.1 = α1)).Nonempty := by
    rw [← Finset.card_pos, hgroup α1 hα1lt]
    omega
  obtain ⟨y1, hy1⟩ := hgroup1
  obtain ⟨hy1A, hy1tag⟩ := Finset.mem_filter.mp hy1
  obtain ⟨dqc, hdqc1, hdqc3, hdqcd, hwqc⟩ :=
    hcross x0 hx0 y1 hy1A (by rw [hy1tag]; exact fun h => hα1ne h.symm)
  have hgroup0 : 2 ≤ (A.filter
      (fun x => tagD s f x.1 = α0)).card := by
    rw [hgroup α0 hα0lt]
    omega
  obtain ⟨x1, hx1, hx1ne⟩ : ∃ x1 ∈ A,
      tagD s f x1.1 = α0 ∧ x1 ≠ x0 := by
    by_contra hcon
    push_neg at hcon
    have hsub : A.filter (fun x => tagD s f x.1 = α0)
        ⊆ {x0} := by
      intro x hx
      obtain ⟨hxA, hxtag⟩ := Finset.mem_filter.mp hx
      by_cases hxx : x = x0
      · simp [hxx]
      · exact absurd (hcon x hxA hxtag) hxx
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  obtain ⟨dqw, hdqw1, hdqw3, hdqwd, hwqw⟩ :=
    hwithin x0 hx0 x1 hx1 (fun h => hx1ne.2 h.symm)
      (by rw [hx1ne.1])
  -- dq 皆 ∈ {1,2} 且 ŵ(2) 取值
  have hdqc_ne3 : dqc ≠ 3 := by
    intro h
    subst h
    rw [depth71_three_iff] at hdqcd
    have h2eq : x0.2 = y1.2 := by
      have h : x0.2 - y1.2 = 0 := by
        simpa [Prod.snd_sub] using hdqcd
      exact sub_eq_zero.mp h
    exact hr_inj x0 hx0 y1 hy1A
      (fun h => by
        have htag : tagD s f x0.1 = tagD s f y1.1 := by
          rw [h]
        rw [hy1tag] at htag
        exact hα1ne htag.symm) h2eq
  have hdqw_ne3 : dqw ≠ 3 := by
    intro h
    subst h
    rw [depth71_three_iff] at hdqwd
    have h2eq : x0.2 = x1.2 := by
      have h : x0.2 - x1.2 = 0 := by
        simpa [Prod.snd_sub] using hdqwd
      exact sub_eq_zero.mp h
    exact hr_inj x0 hx0 x1 hx1 (fun h => hx1ne.2 h.symm) h2eq
  have hw2val : w 2 = -1 ∨ w 2 = s - 1 := by
    have hdqc12 : dqc = 1 ∨ dqc = 2 := by omega
    have hdqw12 : dqw = 1 ∨ dqw = 2 := by omega
    rcases hdqc12 with rfl | rfl <;> rcases hdqw12 with rfl | rfl
    · exfalso
      have h1 : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      linarith
    · exact Or.inl hwqw
    · exact Or.inr hwqc
    · exfalso
      have h1 : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      linarith
  -- μ(f,2) > 0
  have hμf2 : 0 < μ f 2 := by
    rcases lt_or_eq_of_le (hμnn f 2) with h | h
    · exact h
    · exfalso
      have hμ0 : μ f 2 = 0 := h.symm
      rw [hw2, hμ0] at hw2val
      simp only [zero_div, sub_zero] at hw2val
      have h1 : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      have h2 : (2 : ℚ) ≤ t := by exact_mod_cast ht2
      have hnn0 := hμnn f 0
      have hnn1 := hμnn f 1
      rcases hw2val with hval | hval <;> nlinarith [hrowsum]
  -- orientation q-lines 迫同 r 坐标异 tag 点
  have ha0lt : a0 < s ^ (f - 1) := prefD_lt hs.pos hf x0.1
  have hcount := horient hμf2 a0 α0 α1 x0.2.val
    ha0lt hα0lt hα1lt (ZMod.val_lt x0.2)
  have hpos : 0 < (A.filter (fun x => prefD s f x.1 = a0
      ∧ tagD s f x.1 = α0
      ∧ x.2.val % t ^ 2 = x0.2.val)).card := by
    rw [Finset.card_pos]
    exact ⟨x0, Finset.mem_filter.mpr
      ⟨hx0, rfl, rfl, Nat.mod_eq_of_lt (ZMod.val_lt x0.2)⟩⟩
  rw [hcount] at hpos
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzA, -, hztag, hzval⟩ := Finset.mem_filter.mp hz
  have hz2 : z.2 = x0.2 := by
    apply ZMod.val_injective (t ^ 2)
    rw [Nat.mod_eq_of_lt (ZMod.val_lt z.2)] at hzval
    exact hzval
  have hzne : z ≠ x0 := by
    intro h
    rw [h] at hztag
    exact hα1ne hztag.symm
  exact hr_inj z hzA x0 hx0 hzne hz2


/-! ## §D §3 T2 核（Q/R split、rook、tensor contrast） -/

/-- **joint lower prefix rook**：Q/R split 支持下两轴
lower prefix 皆异的对给 `F=1`，故一轴 lower prefix
全同。 -/
theorem pref_const_or72b3 {s t : ℕ}
    (hs : s.Prime) (ht : t.Prime)
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    (hAne : A.Nonempty)
    {μ : ℕ → ℕ → ℚ} (hμ00 : μ 0 0 = 1)
    {f g : ℕ} (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 →
      ¬ ((i = f ∧ j < g) ∨ (j = g ∧ i < f)
        ∨ (i = 0 ∧ j = 0)) → μ i j = 0)
    (hF : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ dp dq : ℕ,
      Depth71 s 2 dp (x - y).1 →
      Depth71 t 2 dq (x - y).2 →
      Fmu72b3 (s := s) (t := t) μ dp dq = 0) :
    (∀ x ∈ A, ∀ y ∈ A, prefD s f x.1 = prefD s f y.1)
      ∨ (∀ x ∈ A, ∀ y ∈ A, prefD t g x.2 = prefD t g y.2) := by
  have hrook : ∀ x ∈ A, ∀ y ∈ A,
      prefD s f x.1 = prefD s f y.1
        ∨ prefD t g x.2 = prefD t g y.2 := by
    intro x hx y hy
    by_contra hcon
    push_neg at hcon
    obtain ⟨hpS, hpT⟩ := hcon
    have hxy : x ≠ y := fun h => hpS (by rw [h])
    have h1 := hF x hx y hy hxy 1 1
      (depth_one_of_pref_ne72b3 hs hf hpS)
      (depth_one_of_pref_ne72b3 ht hg hpT)
    rw [Fmu_split72b3 hf hg hμ00 hsupport
      (le_refl 1) (le_refl 1)] at h1
    have hkS : kernel71 s f 1 = 0 := by
      rcases hf with rfl | rfl
      · simp [prefD] at hpS
      · simp [kernel71]
    have hkT : kernel71 t g 1 = 0 := by
      rcases hg with rfl | rfl
      · simp [prefD] at hpT
      · simp [kernel71]
    rw [hkS, hkT] at h1
    norm_num at h1
  obtain ⟨x0, hx0⟩ := hAne
  by_cases hS : ∀ x ∈ A, prefD s f x.1 = prefD s f x0.1
  · exact Or.inl (fun x hx y hy =>
      (hS x hx).trans (hS y hy).symm)
  · right
    push_neg at hS
    obtain ⟨y1, hy1A, hy1⟩ := hS
    have hy1T : prefD t g y1.2 = prefD t g x0.2 := by
      rcases hrook y1 hy1A x0 hx0 with h | h
      · exact absurd h hy1
      · exact h
    intro x hx y hy
    by_contra hne
    have hxT : prefD t g x.2 ≠ prefD t g x0.2
        ∨ prefD t g y.2 ≠ prefD t g x0.2 := by
      by_contra hcon
      push_neg at hcon
      exact hne (hcon.1.trans hcon.2.symm)
    rcases hxT with hxT | hyT
    · have hxS : prefD s f x.1 = prefD s f x0.1 := by
        rcases hrook x hx x0 hx0 with h | h
        · exact h
        · exact absurd h hxT
      rcases hrook y1 hy1A x hx with h | h
      · rw [hxS] at h
        exact hy1 h
      · rw [hy1T] at h
        exact hxT h.symm
    · have hyS : prefD s f y.1 = prefD s f x0.1 := by
        rcases hrook y hy x0 hx0 with h | h
        · exact h
        · exact absurd h hyT
      rcases hrook y1 hy1A y hy with h | h
      · rw [hyS] at h
        exact hy1 h
      · rw [hy1T] at h
        exact hyT h.symm

/-- fiber 求和应用（split 核的 Fourier 部分，独立引理
避免大上下文统一超时）：tag 决定性已编码进 `hχ` 的
`αOf (prefD t g x.2)` 形。 -/
theorem fiber_apply73 {s t g : ℕ}
    [NeZero (s ^ 2)] [NeZero (t ^ 2)]
    (ht : t.Prime) (hg : g = 1 ∨ g = 2)
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    {ξ1 : ZMod (s ^ 2)} {ξ2 : ZMod (t ^ 2)}
    (αOf : ℕ → ℕ) (Cs Ct : ℕ → ℂ) (ωs ωt : ℂ) (a0 : ℕ)
    (hωt : IsPrimitiveRoot ωt t)
    (hdigitT : ∀ (b β β' : ℕ), β < t → β' < t →
      (A.filter (fun x => prefD t g x.2 = b
          ∧ tagD t g x.2 = β)).card
        = (A.filter (fun x => prefD t g x.2 = b
            ∧ tagD t g x.2 = β')).card)
    (hχ : ∀ x ∈ A,
      ZMod.stdAddChar (x.1 * ξ1) * ZMod.stdAddChar (x.2 * ξ2)
        = (Cs a0 * ωs ^ (αOf (prefD t g x.2))
            * Ct (prefD t g x.2))
          * ωt ^ (tagD t g x.2)) :
    ∑ x ∈ A, ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2) = 0 := by
  have hδ : ∀ x ∈ A, tagD t g x.2 < t :=
    fun x _ => tagD_lt ht.pos hg x.2
  have hcnt : ∀ (k : Fin (t ^ (g - 1))) (d d' : ℕ),
      d < t → d' < t →
      (A.filter (fun x => (⟨prefD t g x.2,
            prefD_lt ht.pos hg x.2⟩ : Fin (t ^ (g - 1))) = k
          ∧ tagD t g x.2 = d)).card
        = (A.filter (fun x => (⟨prefD t g x.2,
            prefD_lt ht.pos hg x.2⟩ : Fin (t ^ (g - 1))) = k
          ∧ tagD t g x.2 = d')).card := by
    intro k d d' hd hd'
    have hfilter : ∀ d : ℕ,
        A.filter (fun x => (⟨prefD t g x.2,
              prefD_lt ht.pos hg x.2⟩ : Fin (t ^ (g - 1))) = k
            ∧ tagD t g x.2 = d)
          = A.filter (fun x => prefD t g x.2 = k.val
              ∧ tagD t g x.2 = d) := by
      intro d
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h1, h2⟩
        exact ⟨hx, congrArg Fin.val h1, h2⟩
      · rintro ⟨hx, h1, h2⟩
        exact ⟨hx, Fin.ext h1, h2⟩
    rw [hfilter d, hfilter d']
    exact hdigitT k.val d d' hd hd'
  exact @sum_eq_zero_of_fiber_const72b3 _ (Fin (t ^ (g - 1)))
    _ _ A
    (fun x => (⟨prefD t g x.2,
      prefD_lt ht.pos hg x.2⟩ : Fin (t ^ (g - 1))))
    (fun x => tagD t g x.2) t ht.pos hδ hcnt
    (fun x => ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2))
    (fun k : Fin (t ^ (g - 1)) =>
      Cs a0 * ωs ^ (αOf k.val) * Ct k.val)
    ωt (hωt.geom_sum_eq_zero ht.one_lt)
    (fun x hx => hχ x hx)

set_option maxHeartbeats 800000 in
/-- **§3 split 核（s-pref 全同情形）**：native table
rook + 纯 t^g 等列 ⇒ s-tag 由 t-parent 决定 ⇒ 一切
阶 `(s^f, t^g)` 混合频率消失。镜像由交换轴供给。
本引理只证 tag 决定性。 -/
theorem tag_det_of_split_prefS72b3 {s t : ℕ}
    [NeZero (s ^ 2)] [NeZero (t ^ 2)]
    (hs : s.Prime) (ht : t.Prime)
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    (hAne : A.Nonempty)
    {μ : ℕ → ℕ → ℚ} (hμnn : ∀ i j : ℕ, 0 ≤ μ i j)
    (hμ00 : μ 0 0 = 1)
    (hμtot : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j = s * t)
    {f g : ℕ} (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 →
      ¬ ((i = f ∧ j < g) ∨ (j = g ∧ i < f)
        ∨ (i = 0 ∧ j = 0)) → μ i j = 0)
    (hdigitT : ∀ (b β β' : ℕ), β < t → β' < t →
      (A.filter (fun x => prefD t g x.2 = b
          ∧ tagD t g x.2 = β)).card
        = (A.filter (fun x => prefD t g x.2 = b
            ∧ tagD t g x.2 = β')).card)
    (hprefS : ∀ x ∈ A, ∀ y ∈ A,
      prefD s f x.1 = prefD s f y.1)
    (hF : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ dp dq : ℕ,
      Depth71 s 2 dp (x - y).1 →
      Depth71 t 2 dq (x - y).2 →
      Fmu72b3 (s := s) (t := t) μ dp dq = 0) :
    ∀ x ∈ A, ∀ y ∈ A,
      prefD t g x.2 = prefD t g y.2 →
      tagD s f x.1 = tagD s f y.1 := by
  classical
  have hs2 : 2 ≤ s := hs.two_le
  have ht2 : 2 ≤ t := ht.two_le
  -- MQ / MR 与总和
  set MQ : ℚ := ∑ j ∈ Finset.range g, μ f j with hMQ
  set MR : ℚ := ∑ i ∈ Finset.range f, μ i g with hMR
  have hMQnn : 0 ≤ MQ :=
    Finset.sum_nonneg (fun j _ => hμnn f j)
  have hMRnn : 0 ≤ MR :=
    Finset.sum_nonneg (fun i _ => hμnn i g)
  have hMQMR : MQ + MR = s * t - 1 := by
    have h := hμtot
    simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, add_zero] at h
    rw [hμ00] at h
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
    · rw [hsupport 0 2 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 1 1 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 1 2 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 0 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 1 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 2 (by norm_num) (by norm_num)
          (by norm_num)] at h
      simp only [hMQ, hMR, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
    · rw [hsupport 0 1 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 1 2 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 0 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 1 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 2 (by norm_num) (by norm_num)
          (by norm_num)] at h
      simp only [hMQ, hMR, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
    · rw [hsupport 0 2 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 1 0 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 1 2 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 1 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 2 (by norm_num) (by norm_num)
          (by norm_num)] at h
      simp only [hMQ, hMR, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
    · rw [hsupport 0 1 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 1 0 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 1 1 (by norm_num) (by norm_num)
          (by norm_num),
        hsupport 2 2 (by norm_num) (by norm_num)
          (by norm_num)] at h
      simp only [hMQ, hMR, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
  -- native table rook
  have hrook : ∀ x ∈ A, ∀ y ∈ A,
      prefD t g x.2 = prefD t g y.2 →
      tagD s f x.1 ≠ tagD s f y.1 →
      tagD t g x.2 = tagD t g y.2 := by
    intro x hx y hy hpT htagS
    by_contra htagT
    have hxy : x ≠ y := fun h => htagS (by rw [h])
    have h1 := hF x hx y hy hxy f g
      (depth_of_pref_eq_tag_ne72b3 hs hf
        (hprefS x hx y hy) htagS)
      (depth_of_pref_eq_tag_ne72b3 ht hg hpT htagT)
    rw [Fmu_split72b3 hf hg hμ00 hsupport
      (by rcases hf with rfl | rfl <;> norm_num)
      (by rcases hg with rfl | rfl <;> norm_num)] at h1
    have hWQ : (∑ j ∈ Finset.range g,
          μ f j * kernel71 t j g) = MQ := by
      rw [hMQ]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hk : kernel71 t j g = 1 := by
        unfold kernel71
        rw [if_pos hj]
      rw [hk, mul_one]
    have hWR : (∑ i ∈ Finset.range f,
          μ i g * kernel71 s i f) = MR := by
      rw [hMR]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hk : kernel71 s i f = 1 := by
        unfold kernel71
        rw [if_pos hi]
      rw [hk, mul_one]
    have hkS : kernel71 s f f = -1 / (s - 1) := by
      rcases hf with rfl | rfl <;> simp [kernel71]
    have hkT : kernel71 t g g = -1 / (t - 1) := by
      rcases hg with rfl | rfl <;> simp [kernel71]
    rw [hWQ, hWR, hkS, hkT] at h1
    -- 1 - MQ/(s-1) - MR/(t-1) < 0
    have hs1 : (0 : ℚ) < s - 1 := by
      have h : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      linarith
    have ht1 : (0 : ℚ) < t - 1 := by
      have h : (2 : ℚ) ≤ t := by exact_mod_cast ht2
      linarith
    have hgt : (1 : ℚ) < MQ / (s - 1) + MR / (t - 1) := by
      rw [div_add_div _ _ hs1.ne' ht1.ne',
        lt_div_iff₀ (mul_pos hs1 ht1)]
      have h1s : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      have h1t : (2 : ℚ) ≤ t := by exact_mod_cast ht2
      rcases le_total s t with hst | hst
      · have hst' : (s : ℚ) ≤ t := by exact_mod_cast hst
        nlinarith [hMQMR, hMQnn, hMRnn, h1s, h1t, hst']
      · have hst' : (t : ℚ) ≤ s := by exact_mod_cast hst
        nlinarith [hMQMR, hMQnn, hMRnn, h1s, h1t, hst']
    have h1' : (1 : ℚ) + -1 / (s - 1) * MQ
        + -1 / (t - 1) * MR = 0 := h1
    have heq : MQ / (s - 1) + MR / (t - 1) = 1 := by
      have e1 : -1 / (s - 1) * MQ = -(MQ / (s - 1)) := by
        ring
      have e2 : -1 / (t - 1) * MR = -(MR / (t - 1)) := by
        ring
      rw [e1, e2] at h1'
      linarith
    linarith
  -- s-tag 由 t-parent 决定
  have htag_det : ∀ x ∈ A, ∀ y ∈ A,
      prefD t g x.2 = prefD t g y.2 →
      tagD s f x.1 = tagD s f y.1 := by
    intro x hx y hy hpT
    by_contra htagS
    have htagT : tagD t g x.2 = tagD t g y.2 :=
      hrook x hx y hy hpT htagS
    set b : ℕ := prefD t g x.2 with hb
    set β : ℕ := tagD t g x.2 with hβ
    have hβlt : β < t := tagD_lt ht.pos hg x.2
    obtain ⟨β', hβ'lt, hβ'ne⟩ : ∃ β', β' < t ∧ β' ≠ β := by
      by_cases h : β = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, ht.pos, fun h1 => h h1.symm⟩
    have hcount := hdigitT b β β' hβlt hβ'lt
    have hpos : 0 < (A.filter (fun z => prefD t g z.2 = b
        ∧ tagD t g z.2 = β)).card := by
      rw [Finset.card_pos]
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩
    rw [hcount] at hpos
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hzA, hzpref, hztag⟩ := Finset.mem_filter.mp hz
    have hzT_x : tagD t g z.2 ≠ tagD t g x.2 := by
      rw [hztag]
      exact hβ'ne
    have hzT_y : tagD t g z.2 ≠ tagD t g y.2 := by
      rw [hztag, ← htagT]
      exact hβ'ne
    have hzx : tagD s f z.1 = tagD s f x.1 := by
      by_contra hne
      exact hzT_x (hrook z hzA x hx
        (by rw [hzpref]) hne)
    have hzy : tagD s f z.1 = tagD s f y.1 := by
      by_contra hne
      exact hzT_y (hrook z hzA y hy
        (by rw [hzpref, hpT]) hne)
    exact htagS (hzx.symm.trans hzy)
  exact htag_det

set_option maxHeartbeats 800000 in
/-- **§3 split 核（s-pref 全同情形）**：native table
rook + 纯 t^g 等列 ⇒ s-tag 由 t-parent 决定 ⇒ 一切
阶 `(s^f, t^g)` 混合频率消失。镜像由交换轴供给。 -/
theorem mixed_zero_of_split_prefS72b3 {s t : ℕ}
    [NeZero (s ^ 2)] [NeZero (t ^ 2)]
    (hs : s.Prime) (ht : t.Prime)
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    (hAne : A.Nonempty)
    {μ : ℕ → ℕ → ℚ} (hμnn : ∀ i j : ℕ, 0 ≤ μ i j)
    (hμ00 : μ 0 0 = 1)
    (hμtot : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j = s * t)
    {f g : ℕ} (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 →
      ¬ ((i = f ∧ j < g) ∨ (j = g ∧ i < f)
        ∨ (i = 0 ∧ j = 0)) → μ i j = 0)
    (hdigitT : ∀ (b β β' : ℕ), β < t → β' < t →
      (A.filter (fun x => prefD t g x.2 = b
          ∧ tagD t g x.2 = β)).card
        = (A.filter (fun x => prefD t g x.2 = b
            ∧ tagD t g x.2 = β')).card)
    (hprefS : ∀ x ∈ A, ∀ y ∈ A,
      prefD s f x.1 = prefD s f y.1)
    (hF : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ dp dq : ℕ,
      Depth71 s 2 dp (x - y).1 →
      Depth71 t 2 dq (x - y).2 →
      Fmu72b3 (s := s) (t := t) μ dp dq = 0)
    {ξ1 : ZMod (s ^ 2)} {ξ2 : ZMod (t ^ 2)}
    (hξ1 : addOrderOf ξ1 = s ^ f)
    (hξ2 : addOrderOf ξ2 = t ^ g) :
    ∑ x ∈ A, ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2) = 0 := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  haveI : NeZero (t ^ 2) := ⟨pow_ne_zero 2 ht.ne_zero⟩
  have hAne' := hAne
  obtain ⟨x0, hx0⟩ := hAne
  have htag_det : ∀ x ∈ A, ∀ y ∈ A,
      prefD t g x.2 = prefD t g y.2 →
      tagD s f x.1 = tagD s f y.1 :=
    tag_det_of_split_prefS72b3 hs ht hAne'
      hμnn hμ00 hμtot hf hg hsupport hdigitT hprefS hF
  have hexists : ∀ b : ℕ, ∃ α : ℕ, ∀ x ∈ A,
      prefD t g x.2 = b → tagD s f x.1 = α := by
    intro b
    rcases Classical.em (∃ x ∈ A, prefD t g x.2 = b) with h | h
    · obtain ⟨x1, hx1A, hx1b⟩ := h
      exact ⟨tagD s f x1.1, fun x hx hxb =>
        htag_det x hx x1 hx1A (hxb.trans hx1b.symm)⟩
    · exact ⟨0, fun x hx hxb =>
        absurd ⟨x, hx, hxb⟩ h⟩
  choose αOf hαOf using hexists
  obtain ⟨ωs, Cs, -, hχs⟩ := char_factor72b3 hs hf hξ1
  obtain ⟨ωt, Ct, hωt, hχt⟩ := char_factor72b3 ht hg hξ2
  have hχ : ∀ x ∈ A,
      ZMod.stdAddChar (x.1 * ξ1) * ZMod.stdAddChar (x.2 * ξ2)
        = (Cs (prefD s f x0.1)
            * ωs ^ (αOf (prefD t g x.2))
            * Ct (prefD t g x.2))
          * ωt ^ (tagD t g x.2) := by
    intro x hx
    rw [hχs x.1, hχt x.2, hprefS x hx x0 hx0,
      hαOf (prefD t g x.2) x hx rfl]
    ring
  exact fiber_apply73 ht hg αOf Cs Ct ωs ωt
    (prefD s f x0.1) hωt hdigitT hχ


/-! ## §E batch73 B 线续接：orientation 消费 + T1/T2 组装

B2 `orientation_of_mu_pos72B2` 的 q-lines/r-lines 计数等式
在此转成 filter 形；无对侧 mark 时 orientation 被迫单向；
T1（`false_of_only_fst72b3` + 镜像）、T2（split 核 + 镜像 +
extra shell 经 lines 平衡给混合零）组装成每 member profile：
sel 单点 `{f},{g}`、混合零、支持含于 selected 并集。
不新造 supply Prop，假设全是 `WeightedFamily45` 本体。 -/

open PaqBRC.SquareBatch72B2
open PaqBRC.SquareBatch72A1

/-- pref/tag 与 prefix 值等价（`a < s^(f-1)`、`α < s`）。 -/
theorem pref_tag_iff73 {s f : ℕ} (hs : s.Prime)
    (hf : f = 1 ∨ f = 2) {a α : ℕ}
    (ha : a < s ^ (f - 1)) (hα : α < s) (x : ZMod (s ^ 2)) :
    (prefD s f x = a ∧ tagD s f x = α)
      ↔ x.val % s ^ f = a + s ^ (f - 1) * α := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  rcases hf with rfl | rfl
  · have ha0 : a = 0 := by
      have : a < 1 := by simpa using ha
      omega
    subst ha0
    simp [prefD, tagD, lowD]
  · have ha' : a < s := by simpa using ha
    constructor
    · rintro ⟨hp, ht⟩
      have hlow : lowD s x = a := by simpa [prefD] using hp
      have hhigh : highD s x = α := by simpa [tagD] using ht
      have hval : x.val = a + s * α := by
        rw [val_eq_low_add x, hlow, hhigh]
      rw [hval, Nat.mod_eq_of_lt]
      · simp
      · calc a + s * α < s + s * α :=
            Nat.add_lt_add_right ha' _
          _ = s * (α + 1) := by ring
          _ ≤ s * s := Nat.mul_le_mul_left s (by omega)
          _ = s ^ 2 := (pow_two s).symm
    · intro h
      have hval : x.val = a + s * α := by
        have hlt : x.val < s ^ 2 := ZMod.val_lt x
        have h2 : x.val % s ^ 2 = x.val :=
          Nat.mod_eq_of_lt hlt
        rw [h2] at h
        simpa using h
      constructor
      · show prefD s 2 x = a
        simp only [prefD, show ¬ (2 = 1) by norm_num, if_false]
        unfold lowD
        rw [hval, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ha']
      · show tagD s 2 x = α
        simp only [tagD, show ¬ (2 = 1) by norm_num, if_false]
        unfold highD
        rw [hval, Nat.add_mul_div_left _ _ hs.pos,
          Nat.div_eq_of_lt ha', zero_add]

/-- q 侧 filter 计数 = B2 `cnt72B2`。 -/
theorem filter_card_eq_cnt73 (hq : q.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {f j a α β : ℕ} (hf : f = 1 ∨ f = 2)
    (ha : a < q ^ (f - 1)) (hα : α < q) (hβ : β < r ^ j)
    (hbound : a + q ^ (f - 1) * α < q ^ f) :
    (A.filter (fun x => prefD q f x.1 = a
        ∧ tagD q f x.1 = α ∧ x.2.val % r ^ j = β)).card
      = cnt72B2 A f j ⟨a + q ^ (f - 1) * α, hbound⟩
          ⟨β, hβ⟩ := by
  unfold cnt72B2
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp, ht, hβ'⟩
    exact ⟨hx, (pref_tag_iff73 hq hf ha hα x.1).mp ⟨hp, ht⟩,
      hβ'⟩
  · rintro ⟨hx, h1, h2⟩
    obtain ⟨hp, ht⟩ :=
      (pref_tag_iff73 hq hf ha hα x.1).mpr h1
    exact ⟨hx, hp, ht, h2⟩

/-- r 侧 filter 计数 = B2 `cnt72B2`。 -/
theorem filter_card_eq_cntR73 (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {i g b β α : ℕ} (hg : g = 1 ∨ g = 2)
    (hb : b < r ^ (g - 1)) (hβ : β < r) (hα : α < q ^ i)
    (hbound : b + r ^ (g - 1) * β < r ^ g) :
    (A.filter (fun x => prefD r g x.2 = b
        ∧ tagD r g x.2 = β ∧ x.1.val % q ^ i = α)).card
      = cnt72B2 A i g ⟨α, hα⟩
          ⟨b + r ^ (g - 1) * β, hbound⟩ := by
  unfold cnt72B2
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp, ht, hα'⟩
    exact ⟨hx, hα',
      (pref_tag_iff73 hr hg hb hβ x.2).mp ⟨hp, ht⟩⟩
  · rintro ⟨hx, h1, h2⟩
    obtain ⟨hp, ht⟩ :=
      (pref_tag_iff73 hr hg hb hβ x.2).mpr h2
    exact ⟨hx, hp, ht, h1⟩

/-- `cnt72B2` 只依赖指标与 Fin 值。 -/
theorem cnt_congr73 {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {i j i' j' : ℕ} (hi : i = i') (hj : j = j')
    {x : Fin (q ^ i)} {x' : Fin (q ^ i')}
    {y : Fin (r ^ j)} {y' : Fin (r ^ j')}
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    cnt72B2 A i j x y = cnt72B2 A i' j' x' y' := by
  subst hi; subst hj
  rw [Fin.ext hx, Fin.ext hy]

/-- **q-lines 平衡（filter 形）**：`μ f j > 0`、
`f,j ∈ {1,2}`、r 侧无 mark `j` ⇒ q tag 计数条件于
（q lower prefix, r prefix through `j`）常值。
r-lines 分支给 r 纯零即 mark `j`，矛盾。 -/
theorem qlines_of_mu_pos73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam)
    {f j : ℕ} (hf : f = 1 ∨ f = 2) (hj : j = 1 ∨ j = 2)
    (hmu : 0 < muB3 m f j)
    (hnomark : j ∉ sel65 (A.image embedH70) 1) :
    ∀ (a α α' β : ℕ), a < q ^ (f - 1) → α < q → α' < q →
      β < r ^ j →
      (A.filter (fun x => prefD q f x.1 = a
          ∧ tagD q f x.1 = α ∧ x.2.val % r ^ j = β)).card
        = (A.filter (fun x => prefD q f x.1 = a
            ∧ tagD q f x.1 = α' ∧ x.2.val % r ^ j = β)).card := by
  classical
  have hf1 : 1 ≤ f := by rcases hf with rfl | rfl <;> norm_num
  have hf2 : f ≤ 2 := by rcases hf with rfl | rfl <;> norm_num
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl <;> norm_num
  have hj2 : j ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
  rcases orientation_of_mu_pos72B2 hq hr hqr hFam hA
      hf1 hf2 hj1 hj2 hmu with hlines | hlines
  · intro a α α' β ha hα hα' hβ
    have hbound : ∀ γ : ℕ, γ < q →
        a + q ^ (f - 1) * γ < q ^ f := by
      intro γ hγ
      rcases hf with rfl | rfl
      · have ha0 : a = 0 := by
          have : a < 1 := by simpa using ha
          omega
        rw [ha0]
        simpa using hγ
      · have ha' : a < q := by simpa using ha
        simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        calc a + q * γ < q + q * γ :=
              Nat.add_lt_add_right ha' _
          _ = q * (γ + 1) := by ring
          _ ≤ q * q := Nat.mul_le_mul_left q (by omega)
          _ = q ^ 2 := (pow_two q).symm
    rw [filter_card_eq_cnt73 hq hf ha hα hβ (hbound α hα),
      filter_card_eq_cnt73 hq hf ha hα' hβ (hbound α' hα')]
    have hβdiv : β / r ^ (j - 1) < r := by
      apply Nat.div_lt_of_lt_mul
      calc β < r ^ j := hβ
        _ = r ^ (j - 1) * r := by
            rw [← pow_succ, Nat.sub_add_cancel hj1]
    have h := hlines ⟨a, ha⟩ ⟨α, hα⟩ ⟨α', hα'⟩
      ⟨β % r ^ (j - 1), Nat.mod_lt _ (pow_pos hr.pos _)⟩
      ⟨β / r ^ (j - 1), hβdiv⟩
    calc cnt72B2 A f j ⟨a + q ^ (f - 1) * α, hbound α hα⟩
            ⟨β, hβ⟩
        = cnt72B2 A (f - 1 + 1) (j - 1 + 1)
            (boxCoord72B2 hq.pos ⟨a, ha⟩ ⟨α, hα⟩)
            (boxCoord72B2 hr.pos
              ⟨β % r ^ (j - 1),
                Nat.mod_lt _ (pow_pos hr.pos _)⟩
              ⟨β / r ^ (j - 1), hβdiv⟩) :=
          cnt_congr73 (by omega) (by omega) rfl
            (Nat.mod_add_div β _).symm
      _ = cnt72B2 A (f - 1 + 1) (j - 1 + 1)
            (boxCoord72B2 hq.pos ⟨a, ha⟩ ⟨α', hα'⟩)
            (boxCoord72B2 hr.pos
              ⟨β % r ^ (j - 1),
                Nat.mod_lt _ (pow_pos hr.pos _)⟩
              ⟨β / r ^ (j - 1), hβdiv⟩) := h
      _ = cnt72B2 A f j ⟨a + q ^ (f - 1) * α', hbound α' hα'⟩
            ⟨β, hβ⟩ :=
          cnt_congr73 (by omega) (by omega) rfl
            (Nat.mod_add_div β _)
  · exfalso
    apply hnomark
    have hbal : ∀ (β : Fin (r ^ (j - 1))) (t t' : Fin r),
        ∑ a, cnt72B2 A (f - 1 + 1) (j - 1 + 1) a
            (boxCoord72B2 hr.pos β t)
          = ∑ a, cnt72B2 A (f - 1 + 1) (j - 1 + 1) a
              (boxCoord72B2 hr.pos β t') := by
      intro β t t'
      rw [sum_cnt_fst_box72B2 hq A (f - 1) (j - 1)
          (boxCoord72B2 hr.pos β t),
        sum_cnt_fst_box72B2 hq A (f - 1) (j - 1)
          (boxCoord72B2 hr.pos β t')]
      exact Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun s _ => hlines α s β t t'
    have hpure := pureZero_snd_of_balance72B2 hq hr hbal
    rw [show j - 1 + 1 = j from by omega] at hpure
    exact (pureZero_snd_iff72 hj1 hj2).mp hpure

/-- **r-lines 平衡（filter 形）**：对称。 -/
theorem rlines_of_mu_pos73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam)
    {i g : ℕ} (hi : i = 1 ∨ i = 2) (hg : g = 1 ∨ g = 2)
    (hmu : 0 < muB3 m i g)
    (hnomark : i ∉ sel65 (A.image embedH70) 0) :
    ∀ (b β β' α : ℕ), b < r ^ (g - 1) → β < r → β' < r →
      α < q ^ i →
      (A.filter (fun x => prefD r g x.2 = b
          ∧ tagD r g x.2 = β ∧ x.1.val % q ^ i = α)).card
        = (A.filter (fun x => prefD r g x.2 = b
            ∧ tagD r g x.2 = β' ∧ x.1.val % q ^ i = α)).card := by
  classical
  have hi1 : 1 ≤ i := by rcases hi with rfl | rfl <;> norm_num
  have hi2 : i ≤ 2 := by rcases hi with rfl | rfl <;> norm_num
  have hg1 : 1 ≤ g := by rcases hg with rfl | rfl <;> norm_num
  have hg2 : g ≤ 2 := by rcases hg with rfl | rfl <;> norm_num
  rcases orientation_of_mu_pos72B2 hq hr hqr hFam hA
      hi1 hi2 hg1 hg2 hmu with hlines | hlines
  · exfalso
    apply hnomark
    have hbal : ∀ (α : Fin (q ^ (i - 1))) (s s' : Fin q),
        ∑ b, cnt72B2 A (i - 1 + 1) (g - 1 + 1)
            (boxCoord72B2 hq.pos α s) b
          = ∑ b, cnt72B2 A (i - 1 + 1) (g - 1 + 1)
              (boxCoord72B2 hq.pos α s') b := by
      intro α s s'
      rw [sum_cnt_snd_box72B2 hr A (i - 1) (g - 1)
          (boxCoord72B2 hq.pos α s),
        sum_cnt_snd_box72B2 hr A (i - 1) (g - 1)
          (boxCoord72B2 hq.pos α s')]
      exact Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun t _ => hlines α s s' β t
    have hpure := pureZero_fst_of_balance72B2 hq hr hbal
    rw [show i - 1 + 1 = i from by omega] at hpure
    exact (pureZero_fst_iff72 hi1 hi2).mp hpure
  · intro b β β' α hb hβ hβ' hα
    have hbound : ∀ γ : ℕ, γ < r →
        b + r ^ (g - 1) * γ < r ^ g := by
      intro γ hγ
      rcases hg with rfl | rfl
      · have hb0 : b = 0 := by
          have : b < 1 := by simpa using hb
          omega
        rw [hb0]
        simpa using hγ
      · have hb' : b < r := by simpa using hb
        simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        calc b + r * γ < r + r * γ :=
              Nat.add_lt_add_right hb' _
          _ = r * (γ + 1) := by ring
          _ ≤ r * r := Nat.mul_le_mul_left r (by omega)
          _ = r ^ 2 := (pow_two r).symm
    rw [filter_card_eq_cntR73 hr hg hb hβ hα (hbound β hβ),
      filter_card_eq_cntR73 hr hg hb hβ' hα (hbound β' hβ')]
    have hαdiv : α / q ^ (i - 1) < q := by
      apply Nat.div_lt_of_lt_mul
      calc α < q ^ i := hα
        _ = q ^ (i - 1) * q := by
            rw [← pow_succ, Nat.sub_add_cancel hi1]
    have h := hlines ⟨α % q ^ (i - 1),
        Nat.mod_lt _ (pow_pos hq.pos _)⟩
      ⟨α / q ^ (i - 1), hαdiv⟩ ⟨b, hb⟩ ⟨β, hβ⟩ ⟨β', hβ'⟩
    calc cnt72B2 A i g ⟨α, hα⟩
            ⟨b + r ^ (g - 1) * β, hbound β hβ⟩
        = cnt72B2 A (i - 1 + 1) (g - 1 + 1)
            (boxCoord72B2 hq.pos ⟨α % q ^ (i - 1),
              Nat.mod_lt _ (pow_pos hq.pos _)⟩
              ⟨α / q ^ (i - 1), hαdiv⟩)
            (boxCoord72B2 hr.pos ⟨b, hb⟩ ⟨β, hβ⟩) :=
          cnt_congr73 (by omega) (by omega)
            (Nat.mod_add_div α _).symm rfl
      _ = cnt72B2 A (i - 1 + 1) (g - 1 + 1)
            (boxCoord72B2 hq.pos ⟨α % q ^ (i - 1),
              Nat.mod_lt _ (pow_pos hq.pos _)⟩
              ⟨α / q ^ (i - 1), hαdiv⟩)
            (boxCoord72B2 hr.pos ⟨b, hb⟩ ⟨β', hβ'⟩) := h
      _ = cnt72B2 A i g ⟨α, hα⟩
            ⟨b + r ^ (g - 1) * β', hbound β' hβ'⟩ :=
          cnt_congr73 (by omega) (by omega)
            (Nat.mod_add_div α _) rfl

/-- 字符只依赖 prefix through 阶：阶 `r^g` 频率在 `x`
处的值由 `x.val % r^j`（`j ≥ g`）决定。 -/
theorem stdAddChar_eq_of_mod73 {s g j : ℕ} [NeZero (s ^ 2)]
    (hs : s.Prime)
    (hgj : g ≤ j) {ξ : ZMod (s ^ 2)}
    (hξ : addOrderOf ξ = s ^ g) (x : ZMod (s ^ 2)) :
    ZMod.stdAddChar (x * ξ)
      = ZMod.stdAddChar
          (((x.val % s ^ j : ℕ) : ZMod (s ^ 2)) * ξ) := by
  haveI : NeZero (s ^ 2) := ⟨pow_ne_zero 2 hs.ne_zero⟩
  have h0 : ((s ^ g : ℕ) : ZMod (s ^ 2)) * ξ = 0 := by
    have h := addOrderOf_nsmul_eq_zero ξ
    rw [hξ, nsmul_eq_mul] at h
    exact h
  have hx : x = ((x.val % s ^ j : ℕ) : ZMod (s ^ 2))
      + ((s ^ j * (x.val / s ^ j) : ℕ) : ZMod (s ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [← Nat.cast_add, Nat.mod_add_div]
  conv_lhs => rw [hx]
  rw [add_mul, AddChar.map_add_eq_mul]
  have hterm : ((s ^ j * (x.val / s ^ j) : ℕ) : ZMod (s ^ 2))
      * ξ = 0 := by
    have hpow : (s : ZMod (s ^ 2)) ^ j
        = (s : ZMod (s ^ 2)) ^ (j - g)
          * (s : ZMod (s ^ 2)) ^ g := by
      rw [← pow_add, Nat.sub_add_cancel hgj]
    have heq : ((s ^ j * (x.val / s ^ j) : ℕ) : ZMod (s ^ 2))
        * ξ
        = ((s ^ (j - g) * (x.val / s ^ j) : ℕ) : ZMod (s ^ 2))
          * (((s ^ g : ℕ) : ZMod (s ^ 2)) * ξ) := by
      have e1 : ((s ^ j * (x.val / s ^ j) : ℕ) : ZMod (s ^ 2))
          * ξ = (s : ZMod (s ^ 2)) ^ j
            * ((x.val / s ^ j : ℕ) : ZMod (s ^ 2)) * ξ := by
        push_cast
        ring
      rw [e1, hpow]
      push_cast
      ring
    rw [heq, h0, mul_zero]
  rw [hterm, AddChar.map_zero_eq_one, mul_one]

/-- **q-lines 平衡 ⇒ 混合零**：q tag 计数条件于
（q lower prefix, r prefix through `j ≥ g`）常值 ⇒
一切阶 `(q^f, r^g)` 混合频率消失（fiber 求和）。 -/
theorem mixed_zero_of_qlines73 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {f g j : ℕ} (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hgj : g ≤ j)
    (hbal : ∀ (a α α' β : ℕ), a < q ^ (f - 1) → α < q →
      α' < q → β < r ^ j →
      (A.filter (fun x => prefD q f x.1 = a
          ∧ tagD q f x.1 = α ∧ x.2.val % r ^ j = β)).card
        = (A.filter (fun x => prefD q f x.1 = a
            ∧ tagD q f x.1 = α' ∧ x.2.val % r ^ j = β)).card)
    {ξ1 : ZMod (q ^ 2)} {ξ2 : ZMod (r ^ 2)}
    (hξ1 : addOrderOf ξ1 = q ^ f)
    (hξ2 : addOrderOf ξ2 = r ^ g) :
    ∑ x ∈ A, ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2) = 0 := by
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  obtain ⟨ω, Cq, hω, hχq⟩ := char_factor72b3 hq hf hξ1
  have hδ : ∀ x ∈ A, tagD q f x.1 < q :=
    fun x _ => tagD_lt hq.pos hf x.1
  have hcnt : ∀ (k : Fin (q ^ (f - 1)) × Fin (r ^ j))
      (d d' : ℕ), d < q → d' < q →
      (A.filter (fun x => (⟨prefD q f x.1,
            prefD_lt hq.pos hf x.1⟩,
          ⟨x.2.val % r ^ j,
            Nat.mod_lt _ (pow_pos hr.pos j)⟩) = k
          ∧ tagD q f x.1 = d)).card
        = (A.filter (fun x => (⟨prefD q f x.1,
            prefD_lt hq.pos hf x.1⟩,
          ⟨x.2.val % r ^ j,
            Nat.mod_lt _ (pow_pos hr.pos j)⟩) = k
          ∧ tagD q f x.1 = d')).card := by
    intro k d d' hd hd'
    have hfilter : ∀ d : ℕ,
        A.filter (fun x => (⟨prefD q f x.1,
              prefD_lt hq.pos hf x.1⟩,
            ⟨x.2.val % r ^ j,
              Nat.mod_lt _ (pow_pos hr.pos j)⟩) = k
            ∧ tagD q f x.1 = d)
          = A.filter (fun x => prefD q f x.1 = k.1.val
              ∧ tagD q f x.1 = d
              ∧ x.2.val % r ^ j = k.2.val) := by
      intro d
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h1, h2⟩
        exact ⟨hx, congrArg Fin.val (congrArg Prod.fst h1), h2,
          congrArg Fin.val (congrArg Prod.snd h1)⟩
      · rintro ⟨hx, h1, h2, h3⟩
        exact ⟨hx, Prod.ext (Fin.ext h1) (Fin.ext h3), h2⟩
    rw [hfilter d, hfilter d']
    exact hbal k.1.val d d' k.2.val k.1.isLt hd hd' k.2.isLt
  have hχ : ∀ x ∈ A,
      ZMod.stdAddChar (x.1 * ξ1) * ZMod.stdAddChar (x.2 * ξ2)
        = (Cq (prefD q f x.1) * ZMod.stdAddChar
            (((x.2.val % r ^ j : ℕ) : ZMod (r ^ 2)) * ξ2))
          * ω ^ (tagD q f x.1) := by
    intro x _
    rw [hχq x.1, stdAddChar_eq_of_mod73 hr hgj hξ2 x.2]
    ring
  exact @sum_eq_zero_of_fiber_const72b3 _
    (Fin (q ^ (f - 1)) × Fin (r ^ j)) _ _ A
    (fun x => (⟨prefD q f x.1, prefD_lt hq.pos hf x.1⟩,
      ⟨x.2.val % r ^ j, Nat.mod_lt _ (pow_pos hr.pos j)⟩))
    (fun x => tagD q f x.1) q hq.pos hδ hcnt
    (fun x => ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2))
    (fun k : Fin (q ^ (f - 1)) × Fin (r ^ j) =>
      Cq k.1.val * ZMod.stdAddChar
        (((k.2.val : ℕ) : ZMod (r ^ 2)) * ξ2))
    ω (hω.geom_sum_eq_zero hq.one_lt) hχ

/-- **r-lines 平衡 ⇒ 混合零**：对称。 -/
theorem mixed_zero_of_rlines73 (hq : q.Prime) (hr : r.Prime)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    {f g i : ℕ} (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hfi : f ≤ i)
    (hbal : ∀ (b β β' α : ℕ), b < r ^ (g - 1) → β < r →
      β' < r → α < q ^ i →
      (A.filter (fun x => prefD r g x.2 = b
          ∧ tagD r g x.2 = β ∧ x.1.val % q ^ i = α)).card
        = (A.filter (fun x => prefD r g x.2 = b
            ∧ tagD r g x.2 = β' ∧ x.1.val % q ^ i = α)).card)
    {ξ1 : ZMod (q ^ 2)} {ξ2 : ZMod (r ^ 2)}
    (hξ1 : addOrderOf ξ1 = q ^ f)
    (hξ2 : addOrderOf ξ2 = r ^ g) :
    ∑ x ∈ A, ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2) = 0 := by
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  obtain ⟨ω, Cr, hω, hχr⟩ := char_factor72b3 hr hg hξ2
  have hδ : ∀ x ∈ A, tagD r g x.2 < r :=
    fun x _ => tagD_lt hr.pos hg x.2
  have hcnt : ∀ (k : Fin (r ^ (g - 1)) × Fin (q ^ i))
      (d d' : ℕ), d < r → d' < r →
      (A.filter (fun x => (⟨prefD r g x.2,
            prefD_lt hr.pos hg x.2⟩,
          ⟨x.1.val % q ^ i,
            Nat.mod_lt _ (pow_pos hq.pos i)⟩) = k
          ∧ tagD r g x.2 = d)).card
        = (A.filter (fun x => (⟨prefD r g x.2,
            prefD_lt hr.pos hg x.2⟩,
          ⟨x.1.val % q ^ i,
            Nat.mod_lt _ (pow_pos hq.pos i)⟩) = k
          ∧ tagD r g x.2 = d')).card := by
    intro k d d' hd hd'
    have hfilter : ∀ d : ℕ,
        A.filter (fun x => (⟨prefD r g x.2,
              prefD_lt hr.pos hg x.2⟩,
            ⟨x.1.val % q ^ i,
              Nat.mod_lt _ (pow_pos hq.pos i)⟩) = k
            ∧ tagD r g x.2 = d)
          = A.filter (fun x => prefD r g x.2 = k.1.val
              ∧ tagD r g x.2 = d
              ∧ x.1.val % q ^ i = k.2.val) := by
      intro d
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h1, h2⟩
        exact ⟨hx, congrArg Fin.val (congrArg Prod.fst h1), h2,
          congrArg Fin.val (congrArg Prod.snd h1)⟩
      · rintro ⟨hx, h1, h2, h3⟩
        exact ⟨hx, Prod.ext (Fin.ext h1) (Fin.ext h3), h2⟩
    rw [hfilter d, hfilter d']
    exact hbal k.1.val d d' k.2.val k.1.isLt hd hd' k.2.isLt
  have hχ : ∀ x ∈ A,
      ZMod.stdAddChar (x.1 * ξ1) * ZMod.stdAddChar (x.2 * ξ2)
        = (Cr (prefD r g x.2) * ZMod.stdAddChar
            (((x.1.val % q ^ i : ℕ) : ZMod (q ^ 2)) * ξ1))
          * ω ^ (tagD r g x.2) := by
    intro x _
    rw [hχr x.2, stdAddChar_eq_of_mod73 hq hfi hξ1 x.1]
    ring
  exact @sum_eq_zero_of_fiber_const72b3 _
    (Fin (r ^ (g - 1)) × Fin (q ^ i)) _ _ A
    (fun x => (⟨prefD r g x.2, prefD_lt hr.pos hg x.2⟩,
      ⟨x.1.val % q ^ i, Nat.mod_lt _ (pow_pos hq.pos i)⟩))
    (fun x => tagD r g x.2) r hr.pos hδ hcnt
    (fun x => ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2))
    (fun k : Fin (r ^ (g - 1)) × Fin (q ^ i) =>
      Cr k.1.val * ZMod.stdAddChar
        (((k.2.val : ℕ) : ZMod (q ^ 2)) * ξ1))
    ω (hω.geom_sum_eq_zero hr.one_lt) hχ

/-- swap filter 计数。 -/
theorem filter_swap_card73 {s t : ℕ}
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    {P : ZMod (t ^ 2) × ZMod (s ^ 2) → Prop} [DecidablePred P] :
    ((A.image Prod.swap).filter P).card
      = (A.filter (fun x => P x.swap)).card := by
  classical
  have h : (A.image Prod.swap).filter P
      = (A.filter (fun x => P x.swap)).image Prod.swap := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hP⟩
      exact ⟨x, ⟨hx, hP⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hP⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hP⟩
  rw [h, Finset.card_image_of_injective]
  intro x y hxy
  exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)

/-- `Fmu72b3` swap。 -/
theorem Fmu_swap73 {s t : ℕ} (μ : ℕ → ℕ → ℚ) (dp dq : ℕ) :
    Fmu72b3 (s := t) (t := s) (fun i j => μ j i) dp dq
      = Fmu72b3 (s := s) (t := t) μ dq dp := by
  unfold Fmu72b3
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- **§2 one-sided 核镜像**：只有 r 侧 mark 不可能
（swap 消费 `false_of_only_fst72b3`）。 -/
theorem false_of_only_snd73 {s t : ℕ}
    (hs : s.Prime) (ht : t.Prime)
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    (hcard : A.card = s * t)
    {μ : ℕ → ℕ → ℚ} (hμnn : ∀ i j : ℕ, 0 ≤ μ i j)
    (hμ00 : μ 0 0 = 1)
    (hμtot : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j = s * t)
    {g : ℕ} (hg : g = 1 ∨ g = 2)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 → j ≠ g →
      ¬ (i = 0 ∧ j = 0) → μ i j = 0)
    (hdigit : ∀ (b β β' : ℕ), β < t → β' < t →
      (A.filter (fun x => prefD t g x.2 = b
          ∧ tagD t g x.2 = β)).card
        = (A.filter (fun x => prefD t g x.2 = b
            ∧ tagD t g x.2 = β')).card)
    (horient : 0 < μ 2 g → ∀ (b β β' α : ℕ),
      b < t ^ (g - 1) → β < t → β' < t → α < s ^ 2 →
      (A.filter (fun x => prefD t g x.2 = b
          ∧ tagD t g x.2 = β
          ∧ x.1.val % s ^ 2 = α)).card
        = (A.filter (fun x => prefD t g x.2 = b
            ∧ tagD t g x.2 = β'
            ∧ x.1.val % s ^ 2 = α)).card)
    (hF : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ dp dq : ℕ,
      Depth71 s 2 dp (x - y).1 →
      Depth71 t 2 dq (x - y).2 →
      Fmu72b3 (s := s) (t := t) μ dp dq = 0) :
    False := by
  apply false_of_only_fst72b3 ht hs
    (A := A.image Prod.swap) (μ := fun i j => μ j i) (f := g)
  · rw [Finset.card_image_of_injective _ (fun x y hxy =>
      Prod.ext (congrArg Prod.snd hxy)
        (congrArg Prod.fst hxy)), hcard, mul_comm]
  · intro i j; exact hμnn j i
  · exact hμ00
  · rw [Finset.sum_comm]
    exact hμtot.trans (mul_comm _ _)
  · exact hg
  · intro i j hi hj hij hne
    exact hsupport j i hj hi hij (fun h => hne ⟨h.2, h.1⟩)
  · intro b β β' hβ hβ'
    rw [filter_swap_card73, filter_swap_card73]
    exact hdigit b β β' hβ hβ'
  · intro hpos b β β' α hb hβ hβ' hα
    rw [filter_swap_card73, filter_swap_card73]
    exact horient hpos b β β' α hb hβ hβ' hα
  · intro x hx y hy hne dp dq hdp hdq
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
    have hne0 : x0 ≠ y0 := fun h => hne (by rw [h])
    rw [Fmu_swap73]
    exact hF x0 hx0 y0 hy0 hne0 dq dp hdq hdp

/-- **§3 split 核镜像**（t-pref 全同情形）。 -/
theorem mixed_zero_of_split_prefT73 {s t : ℕ}
    [NeZero (s ^ 2)] [NeZero (t ^ 2)]
    (hs : s.Prime) (ht : t.Prime)
    {A : Finset (ZMod (s ^ 2) × ZMod (t ^ 2))}
    (hAne : A.Nonempty)
    {μ : ℕ → ℕ → ℚ} (hμnn : ∀ i j : ℕ, 0 ≤ μ i j)
    (hμ00 : μ 0 0 = 1)
    (hμtot : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      μ i j = s * t)
    {f g : ℕ} (hf : f = 1 ∨ f = 2) (hg : g = 1 ∨ g = 2)
    (hsupport : ∀ i j : ℕ, i < 3 → j < 3 →
      ¬ ((i = f ∧ j < g) ∨ (j = g ∧ i < f)
        ∨ (i = 0 ∧ j = 0)) → μ i j = 0)
    (hdigitS : ∀ (a α α' : ℕ), α < s → α' < s →
      (A.filter (fun x => prefD s f x.1 = a
          ∧ tagD s f x.1 = α)).card
        = (A.filter (fun x => prefD s f x.1 = a
            ∧ tagD s f x.1 = α')).card)
    (hprefT : ∀ x ∈ A, ∀ y ∈ A,
      prefD t g x.2 = prefD t g y.2)
    (hF : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ dp dq : ℕ,
      Depth71 s 2 dp (x - y).1 →
      Depth71 t 2 dq (x - y).2 →
      Fmu72b3 (s := s) (t := t) μ dp dq = 0)
    {ξ1 : ZMod (s ^ 2)} {ξ2 : ZMod (t ^ 2)}
    (hξ1 : addOrderOf ξ1 = s ^ f)
    (hξ2 : addOrderOf ξ2 = t ^ g) :
    ∑ x ∈ A, ZMod.stdAddChar (x.1 * ξ1)
      * ZMod.stdAddChar (x.2 * ξ2) = 0 := by
  have hswap := mixed_zero_of_split_prefS72b3 ht hs
    (A := A.image Prod.swap) (μ := fun i j => μ j i)
    (f := g) (g := f) (ξ1 := ξ2) (ξ2 := ξ1)
    (hAne.image _)
    (fun i j => hμnn j i) hμ00
    (by rw [Finset.sum_comm]
        exact hμtot.trans (mul_comm _ _))
    hg hf
    (fun i j hi hj hne => hsupport j i hj hi
      (fun h => hne (by tauto)))
    (fun b β β' hβ hβ' => by
      rw [filter_swap_card73, filter_swap_card73]
      exact hdigitS b β β' hβ hβ')
    (fun x hx y hy => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      exact hprefT x0 hx0 y0 hy0)
    (fun x hx y hy hne dp dq hdp hdq => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      have hne0 : x0 ≠ y0 := fun h => hne (by rw [h])
      rw [Fmu_swap73]
      exact hF x0 hx0 y0 hy0 hne0 dq dp hdq hdp)
    hξ2 hξ1
  rw [Finset.sum_image (fun x _ y _ hxy =>
    Prod.ext (congrArg Prod.snd hxy)
      (congrArg Prod.fst hxy))] at hswap
  rw [← hswap]
  exact Finset.sum_congr rfl fun x _ => by
    show ZMod.stdAddChar (x.1 * ξ1)
        * ZMod.stdAddChar (x.2 * ξ2)
      = ZMod.stdAddChar (x.swap.1 * ξ2)
        * ZMod.stdAddChar (x.swap.2 * ξ1)
    exact mul_comm _ _

/-- sel 单点：mark + 基数 `q*r` ⇒ sel = 单点。 -/
theorem sel_eq_singleton_fst73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card = q * r) {f : ℕ}
    (hf : f ∈ sel65 (A.image embedH70) 0) :
    sel65 (A.image embedH70) 0 = {f} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hf, fun x hx => ?_⟩
  by_contra hne
  have hsub : ({f, x} : Finset ℕ)
      ⊆ sel65 (A.image embedH70) 0 :=
    Finset.insert_subset hf (Finset.singleton_subset_iff.mpr hx)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (Ne.symm hne)] at hle
  have h1 := sel_card_le_one_fst72B2 hq hr hqr hcard
  omega

theorem sel_eq_singleton_snd73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hcard : A.card = q * r) {g : ℕ}
    (hg : g ∈ sel65 (A.image embedH70) 1) :
    sel65 (A.image embedH70) 1 = {g} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hg, fun x hx => ?_⟩
  by_contra hne
  have hsub : ({g, x} : Finset ℕ)
      ⊆ sel65 (A.image embedH70) 1 :=
    Finset.insert_subset hg (Finset.singleton_subset_iff.mpr hx)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (Ne.symm hne)] at hle
  have h1 := sel_card_le_one_snd72B2 hq hr hqr hcard
  omega

set_option maxHeartbeats 800000 in
/-- **每 member profile（T1+T2 组装，batch73）**：
`WeightedFamily45 m (q*r) Fam` 的每 member 有
`f,g ∈ {1,2}` 使 sel 单点 `{f},{g}`、基数 `q*r`、
一切阶 `(q^f,r^g)` 混合频率 `fourierH70` 消失、
支持 shell 含于 selected 并集。纸面 §2/§3 + §1。
结论形与 B4 `h45_assembly72` 的 `hmem` 逐项对齐。 -/
theorem member_profile73 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam) :
    ∃ f g : ℕ, (f = 1 ∨ f = 2) ∧ (g = 1 ∨ g = 2)
      ∧ A.card = q * r
      ∧ sel65 (A.image embedH70) 0 = {f}
      ∧ sel65 (A.image embedH70) 1 = {g}
      ∧ (∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
          addOrderOf ξ.1 = q ^ f → addOrderOf ξ.2 = r ^ g →
          fourierH70 A ξ = 0)
      ∧ (∀ i j : ℕ, i ≤ 2 → j ≤ 2 → (i, j) ≠ (0, 0) →
          mu71 (p := q) (q := r) (a := 2) (c := 2)
              (radial71 m) i j = 0 ∨ i = f ∨ j = g) := by
  classical
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  haveI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have hcard : A.card = q * r := (hFam.2.2.2 A hA).1
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.mul_pos hq.pos hr.pos
  have hμnn : ∀ i j : ℕ, 0 ≤ muB3 m i j :=
    fun i j => muB3_nonneg hFam.1 i j
  have hμ00 : muB3 m 0 0 = 1 := muB3_zero_zero hFam.2.1
  have hμtot : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      muB3 m i j = q * r := by
    apply muB3_total hq hr
    have h := hFam.2.2.1
    push_cast at h ⊢
    exact h
  have hcop : Nat.Coprime (q ^ 2) (r ^ 2) :=
    coprime_sq72B2 hq hr hqr
  have hF : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ dp dq : ℕ,
      Depth71 q 2 dp (x - y).1 →
      Depth71 r 2 dq (x - y).2 →
      Fmu72b3 (s := q) (t := r) (muB3 m) dp dq = 0 := by
    intro x hx y hy hne dp dq hdp hdq
    have h1 : Fmu72b3 (s := q) (t := r) (muB3 m) dp dq
        = F71 (p := q) (q := r) (a := 2) (c := 2) m dp dq := by
      rw [F71_expand72b3]
      rfl
    rw [h1]
    exact F71_eq_zero_of_diff hq hr hcop
      (weightedFamily45_iff71.mpr hFam) hA hx hy hne hdp hdq
  -- §1：正 shell ⇒ 一侧纯 mark
  have hshell : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 →
      ¬ (i = 0 ∧ j = 0) → 0 < muB3 m i j →
      (i ≠ 0 ∧ i ∈ sel65 (A.image embedH70) 0)
        ∨ (j ≠ 0 ∧ j ∈ sel65 (A.image embedH70) 1) :=
    fun i j hi hj hne hpos =>
      pure_mark_of_mu_pos72B2 hq hr hqr hFam hA hi hj hpos hne
  -- 存在非 origin 正 shell
  have hexists : ∃ i j : ℕ, i ≤ 2 ∧ j ≤ 2
      ∧ ¬ (i = 0 ∧ j = 0) ∧ 0 < muB3 m i j := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 →
        ¬ (i = 0 ∧ j = 0) → muB3 m i j = 0 := by
      intro i j hi hj hne
      exact le_antisymm (hcon i j hi hj
          (fun hi0 hj0 => hne ⟨hi0, hj0⟩))
        (hμnn i j)
    have htot1 : (∑ i ∈ Finset.range 3,
        ∑ j ∈ Finset.range 3, muB3 m i j) = 1 := by
      simp only [Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, add_zero]
      rw [hμ00,
        hzero 0 1 (by norm_num) (by norm_num) (by norm_num),
        hzero 0 2 (by norm_num) (by norm_num) (by norm_num),
        hzero 1 0 (by norm_num) (by norm_num) (by norm_num),
        hzero 1 1 (by norm_num) (by norm_num) (by norm_num),
        hzero 1 2 (by norm_num) (by norm_num) (by norm_num),
        hzero 2 0 (by norm_num) (by norm_num) (by norm_num),
        hzero 2 1 (by norm_num) (by norm_num) (by norm_num),
        hzero 2 2 (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    rw [hμtot] at htot1
    have hqr4 : (4 : ℚ) ≤ q * r := by
      have h1 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
      have h2 : (2 : ℚ) ≤ r := by exact_mod_cast hr.two_le
      nlinarith
    linarith
  obtain ⟨i0, j0, hi0, hj0, hne0, hpos0⟩ := hexists
  by_cases hQ : ∃ f : ℕ, (f = 1 ∨ f = 2) ∧ markQ A f
  · by_cases hR : ∃ g : ℕ, (g = 1 ∨ g = 2) ∧ markR A g
    · -- T1 完成；T2
      obtain ⟨f, hf, hfmark⟩ := hQ
      obtain ⟨g, hg, hgmark⟩ := hR
      have hf1 : 1 ≤ f := by rcases hf with rfl | rfl <;> norm_num
      have hf2 : f ≤ 2 := by rcases hf with rfl | rfl <;> norm_num
      have hg1 : 1 ≤ g := by rcases hg with rfl | rfl <;> norm_num
      have hg2 : g ≤ 2 := by rcases hg with rfl | rfl <;> norm_num
      have hsel0 : sel65 (A.image embedH70) 0 = {f} :=
        sel_eq_singleton_fst73 hq hr hqr hcard hfmark
      have hsel1 : sel65 (A.image embedH70) 1 = {g} :=
        sel_eq_singleton_snd73 hq hr hqr hcard hgmark
      have hdigitQ : ∀ (a α α' : ℕ), α < q → α' < q →
          (A.filter (fun x => prefD q f x.1 = a
              ∧ tagD q f x.1 = α)).card
            = (A.filter (fun x => prefD q f x.1 = a
                ∧ tagD q f x.1 = α')).card := by
        intro a α α' hα hα'
        rw [← cntQ_zero_eq_filter72b3, ← cntQ_zero_eq_filter72b3]
        exact cntQ_const_of_markQ72b3 hq hf hfmark a α α' hα hα'
      have hdigitR : ∀ (b β β' : ℕ), β < r → β' < r →
          (A.filter (fun x => prefD r g x.2 = b
              ∧ tagD r g x.2 = β)).card
            = (A.filter (fun x => prefD r g x.2 = b
                ∧ tagD r g x.2 = β')).card := by
        intro b β β' hβ hβ'
        rw [← cntR_zero_eq_filter72b3, ← cntR_zero_eq_filter72b3]
        exact cntR_const_of_markR72b3 hr hg hgmark b β β' hβ hβ'
      have hmixed : ∀ ξ : ZMod (q ^ 2) × ZMod (r ^ 2),
          addOrderOf ξ.1 = q ^ f → addOrderOf ξ.2 = r ^ g →
          fourierH70 A ξ = 0 := by
        intro ξ hξ1 hξ2
        by_cases hμfg : 0 < muB3 m f g
        · exact fourierH70_eq_zero_of_mu_pos72B2 hq hr hqr
            hFam hA hf2 hg2 hμfg (by omega) hξ1 hξ2
        · have hμfg0 : muB3 m f g = 0 :=
            le_antisymm (le_of_not_gt hμfg) (hμnn f g)
          -- fourierH70 展开形
          have hfourier : fourierH70 A ξ
              = ∑ x ∈ A, ZMod.stdAddChar (x.1 * ξ.1)
                  * ZMod.stdAddChar (x.2 * ξ.2) := rfl
          rw [hfourier]
          by_cases hexQ : ∃ h : ℕ, g < h ∧ (h = 1 ∨ h = 2)
              ∧ 0 < muB3 m f h
          · obtain ⟨h, hgh, hh, hpos⟩ := hexQ
            have hnomark : h ∉ sel65 (A.image embedH70) 1 := by
              rw [hsel1]
              simp only [Finset.mem_singleton]
              omega
            exact mixed_zero_of_qlines73 hq hr hf hg
              (le_of_lt hgh)
              (qlines_of_mu_pos73 hq hr hqr hFam hA hf hh
                hpos hnomark)
              hξ1 hξ2
          · by_cases hexR : ∃ k : ℕ, f < k ∧ (k = 1 ∨ k = 2)
                ∧ 0 < muB3 m k g
            · obtain ⟨k, hfk, hk, hpos⟩ := hexR
              have hnomark : k ∉ sel65 (A.image embedH70) 0 := by
                rw [hsel0]
                simp only [Finset.mem_singleton]
                omega
              exact mixed_zero_of_rlines73 hq hr hf hg
                (le_of_lt hfk)
                (rlines_of_mu_pos73 hq hr hqr hFam hA hk hg
                  hpos hnomark)
                hξ1 hξ2
            · -- Q/R split
              have hsupport : ∀ i j : ℕ, i < 3 → j < 3 →
                  ¬ ((i = f ∧ j < g) ∨ (j = g ∧ i < f)
                    ∨ (i = 0 ∧ j = 0)) → muB3 m i j = 0 := by
                intro i j hi hj hne
                by_contra hne0
                have hpos : 0 < muB3 m i j :=
                  lt_of_le_of_ne (hμnn i j) (Ne.symm hne0)
                rcases hshell i j (by omega) (by omega)
                    (fun h => hne (Or.inr (Or.inr h))) hpos
                    with ⟨-, himem⟩ | ⟨-, hjmem⟩
                · rw [hsel0, Finset.mem_singleton] at himem
                  subst himem
                  apply hne
                  by_cases hjg : j < g
                  · exact Or.inl ⟨rfl, hjg⟩
                  · by_cases hjeq : j = g
                    · subst hjeq
                      rw [hμfg0] at hpos
                      exact absurd hpos (lt_irrefl 0)
                    · exfalso
                      apply hexQ
                      exact ⟨j, by omega,
                        by omega, hpos⟩
                · rw [hsel1, Finset.mem_singleton] at hjmem
                  subst hjmem
                  apply hne
                  by_cases hif : i < f
                  · exact Or.inr (Or.inl ⟨rfl, hif⟩)
                  · by_cases hieq : i = f
                    · subst hieq
                      rw [hμfg0] at hpos
                      exact absurd hpos (lt_irrefl 0)
                    · exfalso
                      apply hexR
                      exact ⟨i, by omega,
                        by omega, hpos⟩
              rcases pref_const_or72b3 hq hr hAne hμ00 hf hg
                  hsupport hF with hprefS | hprefT
              · exact mixed_zero_of_split_prefS72b3 hq hr hAne
                  hμnn hμ00 hμtot hf hg hsupport hdigitR hprefS
                  hF hξ1 hξ2
              · exact mixed_zero_of_split_prefT73 hq hr hAne
                  hμnn hμ00 hμtot hf hg hsupport hdigitQ hprefT
                  hF hξ1 hξ2
      refine ⟨f, g, hf, hg, hcard, hsel0, hsel1, hmixed, ?_⟩
      intro i j hi hj hne
      by_cases hpos : 0 < muB3 m i j
      · rcases hshell i j hi hj
            (fun h => hne (Prod.ext h.1 h.2)) hpos
            with ⟨-, himem⟩ | ⟨-, hjmem⟩
        · rw [hsel0, Finset.mem_singleton] at himem
          exact Or.inr (Or.inl himem)
        · rw [hsel1, Finset.mem_singleton] at hjmem
          exact Or.inr (Or.inr hjmem)
      · left
        exact le_antisymm (le_of_not_gt hpos) (hμnn i j)
    · -- 只有 q mark：T1 矛盾
      exfalso
      obtain ⟨f, hf, hfmark⟩ := hQ
      have hf1 : 1 ≤ f := by rcases hf with rfl | rfl <;> norm_num
      have hf2 : f ≤ 2 := by rcases hf with rfl | rfl <;> norm_num
      have hsel0 : sel65 (A.image embedH70) 0 = {f} :=
        sel_eq_singleton_fst73 hq hr hqr hcard hfmark
      have hnomarkR : ∀ j : ℕ, (j = 1 ∨ j = 2) →
          j ∉ sel65 (A.image embedH70) 1 := by
        intro j hj hjmem
        exact hR ⟨j, hj, hjmem⟩
      have hsupport : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ f →
          ¬ (i = 0 ∧ j = 0) → muB3 m i j = 0 := by
        intro i j hi hj hif hne
        by_contra hne0
        have hpos : 0 < muB3 m i j :=
          lt_of_le_of_ne (hμnn i j) (Ne.symm hne0)
        rcases hshell i j (by omega) (by omega) hne hpos
            with ⟨-, himem⟩ | ⟨hj0, hjmem⟩
        · rw [hsel0, Finset.mem_singleton] at himem
          exact hif himem
        · exact hnomarkR j (by omega) hjmem
      have hdigit : ∀ (a α α' : ℕ), α < q → α' < q →
          (A.filter (fun x => prefD q f x.1 = a
              ∧ tagD q f x.1 = α)).card
            = (A.filter (fun x => prefD q f x.1 = a
                ∧ tagD q f x.1 = α')).card := by
        intro a α α' hα hα'
        rw [← cntQ_zero_eq_filter72b3, ← cntQ_zero_eq_filter72b3]
        exact cntQ_const_of_markQ72b3 hq hf hfmark a α α' hα hα'
      exact false_of_only_fst72b3 hq hr hcard hμnn hμ00 hμtot
        hf hsupport hdigit
        (fun hpos a α α' β ha hα hα' hβ =>
          qlines_of_mu_pos73 hq hr hqr hFam hA hf
            (Or.inr rfl) hpos
            (hnomarkR 2 (Or.inr rfl)) a α α' β ha hα hα' hβ)
        hF
  · by_cases hR : ∃ g : ℕ, (g = 1 ∨ g = 2) ∧ markR A g
    · -- 只有 r mark：T1 镜像矛盾
      exfalso
      obtain ⟨g, hg, hgmark⟩ := hR
      have hg1 : 1 ≤ g := by rcases hg with rfl | rfl <;> norm_num
      have hg2 : g ≤ 2 := by rcases hg with rfl | rfl <;> norm_num
      have hsel1 : sel65 (A.image embedH70) 1 = {g} :=
        sel_eq_singleton_snd73 hq hr hqr hcard hgmark
      have hnomarkQ : ∀ i : ℕ, (i = 1 ∨ i = 2) →
          i ∉ sel65 (A.image embedH70) 0 := by
        intro i hi himem
        exact hQ ⟨i, hi, himem⟩
      have hsupport : ∀ i j : ℕ, i < 3 → j < 3 → j ≠ g →
          ¬ (i = 0 ∧ j = 0) → muB3 m i j = 0 := by
        intro i j hi hj hjg hne
        by_contra hne0
        have hpos : 0 < muB3 m i j :=
          lt_of_le_of_ne (hμnn i j) (Ne.symm hne0)
        rcases hshell i j (by omega) (by omega) hne hpos
            with ⟨hi0, himem⟩ | ⟨-, hjmem⟩
        · exact hnomarkQ i (by omega) himem
        · rw [hsel1, Finset.mem_singleton] at hjmem
          exact hjg hjmem
      have hdigit : ∀ (b β β' : ℕ), β < r → β' < r →
          (A.filter (fun x => prefD r g x.2 = b
              ∧ tagD r g x.2 = β)).card
            = (A.filter (fun x => prefD r g x.2 = b
                ∧ tagD r g x.2 = β')).card := by
        intro b β β' hβ hβ'
        rw [← cntR_zero_eq_filter72b3, ← cntR_zero_eq_filter72b3]
        exact cntR_const_of_markR72b3 hr hg hgmark b β β' hβ hβ'
      exact false_of_only_snd73 hq hr hcard hμnn hμ00 hμtot
        hg hsupport hdigit
        (fun hpos b β β' α hb hβ hβ' hα =>
          rlines_of_mu_pos73 hq hr hqr hFam hA
            (Or.inr rfl) hg hpos
            (hnomarkQ 2 (Or.inr rfl)) b β β' α hb hβ hβ' hα)
        hF
    · -- 无 mark 与正 shell 矛盾
      exfalso
      rcases hshell i0 j0 hi0 hj0 hne0 hpos0
          with ⟨hi0', himem⟩ | ⟨hj0', hjmem⟩
      · exact hQ ⟨i0, by omega, himem⟩
      · exact hR ⟨j0, by omega, hjmem⟩

/-- 回归例（真调用）：`member_profile73` 给 profile 包。 -/
theorem example73_b3 (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r)
    {m : ZMod (q ^ 2) × ZMod (r ^ 2) → ℚ}
    {Fam : Set (Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))}
    (hFam : WeightedFamily45 m (q * r) Fam)
    {A : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} (hA : A ∈ Fam) :
    ∃ f g : ℕ, (f = 1 ∨ f = 2) ∧ (g = 1 ∨ g = 2)
      ∧ sel65 (A.image embedH70) 0 = {f}
      ∧ sel65 (A.image embedH70) 1 = {g} := by
  obtain ⟨f, g, hf, hg, -, hsel0, hsel1, -, -⟩ :=
    member_profile73 hq hr hqr hFam hA
  exact ⟨f, g, hf, hg, hsel0, hsel1⟩

#check @pref_tag_iff73
#check @qlines_of_mu_pos73
#check @rlines_of_mu_pos73
#check @mixed_zero_of_qlines73
#check @mixed_zero_of_rlines73
#check @false_of_only_snd73
#check @mixed_zero_of_split_prefT73
#check @member_profile73
#check @example73_b3

#print axioms pref_tag_iff73
#print axioms qlines_of_mu_pos73
#print axioms rlines_of_mu_pos73
#print axioms mixed_zero_of_qlines73
#print axioms mixed_zero_of_rlines73
#print axioms false_of_only_snd73
#print axioms mixed_zero_of_split_prefT73
#print axioms member_profile73
#print axioms example73_b3

end PaqBRC.SquareBatch72B3
