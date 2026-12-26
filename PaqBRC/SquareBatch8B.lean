module

public import PaqBRC.SquareBatch7B

@[expose] public section

/-!
# 三平方支线第八批 B 路：形状/非形状型式分裂 + 奇/二元标记数收缩

纸稿：`note-207.md` §B（两素数 reflection：混合零覆盖是 support
的实质）、`note-202.md`（r-once 结构定理：奇剩余背景；其
top-line/period 分支在项目内尚无 Lean 对应物，本文件不冒充，
只做进入 202 前的标记数算术收缩）。分支图第七批 B 路剩余：
`SupportCore22Shape`、`SupportCore22NoShape`、
`OddRemainingCore7`、`BinaryRemainingCore7`。
已有文件不改，只新建本文件。

## 签名审计与本批路线

四条签名均非空对式假签名（第六/七批已审计）。本批用型式 +
整除 + 点数形状的纯算术把每条核心分裂/收缩到更小核心，
并真证等价或蕴含（无 sorry / 占位 / 改命题）：

1. **形状情形分裂（等价）**：型式 `(1,0)/(0,1)` 在双奇整除
   核心下与形状 `N=q/r` 不相容（另一素数整除 `N`），例外
   型式形状要求 `N=1≠3`；故 `SupportCore22Shape` 恰分裂为
   `(1,1),N=qr` 支与二元素数支 `(q=2,(0,1),N=r)`、
   `(r=2,(1,0),N=q)`，三支合取与原核心等价。
2. **非形状不存在性分裂（等价）**：按型式分裂为
   `(1,1)` 支（`qr∣N`、`N=qr·m`、`2≤m≤min(q,r)`）、
   `(1,0)/(0,1)` 支（双奇时 `qr∣N` 且乘子受纤维 cap 限；
   二元时 `N=q·m`/`r·m`、`2≤m≤4`）、例外支
   `({q,r}={2,3},(0,0),N=3)`，四支合取与原核心等价。
3. **奇剩余收缩**：`t∣N` + 非饱和 + 非满群 + 三轴 cap +
   标记数赋值界迫使双岸 q/r 标记数都 `≤1`（任一岸标记数
   `=2` 时 cap 与整除夹出饱和点数或满群，矛盾）。这是
   note-202 结构路线之前可无条件拿掉的一层：型式
   `(2,·,0)/(·,2,0)` 两支在奇核心中实际为空。
   `OddRemainingCore8`（多带双岸标记数 `≤1` 与
   `N=t·m` 乘子界）⇒ `OddRemainingCore7` ⇒ 完整供给。
4. **二元剩余收缩**：非饱和 + 非 `q²r²` + 非满群下，任一岸
   q 标记数 `=2` 只剩 `N=q²` 或 `N=q²r`（其余子情形夹出
   饱和/`q²r²`/满群），r 标记数 `=2` 只剩 `N=r²` 或
   `N=qr²`；双岸同理。`BinaryRemainingCore8` ⇒
   `BinaryRemainingCore7` ⇒ 完整供给。

未证本体（不冒充）：形状 `(1,1),N=qr` 与二元素数支的混合
坏对排除、非形状四支的不存在性（Song–Wang 核心）、
`OddRemainingCore8`（note-202 top-line/period + 207 §C/D
carry）、`BinaryRemainingCore8`。

含 2 真调用例：canonical `(2,5)` 七支核心真调用完整供给；
奇 `(2,5,3)` 双岸标记数 `≤1` 与核心收缩；二元 `(3,5)`
核心收缩与标记数二分。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch8B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch5B
open PaqBRC.SquareBatch6B
open PaqBRC.SquareBatch7B
open PaqBRC.PrefixRankNorm

variable {q r t s : ℕ} [NeZero q] [NeZero r] [NeZero t] [NeZero s]

/-! ## 0. 算术工具：赋值识别与互素整除合并 -/

/-- **赋值识别**：`p` 素数、`p ∤ M`、`N = M * p ^ b` 时
`padicValNat p N = b`。 -/
theorem padicValNat_eq_of_mul_pow {p M b N : ℕ} (hp : p.Prime)
    (hM : M ≠ 0) (hnot : ¬ p ∣ M) (hN : N = M * p ^ b) :
    padicValNat p N = b := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [hN, padicValNat.mul hM (pow_ne_zero b hp.ne_zero),
    padicValNat.eq_zero_of_not_dvd hnot, padicValNat.prime_pow,
    zero_add]

/-- 标记数赋值界 ⇒ 素数幂整除点数。 -/
theorem pow_dvd_card_of_mark_le_padicVal {p a N : ℕ} (_hN : N ≠ 0)
    (h : a ≤ padicValNat p N) : p ^ a ∣ N :=
  (pow_dvd_pow p h).trans pow_padicValNat_dvd

/-- 三个两两互素的整除合并。 -/
theorem mul_mul_dvd_of_dvd {a b c N : ℕ}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c)
    (ha : a ∣ N) (hb : b ∣ N) (hc : c ∣ N) : a * b * c ∣ N :=
  (Nat.Coprime.mul_left hac hbc).mul_dvd_of_dvd_of_dvd
    (hab.mul_dvd_of_dvd_of_dvd ha hb) hc

/-- 不同素数的幂互素。 -/
theorem coprime_pow_pow_of_prime_ne {p u : ℕ} (hp : p.Prime)
    (hu : u.Prime) (hpu : p ≠ u) (a b : ℕ) :
    Nat.Coprime (p ^ a) (u ^ b) :=
  ((Nat.coprime_primes hp hu).mpr hpu).pow a b

/-! ## 1. 形状情形：型式分类与三支分裂 -/

/-- **形状情形型式分类**：形状 + 型式 + 整除核心只剩
`(1,1),N=qr` 与两个二元素数支；双奇 `(1,0)/(0,1)` 支被
另一素数整除排除，例外支被形状 `N=1≠3` 排除。 -/
theorem shape_cases
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card))
    (hpattern : MarkPattern22 q r X₀)
    (hshape : SupportShape22 q r X₀) :
    (markCountQ22 X₀ = 1 ∧ markCountR22 X₀ = 1 ∧
        X₀.card = q * r) ∨
      (q = 2 ∧ markCountQ22 X₀ = 0 ∧ markCountR22 X₀ = 1 ∧
        X₀.card = r) ∨
      (r = 2 ∧ markCountQ22 X₀ = 1 ∧ markCountR22 X₀ = 0 ∧
        X₀.card = q) := by
  rcases hpattern with ⟨ha, hb⟩ | ⟨ha, hb, hrq⟩ | ⟨ha, hb, hqr'⟩ |
    ⟨hq2, hr3, ha, hb, hN3⟩ | ⟨hr2, hq3, ha, hb, hN3⟩
  · refine Or.inl ⟨ha, hb, ?_⟩
    rw [SupportShape22, ha, hb, pow_one, pow_one] at hshape
    exact hshape
  · -- (1,0)：形状 N = q
    have hN : X₀.card = q := by
      rw [SupportShape22, ha, hb, pow_one, pow_zero, mul_one] at hshape
      exact hshape
    rcases hdiv with ⟨hq2, hr2, hqN, hrN⟩ | ⟨hq2, hrN⟩ | ⟨hr2, hqN⟩
    · exfalso
      rw [hN] at hrN
      exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrN).symm
    · exfalso
      have := hr.two_le
      omega
    · exact Or.inr (Or.inr ⟨hr2, ha, hb, hN⟩)
  · -- (0,1)：形状 N = r（镜像）
    have hN : X₀.card = r := by
      rw [SupportShape22, ha, hb, pow_zero, pow_one, one_mul] at hshape
      exact hshape
    rcases hdiv with ⟨hq2, hr2, hqN, hrN⟩ | ⟨hq2, hrN⟩ | ⟨hr2, hqN⟩
    · exfalso
      rw [hN] at hqN
      exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqN)
    · exact Or.inr (Or.inl ⟨hq2, ha, hb, hN⟩)
    · exfalso
      have := hq.two_le
      omega
  · exfalso
    rw [SupportShape22, ha, hb, pow_zero, pow_zero, mul_one, hN3]
      at hshape
    omega
  · exfalso
    rw [SupportShape22, ha, hb, pow_zero, pow_zero, mul_one, hN3]
      at hshape
    omega

/-- **形状 `(1,1)` 支核心（未证）**：`N = q·r`、双轴各一标记
时的混合坏对排除。 -/
def SupportCore22Shape11 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        X₀.card = q * r →
        NoMixedBadPair22 X₀ Y₀

/-- **形状二元素数支核心 q=2（未证）**：`(0,1)`、`N = r`
时的混合坏对排除。 -/
def SupportCore22ShapeBinQ (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → q = 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        r ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 →
        X₀.card = r →
        NoMixedBadPair22 X₀ Y₀

/-- **形状二元素数支核心 r=2（未证，镜像）**：`(1,0)`、
`N = q` 时的混合坏对排除。 -/
def SupportCore22ShapeBinR (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → r = 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        q ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 →
        X₀.card = q →
        NoMixedBadPair22 X₀ Y₀

/-- **形状分裂等价**：三支合取恰是 `SupportCore22Shape`。 -/
theorem supportCore22Shape_iff_three :
    (SupportCore22Shape11 q r ∧ SupportCore22ShapeBinQ q r ∧
        SupportCore22ShapeBinR q r) ↔ SupportCore22Shape q r := by
  constructor
  · rintro ⟨h11, hbinQ, hbinR⟩ hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hdiv hle1 hle2 hfullQ hfullR hpattern hshape
    rcases shape_cases hq hr hqr hdiv hpattern hshape with
      ⟨ha, hb, hN⟩ | ⟨hq2, ha, hb, hN⟩ | ⟨hr2, ha, hb, hN⟩
    · exact h11 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hN
    · have hrN : r ∣ X₀.card := by rw [hN]
      exact hbinQ hq hr hqr hq2 s hs hqs hrs X₀ Y₀ hX₀ hpair hrN
        hle1 hle2 hfullQ hfullR ha hb hN
    · have hqN : q ∣ X₀.card := by rw [hN]
      exact hbinR hq hr hqr hr2 s hs hqs hrs X₀ Y₀ hX₀ hpair hqN
        hle1 hle2 hfullQ hfullR ha hb hN
  · intro hcore
    refine ⟨?_, ?_, ?_⟩
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR ha hb hN
      exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR (Or.inl ⟨ha, hb⟩) (by
          rw [SupportShape22, ha, hb, pow_one, pow_one]; exact hN)
    · intro hq hr hqr hq2 s _ hs hqs hrs X₀ Y₀ hX₀ hpair hrN hle1
        hle2 hfullQ hfullR ha hb hN
      have hr3 : 2 < r := by
        have h1 := hr.two_le
        omega
      exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair
        (Or.inr (Or.inl ⟨hq2, hrN⟩)) hle1 hle2 hfullQ hfullR
        (Or.inr (Or.inr (Or.inl ⟨ha, hb, by omega⟩))) (by
          rw [SupportShape22, ha, hb, pow_zero, pow_one, one_mul]
          exact hN)
    · intro hq hr hqr hr2 s _ hs hqs hrs X₀ Y₀ hX₀ hpair hqN hle1
        hle2 hfullQ hfullR ha hb hN
      have hq3 : 2 < q := by
        have h1 := hq.two_le
        omega
      exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair
        (Or.inr (Or.inr ⟨hr2, hqN⟩)) hle1 hle2 hfullQ hfullR
        (Or.inr (Or.inl ⟨ha, hb, by omega⟩)) (by
          rw [SupportShape22, ha, hb, pow_one, pow_zero, mul_one]
          exact hN)

/-! ## 2. 非形状不存在性：型式分类与四支分裂 -/

/-- **非形状型式分类**：非形状 + 型式 + 整除核心 + 双小点数
+ 纤维 cap（经真伙伴导出）只剩四支，且每支带乘子界：
`(1,1)` 支 `N=qr·m, 2≤m≤q, m≤r`；`(1,0)` 双奇支
`N=qr·m, r·m≤q`，二元支 `N=q·m, 2≤m≤4`；`(0,1)` 镜像；
例外支原样。 -/
theorem noShape_cases
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card))
    (hle1 : X₀.card ≤ q ^ 2 * r) (hle2 : X₀.card ≤ r ^ 2 * q)
    (hpattern : MarkPattern22 q r X₀)
    (hnoshape : ¬ SupportShape22 q r X₀) :
    (markCountQ22 X₀ = 1 ∧ markCountR22 X₀ = 1 ∧
        ∃ m, X₀.card = q * r * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) ∨
      (markCountQ22 X₀ = 1 ∧ markCountR22 X₀ = 0 ∧ r < q ∧
        ((q ≠ 2 ∧ r ≠ 2 ∧ ∃ m, X₀.card = q * r * m ∧
            1 ≤ m ∧ r * m ≤ q) ∨
          (r = 2 ∧ ∃ m, X₀.card = q * m ∧ 2 ≤ m ∧ m ≤ 4))) ∨
      (markCountQ22 X₀ = 0 ∧ markCountR22 X₀ = 1 ∧ q < r ∧
        ((q ≠ 2 ∧ r ≠ 2 ∧ ∃ m, X₀.card = q * r * m ∧
            1 ≤ m ∧ q * m ≤ r) ∨
          (q = 2 ∧ ∃ m, X₀.card = r * m ∧ 2 ≤ m ∧ m ≤ 4))) ∨
      ((q = 2 ∧ r = 3 ∧ markCountQ22 X₀ = 0 ∧
          markCountR22 X₀ = 0 ∧ X₀.card = 3) ∨
        (r = 2 ∧ q = 3 ∧ markCountQ22 X₀ = 0 ∧
          markCountR22 X₀ = 0 ∧ X₀.card = 3)) := by
  have hNpos : 0 < X₀.card := Finset.card_pos.mpr hX₀
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hcapQ := card_le_rsq_mul_q_pow_markCountQ hq hpair
  have hcapR := card_le_qsq_mul_r_pow_markCountR hr hpair
  rcases hpattern with ⟨ha, hb⟩ | ⟨ha, hb, hrq⟩ | ⟨ha, hb, hqr'⟩ |
    hexc | hexc
  · -- (1,1)：q∣N、r∣N（标记数赋值界），qr∣N，乘子界由双小点数
    refine Or.inl ⟨ha, hb, ?_⟩
    have hqN : q ∣ X₀.card := by
      have h := pow_dvd_card_of_mark_le_padicVal hNpos.ne'
        (markCountQ22_le_padicVal hq hr hqr hX₀ hpair)
      simpa [ha] using h
    have hrN : r ∣ X₀.card := by
      have h := pow_dvd_card_of_mark_le_padicVal hNpos.ne'
        (markCountR22_le_padicVal hq hr hqr hX₀ hpair)
      simpa [hb] using h
    have hqrN : q * r ∣ X₀.card :=
      ((Nat.coprime_primes hq hr).mpr hqr).mul_dvd_of_dvd_of_dvd
        hqN hrN
    obtain ⟨m, hm⟩ := hqrN
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; omega
      · exact h
    have hm2 : 2 ≤ m := by
      by_contra hlt
      push Not at hlt
      interval_cases m
      apply hnoshape
      rw [SupportShape22, ha, hb, pow_one, pow_one]
      rw [hm]; ring
    refine ⟨m, hm, hm2, ?_, ?_⟩
    · -- q*r*m ≤ q^2*r ⇒ m ≤ q
      have h : (q * r) * m ≤ (q * r) * q := by
        have h1 := hle1
        rw [hm] at h1
        calc (q * r) * m = q * r * m := by ring
          _ ≤ q ^ 2 * r := h1
          _ = (q * r) * q := by ring
      exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hqpos hrpos)
    · have h : (q * r) * m ≤ (q * r) * r := by
        have h1 := hle2
        rw [hm] at h1
        calc (q * r) * m = q * r * m := by ring
          _ ≤ r ^ 2 * q := h1
          _ = (q * r) * r := by ring
      exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hqpos hrpos)
  · -- (1,0)
    refine Or.inr (Or.inl ⟨ha, hb, hrq, ?_⟩)
    rcases hdiv with ⟨hq2, hr2, hqN, hrN⟩ | ⟨hq2, hrN⟩ | ⟨hr2, hqN⟩
    · refine Or.inl ⟨hq2, hr2, ?_⟩
      have hqrN : q * r ∣ X₀.card :=
        ((Nat.coprime_primes hq hr).mpr hqr).mul_dvd_of_dvd_of_dvd
          hqN hrN
      obtain ⟨m, hm⟩ := hqrN
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      refine ⟨m, hm, hmpos, ?_⟩
      -- 纤维 cap：N ≤ q^2 * r^0 = q^2 ⇒ r*m ≤ q
      rw [hb, pow_zero, mul_one] at hcapR
      rw [hm] at hcapR
      have h : q * (r * m) ≤ q * q := by
        calc q * (r * m) = q * r * m := by ring
          _ ≤ q ^ 2 := hcapR
          _ = q * q := by ring
      exact Nat.le_of_mul_le_mul_left h hqpos
    · exfalso
      have := hr.two_le
      omega
    · refine Or.inr ⟨hr2, ?_⟩
      obtain ⟨m, hm⟩ := hqN
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      have hm2 : 2 ≤ m := by
        by_contra hlt
        push Not at hlt
        interval_cases m
        apply hnoshape
        rw [SupportShape22, ha, hb, pow_one, pow_zero, mul_one, hm,
          mul_one]
      refine ⟨m, hm, hm2, ?_⟩
      -- hle2：N ≤ r^2*q = 4q ⇒ m ≤ 4
      have hle2' : X₀.card ≤ 2 ^ 2 * q :=
        calc X₀.card ≤ r ^ 2 * q := hle2
          _ = 2 ^ 2 * q := by rw [hr2]
      rw [hm] at hle2'
      have hle2 := hle2'
      have h : q * m ≤ q * 4 := by
        calc q * m ≤ 2 ^ 2 * q := hle2
          _ = q * 4 := by ring
      exact Nat.le_of_mul_le_mul_left h hqpos
  · -- (0,1)：镜像
    refine Or.inr (Or.inr (Or.inl ⟨ha, hb, hqr', ?_⟩))
    rcases hdiv with ⟨hq2, hr2, hqN, hrN⟩ | ⟨hq2, hrN⟩ | ⟨hr2, hqN⟩
    · refine Or.inl ⟨hq2, hr2, ?_⟩
      have hqrN : q * r ∣ X₀.card :=
        ((Nat.coprime_primes hq hr).mpr hqr).mul_dvd_of_dvd_of_dvd
          hqN hrN
      obtain ⟨m, hm⟩ := hqrN
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      refine ⟨m, hm, hmpos, ?_⟩
      rw [ha, pow_zero, mul_one] at hcapQ
      rw [hm] at hcapQ
      have h : r * (q * m) ≤ r * r := by
        calc r * (q * m) = q * r * m := by ring
          _ ≤ r ^ 2 := hcapQ
          _ = r * r := by ring
      exact Nat.le_of_mul_le_mul_left h hrpos
    · refine Or.inr ⟨hq2, ?_⟩
      obtain ⟨m, hm⟩ := hrN
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      have hm2 : 2 ≤ m := by
        by_contra hlt
        push Not at hlt
        interval_cases m
        apply hnoshape
        rw [SupportShape22, ha, hb, pow_zero, pow_one, one_mul, hm,
          mul_one]
      refine ⟨m, hm, hm2, ?_⟩
      have hle1' : X₀.card ≤ 2 ^ 2 * r :=
        calc X₀.card ≤ q ^ 2 * r := hle1
          _ = 2 ^ 2 * r := by rw [hq2]
      rw [hm] at hle1'
      have hle1 := hle1'
      have h : r * m ≤ r * 4 := by
        calc r * m ≤ 2 ^ 2 * r := hle1
          _ = r * 4 := by ring
      exact Nat.le_of_mul_le_mul_left h hrpos
    · exfalso
      have := hq.two_le
      omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl hexc)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hexc)))

/-- **非形状 `(1,1)` 支核心（未证）**：`N=qr·m, 2≤m≤q, m≤r`
时这种真谱对不存在。 -/
def SupportCore22NoShape11 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        (∃ m, X₀.card = q * r * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r) →
        False

/-- **非形状 `(1,0)` 支核心（未证）**。 -/
def SupportCore22NoShape10 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 → r < q →
        ((q ≠ 2 ∧ r ≠ 2 ∧ ∃ m, X₀.card = q * r * m ∧
            1 ≤ m ∧ r * m ≤ q) ∨
          (r = 2 ∧ ∃ m, X₀.card = q * m ∧ 2 ≤ m ∧ m ≤ 4)) →
        False

/-- **非形状 `(0,1)` 支核心（未证，镜像）**。 -/
def SupportCore22NoShape01 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 → q < r →
        ((q ≠ 2 ∧ r ≠ 2 ∧ ∃ m, X₀.card = q * r * m ∧
            1 ≤ m ∧ q * m ≤ r) ∨
          (q = 2 ∧ ∃ m, X₀.card = r * m ∧ 2 ≤ m ∧ m ≤ 4)) →
        False

/-- **非形状例外支核心（未证）**：`({q,r}={2,3},(0,0),N=3)`
真谱对不存在。 -/
def SupportCore22NoShapeExc (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        ((q = 2 ∧ r = 3 ∧ markCountQ22 X₀ = 0 ∧
            markCountR22 X₀ = 0 ∧ X₀.card = 3) ∨
          (r = 2 ∧ q = 3 ∧ markCountQ22 X₀ = 0 ∧
            markCountR22 X₀ = 0 ∧ X₀.card = 3)) →
        False

/-- **非形状分裂等价**：四支合取恰是
`SupportCore22NoShape`。 -/
theorem supportCore22NoShape_iff_four :
    (SupportCore22NoShape11 q r ∧ SupportCore22NoShape10 q r ∧
        SupportCore22NoShape01 q r ∧
        SupportCore22NoShapeExc q r) ↔
      SupportCore22NoShape q r := by
  constructor
  · rintro ⟨h11, h10, h01, hexc⟩ hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hdiv hle1 hle2 hfullQ hfullR hpattern hnoshape
    rcases noShape_cases hq hr hqr hX₀ hpair hdiv hle1 hle2 hpattern
        hnoshape with
      ⟨ha, hb, hm⟩ | ⟨ha, hb, hrq, hm⟩ | ⟨ha, hb, hqr', hm⟩ | hm
    · exact h11 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hm
    · exact h10 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hrq hm
    · exact h01 hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ha hb hqr' hm
    · exact hexc hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR hm
  · intro hcore
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR ha hb ⟨m, hm, hm2, _, _⟩
      refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR (Or.inl ⟨ha, hb⟩) ?_
      rw [SupportShape22, ha, hb, pow_one, pow_one, hm]
      intro h
      have hqrpos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
      have h1 : (q * r) * m = (q * r) * 1 := by
        calc (q * r) * m = q * r * m := by ring
          _ = q * r := h
          _ = (q * r) * 1 := by ring
      have := Nat.mul_left_cancel hqrpos h1
      omega
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR ha hb hrq hm
      refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR (Or.inr (Or.inl ⟨ha, hb, hrq⟩)) ?_
      rw [SupportShape22, ha, hb, pow_one, pow_zero, mul_one]
      rcases hm with ⟨-, hr2, m, hm, hm1, hrm⟩ | ⟨hr2, m, hm, hm2, -⟩
      · rw [hm]
        intro h
        have h1 : q * (r * m) = q * 1 := by
          calc q * (r * m) = q * r * m := by ring
            _ = q := h
            _ = q * 1 := by ring
        have h2 := Nat.mul_left_cancel hq.pos h1
        have hrge := hr.two_le
        have h3 : r * 1 ≤ r * m := Nat.mul_le_mul_left r hm1
        omega
      · rw [hm]
        intro h
        have h1 : q * m = q * 1 := by rw [h, mul_one]
        have := Nat.mul_left_cancel hq.pos h1
        omega
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR ha hb hqr' hm
      refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR
        (Or.inr (Or.inr (Or.inl ⟨ha, hb, hqr'⟩))) ?_
      rw [SupportShape22, ha, hb, pow_zero, pow_one, one_mul]
      rcases hm with ⟨hq2, -, m, hm, hm1, hqm⟩ | ⟨hq2, m, hm, hm2, -⟩
      · rw [hm]
        intro h
        have h1 : r * (q * m) = r * 1 := by
          calc r * (q * m) = q * r * m := by ring
            _ = r := h
            _ = r * 1 := by ring
        have h2 := Nat.mul_left_cancel hr.pos h1
        have hqge := hq.two_le
        have h3 : q * 1 ≤ q * m := Nat.mul_le_mul_left q hm1
        omega
      · rw [hm]
        intro h
        have h1 : r * m = r * 1 := by rw [h, mul_one]
        have := Nat.mul_left_cancel hr.pos h1
        omega
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR hm
      refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR ?_ ?_
      · rcases hm with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases hm with ⟨-, -, ha, hb, hN3⟩ | ⟨-, -, ha, hb, hN3⟩ <;>
          rw [SupportShape22, ha, hb, pow_zero, pow_zero, mul_one,
            hN3] <;> omega

/-- 七支核心（形状三支 + 非形状四支）⇒ 完整 canonical
供给。 -/
theorem twoPrimeCanonicalSupply22_of_seven
    (hshape : SupportCore22Shape11 q r ∧
      SupportCore22ShapeBinQ q r ∧ SupportCore22ShapeBinR q r)
    (hnoshape : SupportCore22NoShape11 q r ∧
      SupportCore22NoShape10 q r ∧ SupportCore22NoShape01 q r ∧
      SupportCore22NoShapeExc q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_shape_noShape
    (supportCore22Shape_iff_three.mp hshape)
    (supportCore22NoShape_iff_four.mp hnoshape)

/-! ## 3. 奇剩余收缩：双岸 q/r 标记数 ≤ 1 -/

/-- **奇标记数算术核心**：`t∣N`、非饱和、非满群、三轴 cap
与素数幂整除（标记数赋值界）迫使 `a ≤ 1 ∧ b ≤ 1`。
`a=2` 时按 `b=0,1,2` 分别夹出饱和点数 `q²t`、`q²tr`
或满群/`t` 整除矛盾；`b=2` 镜像。这是 note-202 结构
路线之前无条件拿掉的一层。 -/
theorem mark_le_one_of_odd_arith
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    {N a b c : ℕ} (hNpos : 0 < N)
    (ha2 : a ≤ 2) (hb2 : b ≤ 2) (hc1 : c ≤ 1)
    (hcapQ : N ≤ r ^ 2 * t * q ^ a)
    (hcapR : N ≤ q ^ 2 * t * r ^ b)
    (hcapT : N ≤ q ^ 2 * r ^ 2 * t ^ c)
    (hdvdQ : q ^ a ∣ N) (hdvdR : r ^ b ∣ N) (htN : t ∣ N)
    (hfull : N ≠ q ^ 2 * r ^ 2 * t)
    (hnsat : ¬ SaturatedOddCard q r t N) :
    a ≤ 1 ∧ b ≤ 1 := by
  have hqpos := hq.pos
  have hrpos := hr.pos
  have htpos := ht.pos
  have htge := ht.two_le
  -- 互素合并：q^a * r^b * t ∣ N
  have hcopQR : Nat.Coprime (q ^ a) (r ^ b) :=
    coprime_pow_pow_of_prime_ne hq hr hqr a b
  have hcopQT : Nat.Coprime (q ^ a) t := by
    simpa using coprime_pow_pow_of_prime_ne hq ht hqt a 1
  have hcopRT : Nat.Coprime (r ^ b) t := by
    simpa using coprime_pow_pow_of_prime_ne hr ht hrt b 1
  have hdvd : q ^ a * r ^ b * t ∣ N :=
    mul_mul_dvd_of_dvd hcopQR hcopQT hcopRT hdvdQ hdvdR htN
  have hge : q ^ a * r ^ b * t ≤ N := Nat.le_of_dvd hNpos hdvd
  constructor
  · by_contra hcon
    push Not at hcon
    have ha : a = 2 := by omega
    subst ha
    interval_cases b
    · -- b=0：N = q^2*t，饱和（v_r = 0）
      apply hnsat
      refine Or.inl ⟨?_, ?_⟩
      · have hN : N = q ^ 2 * t := by
          apply le_antisymm _ _
          · simpa using hcapR
          · simpa using hge
        have hval : padicValNat r N = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          rw [hN]
          intro hd
          rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
          · have h1 : r ∣ q := hr.dvd_of_dvd_pow h
            exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1).symm
          · exact hrt ((Nat.prime_dvd_prime_iff_eq hr ht).mp h)
        omega
      · have hN : N = q ^ 2 * t := by
          apply le_antisymm _ _
          · simpa using hcapR
          · simpa using hge
        have hval : padicValNat r N = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          rw [hN]
          intro hd
          rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
          · have h1 : r ∣ q := hr.dvd_of_dvd_pow h
            exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1).symm
          · exact hrt ((Nat.prime_dvd_prime_iff_eq hr ht).mp h)
        rw [hval, pow_zero, mul_one]
        exact hN
    · -- b=1：N = q^2*t*r，饱和（v_r = 1）
      apply hnsat
      have hN : N = q ^ 2 * t * r ^ 1 := by
        apply le_antisymm hcapR
        calc q ^ 2 * t * r ^ 1 = q ^ 2 * r ^ 1 * t := by ring
          _ ≤ N := hge
      have hval : padicValNat r N = 1 := by
        apply padicValNat_eq_of_mul_pow hr
          (mul_ne_zero (pow_ne_zero 2 hq.ne_zero) ht.ne_zero) _ hN
        intro hd
        rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
        · have h1 : r ∣ q := hr.dvd_of_dvd_pow h
          exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1).symm
        · exact hrt ((Nat.prime_dvd_prime_iff_eq hr ht).mp h)
      exact Or.inl ⟨by omega, by rw [hval]; exact hN⟩
    · -- b=2：q^2*r^2*t ≤ N ≤ q^2*r^2*t^c，c≤1
      interval_cases c
      · simp only [pow_zero, mul_one] at hcapT
        have h1 : q ^ 2 * r ^ 2 * t ≤ q ^ 2 * r ^ 2 :=
          le_trans hge hcapT
        have hpos : 0 < q ^ 2 * r ^ 2 :=
          Nat.mul_pos (pow_pos hqpos 2) (pow_pos hrpos 2)
        nlinarith
      · apply hfull
        apply le_antisymm _ hge
        simpa using hcapT
  · by_contra hcon
    push Not at hcon
    have hb : b = 2 := by omega
    subst hb
    interval_cases a
    · apply hnsat
      have hN : N = r ^ 2 * t := by
        apply le_antisymm _ _
        · simpa using hcapQ
        · simpa using hge
      have hval : padicValNat q N = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        rw [hN]
        intro hd
        rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
        · have h1 : q ∣ r := hq.dvd_of_dvd_pow h
          exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1)
        · exact hqt ((Nat.prime_dvd_prime_iff_eq hq ht).mp h)
      exact Or.inr ⟨by omega, by rw [hval, pow_zero, mul_one]; exact hN⟩
    · apply hnsat
      have hN : N = r ^ 2 * t * q ^ 1 := by
        apply le_antisymm hcapQ
        calc r ^ 2 * t * q ^ 1 = q ^ 1 * r ^ 2 * t := by ring
          _ ≤ N := hge
      have hval : padicValNat q N = 1 := by
        apply padicValNat_eq_of_mul_pow hq
          (mul_ne_zero (pow_ne_zero 2 hr.ne_zero) ht.ne_zero) _ hN
        intro hd
        rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
        · have h1 : q ∣ r := hq.dvd_of_dvd_pow h
          exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1)
        · exact hqt ((Nat.prime_dvd_prime_iff_eq hq ht).mp h)
      exact Or.inr ⟨by omega, by rw [hval]; exact hN⟩
    · interval_cases c
      · simp only [pow_zero, mul_one] at hcapT
        have h1 : q ^ 2 * r ^ 2 * t ≤ q ^ 2 * r ^ 2 :=
          le_trans hge hcapT
        have hpos : 0 < q ^ 2 * r ^ 2 :=
          Nat.mul_pos (pow_pos hqpos 2) (pow_pos hrpos 2)
        nlinarith
      · apply hfull
        apply le_antisymm _ hge
        simpa using hcapT

/-- **奇双岸标记数 ≤ 1**：奇核心假设下固定岸与任一伙伴的
q/r 标记数都 `≤1`。 -/
theorem markCount_le_one_both_of_odd_hyps
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    (htN : t ∣ X'.card)
    (hfull : X'.card ≠ q ^ 2 * r ^ 2 * t)
    (hnsat : ¬ SaturatedOddCard q r t X'.card) :
    (markCountQRed X' ≤ 1 ∧ markCountRRed X' ≤ 1) ∧
      (markCountQRed Y' ≤ 1 ∧ markCountRRed Y' ≤ 1) := by
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have key : ∀ Z W : Finset (Red q r t), Z.Nonempty →
      IsSpectralPair Z W → Z.card = X'.card →
      markCountQRed Z ≤ 1 ∧ markCountRRed Z ≤ 1 := by
    intro Z W hZ hsZW hcardZ
    have hNpos : 0 < Z.card := Finset.card_pos.mpr hZ
    refine mark_le_one_of_odd_arith hq hr ht hqr hqt hrt hNpos
      (markCountQRed_le_two Z) (markCountRRed_le_two Z)
      (markCountTRed_le_one Z)
      (card_le_of_markCountQRed hq hr ht hsZW)
      (card_le_of_markCountRRed hq hr ht hsZW)
      (card_le_of_markCountTRed hq hr ht hsZW)
      (pow_dvd_card_of_mark_le_padicVal hNpos.ne'
        (markCountQRed_le_padicVal hq hr ht hqr hqt hZ hsZW))
      (pow_dvd_card_of_mark_le_padicVal hNpos.ne'
        (markCountRRed_le_padicVal hq hr ht hqr hrt hZ hsZW))
      (by rw [hcardZ]; exact htN)
      (by rw [hcardZ]; exact hfull)
      (by rw [hcardZ]; exact hnsat)
  exact ⟨key X' Y' hX' hs rfl,
    key Y' X' hY' hs.symm hs.card_eq.symm⟩

/-- **奇剩余核心收缩版（未证）**：`OddRemainingCore7` 多带
双岸 q/r 标记数 `≤1`（型式 `(2,·,0)/(·,2,0)` 支已空）、
锐化 cap 与 `N=t·m` 乘子界。note-202 结构 + 207 §C/D
carry 的剩余内容在此。 -/
def OddRemainingCore8 (q r t : ℕ) [NeZero q] [NeZero r] [NeZero t] :
    Prop :=
  q.Prime → r.Prime → t.Prime → t ≠ 2 → q ≠ r → t ≠ q → t ≠ r →
    ∀ X' : Finset (Red q r t), X'.Nonempty →
      t ∣ X'.card → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r t) →
      ¬ TwoFullRed X' →
      ¬ (q ^ 2 * r * t < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      (∃ Y' : Finset (Red q r t), IsSpectralPair X' Y') →
      MarkPatternRed X' →
      X'.card ≤ r ^ 2 * t * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * t * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * t ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat t X'.card →
      ¬ SaturatedOddCard q r t X'.card →
      markCountQRed X' ≤ 1 → markCountRRed X' ≤ 1 →
      (∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        markCountQRed Y' ≤ 1 ∧ markCountRRed Y' ≤ 1) →
      X'.card ≤ r ^ 2 * t * q → X'.card ≤ q ^ 2 * t * r →
      (∃ m, X'.card = t * m ∧ m ≤ r ^ 2 * q ∧ m ≤ q ^ 2 * r) →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **奇剩余收缩**：`OddRemainingCore8` ⇒
`OddRemainingCore7`。双岸标记数 `≤1` 由算术核心导出；
锐化 cap 由 `a,b≤1` 与原 cap；乘子界由 `t∣N` 消去。 -/
theorem oddRemainingCore7_of_core8
    (hcore : OddRemainingCore8 q r t) :
    OddRemainingCore7 q r t := by
  intro hq hr ht ht2 hqr htq htr X' hX' htN hsat_card hfull_card
    htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ hvalR hvalT
    hnsat
  obtain ⟨Y₀, hs₀⟩ := hex
  have hfull : X'.card ≠ q ^ 2 * r ^ 2 * t := by
    intro h
    apply hfull_card
    rw [h]
    simp [Red, Fintype.card_prod, ZMod.card]
    ring
  obtain ⟨⟨ha1, hb1⟩, -⟩ := markCount_le_one_both_of_odd_hyps
    hq hr ht hqr (Ne.symm htq) (Ne.symm htr) hX' hs₀ htN hfull hnsat
  have hpartner : ∀ Y' : Finset (Red q r t),
      IsSpectralPair X' Y' →
      markCountQRed Y' ≤ 1 ∧ markCountRRed Y' ≤ 1 :=
    fun Y' hs => (markCount_le_one_both_of_odd_hyps hq hr ht hqr
      (Ne.symm htq) (Ne.symm htr) hX' hs htN hfull hnsat).2
  have hcapQ' : X'.card ≤ r ^ 2 * t * q := by
    refine le_trans hcapQ ?_
    apply Nat.mul_le_mul_left
    have h := Nat.pow_le_pow_right hq.pos ha1
    simpa using h
  have hcapR' : X'.card ≤ q ^ 2 * t * r := by
    refine le_trans hcapR ?_
    apply Nat.mul_le_mul_left
    have h := Nat.pow_le_pow_right hr.pos hb1
    simpa using h
  obtain ⟨m, hm⟩ := htN
  have hm1 : m ≤ r ^ 2 * q := by
    have h : t * m ≤ t * (r ^ 2 * q) := by
      rw [← hm]
      calc X'.card ≤ r ^ 2 * t * q := hcapQ'
        _ = t * (r ^ 2 * q) := by ring
    exact Nat.le_of_mul_le_mul_left h ht.pos
  have hm2 : m ≤ q ^ 2 * r := by
    have h : t * m ≤ t * (q ^ 2 * r) := by
      rw [← hm]
      calc X'.card ≤ q ^ 2 * t * r := hcapR'
        _ = t * (q ^ 2 * r) := by ring
    exact Nat.le_of_mul_le_mul_left h ht.pos
  exact hcore hq hr ht ht2 hqr htq htr X' hX' ⟨m, hm⟩ hsat_card
    hfull_card htwo hlarge ⟨Y₀, hs₀⟩ hpattern hcapQ hcapR hcapT hvalQ
    hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR'
    ⟨m, hm, hm1, hm2⟩

/-- 奇收缩版 ⇒ `OddRemainingSupply'`。 -/
theorem oddRemainingSupply'_of_core8
    (hcore : OddRemainingCore8 q r t) :
    OddRemainingSupply' q r t :=
  oddRemainingSupply'_of_core7 (oddRemainingCore7_of_core8 hcore)

/-! ## 4. 二元剩余收缩：标记数 2 只剩特殊点数 -/

/-- **二元标记数算术核心**：非饱和、非 `q²r²`、非满群、
三轴 cap 与素数幂整除下，`a=2` 只剩 `N=q²` 或 `N=q²r`，
`b=2` 只剩 `N=r²` 或 `N=qr²`（其余子情形夹出饱和点数、
`q²r²` 或满群）。 -/
theorem mark_eq_two_binary_arith
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {N a b c : ℕ} (hNpos : 0 < N)
    (ha2 : a ≤ 2) (hb2 : b ≤ 2) (hc1 : c ≤ 1)
    (hcapQ : N ≤ r ^ 2 * 2 * q ^ a)
    (hcapR : N ≤ q ^ 2 * 2 * r ^ b)
    (hcapT : N ≤ q ^ 2 * r ^ 2 * 2 ^ c)
    (hdvdQ : q ^ a ∣ N) (hdvdR : r ^ b ∣ N) (hdvdT : 2 ^ c ∣ N)
    (hqr_card : N ≠ q ^ 2 * r ^ 2)
    (hfull : N ≠ q ^ 2 * r ^ 2 * 2)
    (hnsat : ¬ SaturatedBinaryCard q r N) :
    (a ≤ 1 ∨ N = q ^ 2 ∨ N = q ^ 2 * r) ∧
      (b ≤ 1 ∨ N = r ^ 2 ∨ N = q * r ^ 2) := by
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hcopQR : Nat.Coprime (q ^ a) (r ^ b) :=
    coprime_pow_pow_of_prime_ne hq hr hqr a b
  have hcopQT : Nat.Coprime (q ^ a) (2 ^ c) :=
    coprime_pow_pow_of_prime_ne hq Nat.prime_two hq2 a c
  have hcopRT : Nat.Coprime (r ^ b) (2 ^ c) :=
    coprime_pow_pow_of_prime_ne hr Nat.prime_two hr2 b c
  have hdvd : q ^ a * r ^ b * 2 ^ c ∣ N :=
    mul_mul_dvd_of_dvd hcopQR hcopQT hcopRT hdvdQ hdvdR hdvdT
  have hge : q ^ a * r ^ b * 2 ^ c ≤ N := Nat.le_of_dvd hNpos hdvd
  have hnot_r_q2_2 : ¬ r ∣ q ^ 2 * 2 := by
    intro hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
    · have h1 : r ∣ q := hr.dvd_of_dvd_pow h
      exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1).symm
    · have h1 := Nat.le_of_dvd (by norm_num) h
      have h2 := hr.two_le
      omega
  have hnot_q_r2_2 : ¬ q ∣ r ^ 2 * 2 := by
    intro hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · have h1 : q ∣ r := hq.dvd_of_dvd_pow h
      exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1)
    · have h1 := Nat.le_of_dvd (by norm_num) h
      have h2 := hq.two_le
      omega
  constructor
  · by_cases ha1 : a ≤ 1
    · exact Or.inl ha1
    · have ha : a = 2 := by omega
      subst ha
      interval_cases b <;> interval_cases c
      · -- b=0,c=0：q^2∣N、N≤2q^2 ⇒ N=q^2 或 2q^2（饱和）
        obtain ⟨m, hm⟩ := hdvdQ
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hm; omega
          · exact h
        have hmle : m ≤ 2 := by
          rw [hm] at hcapR
          simp only [pow_zero, mul_one] at hcapR
          have h : q ^ 2 * m ≤ q ^ 2 * 2 := hcapR
          exact Nat.le_of_mul_le_mul_left h (pow_pos hqpos 2)
        interval_cases m
        · exact Or.inr (Or.inl (by rw [hm, mul_one]))
        · exfalso
          apply hnsat
          have hN : N = q ^ 2 * 2 * r ^ 0 := by
            rw [hm]; ring
          have hval : padicValNat r N = 0 :=
            padicValNat_eq_of_mul_pow hr
              (mul_ne_zero (pow_ne_zero 2 hq.ne_zero) (by norm_num))
              hnot_r_q2_2 hN
          exact Or.inl ⟨by omega, by rw [hval]; exact hN⟩
      · -- b=0,c=1：N=2q^2 饱和
        exfalso
        apply hnsat
        have hN : N = q ^ 2 * 2 * r ^ 0 := by
          apply le_antisymm _ _
          · simpa using hcapR
          · calc q ^ 2 * 2 * r ^ 0 = q ^ 2 * r ^ 0 * 2 ^ 1 := by ring
              _ ≤ N := hge
        have hval : padicValNat r N = 0 :=
          padicValNat_eq_of_mul_pow hr
            (mul_ne_zero (pow_ne_zero 2 hq.ne_zero) (by norm_num))
            hnot_r_q2_2 hN
        exact Or.inl ⟨by omega, by rw [hval]; exact hN⟩
      · -- b=1,c=0：q^2*r∣N、N≤2q^2*r ⇒ N=q^2*r 或饱和
        obtain ⟨m, hm⟩ : q ^ 2 * r ∣ N := by
          have h : q ^ 2 * r ^ 1 * 2 ^ 0 ∣ N := hdvd
          simpa using h
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hm; omega
          · exact h
        have hmle : m ≤ 2 := by
          rw [hm] at hcapR
          have h : (q ^ 2 * r) * m ≤ (q ^ 2 * r) * 2 := by
            calc (q ^ 2 * r) * m = q ^ 2 * r * m := by ring
              _ ≤ q ^ 2 * 2 * r ^ 1 := hcapR
              _ = (q ^ 2 * r) * 2 := by ring
          exact Nat.le_of_mul_le_mul_left h
            (Nat.mul_pos (pow_pos hqpos 2) hrpos)
        interval_cases m
        · exact Or.inr (Or.inr (by rw [hm, mul_one]))
        · exfalso
          apply hnsat
          have hN : N = q ^ 2 * 2 * r ^ 1 := by
            rw [hm]; ring
          have hval : padicValNat r N = 1 :=
            padicValNat_eq_of_mul_pow hr
              (mul_ne_zero (pow_ne_zero 2 hq.ne_zero) (by norm_num))
              hnot_r_q2_2 hN
          exact Or.inl ⟨by omega, by rw [hval]; exact hN⟩
      · -- b=1,c=1：N=2q^2*r 饱和
        exfalso
        apply hnsat
        have hN : N = q ^ 2 * 2 * r ^ 1 := by
          apply le_antisymm hcapR
          calc q ^ 2 * 2 * r ^ 1 = q ^ 2 * r ^ 1 * 2 ^ 1 := by ring
            _ ≤ N := hge
        have hval : padicValNat r N = 1 :=
          padicValNat_eq_of_mul_pow hr
            (mul_ne_zero (pow_ne_zero 2 hq.ne_zero) (by norm_num))
            hnot_r_q2_2 hN
        exact Or.inl ⟨by omega, by rw [hval]; exact hN⟩
      · -- b=2,c=0：N=q^2*r^2 排除
        exfalso
        apply hqr_card
        apply le_antisymm _ _
        · simpa using hcapT
        · calc q ^ 2 * r ^ 2 = q ^ 2 * r ^ 2 * 2 ^ 0 := by ring
            _ ≤ N := hge
      · -- b=2,c=1：满群排除
        exfalso
        apply hfull
        apply le_antisymm _ _
        · simpa using hcapT
        · calc q ^ 2 * r ^ 2 * 2 = q ^ 2 * r ^ 2 * 2 ^ 1 := by ring
            _ ≤ N := hge
  · by_cases hb1 : b ≤ 1
    · exact Or.inl hb1
    · have hb : b = 2 := by omega
      subst hb
      interval_cases a <;> interval_cases c
      · obtain ⟨m, hm⟩ := hdvdR
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hm; omega
          · exact h
        have hmle : m ≤ 2 := by
          rw [hm] at hcapQ
          simp only [pow_zero, mul_one] at hcapQ
          have h : r ^ 2 * m ≤ r ^ 2 * 2 := hcapQ
          exact Nat.le_of_mul_le_mul_left h (pow_pos hrpos 2)
        interval_cases m
        · exact Or.inr (Or.inl (by rw [hm, mul_one]))
        · exfalso
          apply hnsat
          have hN : N = r ^ 2 * 2 * q ^ 0 := by
            rw [hm]; ring
          have hval : padicValNat q N = 0 :=
            padicValNat_eq_of_mul_pow hq
              (mul_ne_zero (pow_ne_zero 2 hr.ne_zero) (by norm_num))
              hnot_q_r2_2 hN
          exact Or.inr ⟨by omega, by rw [hval]; exact hN⟩
      · exfalso
        apply hnsat
        have hN : N = r ^ 2 * 2 * q ^ 0 := by
          apply le_antisymm _ _
          · simpa using hcapQ
          · calc r ^ 2 * 2 * q ^ 0 = q ^ 0 * r ^ 2 * 2 ^ 1 := by ring
              _ ≤ N := hge
        have hval : padicValNat q N = 0 :=
          padicValNat_eq_of_mul_pow hq
            (mul_ne_zero (pow_ne_zero 2 hr.ne_zero) (by norm_num))
            hnot_q_r2_2 hN
        exact Or.inr ⟨by omega, by rw [hval]; exact hN⟩
      · obtain ⟨m, hm⟩ : q * r ^ 2 ∣ N := by
          have h : q ^ 1 * r ^ 2 * 2 ^ 0 ∣ N := hdvd
          simpa using h
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hm; omega
          · exact h
        have hmle : m ≤ 2 := by
          rw [hm] at hcapQ
          have h : (q * r ^ 2) * m ≤ (q * r ^ 2) * 2 := by
            calc (q * r ^ 2) * m = q * r ^ 2 * m := by ring
              _ ≤ r ^ 2 * 2 * q ^ 1 := hcapQ
              _ = (q * r ^ 2) * 2 := by ring
          exact Nat.le_of_mul_le_mul_left h
            (Nat.mul_pos hqpos (pow_pos hrpos 2))
        interval_cases m
        · exact Or.inr (Or.inr (by rw [hm, mul_one]))
        · exfalso
          apply hnsat
          have hN : N = r ^ 2 * 2 * q ^ 1 := by
            rw [hm]; ring
          have hval : padicValNat q N = 1 :=
            padicValNat_eq_of_mul_pow hq
              (mul_ne_zero (pow_ne_zero 2 hr.ne_zero) (by norm_num))
              hnot_q_r2_2 hN
          exact Or.inr ⟨by omega, by rw [hval]; exact hN⟩
      · exfalso
        apply hnsat
        have hN : N = r ^ 2 * 2 * q ^ 1 := by
          apply le_antisymm hcapQ
          calc r ^ 2 * 2 * q ^ 1 = q ^ 1 * r ^ 2 * 2 ^ 1 := by ring
            _ ≤ N := hge
        have hval : padicValNat q N = 1 :=
          padicValNat_eq_of_mul_pow hq
            (mul_ne_zero (pow_ne_zero 2 hr.ne_zero) (by norm_num))
            hnot_q_r2_2 hN
        exact Or.inr ⟨by omega, by rw [hval]; exact hN⟩
      · exfalso
        apply hqr_card
        apply le_antisymm _ _
        · simpa using hcapT
        · calc q ^ 2 * r ^ 2 = q ^ 2 * r ^ 2 * 2 ^ 0 := by ring
            _ ≤ N := hge
      · exfalso
        apply hfull
        apply le_antisymm _ _
        · simpa using hcapT
        · calc q ^ 2 * r ^ 2 * 2 = q ^ 2 * r ^ 2 * 2 ^ 1 := by ring
            _ ≤ N := hge

/-- **二元双岸标记数二分**：二元核心假设下双岸各自
`a≤1 ∨ N=q² ∨ N=q²r` 且 `b≤1 ∨ N=r² ∨ N=qr²`。 -/
theorem mark_dichotomy_both_of_binary_hyps
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {X' Y' : Finset (Red q r 2)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    (hqr_card : X'.card ≠ q ^ 2 * r ^ 2)
    (hfull : X'.card ≠ q ^ 2 * r ^ 2 * 2)
    (hnsat : ¬ SaturatedBinaryCard q r X'.card) :
    ((markCountQRed X' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) ∧
      (markCountRRed X' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2)) ∧
    ((markCountQRed Y' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) ∧
      (markCountRRed Y' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2)) := by
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have key : ∀ Z W : Finset (Red q r 2), Z.Nonempty →
      IsSpectralPair Z W → Z.card = X'.card →
      (markCountQRed Z ≤ 1 ∨ X'.card = q ^ 2 ∨
          X'.card = q ^ 2 * r) ∧
        (markCountRRed Z ≤ 1 ∨ X'.card = r ^ 2 ∨
          X'.card = q * r ^ 2) := by
    intro Z W hZ hsZW hcardZ
    have hNpos : 0 < Z.card := Finset.card_pos.mpr hZ
    have h := mark_eq_two_binary_arith hq hr hq2 hr2 hqr hNpos
      (markCountQRed_le_two Z) (markCountRRed_le_two Z)
      (markCountTRed_le_one Z)
      (card_le_of_markCountQRed hq hr Nat.prime_two hsZW)
      (card_le_of_markCountRRed hq hr Nat.prime_two hsZW)
      (card_le_of_markCountTRed hq hr Nat.prime_two hsZW)
      (pow_dvd_card_of_mark_le_padicVal hNpos.ne'
        (markCountQRed_le_padicVal hq hr Nat.prime_two hqr hq2
          hZ hsZW))
      (pow_dvd_card_of_mark_le_padicVal hNpos.ne'
        (markCountRRed_le_padicVal hq hr Nat.prime_two hqr hr2
          hZ hsZW))
      (pow_dvd_card_of_mark_le_padicVal hNpos.ne'
        (markCountTRed_le_padicVal hq hr Nat.prime_two hq2 hr2
          hZ hsZW))
      (by rw [hcardZ]; exact hqr_card)
      (by rw [hcardZ]; exact hfull)
      (by rw [hcardZ]; exact hnsat)
    rw [hcardZ] at h
    exact h
  exact ⟨key X' Y' hX' hs rfl,
    key Y' X' hY' hs.symm hs.card_eq.symm⟩

/-- **二元剩余核心收缩版（未证）**：`BinaryRemainingCore7`
多带双岸标记数二分。 -/
def BinaryRemainingCore8 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ TwoFullRed X' → ¬ TwoFullRed Y' →
      ¬ SaturatedBinaryCard q r X'.card →
      MarkPatternRed X' → MarkPatternRed Y' →
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed X' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed X' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed X' →
      markCountQRed X' ≤ padicValNat q X'.card →
      markCountRRed X' ≤ padicValNat r X'.card →
      markCountTRed X' ≤ padicValNat 2 X'.card →
      (markCountQRed X' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed X' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      (markCountQRed Y' ≤ 1 ∨ X'.card = q ^ 2 ∨
        X'.card = q ^ 2 * r) →
      (markCountRRed Y' ≤ 1 ∨ X'.card = r ^ 2 ∨
        X'.card = q * r ^ 2) →
      TilesG X' ∧ TilesG Y'

/-- **二元剩余收缩**：`BinaryRemainingCore8` ⇒
`BinaryRemainingCore7`。 -/
theorem binaryRemainingCore7_of_core8
    (hcore : BinaryRemainingCore8 q r) :
    BinaryRemainingCore7 q r := by
  intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card
    hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT
    hvalQ hvalR hvalT
  have hfull : X'.card ≠ q ^ 2 * r ^ 2 * 2 := by
    intro h
    apply hfull_card
    rw [h]
    simp [Red, Fintype.card_prod, ZMod.card]
    ring
  obtain ⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩ :=
    mark_dichotomy_both_of_binary_hyps hq hr hq2 hr2 hqr hX' hs
      hqr_card hfull hnsat
  exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card
    hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ
    hcapR hcapT hvalQ hvalR hvalT hX1 hX2 hY1 hY2

/-- 二元收缩版 ⇒ `BinaryRemainingSupply'`。 -/
theorem binaryRemainingSupply'_of_core8
    (hcore : BinaryRemainingCore8 q r) :
    BinaryRemainingSupply' q r :=
  binaryRemainingSupply'_of_core7 (binaryRemainingCore7_of_core8 hcore)

/-! ## 5. 含 2 真调用例 -/

/-- 例一（canonical 含 2，`(q,r)=(2,5)`）：形状三支 +
非形状四支真调用完整 canonical 供给；形状型式分类在
`(2,5)` 的具体形式。 -/
theorem example_canonical8_25 :
    ((SupportCore22Shape11 2 5 ∧ SupportCore22ShapeBinQ 2 5 ∧
        SupportCore22ShapeBinR 2 5) ∧
      (SupportCore22NoShape11 2 5 ∧ SupportCore22NoShape10 2 5 ∧
        SupportCore22NoShape01 2 5 ∧
        SupportCore22NoShapeExc 2 5) →
      TwoPrimeCanonicalSupply22 2 5) ∧
    (∀ X₀ : Finset (ZMod (2 ^ 2) × ZMod (5 ^ 2)),
      ((2 ≠ 2 ∧ 5 ≠ 2 ∧ 2 ∣ X₀.card ∧ 5 ∣ X₀.card) ∨
        (2 = 2 ∧ 5 ∣ X₀.card) ∨ (5 = 2 ∧ 2 ∣ X₀.card)) →
      MarkPattern22 2 5 X₀ → SupportShape22 2 5 X₀ →
      (markCountQ22 X₀ = 1 ∧ markCountR22 X₀ = 1 ∧
          X₀.card = 2 * 5) ∨
        ((2 : ℕ) = 2 ∧ markCountQ22 X₀ = 0 ∧
          markCountR22 X₀ = 1 ∧ X₀.card = 5) ∨
        ((5 : ℕ) = 2 ∧ markCountQ22 X₀ = 1 ∧
          markCountR22 X₀ = 0 ∧ X₀.card = 2)) :=
  ⟨fun h => twoPrimeCanonicalSupply22_of_seven h.1 h.2,
    fun X₀ hdiv hpattern hshape =>
      shape_cases (by decide) (by decide) (by decide) hdiv hpattern
        hshape⟩

/-- 例二（奇含 2，`(q,r,t)=(2,5,3)`）：奇收缩版真调用；
奇核心假设下双岸 q/r 标记数 `≤1` 无条件。 -/
theorem example_odd8_253 :
    (OddRemainingCore8 2 5 3 → OddRemainingSupply' 2 5 3) ∧
    (∀ X' Y' : Finset (Red 2 5 3), X'.Nonempty →
      IsSpectralPair X' Y' → 3 ∣ X'.card →
      X'.card ≠ 2 ^ 2 * 5 ^ 2 * 3 →
      ¬ SaturatedOddCard 2 5 3 X'.card →
      (markCountQRed X' ≤ 1 ∧ markCountRRed X' ≤ 1) ∧
        (markCountQRed Y' ≤ 1 ∧ markCountRRed Y' ≤ 1)) :=
  ⟨oddRemainingSupply'_of_core8,
    fun X' Y' hX' hs htN hfull hnsat =>
      markCount_le_one_both_of_odd_hyps (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hX' hs htN
        hfull hnsat⟩

/-- 例三（二元，`(q,r)=(3,5)`，第三轴为 2）：二元收缩版
真调用；核心假设下双岸标记数二分无条件。 -/
theorem example_binary8_35 :
    (BinaryRemainingCore8 3 5 → BinaryRemainingSupply' 3 5) ∧
    (∀ X' Y' : Finset (Red 3 5 2), X'.Nonempty →
      IsSpectralPair X' Y' → X'.card ≠ 3 ^ 2 * 5 ^ 2 →
      X'.card ≠ 3 ^ 2 * 5 ^ 2 * 2 →
      ¬ SaturatedBinaryCard 3 5 X'.card →
      ((markCountQRed X' ≤ 1 ∨ X'.card = 3 ^ 2 ∨
          X'.card = 3 ^ 2 * 5) ∧
        (markCountRRed X' ≤ 1 ∨ X'.card = 5 ^ 2 ∨
          X'.card = 3 * 5 ^ 2)) ∧
      ((markCountQRed Y' ≤ 1 ∨ X'.card = 3 ^ 2 ∨
          X'.card = 3 ^ 2 * 5) ∧
        (markCountRRed Y' ≤ 1 ∨ X'.card = 5 ^ 2 ∨
          X'.card = 3 * 5 ^ 2))) :=
  ⟨binaryRemainingSupply'_of_core8,
    fun X' Y' hX' hs h1 h2 h3 =>
      mark_dichotomy_both_of_binary_hyps (by decide) (by decide)
        (by decide) (by decide) (by decide) hX' hs h1 h2 h3⟩

/-! ## 验收：签名与公理 -/

#check @padicValNat_eq_of_mul_pow
#check @shape_cases
#check @SupportCore22Shape11
#check @SupportCore22ShapeBinQ
#check @SupportCore22ShapeBinR
#check @supportCore22Shape_iff_three
#check @noShape_cases
#check @SupportCore22NoShape11
#check @SupportCore22NoShape10
#check @SupportCore22NoShape01
#check @SupportCore22NoShapeExc
#check @supportCore22NoShape_iff_four
#check @twoPrimeCanonicalSupply22_of_seven
#check @mark_le_one_of_odd_arith
#check @markCount_le_one_both_of_odd_hyps
#check @OddRemainingCore8
#check @oddRemainingCore7_of_core8
#check @mark_eq_two_binary_arith
#check @mark_dichotomy_both_of_binary_hyps
#check @BinaryRemainingCore8
#check @binaryRemainingCore7_of_core8
#check @example_canonical8_25
#check @example_odd8_253
#check @example_binary8_35

#print axioms padicValNat_eq_of_mul_pow
#print axioms shape_cases
#print axioms supportCore22Shape_iff_three
#print axioms noShape_cases
#print axioms supportCore22NoShape_iff_four
#print axioms twoPrimeCanonicalSupply22_of_seven
#print axioms mark_le_one_of_odd_arith
#print axioms markCount_le_one_both_of_odd_hyps
#print axioms oddRemainingCore7_of_core8
#print axioms oddRemainingSupply'_of_core8
#print axioms mark_eq_two_binary_arith
#print axioms mark_dichotomy_both_of_binary_hyps
#print axioms binaryRemainingCore7_of_core8
#print axioms binaryRemainingSupply'_of_core8
#print axioms example_canonical8_25
#print axioms example_odd8_253
#print axioms example_binary8_35

end PaqBRC.SquareBatch8B
