module

public import PaqBRC.SquareBatch5B

@[expose] public section

/-!
# 三平方支线第六批 B 路：两素数核心型式分类 + Red 双轴全满/饱和收缩

纸稿：`note-207.md` §B（两素数 reflection：共同补集来自纯标记表，
混合零覆盖是 support 的实质）、`note-202.md`（r-once 结构定理，
奇剩余 `OddRemainingCore'` 的背景；§§1–4 的 top-line/period 分支
在项目内尚无 Lean 对应物，本文件不冒充）。分支图第五批 B 路剩余：
`TwoPrimeCanonicalCore22` / `SupportCore22`（整除核心 + 双小点数 +
双表不满）、`OddRemainingCore'`、`BinaryRemainingCore'`。
门槛线不动，已有文件不改，只新建本文件。

## 签名审计（先审计，后收缩）

四条签名均非空对式假签名：都要求非空固定岸（support/二元版还
要求真谱对伙伴）与整除核心，结论分别是共同补集 / support /
双岸铺砌，即 Song–Wang 两素数 reflection 与 note-207 §B/D 的
内容；无反例可从空集/饱和点数直接构造（第五批已排除的情形
正是那些）。非空虚性（纸面例子）：两素数 `(q,r)=(2,5)`、
`X₀={(0,5k)}`、`Y₀={(0,j):j<5}` 是真谱对且落入核心整除/
小点数/双表不满；奇 `(2,5,3)` 的 t 线三点集自成谱对且满足
`OddRemainingCore6` 全部假设；二元 `(3,5)` 的 t 线两点集满足
`BinaryRemainingCore6` 全部假设。故收缩目标是真命题的更小
核心，不是把假签名修正掉。例外型式 `(q,r,N)=(2,3,3)`、
标记数 `(0,0)` 在本文件保留为核心分支（未证其不可能，
不冒充已排除）。

## 本文件真证（无 sorry / 占位 / 改命题 / 加假设绕过）

1. **两素数标记型式分类**：核心情形（整除核心 + 双表不满 +
   真伙伴）下固定岸两轴标记数 `(a,b)` 只能是
   `(1,1)`、`(1,0)∧r<q`、`(0,1)∧q<r`，或例外
   `(0,0)∧{q,r}={2,3}∧N=3`。路线：纤维 cap
   `N ≤ r²q^a`、`N ≤ q²r^b`（`card_le_of_pureCount`）+
   标记数 ≤ 赋值。注意 partner 标记数只 ≤ 赋值本身，
   不用错误的「赋值减固定岸标记数」。
2. **support 的混合坏对刻画**：同坐标伙伴比较自动给出纯标记
   （`pureZeroQ22_of_same_snd` / `pureZeroR22_of_same_fst`），
   故 `Support₂` ⟺ 无混合坏对（两坐标皆异、两阶皆未标记）。
   于是 `SupportCore22` 收缩为 `SupportCore22'`
   （型式 + 双表不满 + 无混合坏对结论），
   `TwoPrimeCanonicalCore22` 收缩为 `TwoPrimeCanonicalCore22'`
   （无伙伴时共同补集空真，有伙伴时型式由该伙伴导出）。
3. **Red 任意双轴全满 ⇒ support**：第五批只用了 r/t 双满；
   本文件补 q/r 双满与 q/t 双满（剩余轴差由同 H 比较分离），
   故固定岸任意两轴纯表全满时数字补集给出共同补集。
   `OddRemainingCore'` 收缩为 `OddRemainingCore6`
   （多排除 `TwoFullRed`，即至多一轴全满）。
4. **二元饱和 + 双轴全满收缩**：`BinaryRemainingCore'`
   收缩为 `BinaryRemainingCore6`（多排除双岸 `TwoFullRed`
   与 q/r 轴饱和点数 `N=q²·2·r^{v_r}` / `N=r²·2·q^{v_q}`，
   饱和时 `tiles_q/p_of_saturated` 无条件双岸铺砌）。

含 2 真调用例：canonical/support `(2,5)`、奇 `(2,5,3)`
双轴全满与核心收缩、二元 `(3,5)` 饱和 `N=90`。
下一站：`SupportCore22'` 的混合坏对排除（207 §B 混合零覆盖）、
`OddRemainingCore6`（note-202 结构 + 207 §C/D carry）、
`BinaryRemainingCore6`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch6B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch5B
open PaqBRC.PrefixRankNorm

variable {q r t s : ℕ} [NeZero q] [NeZero r] [NeZero t] [NeZero s]

/-! ## 1. 两轴标记数：定义、满表刻画、纤维 cap、赋值界 -/

/-- `q` 轴标记数（层级 1、2 中纯零点的个数），经
`embedFstAxis` 把 q 轴搬到第三轴后取 `pureCount`。 -/
noncomputable def markCountQ22 (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : ℕ :=
  pureCount (X₀.image TwoPrime.embedFstAxis) 2

/-- `r` 轴标记数，经 `embedSndAxis`。 -/
noncomputable def markCountR22 (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : ℕ :=
  pureCount (X₀.image TwoPrime.embedSndAxis) 2

theorem pureMark_embedFstAxis_iff
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k : ℕ} :
    PureMark (X₀.image TwoPrime.embedFstAxis) k ↔ PureZeroQ22 X₀ k := by
  rw [PureMark, PureZeroQ22,
    Finset.sum_image TwoPrime.embedFstAxis_injective.injOn]
  exact Iff.rfl

theorem pureMark_embedSndAxis_iff
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k : ℕ} :
    PureMark (X₀.image TwoPrime.embedSndAxis) k ↔ PureZeroR22 X₀ k := by
  rw [PureMark, PureZeroR22,
    Finset.sum_image TwoPrime.embedSndAxis_injective.injOn]
  exact Iff.rfl

/-- 指数 2 时标记数 = 2 ⟺ 两层皆标记。 -/
theorem pureCount_two_eq_two_iff {m n ℓ : ℕ} [NeZero m] [NeZero n]
    [NeZero ℓ] {Z : Finset (G m n ℓ 2)} :
    pureCount Z 2 = 2 ↔ PureMark Z 1 ∧ PureMark Z 2 := by
  classical
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  by_cases h1 : PureMark Z 1 <;> by_cases h2 : PureMark Z 2 <;>
    simp [pureCount, pureMarks, hIcc, h1, h2, Finset.filter_insert,
      Finset.filter_singleton]

/-- 指数 2 时标记数 = 1 ⟺ 恰一层标记。 -/
theorem pureCount_two_eq_one_iff {m n ℓ : ℕ} [NeZero m] [NeZero n]
    [NeZero ℓ] {Z : Finset (G m n ℓ 2)} :
    pureCount Z 2 = 1 ↔
      (PureMark Z 1 ∧ ¬ PureMark Z 2) ∨
        (¬ PureMark Z 1 ∧ PureMark Z 2) := by
  classical
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  by_cases h1 : PureMark Z 1 <;> by_cases h2 : PureMark Z 2 <;>
    simp [pureCount, pureMarks, hIcc, h1, h2, Finset.filter_insert,
      Finset.filter_singleton]

theorem markCountQ22_le_two
    (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    markCountQ22 X₀ ≤ 2 :=
  FiberSaturation.pureCount_le _

theorem markCountR22_le_two
    (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) :
    markCountR22 X₀ ≤ 2 :=
  FiberSaturation.pureCount_le _

theorem fullTableQ22_iff_markCount_eq_two
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    FullTableQ22 X₀ ↔ markCountQ22 X₀ = 2 := by
  rw [markCountQ22, pureCount_two_eq_two_iff,
    pureMark_embedFstAxis_iff, pureMark_embedFstAxis_iff]
  constructor
  · intro h
    exact ⟨h 1 le_rfl (by norm_num), h 2 (by norm_num) le_rfl⟩
  · rintro ⟨h1, h2⟩ k hk1 hk2
    interval_cases k
    · exact h1
    · exact h2

theorem fullTableR22_iff_markCount_eq_two
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    FullTableR22 X₀ ↔ markCountR22 X₀ = 2 := by
  rw [markCountR22, pureCount_two_eq_two_iff,
    pureMark_embedSndAxis_iff, pureMark_embedSndAxis_iff]
  constructor
  · intro h
    exact ⟨h 1 le_rfl (by norm_num), h 2 (by norm_num) le_rfl⟩
  · rintro ⟨h1, h2⟩ k hk1 hk2
    interval_cases k
    · exact h1
    · exact h2

theorem markCountQ22_le_one_of_not_full
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : ¬ FullTableQ22 X₀) : markCountQ22 X₀ ≤ 1 := by
  have hle := markCountQ22_le_two X₀
  by_contra hcon
  push Not at hcon
  exact h (fullTableQ22_iff_markCount_eq_two.mpr (by omega))

theorem markCountR22_le_one_of_not_full
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : ¬ FullTableR22 X₀) : markCountR22 X₀ ≤ 1 := by
  have hle := markCountR22_le_two X₀
  by_contra hcon
  push Not at hcon
  exact h (fullTableR22_iff_markCount_eq_two.mpr (by omega))

/-- 标记数 1 的层级刻画（q 轴）：恰一层纯零点。 -/
theorem markCountQ22_eq_one_iff
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    markCountQ22 X₀ = 1 ↔
      (PureZeroQ22 X₀ 1 ∧ ¬ PureZeroQ22 X₀ 2) ∨
        (¬ PureZeroQ22 X₀ 1 ∧ PureZeroQ22 X₀ 2) := by
  rw [markCountQ22, pureCount_two_eq_one_iff,
    pureMark_embedFstAxis_iff, pureMark_embedFstAxis_iff]

/-- 标记数 1 的层级刻画（r 轴）。 -/
theorem markCountR22_eq_one_iff
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} :
    markCountR22 X₀ = 1 ↔
      (PureZeroR22 X₀ 1 ∧ ¬ PureZeroR22 X₀ 2) ∨
        (¬ PureZeroR22 X₀ 1 ∧ PureZeroR22 X₀ 2) := by
  rw [markCountR22, pureCount_two_eq_one_iff,
    pureMark_embedSndAxis_iff, pureMark_embedSndAxis_iff]

/-- **q 轴纤维 cap**：`N ≤ r² · q^(q 轴标记数)`。 -/
theorem card_le_rsq_mul_q_pow_markCountQ
    (hq : q.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    X₀.card ≤ r ^ 2 * q ^ markCountQ22 X₀ := by
  have h := FiberSaturation.card_le_of_pureCount (m := r ^ 2)
    (n := r ^ 0) (ℓ := q) (B := 2) hq
    (TwoPrime.spectralPair_embedFstAxis (spectralPair₂₂_symm hpair))
  rw [Finset.card_image_of_injective _
    TwoPrime.embedFstAxis_injective, ← hpair.card_eq] at h
  simpa [markCountQ22] using h

/-- **r 轴纤维 cap**：`N ≤ q² · r^(r 轴标记数)`。 -/
theorem card_le_qsq_mul_r_pow_markCountR
    (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    X₀.card ≤ q ^ 2 * r ^ markCountR22 X₀ := by
  have h := FiberSaturation.card_le_of_pureCount (m := q ^ 2)
    (n := q ^ 0) (ℓ := r) (B := 2) hr
    (TwoPrime.spectralPair_embedSndAxis (spectralPair₂₂_symm hpair))
  rw [Finset.card_image_of_injective _
    TwoPrime.embedSndAxis_injective, ← hpair.card_eq] at h
  simpa [markCountR22] using h

/-- q 轴标记数 ≤ `v_q(N)`。 -/
theorem markCountQ22_le_padicVal
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    markCountQ22 X₀ ≤ padicValNat q X₀.card := by
  have hY₀ : Y₀.Nonempty := by
    rw [← Finset.card_pos, ← hpair.card_eq]
    exact Finset.card_pos.mpr hX₀
  have hcop : Nat.Coprime q (r ^ 2 * r ^ 0) := by
    simpa using ((Nat.coprime_primes hq hr).mpr hqr).pow_right 2
  have h := FiberSaturation.pureCount_le_padicVal (m := r ^ 2)
    (n := r ^ 0) (ℓ := q) (B := 2) hq hcop
    (TwoPrime.spectralPair_embedFstAxis (spectralPair₂₂_symm hpair)) (hY₀.image _)
  rw [Finset.card_image_of_injective _
    TwoPrime.embedFstAxis_injective, ← hpair.card_eq] at h
  exact h

/-- r 轴标记数 ≤ `v_r(N)`。 -/
theorem markCountR22_le_padicVal
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    markCountR22 X₀ ≤ padicValNat r X₀.card := by
  have hY₀ : Y₀.Nonempty := by
    rw [← Finset.card_pos, ← hpair.card_eq]
    exact Finset.card_pos.mpr hX₀
  have hcop : Nat.Coprime r (q ^ 2 * q ^ 0) := by
    simpa using ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right 2
  have h := FiberSaturation.pureCount_le_padicVal (m := q ^ 2)
    (n := q ^ 0) (ℓ := r) (B := 2) hr hcop
    (TwoPrime.spectralPair_embedSndAxis (spectralPair₂₂_symm hpair)) (hY₀.image _)
  rw [Finset.card_image_of_injective _
    TwoPrime.embedSndAxis_injective, ← hpair.card_eq] at h
  exact h

/-! ## 2. 核心标记型式分类 -/

/-- **核心标记型式**：固定岸标记数 `(a,b)` 的可能形状。
`(1,1)` 平衡型；`(1,0)` 迫使 `r<q`，`(0,1)` 迫使 `q<r`；
`(0,0)` 只剩例外 `(q,r,N)=(2,3,3)` 或镜像。 -/
def MarkPattern22 (q r : ℕ) [NeZero q] [NeZero r]
    (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  (markCountQ22 X₀ = 1 ∧ markCountR22 X₀ = 1) ∨
    (markCountQ22 X₀ = 1 ∧ markCountR22 X₀ = 0 ∧ r < q) ∨
    (markCountQ22 X₀ = 0 ∧ markCountR22 X₀ = 1 ∧ q < r) ∨
    (q = 2 ∧ r = 3 ∧ markCountQ22 X₀ = 0 ∧ markCountR22 X₀ = 0 ∧
      X₀.card = 3) ∨
    (r = 2 ∧ q = 3 ∧ markCountQ22 X₀ = 0 ∧ markCountR22 X₀ = 0 ∧
      X₀.card = 3)

/-- **型式分类**：整除核心 + 双表不满 + 真伙伴 ⇒ 标记型式。
只用纤维 cap 与标记数 ≤ 赋值；双小点数假设不需要。 -/
theorem markPattern22_of_core
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card))
    (hfullQ : ¬ FullTableQ22 X₀) (hfullR : ¬ FullTableR22 X₀) :
    MarkPattern22 q r X₀ := by
  classical
  set a := markCountQ22 X₀ with ha
  set b := markCountR22 X₀ with hb
  have ha1 : a ≤ 1 := markCountQ22_le_one_of_not_full hfullQ
  have hb1 : b ≤ 1 := markCountR22_le_one_of_not_full hfullR
  have hcapQ := card_le_rsq_mul_q_pow_markCountQ hq hpair
  have hcapR := card_le_qsq_mul_r_pow_markCountR hr hpair
  rw [← ha] at hcapQ
  rw [← hb] at hcapR
  unfold MarkPattern22
  rw [← ha, ← hb]
  have hNpos : 0 < X₀.card := Finset.card_pos.mpr hX₀
  have hqpos := hq.pos
  have hrpos := hr.pos
  rcases hdiv with ⟨hq2, hr2, hqN, hrN⟩ | ⟨hq2, hrN⟩ | ⟨hr2, hqN⟩
  · -- 双奇：q∣N、r∣N
    have hqrN : q * r ∣ X₀.card :=
      ((Nat.coprime_primes hq hr).mpr hqr).mul_dvd_of_dvd_of_dvd hqN hrN
    have hqr_le : q * r ≤ X₀.card := Nat.le_of_dvd hNpos hqrN
    interval_cases a <;> interval_cases b
    · -- (0,0)：qr ≤ q² 且 qr ≤ r²，迫使 q=r，矛盾
      exfalso
      simp only [pow_zero, mul_one] at hcapQ hcapR
      have hle1 : q * r ≤ q * q := by
        have h := le_trans hqr_le hcapR
        rwa [pow_two] at h
      have h1 : r ≤ q := Nat.le_of_mul_le_mul_left hle1 hqpos
      have hle2 : r * q ≤ r * r := by
        have h : q * r ≤ r ^ 2 := le_trans hqr_le hcapQ
        rw [pow_two] at h
        rwa [mul_comm] at h
      have h2 : q ≤ r := Nat.le_of_mul_le_mul_left hle2 hrpos
      exact hqr (le_antisymm h2 h1)
    · -- (0,1)：q<r
      refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
      simp only [pow_zero, mul_one] at hcapQ
      have hle : r * q ≤ r * r := by
        have h : q * r ≤ r ^ 2 := le_trans hqr_le hcapQ
        rw [pow_two] at h
        rwa [mul_comm] at h
      have h1 : q ≤ r := Nat.le_of_mul_le_mul_left hle hrpos
      exact lt_of_le_of_ne h1 hqr
    · -- (1,0)：r<q
      refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      simp only [pow_zero, mul_one] at hcapR
      have hle : q * r ≤ q * q := by
        have h := le_trans hqr_le hcapR
        rwa [pow_two] at h
      have h1 : r ≤ q := Nat.le_of_mul_le_mul_left hle hqpos
      exact lt_of_le_of_ne h1 (Ne.symm hqr)
    · exact Or.inl ⟨rfl, rfl⟩
  · -- q=2：r∣N，r≥3
    subst hq2
    have hr3 : 3 ≤ r := by
      have := hr.two_le
      omega
    interval_cases a <;> interval_cases b
    · -- (0,0)：N≤4、r∣N ⇒ r=3、N=3
      simp only [pow_zero, mul_one] at hcapR
      obtain ⟨k, hk⟩ := hrN
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => by
        rw [h, mul_zero] at hk; omega)
      have hr_eq : r = 3 := by
        have h1 : r ≤ X₀.card := by
          rw [hk]; exact Nat.le_mul_of_pos_right r hkpos
        have hr_le : r ≤ 4 := le_trans h1 (by simpa using hcapR)
        interval_cases r
        · rfl
        · norm_num at hr
      subst hr_eq
      have hN3 : X₀.card = 3 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, rfl, rfl, hN3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
    · -- (1,0)：N≤4、2∣N、r∣N、r≥3 不可能
      exfalso
      simp only [pow_zero, mul_one] at hcapR
      have hval := markCountQ22_le_padicVal hq hr hqr hX₀ hpair
      have h2N : 2 ∣ X₀.card := by
        have h1 : (2 : ℕ) ^ 1 ∣ X₀.card :=
          (padicValNat_dvd_iff_le hNpos.ne').mpr (by omega)
        simpa using h1
      have h2rN : 2 * r ∣ X₀.card :=
        ((Nat.coprime_primes (by decide) hr).mpr
          (by omega)).mul_dvd_of_dvd_of_dvd h2N hrN
      have hle := Nat.le_of_dvd hNpos h2rN
      omega
    · exact Or.inl ⟨rfl, rfl⟩
  · -- r=2：镜像
    subst hr2
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    interval_cases a <;> interval_cases b
    · simp only [pow_zero, mul_one] at hcapQ
      obtain ⟨k, hk⟩ := hqN
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => by
        rw [h, mul_zero] at hk; omega)
      have hq_eq : q = 3 := by
        have h1 : q ≤ X₀.card := by
          rw [hk]; exact Nat.le_mul_of_pos_right q hkpos
        have hq_le : q ≤ 4 := le_trans h1 (by simpa using hcapQ)
        interval_cases q
        · rfl
        · norm_num at hq
      subst hq_eq
      have hN3 : X₀.card = 3 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, rfl, rfl, rfl, hN3⟩)))
    · -- (0,1)：N≤4、2∣N、q∣N、q≥3 不可能
      exfalso
      simp only [pow_zero, mul_one] at hcapQ
      have hval := markCountR22_le_padicVal hq hr hqr hX₀ hpair
      have h2N : 2 ∣ X₀.card := by
        have h1 : (2 : ℕ) ^ 1 ∣ X₀.card :=
          (padicValNat_dvd_iff_le hNpos.ne').mpr (by omega)
        simpa using h1
      have h2qN : 2 * q ∣ X₀.card :=
        ((Nat.coprime_primes (by decide) hq).mpr
          (by omega)).mul_dvd_of_dvd_of_dvd h2N hqN
      have hle := Nat.le_of_dvd hNpos h2qN
      omega
    · exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · exact Or.inl ⟨rfl, rfl⟩

/-! ## 3. 同坐标强制标记与混合坏对刻画 -/

/-- **同 r 坐标 ⇒ q 纯标记**：伙伴两点 r 坐标相同、q 差阶
`q^k` 时，固定岸有 q 轴层级 k 纯零点。 -/
theorem pureZeroQ22_of_same_snd
    (hq : q.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀)
    {y z : ZMod (q ^ 2) × ZMod (r ^ 2)} (hy : y ∈ Y₀) (hz : z ∈ Y₀)
    (hr_eq : y.2 = z.2) (hq_ne : y.1 ≠ z.1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hkord : addOrderOf (y.1 - z.1) = q ^ k) :
    PureZeroQ22 X₀ k := by
  classical
  rw [← pureMark_embedFstAxis_iff]
  exact pureMark_of_same_H hq
    (TwoPrime.spectralPair_embedFstAxis (spectralPair₂₂_symm hpair))
    (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    (fun h => hq_ne (by
      have h3 := congrArg (fun w : CRTBox.Crt r r q 2 0 2 => w.2.2) h
      exact h3))
    hr_eq rfl hk1 hk2 hkord

/-- **同 q 坐标 ⇒ r 纯标记**（镜像）。 -/
theorem pureZeroR22_of_same_fst
    (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀)
    {y z : ZMod (q ^ 2) × ZMod (r ^ 2)} (hy : y ∈ Y₀) (hz : z ∈ Y₀)
    (hq_eq : y.1 = z.1) (hr_ne : y.2 ≠ z.2)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hkord : addOrderOf (y.2 - z.2) = r ^ k) :
    PureZeroR22 X₀ k := by
  classical
  rw [← pureMark_embedSndAxis_iff]
  exact pureMark_of_same_H hr
    (TwoPrime.spectralPair_embedSndAxis (spectralPair₂₂_symm hpair))
    (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    (fun h => hr_ne (by
      have h3 := congrArg (fun w : CRTBox.Crt q q r 2 0 2 => w.2.2) h
      exact h3))
    hq_eq rfl hk1 hk2 hkord

/-- **无混合坏对**：伙伴两点两坐标皆异时，q 差阶与 r 差阶
至少一个是固定岸纯标记层级。这是 207 §B 混合零覆盖在
(2,2) 的精确剩余内容。 -/
def NoMixedBadPair22
    (X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  ∀ y ∈ Y₀, ∀ z ∈ Y₀, y.1 ≠ z.1 → y.2 ≠ z.2 →
    ∀ k l : ℕ, 1 ≤ k → k ≤ 2 → 1 ≤ l → l ≤ 2 →
      addOrderOf (y.1 - z.1) = q ^ k →
      addOrderOf (y.2 - z.2) = r ^ l →
      PureZeroQ22 X₀ k ∨ PureZeroR22 X₀ l

/-- **support ⟺ 无混合坏对**（真谱对下）：同坐标情形由
同坐标强制标记自动分离，只剩混合情形。 -/
theorem support₂_iff_noMixedBadPair22
    (hq : q.Prime) (hr : r.Prime) (_hs : s.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    BranchCover.Support₂ s Y₀ X₀ ↔ NoMixedBadPair22 X₀ Y₀ := by
  classical
  constructor
  · intro hsup y hy z hz hq_ne hr_ne k l hk1 hk2 hl1 hl2 hkord hlord
    rw [BranchCover.Support₂, CRTBox.support_iff] at hsup
    obtain ⟨i, m, hm1, hm2, hmord, hmark⟩ := hsup
      (embed22 s y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      (embed22 s z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
      (fun h => hq_ne (congrArg (fun w : CRTBox.Crt q r s 2 2 0 => w.1) h))
    fin_cases i
    · left
      have hm_eq : m = k :=
        Nat.pow_right_injective hq.two_le (hmord.symm.trans hkord)
      subst hm_eq
      exact pureZero_embed22_axis_zero.mp hmark
    · right
      have hm_eq : m = l :=
        Nat.pow_right_injective hr.two_le (hmord.symm.trans hlord)
      subst hm_eq
      exact pureZero_embed22_axis_one.mp hmark
    · simp [CRTBox.axes] at hm2
      omega
  · intro hbad
    rw [BranchCover.Support₂, CRTBox.support_iff]
    intro y hy z hz hne
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
    have hne₀ : y₀ ≠ z₀ := fun h => hne (by rw [h])
    by_cases hq_eq : y₀.1 = z₀.1
    · have hr_ne : y₀.2 ≠ z₀.2 := fun h => hne₀ (Prod.ext hq_eq h)
      obtain ⟨l, hl1, hl2, hlord⟩ :=
        TwoPrimeV7.exists_order_pow_of_ne hr hr_ne
      refine ⟨1, l, hl1, by simpa [CRTBox.axes] using hl2, ?_, ?_⟩
      · show addOrderOf (y₀.2 - z₀.2) = r ^ l
        exact hlord
      · exact pureZero_embed22_axis_one.mpr
          (pureZeroR22_of_same_fst hr hpair hy₀ hz₀ hq_eq hr_ne
            hl1 hl2 hlord)
    · by_cases hr_eq : y₀.2 = z₀.2
      · obtain ⟨k, hk1, hk2, hkord⟩ :=
          TwoPrimeV7.exists_order_pow_of_ne hq hq_eq
        refine ⟨0, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
        · show addOrderOf (y₀.1 - z₀.1) = q ^ k
          exact hkord
        · exact pureZero_embed22_axis_zero.mpr
            (pureZeroQ22_of_same_snd hq hpair hy₀ hz₀ hr_eq hq_eq
              hk1 hk2 hkord)
      · obtain ⟨k, hk1, hk2, hkord⟩ :=
          TwoPrimeV7.exists_order_pow_of_ne hq hq_eq
        obtain ⟨l, hl1, hl2, hlord⟩ :=
          TwoPrimeV7.exists_order_pow_of_ne hr hr_eq
        rcases hbad y₀ hy₀ z₀ hz₀ hq_eq hr_eq k l hk1 hk2 hl1 hl2
            hkord hlord with hmark | hmark
        · refine ⟨0, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
          · show addOrderOf (y₀.1 - z₀.1) = q ^ k
            exact hkord
          · exact pureZero_embed22_axis_zero.mpr hmark
        · refine ⟨1, l, hl1, by simpa [CRTBox.axes] using hl2, ?_, ?_⟩
          · show addOrderOf (y₀.2 - z₀.2) = r ^ l
            exact hlord
          · exact pureZero_embed22_axis_one.mpr hmark

/-! ## 4. 两素数核心收缩：型式 + 无混合坏对 -/

/-- **support 核心收缩版（未证）**：`SupportCore22` 再加
双表不满与标记型式，结论换成无混合坏对（与 support 等价，
见 `support₂_iff_noMixedBadPair22`）。一轴纯表全满情形已由
第五批无条件闭合，不在此列。 -/
def SupportCore22' (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        MarkPattern22 q r X₀ →
        NoMixedBadPair22 X₀ Y₀

/-- **support 收缩**：`SupportCore22'` ⇒ `SupportCore22`。
一轴全满走第五批 support 子情形；双表不满时型式分类 +
无混合坏对刻画给出 support。 -/
theorem supportCore22_of_supportCore22'
    (hcore : SupportCore22' q r) : SupportCore22 q r := by
  classical
  intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
  by_cases hfullQ : FullTableQ22 X₀
  · exact support₂_of_fullTableQ22 hq hr hs hpair hfullQ
  · by_cases hfullR : FullTableR22 X₀
    · exact support₂_of_fullTableR22 hq hr hs hpair hfullR
    · exact (support₂_iff_noMixedBadPair22 hq hr hs hpair).mpr
        (hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
          hfullQ hfullR
          (markPattern22_of_core hq hr hqr hX₀ hpair hdiv hfullQ
            hfullR))

/-- support 收缩版 ⇒ 完整 canonical 供给（经第五批组装）。 -/
theorem twoPrimeCanonicalSupply22_of_supportCore22'
    (hcore : SupportCore22' q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_supportCore
    (supportCore22_of_supportCore22' hcore)

/-- **canonical 核心收缩版（未证）**：`TwoPrimeCanonicalCore22`
再加标记型式。型式只依赖固定岸，故共同补集的选取仍不依赖
伙伴；无伙伴时原核心空真（见下条收缩证明）。 -/
def TwoPrimeCanonicalCore22' (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)), X₀.Nonempty →
      ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
        (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
      X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
      ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
      MarkPattern22 q r X₀ →
      ∃ C₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2)),
        ∀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
          IsSpectralPair₂₂ X₀ Y₀ → TilesWith Y₀ C₀

/-- **canonical 收缩**：`TwoPrimeCanonicalCore22'` ⇒
`TwoPrimeCanonicalCore22`。有伙伴时型式由任一伙伴导出；
无伙伴时任取补集空真。 -/
theorem twoPrimeCanonicalCore22_of_core22'
    (hcore : TwoPrimeCanonicalCore22' q r) :
    TwoPrimeCanonicalCore22 q r := by
  classical
  intro hq hr hqr X₀ hX₀ hdiv hle1 hle2 hfullQ hfullR
  by_cases hex : ∃ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
      IsSpectralPair₂₂ X₀ Y₀
  · obtain ⟨Y₀, hpair⟩ := hex
    exact hcore hq hr hqr X₀ hX₀ hdiv hle1 hle2 hfullQ hfullR
      (markPattern22_of_core hq hr hqr hX₀ hpair hdiv hfullQ hfullR)
  · exact ⟨∅, fun Y₀ hpair => absurd ⟨Y₀, hpair⟩ hex⟩

/-- canonical 收缩版 ⇒ 完整 canonical 供给。 -/
theorem twoPrimeCanonicalSupply22_of_core22'
    (hcore : TwoPrimeCanonicalCore22' q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_core
    (twoPrimeCanonicalCore22_of_core22' hcore)

/-! ## 5. Red 任意双轴全满 ⇒ support ⇒ 数字补集共同补集

第五批 `FullTablesRed` 只含 r/t 双满。本节补 q 轴：任意两轴
纯表全满时，剩余轴的差由同 H 比较分离（note-207 §B 的
support 机制在三轴的完整形式）。 -/

/-- `Red` 固定岸 q 轴纯表全满（层级 1、2 皆纯零点）。 -/
def FullTableQRed (X' : Finset (Red q r t)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 2 → CRTBox.PureZero (X'.image redToG) 0 k

/-- `Red` 固定岸 r 轴纯表全满。 -/
def FullTableRRed (X' : Finset (Red q r t)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 2 → CRTBox.PureZero (X'.image redToG) 1 k

/-- `Red` 固定岸 t 轴纯表全满（指数 1，只层级 1）。 -/
def FullTableTRed (X' : Finset (Red q r t)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 1 → CRTBox.PureZero (X'.image redToG) 2 k

/-- **任意双轴全满**：三轴中至少两轴纯表全满。 -/
def TwoFullRed (X' : Finset (Red q r t)) : Prop :=
  (FullTableQRed X' ∧ FullTableRRed X') ∨
    (FullTableQRed X' ∧ FullTableTRed X') ∨
    (FullTableRRed X' ∧ FullTableTRed X')

/-- 第五批 `FullTablesRed`（r/t 双满）是 `TwoFullRed` 的一支。 -/
theorem twoFullRed_of_fullTablesRed
    {X' : Finset (Red q r t)} (h : FullTablesRed X') :
    TwoFullRed X' :=
  Or.inr (Or.inr ⟨h.1, h.2⟩)

/-- **q/r 双满 ⇒ support**：q、r 差由全满表分离；q、r 皆同
而 t 差时同 H 比较给出 t 纯标记。 -/
theorem support_red_of_fullQR
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y')
    (hQ : FullTableQRed X') (hR : FullTableRRed X') :
    CRTBox.Support (Y'.image redToG) (X'.image redToG) := by
  classical
  rw [CRTBox.support_iff]
  intro y hy z hz hne
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
  have hne₀ : y₀ ≠ z₀ := fun h => hne (by rw [h])
  by_cases hq_eq : y₀.1 = z₀.1
  · by_cases hr_eq : y₀.2.1 = z₀.2.1
    · have ht_ne : (redToG y₀).2.2 ≠ (redToG z₀).2.2 := by
        intro h
        exact hne₀ (redToG.injective (Prod.ext hq_eq (Prod.ext hr_eq h)))
      obtain ⟨k, hk1, hk2, hkord⟩ :=
        TwoPrimeV7.exists_order_pow_of_ne ht ht_ne
      refine ⟨2, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
      · show addOrderOf ((redToG y₀).2.2 - (redToG z₀).2.2) = t ^ k
        exact hkord
      · rw [TwoPrimeV7.pureZero_axis_two_iff]
        exact pureMark_of_same_H ht (spectralPair_image_redToG hs).symm
          (Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩)
          (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩)
          (fun h => hne₀ (redToG.injective h)) hq_eq hr_eq hk1 hk2
          hkord
    · obtain ⟨k, hk1, hk2, hkord⟩ :=
        TwoPrimeV7.exists_order_pow_of_ne hr hr_eq
      refine ⟨1, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, hR k hk1 hk2⟩
      show addOrderOf (y₀.2.1 - z₀.2.1) = r ^ k
      exact hkord
  · obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hq hq_eq
    refine ⟨0, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, hQ k hk1 hk2⟩
    show addOrderOf (y₀.1 - z₀.1) = q ^ k
    exact hkord

/-- **q/t 双满 ⇒ support**：q、t 差由全满表分离；q、t 皆同
而 r 差时交换后两轴、同 H 比较给出 r 纯标记。 -/
theorem support_red_of_fullQT
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y')
    (hQ : FullTableQRed X') (hT : FullTableTRed X') :
    CRTBox.Support (Y'.image redToG) (X'.image redToG) := by
  classical
  rw [CRTBox.support_iff]
  intro y hy z hz hne
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
  have hne₀ : y₀ ≠ z₀ := fun h => hne (by rw [h])
  by_cases hq_eq : y₀.1 = z₀.1
  · by_cases ht_eq : (redToG y₀).2.2 = (redToG z₀).2.2
    · have hr_ne : y₀.2.1 ≠ z₀.2.1 := by
        intro h
        apply hne₀
        exact redToG.injective (Prod.ext hq_eq (Prod.ext h ht_eq))
      obtain ⟨k, hk1, hk2, hkord⟩ :=
        TwoPrimeV7.exists_order_pow_of_ne hr hr_ne
      refine ⟨1, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, ?_⟩
      · show addOrderOf (y₀.2.1 - z₀.2.1) = r ^ k
        exact hkord
      · rw [TwoPrimeV7.pureZero_axis_one_iff]
        have hs_swap := FiberSaturation.spectralPair_swap23
          (spectralPair_image_redToG hs).symm
        exact pureMark_of_same_H hr hs_swap
          (Finset.mem_image.mpr ⟨redToG y₀,
            Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩, rfl⟩)
          (Finset.mem_image.mpr ⟨redToG z₀,
            Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩, rfl⟩)
          (fun h => hne₀ (redToG.injective
            ((FiberSaturation.axisSwap23 q r t 2 2 1).injective h)))
          hq_eq ht_eq hk1 hk2 hkord
    · obtain ⟨k, hk1, hk2, hkord⟩ :=
        TwoPrimeV7.exists_order_pow_of_ne ht ht_eq
      refine ⟨2, k, hk1, by simpa [CRTBox.axes] using hk2, ?_,
        hT k hk1 hk2⟩
      show addOrderOf ((redToG y₀).2.2 - (redToG z₀).2.2) = t ^ k
      exact hkord
  · obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hq hq_eq
    refine ⟨0, k, hk1, by simpa [CRTBox.axes] using hk2, ?_, hQ k hk1 hk2⟩
    show addOrderOf (y₀.1 - z₀.1) = q ^ k
    exact hkord

/-- **任意双轴全满 ⇒ 数字补集共同补集**：固定岸 `TwoFullRed`
时，`digitComplementRed X'` 铺砌一切伙伴。 -/
theorem tilesWith_digitComplementRed_of_twoFull
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') (hfull : TwoFullRed X') :
    TilesWith Y' (digitComplementRed X') := by
  rcases hfull with ⟨hQ, hR⟩ | ⟨hQ, hT⟩ | ⟨hR, hT⟩
  · exact tilesWith_digitComplementRed_of_support hq hr ht hqr hqt
      hrt hX' hs (support_red_of_fullQR hq hr ht hs hQ hR)
  · exact tilesWith_digitComplementRed_of_support hq hr ht hqr hqt
      hrt hX' hs (support_red_of_fullQT hq hr ht hs hQ hT)
  · exact tilesWith_digitComplementRed_of_fullTables hq hr ht hqr
      hqt hrt hX' hs ⟨hR, hT⟩

/-! ## 6. 奇剩余收缩：至多一轴全满 -/

/-- **奇剩余核心收缩版（未证）**：`OddRemainingCore'` 多排除
固定岸任意双轴全满（`TwoFullRed`），即至多一轴纯表全满。
note-202 r-once 结构 + note-207 §C/D carry 的剩余内容在此。 -/
def OddRemainingCore6 (q r t : ℕ) [NeZero q] [NeZero r] [NeZero t] :
    Prop :=
  q.Prime → r.Prime → t.Prime → t ≠ 2 → q ≠ r → t ≠ q → t ≠ r →
    ∀ X' : Finset (Red q r t), X'.Nonempty →
      t ∣ X'.card → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r t) →
      ¬ TwoFullRed X' →
      ¬ (q ^ 2 * r * t < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **奇剩余收缩**：`OddRemainingCore6` ⇒ `OddRemainingCore'`。
双轴全满时数字补集无条件给出共同补集。 -/
theorem oddRemainingCore'_of_core6
    (hcore : OddRemainingCore6 q r t) :
    OddRemainingCore' q r t := by
  classical
  intro hq hr ht ht2 hqr htq htr X' hX' htN hsat hfull_card
    _hfull hlarge
  by_cases htwo : TwoFullRed X'
  · exact ⟨digitComplementRed X', fun Y' hs =>
      tilesWith_digitComplementRed_of_twoFull hq hr ht hqr
        (Ne.symm htq) (Ne.symm htr) hX' hs htwo⟩
  · exact hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat
      hfull_card htwo hlarge

/-- 奇收缩版 ⇒ `OddRemainingSupply'`（经第五批组装）。 -/
theorem oddRemainingSupply'_of_core6
    (hcore : OddRemainingCore6 q r t) :
    OddRemainingSupply' q r t :=
  oddRemainingSupply'_of_core (oddRemainingCore'_of_core6 hcore)

/-! ## 7. 二元剩余收缩：双岸双轴全满与 q/r 轴饱和 -/

/-- **二元饱和点数**：`N = q²·2·r^{v_r(N)}`（`v_r ≤ 2`）或
`N = r²·2·q^{v_q(N)}`（`v_q ≤ 2`）。饱和时纤维 cap 取等，
自由位补集无条件铺砌（207 §A 共指标终端的本形状形式）。 -/
def SaturatedBinaryCard (q r N : ℕ) : Prop :=
  (padicValNat r N ≤ 2 ∧ N = q ^ 2 * 2 * r ^ padicValNat r N) ∨
    (padicValNat q N ≤ 2 ∧ N = r ^ 2 * 2 * q ^ padicValNat q N)

/-- `CRTBox.Tiles`（redToG 像）⇒ `TilesG`（原集），补集取原像。 -/
theorem tilesG_red_of_tiles_image_redToG
    {X' : Finset (Red q r t)}
    (h : CRTBox.Tiles (X'.image redToG)) : TilesG X' := by
  classical
  obtain ⟨T, hT⟩ := h
  exact ⟨redToG ⁻¹' T,
    tilesWith_preimage redToG (fun a b => map_add redToG a b)
      (fun a b => map_sub redToG a b) redToG.injective.injOn hT⟩

/-- **r 轴饱和 ⇒ 双岸铺砌**：`N = q²·2·r^v`、`v = v_r(N) ≤ 2`。 -/
theorem tiles_both_red_of_saturated_r
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hr2 : r ≠ 2)
    {X' Y' : Finset (Red q r 2)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    {v : ℕ} (hv : v ≤ 2) (hcard : X'.card = q ^ 2 * 2 * r ^ v)
    (hval : padicValNat r X'.card = v) :
    TilesG X' ∧ TilesG Y' := by
  classical
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hcardY : Y'.card = q ^ 2 * 2 * r ^ v := by
    rw [← hs.card_eq]; exact hcard
  have hvalY : padicValNat r Y'.card = v := by
    rw [← hs.card_eq]; exact hval
  have hsat : ∀ Z' W' : Finset (Red q r 2), Z'.Nonempty →
      IsSpectralPair Z' W' → Z'.card = q ^ 2 * 2 * r ^ v →
      padicValNat r Z'.card = v → TilesG Z' := by
    intro Z' W' hZ' hsZW hcardZ hvalZ
    refine tilesG_red_of_tiles_image_redToG ?_
    refine (FiberSaturation.tiles_q_of_saturated (p := q) (q := r)
      (r := 2) (a := 2) (b := 2) (c := 1) hr hqr (by omega) hq
      Nat.prime_two (spectralPair_image_redToG hsZW) (hZ'.image _)
      hv ?_ ?_).1
    · rw [Finset.card_image_of_injective _ redToG.injective, hcardZ]
      ring
    · rw [Finset.card_image_of_injective _ redToG.injective]
      exact hvalZ
  exact ⟨hsat X' Y' hX' hs hcard hval,
    hsat Y' X' hY' hs.symm hcardY hvalY⟩

/-- **q 轴饱和 ⇒ 双岸铺砌**（镜像）。 -/
theorem tiles_both_red_of_saturated_q
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hq2 : q ≠ 2)
    {X' Y' : Finset (Red q r 2)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    {v : ℕ} (hv : v ≤ 2) (hcard : X'.card = r ^ 2 * 2 * q ^ v)
    (hval : padicValNat q X'.card = v) :
    TilesG X' ∧ TilesG Y' := by
  classical
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hcardY : Y'.card = r ^ 2 * 2 * q ^ v := by
    rw [← hs.card_eq]; exact hcard
  have hvalY : padicValNat q Y'.card = v := by
    rw [← hs.card_eq]; exact hval
  have hsat : ∀ Z' W' : Finset (Red q r 2), Z'.Nonempty →
      IsSpectralPair Z' W' → Z'.card = r ^ 2 * 2 * q ^ v →
      padicValNat q Z'.card = v → TilesG Z' := by
    intro Z' W' hZ' hsZW hcardZ hvalZ
    refine tilesG_red_of_tiles_image_redToG ?_
    refine (FiberSaturation.tiles_p_of_saturated (p := q) (q := r)
      (r := 2) (a := 2) (b := 2) (c := 1) hq hqr (by omega) hr
      Nat.prime_two (spectralPair_image_redToG hsZW) (hZ'.image _)
      hv ?_ ?_).1
    · rw [Finset.card_image_of_injective _ redToG.injective, hcardZ]
      ring
    · rw [Finset.card_image_of_injective _ redToG.injective]
      exact hvalZ
  exact ⟨hsat X' Y' hX' hs hcard hval,
    hsat Y' X' hY' hs.symm hcardY hvalY⟩

/-- 饱和点数 ⇒ 双岸铺砌。 -/
theorem tiles_both_red_of_saturatedBinaryCard
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    {X' Y' : Finset (Red q r 2)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    (hsat : SaturatedBinaryCard q r X'.card) :
    TilesG X' ∧ TilesG Y' := by
  rcases hsat with ⟨hv, hcard⟩ | ⟨hv, hcard⟩
  · exact tiles_both_red_of_saturated_r hq hr hqr hr2 hX' hs hv hcard rfl
  · exact tiles_both_red_of_saturated_q hq hr hqr hq2 hX' hs hv hcard rfl

/-- **二元剩余核心收缩版（未证）**：`BinaryRemainingCore'`
多排除双岸任意双轴全满与 q/r 轴饱和点数。 -/
def BinaryRemainingCore6 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ 2 → r ≠ 2 → q ≠ r →
    ∀ X' Y' : Finset (Red q r 2), X'.Nonempty →
      IsSpectralPair X' Y' →
      X'.card ≠ 1 → X'.card ≠ q ^ 2 * r ^ 2 →
      X'.card ≠ Fintype.card (Red q r 2) →
      ¬ (q ^ 2 * r * 2 < X'.card ∧ q ^ 2 * r ^ 2 < X'.card) →
      ¬ (TwoFullRed X' ∧ TwoFullRed Y') →
      ¬ SaturatedBinaryCard q r X'.card →
      TilesG X' ∧ TilesG Y'

/-- **二元剩余收缩**：`BinaryRemainingCore6` ⇒
`BinaryRemainingCore'`。饱和走饱和铺砌；双岸双轴全满走
数字补集双向铺砌。 -/
theorem binaryRemainingCore'_of_core6
    (hcore : BinaryRemainingCore6 q r) :
    BinaryRemainingCore' q r := by
  classical
  intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat_card hfull_card
    hlarge _hfull
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  by_cases hsat : SaturatedBinaryCard q r X'.card
  · exact tiles_both_red_of_saturatedBinaryCard hq hr hqr hq2 hr2 hX' hs hsat
  · by_cases htwo : TwoFullRed X' ∧ TwoFullRed Y'
    · exact ⟨⟨digitComplementRed Y',
          tilesWith_digitComplementRed_of_twoFull hq hr Nat.prime_two
            hqr hq2 hr2 hY' hs.symm htwo.2⟩,
        ⟨digitComplementRed X',
          tilesWith_digitComplementRed_of_twoFull hq hr Nat.prime_two
            hqr hq2 hr2 hX' hs htwo.1⟩⟩
    · exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat_card
        hfull_card hlarge htwo hsat

/-- 二元收缩版 ⇒ `BinaryRemainingSupply'`（经第五批组装）。 -/
theorem binaryRemainingSupply'_of_core6
    (hcore : BinaryRemainingCore6 q r) :
    BinaryRemainingSupply' q r :=
  binaryRemainingSupply'_of_core (binaryRemainingCore'_of_core6 hcore)

/-! ## 8. 含 2 真调用例 -/

/-- 例一（canonical/support 含 2，`(q,r)=(2,5)`）：收缩版
核心真调用完整 canonical 供给。 -/
theorem example_canonical6_25 :
    (SupportCore22' 2 5 → TwoPrimeCanonicalSupply22 2 5) ∧
    (TwoPrimeCanonicalCore22' 2 5 → TwoPrimeCanonicalSupply22 2 5) :=
  ⟨twoPrimeCanonicalSupply22_of_supportCore22',
    twoPrimeCanonicalSupply22_of_core22'⟩

/-- 例二（奇含 2，`(q,r,t)=(2,5,3)`）：奇收缩版真调用；
固定岸双轴全满时共同补集无条件（数字补集）。 -/
theorem example_odd6_253 :
    (OddRemainingCore6 2 5 3 → OddRemainingSupply' 2 5 3) ∧
    (∀ X' Y' : Finset (Red 2 5 3), X'.Nonempty →
      IsSpectralPair X' Y' → TwoFullRed X' →
      TilesWith Y' (digitComplementRed X')) :=
  ⟨oddRemainingSupply'_of_core6,
    fun X' Y' hX' hs hfull =>
      tilesWith_digitComplementRed_of_twoFull (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hX' hs hfull⟩

/-- 例三（二元，`(q,r)=(3,5)`）：二元收缩版真调用；
饱和点数 `N=90=3²·2·5¹` 时双岸铺砌无条件。 -/
theorem example_binary6_35 :
    (BinaryRemainingCore6 3 5 → BinaryRemainingSupply' 3 5) ∧
    (∀ X' Y' : Finset (Red 3 5 2), X'.Nonempty →
      IsSpectralPair X' Y' → X'.card = 90 →
      TilesG X' ∧ TilesG Y') := by
  refine ⟨binaryRemainingSupply'_of_core6, fun X' Y' hX' hs hN => ?_⟩
  refine tiles_both_red_of_saturated_r (by decide) (by decide)
    (by decide) (by decide) hX' hs (v := 1) (by norm_num) (by omega) ?_
  rw [hN]
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply le_antisymm
  · by_contra h
    push Not at h
    have hdvd : (5 : ℕ) ^ 2 ∣ 90 :=
      (padicValNat_dvd_iff_le (by norm_num)).mpr h
    norm_num at hdvd
  · exact (padicValNat_dvd_iff_le (by norm_num)).mp (by norm_num)

/-! ## 验收：签名与公理 -/

#check @markCountQ22
#check @markCountR22
#check @card_le_rsq_mul_q_pow_markCountQ
#check @card_le_qsq_mul_r_pow_markCountR
#check @MarkPattern22
#check @markPattern22_of_core
#check @pureZeroQ22_of_same_snd
#check @pureZeroR22_of_same_fst
#check @NoMixedBadPair22
#check @support₂_iff_noMixedBadPair22
#check @SupportCore22'
#check @supportCore22_of_supportCore22'
#check @TwoPrimeCanonicalCore22'
#check @twoPrimeCanonicalCore22_of_core22'
#check @FullTableQRed
#check @TwoFullRed
#check @support_red_of_fullQR
#check @support_red_of_fullQT
#check @tilesWith_digitComplementRed_of_twoFull
#check @OddRemainingCore6
#check @oddRemainingCore'_of_core6
#check @SaturatedBinaryCard
#check @tiles_both_red_of_saturatedBinaryCard
#check @BinaryRemainingCore6
#check @binaryRemainingCore'_of_core6
#check @example_canonical6_25
#check @example_odd6_253
#check @example_binary6_35

#print axioms card_le_rsq_mul_q_pow_markCountQ
#print axioms markPattern22_of_core
#print axioms pureZeroQ22_of_same_snd
#print axioms support₂_iff_noMixedBadPair22
#print axioms supportCore22_of_supportCore22'
#print axioms twoPrimeCanonicalCore22_of_core22'
#print axioms support_red_of_fullQR
#print axioms support_red_of_fullQT
#print axioms tilesWith_digitComplementRed_of_twoFull
#print axioms oddRemainingCore'_of_core6
#print axioms tiles_both_red_of_saturatedBinaryCard
#print axioms binaryRemainingCore'_of_core6
#print axioms example_canonical6_25
#print axioms example_odd6_253
#print axioms example_binary6_35

end PaqBRC.SquareBatch6B
