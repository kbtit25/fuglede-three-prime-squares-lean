module

public import PaqBRC.SquareBatch8B

@[expose] public section

/-!
# 三平方支线第九批 B 路：坏对单型 pinpoint + 非形状伙伴细化 + Core9

纸稿：`note-207.md` §B（两素数 reflection：混合零覆盖是 support
的实质）、`note-202.md`（r-once 结构：top-line/period 分支在项目
内尚无 Lean 对应物，本文件不冒充）。分支图第八批 B 路剩余：
形状三支坏对排除、非形状四支不存在性、
`OddRemainingCore8`、`BinaryRemainingCore8` 本体。
已有文件不改，只新建本文件。

## 本批真证（无 sorry / 占位 / 改命题 / 加假设绕过）

1. **形状坏对单型 pinpoint（等价）**：标记数 `=1` 即恰一层标记。
   形状 `(1,1)` 支的无混合坏对恰等价于「伙伴无一对比较同时取
   两轴未标记层级阶」`¬BadPairAt Y₀ k₀ l₀`（`k₀,l₀` 为未标记
   层级）；二元素数支恰等价于「伙伴任一对不同点的另一轴差阶
   不是未标记层级阶」（同坐标情形由同坐标强制标记排除，故连
   坐标相异条件都可去掉）。于是三支核心分别与
   `∀ k₀ l₀, SupportCore22Shape11At k₀ l₀`、
   `∀ l₀, SupportCore22ShapeBinQAt l₀`、
   `∀ k₀, SupportCore22ShapeBinRAt k₀` 等价——每支剩余内容被
   pinpoint 为单一比较型式的排除。推论：二元支标记层级为 2 时
   伙伴不同点另一轴差阶恒为满阶平方；标记层级为 1 时恒非满阶。
2. **非形状伙伴/赋值/case 细化（等价）**：四支各与带伙伴标记
   赋值界、精确赋值、case 分裂的 primed 核心等价：
   `(1,1)` 支乘子 `m=q / m=r / ¬q∣m∧¬r∣m` 三案（第三案伙伴
   标记数双 `≤1` 且满足标记型式）；`(1,0)/(0,1)` 支双奇案
   精确赋值 `v=1`、二元案乘子 `m∈{2,3,4}` 逐值；例外支伙伴
   标记数与双坐标单射 pinpoint。
3. **奇 Core9（等价）**：`OddRemainingCore9` 在 Core8 之上多带
   型式简化（双岸至多一轴全满自动）、伙伴 cap/赋值界、
   `q^a r^b t ∣ N` 整除合并与乘子下界；与 Core8 等价真证。
4. **二元 Core9 五案（等价）**：`BinaryRemainingCore8` 恰分裂为
   通用案（双岸 q/r 标记数皆 `≤1`）与四个特殊点数案
   `N=q²/q²r/r²/qr²`（各带赋值迫使的标记数消失/界与伙伴
   cap/赋值界），五案合取与 Core8 等价。

未证本体（不冒充）：单型坏对排除本身（207 §B 混合零覆盖）、
非形状 primed 四支不存在性（Song–Wang 核心）、
`OddRemainingCore9`（note-202 结构 + 207 §C/D carry）、
二元五案本体。

含 2 真调用例：canonical `(2,5)` pinpoint 七支 ⇒ 完整供给；
奇 `(2,5,3)` Core9 ⇒ 供给 + 伙伴非双满；二元 `(3,5)`（第三
轴 2）五案 ⇒ 供给。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch9B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch5B
open PaqBRC.SquareBatch6B
open PaqBRC.SquareBatch7B
open PaqBRC.SquareBatch8B
open PaqBRC.PrefixRankNorm

variable {q r t s : ℕ} [NeZero q] [NeZero r] [NeZero t] [NeZero s]

/-! ## 0. 赋值工具 -/

/-- 素数不整除另一素数幂。 -/
theorem not_prime_dvd_prime_pow {p u : ℕ} (hp : p.Prime)
    (hu : u.Prime) (hpu : p ≠ u) (a : ℕ) : ¬ p ∣ u ^ a := by
  intro hd
  rcases Nat.eq_zero_or_pos a with h | h
  · rw [h, pow_zero] at hd
    have := Nat.le_of_dvd one_pos hd
    have := hp.two_le
    omega
  · have h1 : p ∣ u := hp.dvd_of_dvd_pow hd
    exact hpu ((Nat.prime_dvd_prime_iff_eq hp hu).mp h1)

/-- `v_q(q * r * m) = 1`（`q ∤ m`，不同素数）。 -/
theorem padicValNat_q_mul_mul_of_not_dvd
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {m : ℕ} (hm : m ≠ 0) (hqm : ¬ q ∣ m) :
    padicValNat q (q * r * m) = 1 := by
  apply padicValNat_eq_of_mul_pow hq
    (mul_ne_zero hr.ne_zero hm) _ (by ring)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
  · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
  · exact hqm h

/-- `v_r(q * r * m) = 1`（`r ∤ m`，镜像）。 -/
theorem padicValNat_r_mul_mul_of_not_dvd
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {m : ℕ} (hm : m ≠ 0) (hrm : ¬ r ∣ m) :
    padicValNat r (q * r * m) = 1 := by
  apply padicValNat_eq_of_mul_pow hr
    (mul_ne_zero hq.ne_zero hm) _ (by ring)
  intro hd
  rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
  · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
  · exact hrm h

/-! ## 1. 形状坏对单型 pinpoint -/

/-- **指定层级坏对**：伙伴两点两坐标皆异、q 差阶 `q^k`、
r 差阶 `r^l`。 -/
def BadPairAt (Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (k l : ℕ) : Prop :=
  ∃ y ∈ Y₀, ∃ z ∈ Y₀, y.1 ≠ z.1 ∧ y.2 ≠ z.2 ∧
    addOrderOf (y.1 - z.1) = q ^ k ∧
    addOrderOf (y.2 - z.2) = r ^ l

/-- **r 轴指定层级坏对**（q 坐标相异、r 差阶 `r^l`）。 -/
def BadPairRAt (Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (l : ℕ) : Prop :=
  ∃ y ∈ Y₀, ∃ z ∈ Y₀, y.1 ≠ z.1 ∧ y.2 ≠ z.2 ∧
    addOrderOf (y.2 - z.2) = r ^ l

/-- **q 轴指定层级坏对**（镜像）。 -/
def BadPairQAt (Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)))
    (k : ℕ) : Prop :=
  ∃ y ∈ Y₀, ∃ z ∈ Y₀, y.1 ≠ z.1 ∧ y.2 ≠ z.2 ∧
    addOrderOf (y.1 - z.1) = q ^ k

/-- **单型 pinpoint（双轴）**：两轴各恰一层未标记
（`k₀`/`l₀` 未标记、其余层级皆标记）时，无混合坏对恰等价于
无 `(k₀,l₀)` 型坏对。 -/
theorem noMixedBadPair22_iff_not_badPairAt
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k₀ l₀ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀2 : k₀ ≤ 2) (hl₀1 : 1 ≤ l₀) (hl₀2 : l₀ ≤ 2)
    (hQnot : ¬ PureZeroQ22 X₀ k₀) (hRnot : ¬ PureZeroR22 X₀ l₀)
    (hQother : ∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k)
    (hRother : ∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) :
    NoMixedBadPair22 X₀ Y₀ ↔ ¬ BadPairAt Y₀ k₀ l₀ := by
  constructor
  · intro hbad ⟨y, hy, z, hz, h1, h2, hk, hl⟩
    rcases hbad y hy z hz h1 h2 k₀ l₀ hk₀1 hk₀2 hl₀1 hl₀2 hk hl with
      h | h
    · exact hQnot h
    · exact hRnot h
  · intro hnot y hy z hz h1 h2 k l hk1 hk2 hl1 hl2 hkord hlord
    by_cases hk : k = k₀
    · right
      apply hRother l hl1 hl2
      intro hl
      apply hnot
      exact ⟨y, hy, z, hz, h1, h2, by rw [hkord, hk], by rw [hlord, hl]⟩
    · exact Or.inl (hQother k hk1 hk2 hk)


/-- **单型 pinpoint（r 轴）**：q 轴无标记、r 轴恰 `l₀` 未标记
时，无混合坏对恰等价于无 r 轴 `l₀` 型坏对。 -/
theorem noMixedBadPair22_iff_not_badPairRAt
    (hq : q.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {l₀ : ℕ}
    (hl₀1 : 1 ≤ l₀) (hl₀2 : l₀ ≤ 2)
    (hQnone : ∀ k, 1 ≤ k → k ≤ 2 → ¬ PureZeroQ22 X₀ k)
    (hRnot : ¬ PureZeroR22 X₀ l₀)
    (hRother : ∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l)
    (_hpair : IsSpectralPair₂₂ X₀ Y₀) :
    NoMixedBadPair22 X₀ Y₀ ↔ ¬ BadPairRAt Y₀ l₀ := by
  constructor
  · intro hbad ⟨y, hy, z, hz, h1, h2, hl⟩
    obtain ⟨k, hk1, hk2, hkord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hq h1
    rcases hbad y hy z hz h1 h2 k l₀ hk1 hk2 hl₀1 hl₀2 hkord hl with
      h | h
    · exact hQnone k hk1 hk2 h
    · exact hRnot h
  · intro hnot y hy z hz h1 h2 k l hk1 hk2 hl1 hl2 _ hlord
    by_cases hl : l = l₀
    · exact absurd ⟨y, hy, z, hz, h1, h2, by rw [hlord, hl]⟩ hnot
    · exact Or.inr (hRother l hl1 hl2 hl)

/-- **单型 pinpoint（q 轴，镜像）**。 -/
theorem noMixedBadPair22_iff_not_badPairQAt
    (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k₀ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀2 : k₀ ≤ 2)
    (hRnone : ∀ l, 1 ≤ l → l ≤ 2 → ¬ PureZeroR22 X₀ l)
    (hQnot : ¬ PureZeroQ22 X₀ k₀)
    (hQother : ∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k)
    (_hpair : IsSpectralPair₂₂ X₀ Y₀) :
    NoMixedBadPair22 X₀ Y₀ ↔ ¬ BadPairQAt Y₀ k₀ := by
  constructor
  · intro hbad ⟨y, hy, z, hz, h1, h2, hk⟩
    obtain ⟨l, hl1, hl2, hlord⟩ :=
      TwoPrimeV7.exists_order_pow_of_ne hr h2
    rcases hbad y hy z hz h1 h2 k₀ l hk₀1 hk₀2 hl1 hl2 hk hlord with
      h | h
    · exact hQnot h
    · exact hRnone l hl1 hl2 h
  · intro hnot y hy z hz h1 h2 k l hk1 hk2 hl1 hl2 hkord _
    by_cases hk : k = k₀
    · exact absurd ⟨y, hy, z, hz, h1, h2, by rw [hkord, hk]⟩ hnot
    · exact Or.inl (hQother k hk1 hk2 hk)

/-- **去掉坐标条件（r 轴）**：同 q 坐标的伙伴比较自动给出
r 纯标记，故无 r 轴 `l₀` 型坏对恰等价于伙伴任一对不同点的
r 差阶都不是 `r^l₀`。 -/
theorem not_badPairRAt_iff_forall_order_ne
    (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {l₀ : ℕ}
    (hl₀1 : 1 ≤ l₀) (hl₀2 : l₀ ≤ 2)
    (hRnot : ¬ PureZeroR22 X₀ l₀)
    (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    ¬ BadPairRAt Y₀ l₀ ↔
      ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z →
        addOrderOf (y.2 - z.2) ≠ r ^ l₀ := by
  constructor
  · intro hnot y hy z hz hne hord
    by_cases hfst : y.1 = z.1
    · have hsnd : y.2 ≠ z.2 :=
        fun h => hne (Prod.ext hfst h)
      exact hRnot (pureZeroR22_of_same_fst hr hpair hy hz hfst hsnd
        hl₀1 hl₀2 hord)
    · have hsnd : y.2 ≠ z.2 := by
        intro h
        rw [h, sub_self, addOrderOf_zero] at hord
        have h1 : 1 < r ^ l₀ :=
          one_lt_pow₀ hr.one_lt (by omega)
        omega
      exact hnot ⟨y, hy, z, hz, hfst, hsnd, hord⟩
  · intro hforall ⟨y, hy, z, hz, h1, _, hl⟩
    exact hforall y hy z hz (fun h => h1 (congrArg Prod.fst h)) hl

/-- **去掉坐标条件（q 轴，镜像）**。 -/
theorem not_badPairQAt_iff_forall_order_ne
    (hq : q.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k₀ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀2 : k₀ ≤ 2)
    (hQnot : ¬ PureZeroQ22 X₀ k₀)
    (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    ¬ BadPairQAt Y₀ k₀ ↔
      ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z →
        addOrderOf (y.1 - z.1) ≠ q ^ k₀ := by
  constructor
  · intro hnot y hy z hz hne hord
    by_cases hsnd : y.2 = z.2
    · have hfst : y.1 ≠ z.1 :=
        fun h => hne (Prod.ext h hsnd)
      exact hQnot (pureZeroQ22_of_same_snd hq hpair hy hz hsnd hfst
        hk₀1 hk₀2 hord)
    · have hfst : y.1 ≠ z.1 := by
        intro h
        rw [h, sub_self, addOrderOf_zero] at hord
        have h1 : 1 < q ^ k₀ :=
          one_lt_pow₀ hq.one_lt (by omega)
        omega
      exact hnot ⟨y, hy, z, hz, hfst, hsnd, hord⟩
  · intro hforall ⟨y, hy, z, hz, h1, _, hk⟩
    exact hforall y hy z hz (fun h => h1 (congrArg Prod.fst h)) hk

/-- 二元支标记层级 2（未标记 1）时伙伴不同点 r 差阶恒满阶。 -/
theorem order_snd_eq_rsq_of_not_badPairRAt_one
    (hq : q.Prime) (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hmarkQ : markCountQ22 X₀ = 0)
    (hRnot : ¬ PureZeroR22 X₀ 1)
    (hnot : ¬ BadPairRAt Y₀ 1) :
    ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z →
      addOrderOf (y.2 - z.2) = r ^ 2 := by
  intro y hy z hz hne
  have hne1 := (not_badPairRAt_iff_forall_order_ne hr le_rfl
    (by norm_num) hRnot hpair).mp hnot y hy z hz hne
  have hsnd : y.2 ≠ z.2 := by
    intro h
    exact hne (injOn_snd_of_markCountQ22_eq_zero hq hpair hmarkQ
      (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) h)
  obtain ⟨l, hl1, hl2, hlord⟩ :=
    TwoPrimeV7.exists_order_pow_of_ne hr hsnd
  have hl : l = 2 := by
    by_contra h
    interval_cases l
    · exact hne1 hlord
    · exact h rfl
  rw [hlord, hl]

/-- 二元支标记层级 1（未标记 2）时伙伴不同点 r 差阶恒非满阶。 -/
theorem order_snd_ne_rsq_of_not_badPairRAt_two
    (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hRnot : ¬ PureZeroR22 X₀ 2)
    (hnot : ¬ BadPairRAt Y₀ 2) :
    ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z →
      addOrderOf (y.2 - z.2) ≠ r ^ 2 :=
  (not_badPairRAt_iff_forall_order_ne hr (by norm_num) le_rfl
    hRnot hpair).mp hnot

/-- 二元镜像支标记层级 2 时伙伴不同点 q 差阶恒满阶。 -/
theorem order_fst_eq_qsq_of_not_badPairQAt_one
    (hq : q.Prime) (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hmarkR : markCountR22 X₀ = 0)
    (hQnot : ¬ PureZeroQ22 X₀ 1)
    (hnot : ¬ BadPairQAt Y₀ 1) :
    ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z →
      addOrderOf (y.1 - z.1) = q ^ 2 := by
  intro y hy z hz hne
  have hne1 := (not_badPairQAt_iff_forall_order_ne hq le_rfl
    (by norm_num) hQnot hpair).mp hnot y hy z hz hne
  have hfst : y.1 ≠ z.1 := by
    intro h
    exact hne (injOn_fst_of_markCountR22_eq_zero hr hpair hmarkR
      (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) h)
  obtain ⟨k, hk1, hk2, hkord⟩ :=
    TwoPrimeV7.exists_order_pow_of_ne hq hfst
  have hk : k = 2 := by
    by_contra h
    interval_cases k
    · exact hne1 hkord
    · exact h rfl
  rw [hkord, hk]

/-- 二元镜像支标记层级 1 时伙伴不同点 q 差阶恒非满阶。 -/
theorem order_fst_ne_qsq_of_not_badPairQAt_two
    (hq : q.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hQnot : ¬ PureZeroQ22 X₀ 2)
    (hnot : ¬ BadPairQAt Y₀ 2) :
    ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z →
      addOrderOf (y.1 - z.1) ≠ q ^ 2 :=
  (not_badPairQAt_iff_forall_order_ne hq (by norm_num) le_rfl
    hQnot hpair).mp hnot

/-! ### 形状三支的 pinpoint 核心与等价 -/

/-- **形状 `(1,1)` pinpoint 核心**：未标记层级 `(k₀,l₀)` 时
结论只剩无 `(k₀,l₀)` 型坏对。 -/
def SupportCore22Shape11At (q r k₀ l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → 1 ≤ k₀ → k₀ ≤ 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        X₀.card = q * r →
        ¬ PureZeroQ22 X₀ k₀ → ¬ PureZeroR22 X₀ l₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        ¬ BadPairAt Y₀ k₀ l₀

/-- 标记数 1 时未标记层级的存在性（q 轴）。 -/
theorem exists_unmarkedQ_of_markCount_eq_one
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : markCountQ22 X₀ = 1) :
    ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ 2 ∧ ¬ PureZeroQ22 X₀ k₀ ∧
      ∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k := by
  rcases markCountQ22_eq_one_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨2, by norm_num, le_rfl, h2, fun k hk1 hk2 hk => ?_⟩
    interval_cases k
    · exact h1
    · exact absurd rfl hk
  · refine ⟨1, le_rfl, by norm_num, h1, fun k hk1 hk2 hk => ?_⟩
    interval_cases k
    · exact absurd rfl hk
    · exact h2

/-- 标记数 1 时未标记层级的存在性（r 轴）。 -/
theorem exists_unmarkedR_of_markCount_eq_one
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : markCountR22 X₀ = 1) :
    ∃ l₀, 1 ≤ l₀ ∧ l₀ ≤ 2 ∧ ¬ PureZeroR22 X₀ l₀ ∧
      ∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l := by
  rcases markCountR22_eq_one_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨2, by norm_num, le_rfl, h2, fun l hl1 hl2 hl => ?_⟩
    interval_cases l
    · exact h1
    · exact absurd rfl hl
  · refine ⟨1, le_rfl, by norm_num, h1, fun l hl1 hl2 hl => ?_⟩
    interval_cases l
    · exact absurd rfl hl
    · exact h2

/-- **形状 `(1,1)` pinpoint 等价**。 -/
theorem supportCore22Shape11_iff_forall_at :
    SupportCore22Shape11 q r ↔
      ∀ k₀ l₀, SupportCore22Shape11At q r k₀ l₀ := by
  constructor
  · intro hcore k₀ l₀ hq hr hqr hk₀1 hk₀2 hl₀1 hl₀2 s _ hs hqs hrs
      X₀ Y₀ hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN
      hQnot hRnot hQother hRother
    exact (noMixedBadPair22_iff_not_badPairAt hk₀1 hk₀2 hl₀1 hl₀2
      hQnot hRnot hQother hRother).mp
      (hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR ha hb hN)
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hN
    obtain ⟨k₀, hk₀1, hk₀2, hQnot, hQother⟩ :=
      exists_unmarkedQ_of_markCount_eq_one ha
    obtain ⟨l₀, hl₀1, hl₀2, hRnot, hRother⟩ :=
      exists_unmarkedR_of_markCount_eq_one hb
    exact (noMixedBadPair22_iff_not_badPairAt hk₀1 hk₀2 hl₀1 hl₀2
      hQnot hRnot hQother hRother).mpr
      (hcore k₀ l₀ hq hr hqr hk₀1 hk₀2 hl₀1 hl₀2 s hs hqs hrs X₀ Y₀
        hX₀ hpair hdiv hle1 hle2 hfullQ hfullR ha hb hN hQnot hRnot
        hQother hRother)

/-- **形状二元素数支 q=2 pinpoint 核心**。 -/
def SupportCore22ShapeBinQAt (q r l₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → q = 2 → 1 ≤ l₀ → l₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        r ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 →
        X₀.card = r →
        ¬ PureZeroR22 X₀ l₀ →
        (∀ l, 1 ≤ l → l ≤ 2 → l ≠ l₀ → PureZeroR22 X₀ l) →
        ¬ BadPairRAt Y₀ l₀

/-- **形状二元素数支 q=2 pinpoint 等价**。 -/
theorem supportCore22ShapeBinQ_iff_forall_at :
    SupportCore22ShapeBinQ q r ↔
      ∀ l₀, SupportCore22ShapeBinQAt q r l₀ := by
  constructor
  · intro hcore l₀ hq hr hqr hq2 hl₀1 hl₀2 s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother
    exact (noMixedBadPair22_iff_not_badPairRAt hq hl₀1 hl₀2
      (fun k hk1 hk2 =>
        not_pureZeroQ22_of_markCount_eq_zero ha hk1 hk2)
      hRnot hRother hpair).mp
      (hcore hq hr hqr hq2 s hs hqs hrs X₀ Y₀ hX₀ hpair hrN hle1
        hle2 hfullQ hfullR ha hb hN)
  · intro hcore hq hr hqr hq2 s _ hs hqs hrs X₀ Y₀ hX₀ hpair hrN
      hle1 hle2 hfullQ hfullR ha hb hN
    obtain ⟨l₀, hl₀1, hl₀2, hRnot, hRother⟩ :=
      exists_unmarkedR_of_markCount_eq_one hb
    exact (noMixedBadPair22_iff_not_badPairRAt hq hl₀1 hl₀2
      (fun k hk1 hk2 =>
        not_pureZeroQ22_of_markCount_eq_zero ha hk1 hk2)
      hRnot hRother hpair).mpr
      (hcore l₀ hq hr hqr hq2 hl₀1 hl₀2 s hs hqs hrs X₀ Y₀ hX₀
        hpair hrN hle1 hle2 hfullQ hfullR ha hb hN hRnot hRother)

/-- **形状二元素数支 r=2 pinpoint 核心（镜像）**。 -/
def SupportCore22ShapeBinRAt (q r k₀ : ℕ)
    [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r → r = 2 → 1 ≤ k₀ → k₀ ≤ 2 →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        q ∣ X₀.card →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 0 →
        X₀.card = q →
        ¬ PureZeroQ22 X₀ k₀ →
        (∀ k, 1 ≤ k → k ≤ 2 → k ≠ k₀ → PureZeroQ22 X₀ k) →
        ¬ BadPairQAt Y₀ k₀

/-- **形状二元素数支 r=2 pinpoint 等价**。 -/
theorem supportCore22ShapeBinR_iff_forall_at :
    SupportCore22ShapeBinR q r ↔
      ∀ k₀, SupportCore22ShapeBinRAt q r k₀ := by
  constructor
  · intro hcore k₀ hq hr hqr hr2 hk₀1 hk₀2 s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother
    exact (noMixedBadPair22_iff_not_badPairQAt hr hk₀1 hk₀2
      (fun l hl1 hl2 =>
        not_pureZeroR22_of_markCount_eq_zero hb hl1 hl2)
      hQnot hQother hpair).mp
      (hcore hq hr hqr hr2 s hs hqs hrs X₀ Y₀ hX₀ hpair hqN hle1
        hle2 hfullQ hfullR ha hb hN)
  · intro hcore hq hr hqr hr2 s _ hs hqs hrs X₀ Y₀ hX₀ hpair hqN
      hle1 hle2 hfullQ hfullR ha hb hN
    obtain ⟨k₀, hk₀1, hk₀2, hQnot, hQother⟩ :=
      exists_unmarkedQ_of_markCount_eq_one ha
    exact (noMixedBadPair22_iff_not_badPairQAt hr hk₀1 hk₀2
      (fun l hl1 hl2 =>
        not_pureZeroR22_of_markCount_eq_zero hb hl1 hl2)
      hQnot hQother hpair).mpr
      (hcore k₀ hq hr hqr hr2 hk₀1 hk₀2 s hs hqs hrs X₀ Y₀ hX₀
        hpair hqN hle1 hle2 hfullQ hfullR ha hb hN hQnot hQother)

/-! ## 2. 非形状四支伙伴/赋值/case 细化（等价） -/

/-- 奇素数不被 2 整除。 -/
theorem not_two_dvd_prime_ne_two {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : ¬ 2 ∣ p := by
  intro hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm

/-- **非形状 `(1,1)` 细化核心**：乘子三案 + 精确赋值 +
伙伴标记界；第三案伙伴双标记数 `≤1` 且满足标记型式。 -/
def SupportCore22NoShape11' (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        markCountQ22 X₀ = 1 → markCountR22 X₀ = 1 →
        (∃ m, X₀.card = q * r * m ∧ 2 ≤ m ∧ m ≤ q ∧ m ≤ r ∧
          X₀.card ≠ 3 ∧
          ((m = q ∧ padicValNat q X₀.card = 2 ∧
              padicValNat r X₀.card = 1) ∨
            (m = r ∧ padicValNat q X₀.card = 1 ∧
              padicValNat r X₀.card = 2) ∨
            (¬ q ∣ m ∧ ¬ r ∣ m ∧ padicValNat q X₀.card = 1 ∧
              padicValNat r X₀.card = 1 ∧
              markCountQ22 Y₀ ≤ 1 ∧ markCountR22 Y₀ ≤ 1 ∧
              MarkPattern22 q r Y₀))) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        False

/-- **非形状 `(1,1)` 细化等价**。 -/
theorem supportCore22NoShape11_iff_prime :
    SupportCore22NoShape11' q r ↔ SupportCore22NoShape11 q r := by
  constructor
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb ⟨m, hm, hm2, hmq, hmr⟩
    have hmpos : 0 < m := by omega
    have hcard3 : X₀.card ≠ 3 := by
      rw [hm]
      have h1 : 2 * 2 * 2 ≤ q * r * m :=
        Nat.mul_le_mul (Nat.mul_le_mul hq.two_le hr.two_le) hm2
      omega
    have hpartnerQ := markCountQ22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    have hpartnerR := markCountR22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb ⟨m, hm, hm2, hmq, hmr, hcard3, ?_⟩
      hpartnerQ hpartnerR
    by_cases hqm : q ∣ m
    · have hmq' : m = q :=
        le_antisymm hmq (Nat.le_of_dvd hmpos hqm)
      refine Or.inl ⟨hmq', ?_, ?_⟩
      · rw [hm, hmq']
        apply padicValNat_eq_of_mul_pow hq hr.ne_zero _ (by ring)
        intro hd
        exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
      · rw [hm, hmq']
        exact padicValNat_r_mul_mul_of_not_dvd hq hr hqr hq.ne_zero
          (fun hd => hqr
            ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm)
    · by_cases hrm : r ∣ m
      · have hmr' : m = r :=
          le_antisymm hmr (Nat.le_of_dvd hmpos hrm)
        refine Or.inr (Or.inl ⟨hmr', ?_, ?_⟩)
        · rw [hm, hmr']
          exact padicValNat_q_mul_mul_of_not_dvd hq hr hqr hr.ne_zero
            (fun hd => hqr
              ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd))
        · rw [hm, hmr']
          apply padicValNat_eq_of_mul_pow hr hq.ne_zero _ (by ring)
          intro hd
          exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm
      · have hvq : padicValNat q X₀.card = 1 := by
          rw [hm]
          exact padicValNat_q_mul_mul_of_not_dvd hq hr hqr
            hmpos.ne' hqm
        have hvr : padicValNat r X₀.card = 1 := by
          rw [hm]
          exact padicValNat_r_mul_mul_of_not_dvd hq hr hqr
            hmpos.ne' hrm
        have ha' : markCountQ22 Y₀ ≤ 1 := by
          rw [hvq] at hpartnerQ; exact hpartnerQ
        have hb' : markCountR22 Y₀ ≤ 1 := by
          rw [hvr] at hpartnerR; exact hpartnerR
        have hpattern : MarkPattern22 q r Y₀ := by
          rcases partner_full_or_pattern22 hq hr hqr hX₀ hpair hdiv
            with h | h | h
          · rw [fullTableQ22_iff_markCount_eq_two] at h; omega
          · rw [fullTableR22_iff_markCount_eq_two] at h; omega
          · exact h
        exact Or.inr (Or.inr ⟨hqm, hrm, hvq, hvr, ha', hb',
          hpattern⟩)
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb ⟨m, hm, hm2, hmq, hmr, _, _⟩ _ _
    exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb ⟨m, hm, hm2, hmq, hmr⟩

/-- **非形状 `(1,0)` 细化核心**：双奇案 `¬q∣m`、精确赋值
`v_q=1`、伙伴 q 标记数 `≤1`；二元案乘子逐值与精确赋值。 -/
def SupportCore22NoShape10' (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
            1 ≤ m ∧ r * m ≤ q ∧ ¬ q ∣ m ∧
            padicValNat q X₀.card = 1 ∧
            markCountQ22 Y₀ ≤ 1) ∨
          (r = 2 ∧ ∃ m, X₀.card = q * m ∧
            ((m = 2 ∧ padicValNat 2 X₀.card = 1 ∧
                padicValNat q X₀.card = 1) ∨
              (m = 3 ∧ padicValNat 2 X₀.card = 0) ∨
              (m = 4 ∧ padicValNat 2 X₀.card = 2 ∧
                padicValNat q X₀.card = 1)))) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        False

/-- **非形状 `(1,0)` 细化等价**。 -/
theorem supportCore22NoShape10_iff_prime :
    SupportCore22NoShape10' q r ↔ SupportCore22NoShape10 q r := by
  constructor
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hrq hm
    have hpartnerQ := markCountQ22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    have hpartnerR := markCountR22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hrq ?_ hpartnerQ hpartnerR
    rcases hm with ⟨hq2, hr2, m, hm, hm1, hrm⟩ | ⟨hr2, m, hm, hm2, hm4⟩
    · refine Or.inl ⟨hq2, hr2, m, hm, hm1, hrm, ?_, ?_, ?_⟩
      · intro hqm
        have h1 : q ≤ m := Nat.le_of_dvd (by omega) hqm
        have h2 : 2 * q ≤ r * m :=
          Nat.mul_le_mul hr.two_le h1
        omega
      · rw [hm]
        exact padicValNat_q_mul_mul_of_not_dvd hq hr hqr
          (by omega) (fun hqm => by
            have h1 : q ≤ m := Nat.le_of_dvd (by omega) hqm
            have h2 : 2 * q ≤ r * m :=
              Nat.mul_le_mul hr.two_le h1
            omega)
      · have hvq : padicValNat q X₀.card = 1 := by
          rw [hm]
          exact padicValNat_q_mul_mul_of_not_dvd hq hr hqr
            (by omega) (fun hqm => by
              have h1 : q ≤ m := Nat.le_of_dvd (by omega) hqm
              have h2 : 2 * q ≤ r * m :=
                Nat.mul_le_mul hr.two_le h1
              omega)
        rw [hvq] at hpartnerQ
        exact hpartnerQ
    · have hq2 : q ≠ 2 := by omega
      refine Or.inr ⟨hr2, m, hm, ?_⟩
      interval_cases m
      · refine Or.inl ⟨rfl, ?_, ?_⟩
        · rw [hm]
          exact padicValNat_eq_of_mul_pow (p := 2) (M := q) (b := 1)
            Nat.prime_two hq.ne_zero
            (not_two_dvd_prime_ne_two hq hq2) (by ring)
        · rw [hm]
          apply padicValNat_eq_of_mul_pow (M := 2) (b := 1) hq
            (by norm_num) _ (by ring)
          intro hd
          have h1 := Nat.le_of_dvd (by norm_num) hd
          have h2 := hq.two_le
          omega
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        rw [hm]
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h | h
        · exact not_two_dvd_prime_ne_two hq hq2 h
        · norm_num at h
      · refine Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)
        · rw [hm]
          exact padicValNat_eq_of_mul_pow (p := 2) (M := q) (b := 2)
            Nat.prime_two hq.ne_zero
            (not_two_dvd_prime_ne_two hq hq2) (by ring)
        · rw [hm]
          apply padicValNat_eq_of_mul_pow (M := 4) (b := 1) hq
            (by norm_num) _ (by ring)
          intro hd
          have h1 : ¬ q ∣ 2 ^ 2 :=
            not_prime_dvd_prime_pow hq Nat.prime_two hq2 2
          exact h1 (by simpa using hd)
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hrq hm _ _
    refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hrq ?_
    rcases hm with ⟨hq2, hr2, m, hm, hm1, hrm, _, _, _⟩ |
      ⟨hr2, m, hm, hmcase⟩
    · exact Or.inl ⟨hq2, hr2, m, hm, hm1, hrm⟩
    · refine Or.inr ⟨hr2, m, hm, ?_, ?_⟩ <;>
        rcases hmcase with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        norm_num

/-- **非形状 `(0,1)` 细化核心（镜像）**。 -/
def SupportCore22NoShape01' (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
            1 ≤ m ∧ q * m ≤ r ∧ ¬ r ∣ m ∧
            padicValNat r X₀.card = 1 ∧
            markCountR22 Y₀ ≤ 1) ∨
          (q = 2 ∧ ∃ m, X₀.card = r * m ∧
            ((m = 2 ∧ padicValNat 2 X₀.card = 1 ∧
                padicValNat r X₀.card = 1) ∨
              (m = 3 ∧ padicValNat 2 X₀.card = 0) ∨
              (m = 4 ∧ padicValNat 2 X₀.card = 2 ∧
                padicValNat r X₀.card = 1)))) →
        markCountQ22 Y₀ ≤ padicValNat q X₀.card →
        markCountR22 Y₀ ≤ padicValNat r X₀.card →
        False

/-- **非形状 `(0,1)` 细化等价**。 -/
theorem supportCore22NoShape01_iff_prime :
    SupportCore22NoShape01' q r ↔ SupportCore22NoShape01 q r := by
  constructor
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hqr' hm
    have hpartnerQ := markCountQ22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    have hpartnerR := markCountR22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hqr' ?_ hpartnerQ hpartnerR
    rcases hm with ⟨hq2, hr2, m, hm, hm1, hqm⟩ | ⟨hq2, m, hm, hm2, hm4⟩
    · have hnot : ¬ r ∣ m := fun hrm => by
        have h1 : r ≤ m := Nat.le_of_dvd (by omega) hrm
        have h2 : 2 * r ≤ q * m :=
          Nat.mul_le_mul hq.two_le h1
        omega
      have hvr : padicValNat r X₀.card = 1 := by
        rw [hm]
        exact padicValNat_r_mul_mul_of_not_dvd hq hr hqr
          (by omega) hnot
      refine Or.inl ⟨hq2, hr2, m, hm, hm1, hqm, hnot, hvr, ?_⟩
      rw [hvr] at hpartnerR
      exact hpartnerR
    · have hr2 : r ≠ 2 := by omega
      refine Or.inr ⟨hq2, m, hm, ?_⟩
      interval_cases m
      · refine Or.inl ⟨rfl, ?_, ?_⟩
        · rw [hm]
          exact padicValNat_eq_of_mul_pow (p := 2) (M := r) (b := 1)
            Nat.prime_two hr.ne_zero
            (not_two_dvd_prime_ne_two hr hr2) (by ring)
        · rw [hm]
          apply padicValNat_eq_of_mul_pow (M := 2) (b := 1) hr
            (by norm_num) _ (by ring)
          intro hd
          have h1 := Nat.le_of_dvd (by norm_num) hd
          have h2 := hq.two_le
          omega
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        rw [hm]
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h | h
        · exact not_two_dvd_prime_ne_two hr hr2 h
        · norm_num at h
      · refine Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)
        · rw [hm]
          exact padicValNat_eq_of_mul_pow (p := 2) (M := r) (b := 2)
            Nat.prime_two hr.ne_zero
            (not_two_dvd_prime_ne_two hr hr2) (by ring)
        · rw [hm]
          apply padicValNat_eq_of_mul_pow (M := 4) (b := 1) hr
            (by norm_num) _ (by ring)
          intro hd
          have h1 : ¬ r ∣ 2 ^ 2 :=
            not_prime_dvd_prime_pow hr Nat.prime_two hr2 2
          exact h1 (by simpa using hd)
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hqr' hm _ _
    refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR ha hb hqr' ?_
    rcases hm with ⟨hq2, hr2, m, hm, hm1, hqm, _, _, _⟩ |
      ⟨hq2, m, hm, hmcase⟩
    · exact Or.inl ⟨hq2, hr2, m, hm, hm1, hqm⟩
    · refine Or.inr ⟨hq2, m, hm, ?_, ?_⟩ <;>
        rcases hmcase with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        norm_num

/-- **非形状例外支细化核心**：伙伴双坐标单射、伙伴标记数
pinpoint。 -/
def SupportCore22NoShapeExc' (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
        Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) →
        ((q = 2 ∧ r = 3 ∧ markCountQ22 Y₀ = 0 ∧
            markCountR22 Y₀ ≤ 1) ∨
          (r = 2 ∧ q = 3 ∧ markCountR22 Y₀ = 0 ∧
            markCountQ22 Y₀ ≤ 1)) →
        False

/-- **非形状例外支细化等价**。 -/
theorem supportCore22NoShapeExc_iff_prime :
    SupportCore22NoShapeExc' q r ↔ SupportCore22NoShapeExc q r := by
  constructor
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR hm
    have hpartnerQ := markCountQ22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    have hpartnerR := markCountR22_partner_le_padicVal hq hr hqr
      hX₀ hpair
    rcases hm with ⟨hq2, hr3, ha, hb, hN3⟩ | ⟨hr2, hq3, ha, hb, hN3⟩
    · refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR (Or.inl ⟨hq2, hr3, ha, hb, hN3⟩)
        (injOn_fst_of_markCountR22_eq_zero hr hpair hb)
        (injOn_snd_of_markCountQ22_eq_zero hq hpair ha)
        (Or.inl ⟨hq2, hr3, ?_, ?_⟩)
      · have hv : padicValNat q X₀.card = 0 := by
          rw [hN3, hq2]
          exact padicValNat.eq_zero_of_not_dvd (by norm_num)
        omega
      · have hv : padicValNat r X₀.card = 1 := by
          rw [hN3, hr3]
          exact padicValNat_eq_of_mul_pow (p := 3) (M := 1) (b := 1)
            (by norm_num) one_ne_zero (by norm_num) (by norm_num)
        omega
    · refine hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
        hle2 hfullQ hfullR (Or.inr ⟨hr2, hq3, ha, hb, hN3⟩)
        (injOn_fst_of_markCountR22_eq_zero hr hpair hb)
        (injOn_snd_of_markCountQ22_eq_zero hq hpair ha)
        (Or.inr ⟨hr2, hq3, ?_, ?_⟩)
      · have hv : padicValNat r X₀.card = 0 := by
          rw [hN3, hr2]
          exact padicValNat.eq_zero_of_not_dvd (by norm_num)
        omega
      · have hv : padicValNat q X₀.card = 1 := by
          rw [hN3, hq3]
          exact padicValNat_eq_of_mul_pow (p := 3) (M := 1) (b := 1)
            (by norm_num) one_ne_zero (by norm_num) (by norm_num)
        omega
  · intro hcore hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR hm _ _ _
    exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1
      hle2 hfullQ hfullR hm

/-! ## 3. 奇剩余 Core9（等价） -/

/-- **奇剩余核心 Core9**：Core8 多带型式简化、伙伴非双满/
型式/cap/赋值界、`q^a r^b t ∣ N` 与乘子下界。 -/
def OddRemainingCore9 (q r t : ℕ) [NeZero q] [NeZero r] [NeZero t] :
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
      ((markCountTRed X' = 1 ∧ markCountQRed X' ≤ 1 ∧
          markCountRRed X' ≤ 1) ∨
        (markCountTRed X' = 0 ∧ markCountQRed X' ≤ 1 ∧
          markCountRRed X' ≤ 1)) →
      (∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        ¬ TwoFullRed Y' ∧ MarkPatternRed Y' ∧
        X'.card ≤ r ^ 2 * t * q ^ markCountQRed Y' ∧
        X'.card ≤ q ^ 2 * t * r ^ markCountRRed Y' ∧
        X'.card ≤ q ^ 2 * r ^ 2 * t ^ markCountTRed Y' ∧
        markCountQRed Y' ≤ padicValNat q X'.card ∧
        markCountRRed Y' ≤ padicValNat r X'.card ∧
        markCountTRed Y' ≤ padicValNat t X'.card) →
      q ^ markCountQRed X' * r ^ markCountRRed X' * t ∣ X'.card →
      (∃ m, X'.card = t * m ∧
        q ^ markCountQRed X' * r ^ markCountRRed X' ≤ m ∧
        m ≤ r ^ 2 * q ∧ m ≤ q ^ 2 * r) →
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **奇 Core9 等价**：多带数据皆由 Core8 假设导出。 -/
theorem oddRemainingCore9_iff_core8 :
    OddRemainingCore9 q r t ↔ OddRemainingCore8 q r t := by
  constructor
  · intro hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat_card
      hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ
      hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR' hm
    -- 型式简化
    have hc := markCountTRed_le_one X'
    have hpattern' : (markCountTRed X' = 1 ∧
          markCountQRed X' ≤ 1 ∧ markCountRRed X' ≤ 1) ∨
        (markCountTRed X' = 0 ∧ markCountQRed X' ≤ 1 ∧
          markCountRRed X' ≤ 1) := by omega
    -- 伙伴数据
    have hpartner' : ∀ Y' : Finset (Red q r t),
        IsSpectralPair X' Y' →
        ¬ TwoFullRed Y' ∧ MarkPatternRed Y' ∧
        X'.card ≤ r ^ 2 * t * q ^ markCountQRed Y' ∧
        X'.card ≤ q ^ 2 * t * r ^ markCountRRed Y' ∧
        X'.card ≤ q ^ 2 * r ^ 2 * t ^ markCountTRed Y' ∧
        markCountQRed Y' ≤ padicValNat q X'.card ∧
        markCountRRed Y' ≤ padicValNat r X'.card ∧
        markCountTRed Y' ≤ padicValNat t X'.card := by
      intro Y' hs
      have hY' : Y'.Nonempty := by
        rw [← Finset.card_pos, ← hs.card_eq]
        exact Finset.card_pos.mpr hX'
      obtain ⟨ha'1, hb'1⟩ := hpartner Y' hs
      have htwo' : ¬ TwoFullRed Y' := by
        intro htwo
        rcases htwo with ⟨hQ, -⟩ | ⟨hQ, -⟩ | ⟨hR, -⟩
        · have h2 := fullTableQRed_iff_markCount_eq_two.mp hQ
          omega
        · have h2 := fullTableQRed_iff_markCount_eq_two.mp hQ
          omega
        · have h2 := fullTableRRed_iff_markCount_eq_two.mp hR
          omega
      have hcapQY := card_le_of_markCountQRed hq hr ht hs.symm
      have hcapRY := card_le_of_markCountRRed hq hr ht hs.symm
      have hcapTY := card_le_of_markCountTRed hq hr ht hs.symm
      rw [← hs.card_eq] at hcapQY hcapRY hcapTY
      have hvalQY := markCountQRed_le_padicVal hq hr ht hqr
        (Ne.symm htq) hY' hs.symm
      have hvalRY := markCountRRed_le_padicVal hq hr ht hqr
        (Ne.symm htr) hY' hs.symm
      have hvalTY := markCountTRed_le_padicVal hq hr ht
        (Ne.symm htq) (Ne.symm htr) hY' hs.symm
      rw [← hs.card_eq] at hvalQY hvalRY hvalTY
      exact ⟨htwo', markPatternRed_of_not_twoFull htwo', hcapQY,
        hcapRY, hcapTY, hvalQY, hvalRY, hvalTY⟩
    -- 整除合并
    have hNpos : 0 < X'.card := Finset.card_pos.mpr hX'
    have hdvdQ : q ^ markCountQRed X' ∣ X'.card :=
      pow_dvd_card_of_mark_le_padicVal hNpos.ne' hvalQ
    have hdvdR : r ^ markCountRRed X' ∣ X'.card :=
      pow_dvd_card_of_mark_le_padicVal hNpos.ne' hvalR
    have hcopQR : Nat.Coprime (q ^ markCountQRed X')
        (r ^ markCountRRed X') :=
      coprime_pow_pow_of_prime_ne hq hr hqr _ _
    have hcopQT : Nat.Coprime (q ^ markCountQRed X') t := by
      have h := coprime_pow_pow_of_prime_ne hq ht (Ne.symm htq)
        (markCountQRed X') 1
      simpa using h
    have hcopRT : Nat.Coprime (r ^ markCountRRed X') t := by
      have h := coprime_pow_pow_of_prime_ne hr ht (Ne.symm htr)
        (markCountRRed X') 1
      simpa using h
    have hdvd : q ^ markCountQRed X' * r ^ markCountRRed X' * t ∣
        X'.card :=
      mul_mul_dvd_of_dvd hcopQR hcopQT hcopRT hdvdQ hdvdR htN
    obtain ⟨m, hm_eq, hm1, hm2⟩ := hm
    have hm_lower : q ^ markCountQRed X' * r ^ markCountRRed X'
        ≤ m := by
      have hle : (q ^ markCountQRed X' * r ^ markCountRRed X') * t
          ≤ m * t := by
        calc (q ^ markCountQRed X' * r ^ markCountRRed X') * t
            = q ^ markCountQRed X' * r ^ markCountRRed X' * t := by
              ring
          _ ≤ X'.card := Nat.le_of_dvd hNpos hdvd
          _ = m * t := by rw [hm_eq]; ring
      exact Nat.le_of_mul_le_mul_right hle ht.pos
    exact hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat_card
      hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ
      hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR'
      ⟨m, hm_eq, hm1, hm2⟩ hpattern' hpartner' hdvd
      ⟨m, hm_eq, hm_lower, hm1, hm2⟩
  · intro hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat_card
      hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ
      hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR' hm
      _ _ _ _
    exact hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat_card
      hfull_card htwo hlarge hex hpattern hcapQ hcapR hcapT hvalQ
      hvalR hvalT hnsat ha1 hb1 hpartner hcapQ' hcapR' hm

/-- 奇 Core9 ⇒ `OddRemainingSupply'`。 -/
theorem oddRemainingSupply'_of_core9
    (hcore : OddRemainingCore9 q r t) :
    OddRemainingSupply' q r t :=
  oddRemainingSupply'_of_core8 (oddRemainingCore9_iff_core8.mp hcore)

/-! ## 4. 二元剩余 Core9 五案（等价） -/

/-- 二元伙伴 cap/赋值界打包。 -/
theorem partner_caps_vals_binary
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {X' Y' : Finset (Red q r 2)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') :
    X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' ∧
    X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' ∧
    X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' ∧
    markCountQRed Y' ≤ padicValNat q X'.card ∧
    markCountRRed Y' ≤ padicValNat r X'.card ∧
    markCountTRed Y' ≤ padicValNat 2 X'.card := by
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have h1 := card_le_of_markCountQRed hq hr Nat.prime_two hs.symm
  have h2 := card_le_of_markCountRRed hq hr Nat.prime_two hs.symm
  have h3 := card_le_of_markCountTRed hq hr Nat.prime_two hs.symm
  rw [← hs.card_eq] at h1 h2 h3
  have h4 := markCountQRed_le_padicVal hq hr Nat.prime_two hqr hq2
    hY' hs.symm
  have h5 := markCountRRed_le_padicVal hq hr Nat.prime_two hqr hr2
    hY' hs.symm
  have h6 := markCountTRed_le_padicVal hq hr Nat.prime_two hq2 hr2
    hY' hs.symm
  rw [← hs.card_eq] at h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- 特殊点数 `q²` 的赋值。 -/
theorem padicValNat_qsq_binary
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hqr : q ≠ r)
    {N : ℕ} (hN : N = q ^ 2) :
    padicValNat r N = 0 ∧ padicValNat 2 N = 0 := by
  rw [hN]
  exact ⟨padicValNat.eq_zero_of_not_dvd
      (not_prime_dvd_prime_pow hr hq (Ne.symm hqr) 2),
    padicValNat.eq_zero_of_not_dvd
      (not_prime_dvd_prime_pow Nat.prime_two hq (Ne.symm hq2) 2)⟩

/-- 特殊点数 `q²r` 的赋值。 -/
theorem padicValNat_qsq_mul_r_binary
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {N : ℕ} (hN : N = q ^ 2 * r) :
    padicValNat 2 N = 0 ∧ padicValNat r N = 1 := by
  rw [hN]
  constructor
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h | h
    · exact not_prime_dvd_prime_pow Nat.prime_two hq
        (Ne.symm hq2) 2 h
    · exact not_two_dvd_prime_ne_two hr hr2 h
  · exact padicValNat_eq_of_mul_pow (M := q ^ 2) (b := 1) hr
      (pow_ne_zero 2 hq.ne_zero)
      (not_prime_dvd_prime_pow hr hq (Ne.symm hqr) 2) (by ring)

/-- 特殊点数 `r²` 的赋值（镜像）。 -/
theorem padicValNat_rsq_binary
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hqr : q ≠ r)
    {N : ℕ} (hN : N = r ^ 2) :
    padicValNat q N = 0 ∧ padicValNat 2 N = 0 := by
  rw [hN]
  exact ⟨padicValNat.eq_zero_of_not_dvd
      (not_prime_dvd_prime_pow hq hr hqr 2),
    padicValNat.eq_zero_of_not_dvd
      (not_prime_dvd_prime_pow Nat.prime_two hr (Ne.symm hr2) 2)⟩

/-- 特殊点数 `qr²` 的赋值（镜像）。 -/
theorem padicValNat_q_mul_rsq_binary
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {N : ℕ} (hN : N = q * r ^ 2) :
    padicValNat 2 N = 0 ∧ padicValNat q N = 1 := by
  rw [hN]
  constructor
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h | h
    · exact not_two_dvd_prime_ne_two hq hq2 h
    · exact not_prime_dvd_prime_pow Nat.prime_two hr
        (Ne.symm hr2) 2 h
  · exact padicValNat_eq_of_mul_pow (M := r ^ 2) (b := 1) hq
      (pow_ne_zero 2 hr.ne_zero)
      (not_prime_dvd_prime_pow hq hr hqr 2) (by ring)
/-- **二元 Core9 通用案：双岸 q/r 标记数皆 `≤1`**（带伙伴 cap/赋值界）。 -/
def BinaryRemainingCore9Gen (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      markCountQRed X' ≤ 1 → markCountRRed X' ≤ 1 →
      markCountQRed Y' ≤ 1 → markCountRRed Y' ≤ 1 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core9 特殊点数案 `N=q²`：r/2 标记数双岸消失**（带伙伴 cap/赋值界）。 -/
def BinaryRemainingCore9Q2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = q ^ 2 → markCountRRed X' = 0 →
      markCountRRed Y' = 0 → markCountTRed X' = 0 →
      markCountTRed Y' = 0 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core9 特殊点数案 `N=q²r`：2 标记数消失、r 标记数 `≤1`**（带伙伴 cap/赋值界）。 -/
def BinaryRemainingCore9Q2R (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = q ^ 2 * r → markCountTRed X' = 0 →
      markCountTRed Y' = 0 → markCountRRed X' ≤ 1 →
      markCountRRed Y' ≤ 1 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core9 特殊点数案 `N=r²`（镜像）**（带伙伴 cap/赋值界）。 -/
def BinaryRemainingCore9R2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = r ^ 2 → markCountQRed X' = 0 →
      markCountQRed Y' = 0 → markCountTRed X' = 0 →
      markCountTRed Y' = 0 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core9 特殊点数案 `N=qr²`（镜像）**（带伙伴 cap/赋值界）。 -/
def BinaryRemainingCore9QR2 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
      X'.card ≤ r ^ 2 * 2 * q ^ markCountQRed Y' →
      X'.card ≤ q ^ 2 * 2 * r ^ markCountRRed Y' →
      X'.card ≤ q ^ 2 * r ^ 2 * 2 ^ markCountTRed Y' →
      markCountQRed Y' ≤ padicValNat q X'.card →
      markCountRRed Y' ≤ padicValNat r X'.card →
      markCountTRed Y' ≤ padicValNat 2 X'.card →
      X'.card = q * r ^ 2 → markCountTRed X' = 0 →
      markCountTRed Y' = 0 → markCountQRed X' ≤ 1 →
      markCountQRed Y' ≤ 1 →
      TilesG X' ∧ TilesG Y'

/-- **二元 Core9 五案等价**：五案合取恰是
`BinaryRemainingCore8`。 -/
theorem binaryRemainingCore9_five_iff_core8 :
    (BinaryRemainingCore9Gen q r ∧ BinaryRemainingCore9Q2 q r ∧
      BinaryRemainingCore9Q2R q r ∧ BinaryRemainingCore9R2 q r ∧
      BinaryRemainingCore9QR2 q r) ↔
      BinaryRemainingCore8 q r := by
  constructor
  · rintro ⟨hgen, hcaseQ2, hcaseQ2R, hcaseR2, hcaseQR2⟩
      hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4
    obtain ⟨pc1, pc2, pc3, pv1, pv2, pv3⟩ :=
      partner_caps_vals_binary hq hr hq2 hr2 hqr hX' hs
    by_cases hN1 : X'.card = q ^ 2
    · obtain ⟨hvr, hv2⟩ :=
        padicValNat_qsq_binary hq hr hq2 hqr hN1
      exact hcaseQ2 hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN1 (by omega) (by omega) (by omega) (by omega)
    by_cases hN2 : X'.card = q ^ 2 * r
    · obtain ⟨hv2, hvr⟩ :=
        padicValNat_qsq_mul_r_binary hq hr hq2 hr2 hqr hN2
      exact hcaseQ2R hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN2 (by omega) (by omega) (by omega) (by omega)
    by_cases hN3 : X'.card = r ^ 2
    · obtain ⟨hvq, hv2⟩ :=
        padicValNat_rsq_binary hq hr hr2 hqr hN3
      exact hcaseR2 hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN3 (by omega) (by omega) (by omega) (by omega)
    by_cases hN4 : X'.card = q * r ^ 2
    · obtain ⟨hv2, hvq⟩ :=
        padicValNat_q_mul_rsq_binary hq hr hq2 hr2 hqr hN4
      exact hcaseQR2 hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 hN4 (by omega) (by omega) (by omega) (by omega)
    have ha1 : markCountQRed X' ≤ 1 := by
      rcases hd1 with h | h | h
      · exact h
      · exact absurd h hN1
      · exact absurd h hN2
    have hb1 : markCountRRed X' ≤ 1 := by
      rcases hd2 with h | h | h
      · exact h
      · exact absurd h hN3
      · exact absurd h hN4
    have ha1' : markCountQRed Y' ≤ 1 := by
      rcases hd3 with h | h | h
      · exact h
      · exact absurd h hN1
      · exact absurd h hN2
    have hb1' : markCountRRed Y' ≤ 1 := by
      rcases hd4 with h | h | h
      · exact h
      · exact absurd h hN3
      · exact absurd h hN4
    exact hgen hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 pc1 pc2 pc3 pv1 pv2 pv3 ha1 hb1 ha1' hb1'
  · intro hcore
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 _ _ _ _ _ _ _ _ _ _
      exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4
    · intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 _ _ _ _ _ _ _ _ _ _ _
      exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4
    · intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 _ _ _ _ _ _ _ _ _ _ _
      exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4
    · intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 _ _ _ _ _ _ _ _ _ _ _
      exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4
    · intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4 _ _ _ _ _ _ _ _ _ _ _
      exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hqr_card hfull_card hlarge htwoX htwoY hnsat hpatternX hpatternY hcapQ hcapR hcapT hvalQ hvalR hvalT hd1 hd2 hd3 hd4

/-- 二元五案 ⇒ `BinaryRemainingSupply'`。 -/
theorem binaryRemainingSupply'_of_core9_five
    (h : BinaryRemainingCore9Gen q r ∧ BinaryRemainingCore9Q2 q r ∧
      BinaryRemainingCore9Q2R q r ∧ BinaryRemainingCore9R2 q r ∧
      BinaryRemainingCore9QR2 q r) :
    BinaryRemainingSupply' q r :=
  binaryRemainingSupply'_of_core8
    (binaryRemainingCore9_five_iff_core8.mp h)

/-! ## 5. 组装与含 2 真调用例 -/

/-- pinpoint 形状三支 + 细化非形状四支 ⇒ 完整 canonical 供给。 -/
theorem twoPrimeCanonicalSupply22_of_pinpoint_nine
    (hshape11 : ∀ k₀ l₀, SupportCore22Shape11At q r k₀ l₀)
    (hbinQ : ∀ l₀, SupportCore22ShapeBinQAt q r l₀)
    (hbinR : ∀ k₀, SupportCore22ShapeBinRAt q r k₀)
    (hnoshape : SupportCore22NoShape11' q r ∧
      SupportCore22NoShape10' q r ∧
      SupportCore22NoShape01' q r ∧
      SupportCore22NoShapeExc' q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_seven
    ⟨supportCore22Shape11_iff_forall_at.mpr hshape11,
      supportCore22ShapeBinQ_iff_forall_at.mpr hbinQ,
      supportCore22ShapeBinR_iff_forall_at.mpr hbinR⟩
    ⟨supportCore22NoShape11_iff_prime.mp hnoshape.1,
      supportCore22NoShape10_iff_prime.mp hnoshape.2.1,
      supportCore22NoShape01_iff_prime.mp hnoshape.2.2.1,
      supportCore22NoShapeExc_iff_prime.mp hnoshape.2.2.2⟩

/-- 例一（canonical 含 2，`(q,r)=(2,5)`）：pinpoint 七支真调用
完整供给；二元支标记层级 2 时伙伴差阶恒满阶。 -/
theorem example_canonical9_25 :
    (((∀ k₀ l₀, SupportCore22Shape11At 2 5 k₀ l₀) ∧
        (∀ l₀, SupportCore22ShapeBinQAt 2 5 l₀) ∧
        (∀ k₀, SupportCore22ShapeBinRAt 2 5 k₀) ∧
        (SupportCore22NoShape11' 2 5 ∧
          SupportCore22NoShape10' 2 5 ∧
          SupportCore22NoShape01' 2 5 ∧
          SupportCore22NoShapeExc' 2 5)) →
      TwoPrimeCanonicalSupply22 2 5) ∧
    (∀ X₀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (5 ^ 2)),
      IsSpectralPair₂₂ X₀ Y₀ → markCountQ22 X₀ = 0 →
      ¬ PureZeroR22 X₀ 1 → ¬ BadPairRAt Y₀ 1 →
      ∀ y ∈ Y₀, ∀ z ∈ Y₀, y ≠ z →
        addOrderOf (y.2 - z.2) = 5 ^ 2) :=
  ⟨fun h => twoPrimeCanonicalSupply22_of_pinpoint_nine
      h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun X₀ Y₀ hpair hmarkQ hRnot hnot =>
      order_snd_eq_rsq_of_not_badPairRAt_one (by decide)
        (by decide) hpair hmarkQ hRnot hnot⟩

/-- 例二（奇含 2，`(q,r,t)=(2,5,3)`）：Core9 真调用供给，
且与 Core8 等价。 -/
theorem example_odd9_253 :
    (OddRemainingCore9 2 5 3 → OddRemainingSupply' 2 5 3) ∧
    (OddRemainingCore9 2 5 3 ↔ OddRemainingCore8 2 5 3) :=
  ⟨oddRemainingSupply'_of_core9, oddRemainingCore9_iff_core8⟩

/-- 例三（二元，`(q,r)=(3,5)`，第三轴为 2）：五案真调用供给，
且与 Core8 等价。 -/
theorem example_binary9_35 :
    ((BinaryRemainingCore9Gen 3 5 ∧ BinaryRemainingCore9Q2 3 5 ∧
        BinaryRemainingCore9Q2R 3 5 ∧ BinaryRemainingCore9R2 3 5 ∧
        BinaryRemainingCore9QR2 3 5) →
      BinaryRemainingSupply' 3 5) ∧
    ((BinaryRemainingCore9Gen 3 5 ∧ BinaryRemainingCore9Q2 3 5 ∧
        BinaryRemainingCore9Q2R 3 5 ∧ BinaryRemainingCore9R2 3 5 ∧
        BinaryRemainingCore9QR2 3 5) ↔
      BinaryRemainingCore8 3 5) :=
  ⟨binaryRemainingSupply'_of_core9_five,
    binaryRemainingCore9_five_iff_core8⟩

/-! ## 验收：签名与公理 -/

#check @BadPairAt
#check @noMixedBadPair22_iff_not_badPairAt
#check @noMixedBadPair22_iff_not_badPairRAt
#check @noMixedBadPair22_iff_not_badPairQAt
#check @not_badPairRAt_iff_forall_order_ne
#check @order_snd_eq_rsq_of_not_badPairRAt_one
#check @order_fst_eq_qsq_of_not_badPairQAt_one
#check @SupportCore22Shape11At
#check @supportCore22Shape11_iff_forall_at
#check @supportCore22ShapeBinQ_iff_forall_at
#check @supportCore22ShapeBinR_iff_forall_at
#check @SupportCore22NoShape11'
#check @supportCore22NoShape11_iff_prime
#check @supportCore22NoShape10_iff_prime
#check @supportCore22NoShape01_iff_prime
#check @supportCore22NoShapeExc_iff_prime
#check @OddRemainingCore9
#check @oddRemainingCore9_iff_core8
#check @BinaryRemainingCore9Gen
#check @BinaryRemainingCore9Q2
#check @binaryRemainingCore9_five_iff_core8
#check @twoPrimeCanonicalSupply22_of_pinpoint_nine
#check @example_canonical9_25
#check @example_odd9_253
#check @example_binary9_35

#print axioms noMixedBadPair22_iff_not_badPairAt
#print axioms noMixedBadPair22_iff_not_badPairRAt
#print axioms noMixedBadPair22_iff_not_badPairQAt
#print axioms not_badPairRAt_iff_forall_order_ne
#print axioms not_badPairQAt_iff_forall_order_ne
#print axioms order_snd_eq_rsq_of_not_badPairRAt_one
#print axioms order_snd_ne_rsq_of_not_badPairRAt_two
#print axioms order_fst_eq_qsq_of_not_badPairQAt_one
#print axioms order_fst_ne_qsq_of_not_badPairQAt_two
#print axioms supportCore22Shape11_iff_forall_at
#print axioms supportCore22ShapeBinQ_iff_forall_at
#print axioms supportCore22ShapeBinR_iff_forall_at
#print axioms supportCore22NoShape11_iff_prime
#print axioms supportCore22NoShape10_iff_prime
#print axioms supportCore22NoShape01_iff_prime
#print axioms supportCore22NoShapeExc_iff_prime
#print axioms oddRemainingCore9_iff_core8
#print axioms oddRemainingSupply'_of_core9
#print axioms partner_caps_vals_binary
#print axioms binaryRemainingCore9_five_iff_core8
#print axioms binaryRemainingSupply'_of_core9_five
#print axioms twoPrimeCanonicalSupply22_of_pinpoint_nine
#print axioms example_canonical9_25
#print axioms example_odd9_253
#print axioms example_binary9_35

end PaqBRC.SquareBatch9B
