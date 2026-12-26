module

public import PaqBRC.SquareBatch6B

@[expose] public section

/-!
# 三平方支线第七批 B 路：混合坏对的点数形状分裂 + 奇饱和共同补集 + 二元双岸非双满

纸稿：`note-207.md` §B（两素数 reflection：共同补集只依赖固定岸
纯标记表，混合零覆盖是 support 的实质）、`note-202.md`（r-once
结构定理：奇剩余的背景；其 top-line/period 分支在项目内尚无
Lean 对应物，本文件不冒充）、`note-222.md` §0（缺位降阶与
canonical 共用补集接口）。分支图第六批 B 路剩余：
`SupportCore22'`、`OddRemainingCore6`、`BinaryRemainingCore6`。
门槛线不动，已有文件不改，只新建本文件。

## 签名审计（先审计，后收缩）

三条签名均非空对式假签名（第六批已审计）：都要求非空固定岸与
真谱对伙伴，结论分别是无混合坏对 / 共同补集 / 双岸铺砌。
本批的关键新观察是点数形状的强制性：无混合坏对等价于
support（第六批），而 support 的点数公式
（`SupportTiling.cardinality_of_support`）迫使
`N = q^a · r^b`（`a,b` 为固定岸两轴标记数）。于是型式
`(1,0)` 且 `N > q`、型式 `(0,1)` 且 `N > r`、型式 `(1,1)`
且 `N ≠ q·r`、例外型式 `(0,0), N=3` 时，无混合坏对结论
本身为假——这些分支的 `SupportCore22'` 内容等价于「这种
真谱对不存在」，不是混合坏对排除。把这层说清后，核心分裂为
形状情形（`N = q^a r^b`，真混合坏对排除）与非形状情形
（不存在性），且与原核心等价（真证双向）。

奇侧：饱和点数形状（`N = q²·t·r^{v_r}` 或 `N = r²·t·q^{v_q}`）
时自由位补集只依赖固定岸标记表，故给出共同补集（显式补集版
饱和定理，真证）；`OddRemainingCore6` 因此收缩为
`OddRemainingCore7`（多排除饱和形状、伙伴双轴全满，并带
三轴标记型式与 cap/赋值界）。二元侧：任一岸双轴全满时
support 点数公式迫使点数饱和或被核心假设排除，故
`BinaryRemainingCore6` 的「非双岸双满」加强为「双岸各自
非双满」，收缩为 `BinaryRemainingCore7`（带双岸标记型式与
cap/赋值界）。

## 本文件真证（无 sorry / 占位 / 改命题 / 加假设绕过）

1. **support 点数公式**：`NoMixedBadPair22` ⇒
   `N = q^(markCountQ22) · r^(markCountR22)`；Red 版：
   support ⇒ `N = q^a r^b t^c`（三轴标记数）。
2. **型式分支的结论真假判定**：`(1,0)∧q<N`、`(0,1)∧r<N`、
   `(1,1)∧N≠qr`、例外型式时 `¬NoMixedBadPair22`；
   同坐标注入性（标记数 0 的轴上伙伴坐标单射）、伙伴标记数
   赋值界、逐深度标记数和界、伙伴型式二分。
3. **核心分裂等价**：`SupportCore22Shape ∧ SupportCore22NoShape
   ↔ SupportCore22'`。
4. **显式饱和补集**：第三轴饱和时 `freeComplement`（只依赖
   对岸标记表）真铺砌；由此奇饱和形状给出共同补集。
5. **奇/二元收缩**：`OddRemainingCore7 ⇒ OddRemainingCore6`、
   `BinaryRemainingCore7 ⇒ BinaryRemainingCore6`，进而完整供给。

含 2 真调用例：canonical `(2,5)` 形状分裂、奇 `(2,5,3)`
饱和 `N=60` 共同补集与核心收缩、二元 `(3,5)` 核心收缩。
下一站：`SupportCore22Shape` 的形状情形混合坏对排除
（`N=qr/q/r`）、`SupportCore22NoShape` 不存在性
（Song–Wang 核心）、`OddRemainingCore7`（note-202 结构 +
207 §C/D carry）、`BinaryRemainingCore7`。
-/

set_option linter.unusedSectionVars false

namespace PaqBRC.SquareBatch7B

open Finset
open PaqBRC.SquareMissing
open PaqBRC.SquareBatch3C
open PaqBRC.SquareBatch4D
open PaqBRC.SquareBatch5B
open PaqBRC.SquareBatch6B
open PaqBRC.PrefixRankNorm

variable {q r t s : ℕ} [NeZero q] [NeZero r] [NeZero t] [NeZero s]

/-! ## 0. 通用工具：marks 卡数 = pureCount -/

/-- **marks 卡数识别**：轴 `i` 的反射标记位个数等于该轴
`pureCount`，只要逐层级纯零点与 `PureMark W` 等价。 -/
theorem marks_card_eq_pureCount {p₁ p₂ p₃ e₁ e₂ e₃ m n ℓ B : ℕ}
    [NeZero p₁] [NeZero p₂] [NeZero p₃] [NeZero m] [NeZero n] [NeZero ℓ]
    {Z : Finset (CRTBox.Crt p₁ p₂ p₃ e₁ e₂ e₃)}
    {W : Finset (G m n ℓ B)} {i : Fin 3}
    (hB : CRTBox.axes e₁ e₂ e₃ i = B)
    (hiff : ∀ k, CRTBox.PureZero Z i k ↔ PureMark W k) :
    (SupportTiling.marks (CRTBox.axes p₁ p₂ p₃)
      (CRTBox.axes e₁ e₂ e₃) (CRTBox.boxImage Z) i).card
      = pureCount W B := by
  classical
  rw [pureCount]
  apply Finset.card_bij (fun j _ => B - j.val)
  · intro j hj
    have hjlt : j.val < B := by have h := j.isLt; omega
    have hj' : CRTBox.PureZero Z i (B - j.val) := by
      have h := hj
      simp only [SupportTiling.marks, Finset.mem_filter, Finset.mem_univ,
        true_and, hB] at h
      exact h
    rw [mem_pureMarks]
    exact ⟨⟨by omega, by omega⟩, (hiff _).mp hj'⟩
  · intro j₁ _ j₂ _ h
    apply Fin.ext
    have h1 : j₁.val < B := by have hh := j₁.isLt; omega
    have h2 : j₂.val < B := by have hh := j₂.isLt; omega
    omega
  · intro k hk
    rw [mem_pureMarks] at hk
    have hk1 := hk.1.1
    have hk2 := hk.1.2
    refine ⟨⟨B - k, by omega⟩, ?_, by show B - (B - k) = k; omega⟩
    simp only [SupportTiling.marks, Finset.mem_filter, Finset.mem_univ,
      true_and, hB]
    have hkk : B - (B - k) = k := by omega
    rw [hkk]
    exact (hiff k).mpr hk.2

/-! ## 1. 两素数：标记数 0 的注入性、伙伴界、逐深度界 -/

theorem one_le_markCountQ22_of_pureZero
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (h : PureZeroQ22 X₀ k) :
    1 ≤ markCountQ22 X₀ := by
  rw [markCountQ22, pureCount, Finset.one_le_card]
  exact ⟨k, mem_pureMarks.mpr
    ⟨⟨hk1, hk2⟩, pureMark_embedFstAxis_iff.mpr h⟩⟩

theorem one_le_markCountR22_of_pureZero
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (h : PureZeroR22 X₀ k) :
    1 ≤ markCountR22 X₀ := by
  rw [markCountR22, pureCount, Finset.one_le_card]
  exact ⟨k, mem_pureMarks.mpr
    ⟨⟨hk1, hk2⟩, pureMark_embedSndAxis_iff.mpr h⟩⟩

theorem not_pureZeroQ22_of_markCount_eq_zero
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : markCountQ22 X₀ = 0) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ¬ PureZeroQ22 X₀ k :=
  fun hk => by
    have := one_le_markCountQ22_of_pureZero hk1 hk2 hk
    omega

theorem not_pureZeroR22_of_markCount_eq_zero
    {X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (h : markCountR22 X₀ = 0) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ¬ PureZeroR22 X₀ k :=
  fun hk => by
    have := one_le_markCountR22_of_pureZero hk1 hk2 hk
    omega

/-- **r 标记数为 0 ⇒ 伙伴 q 坐标单射**：同 q 坐标的伙伴比较
会给出 r 纯标记（第六批同坐标强制标记）。 -/
theorem injOn_fst_of_markCountR22_eq_zero
    (hr : r.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (h : markCountR22 X₀ = 0) :
    Set.InjOn Prod.fst (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
  intro y hy z hz hfst
  rw [Finset.mem_coe] at hy hz
  by_contra hne
  have hr_ne : y.2 ≠ z.2 := fun hh => hne (Prod.ext hfst hh)
  obtain ⟨l, hl1, hl2, hlord⟩ :=
    TwoPrimeV7.exists_order_pow_of_ne hr hr_ne
  exact not_pureZeroR22_of_markCount_eq_zero h hl1 hl2
    (pureZeroR22_of_same_fst hr hpair hy hz hfst hr_ne hl1 hl2 hlord)

/-- **q 标记数为 0 ⇒ 伙伴 r 坐标单射**（镜像）。 -/
theorem injOn_snd_of_markCountQ22_eq_zero
    (hq : q.Prime)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hpair : IsSpectralPair₂₂ X₀ Y₀) (h : markCountQ22 X₀ = 0) :
    Set.InjOn Prod.snd (↑Y₀ : Set (ZMod (q ^ 2) × ZMod (r ^ 2))) := by
  intro y hy z hz hsnd
  rw [Finset.mem_coe] at hy hz
  by_contra hne
  have hq_ne : y.1 ≠ z.1 := fun hh => hne (Prod.ext hh hsnd)
  obtain ⟨k, hk1, hk2, hkord⟩ :=
    TwoPrimeV7.exists_order_pow_of_ne hq hq_ne
  exact not_pureZeroQ22_of_markCount_eq_zero h hk1 hk2
    (pureZeroQ22_of_same_snd hq hpair hy hz hsnd hq_ne hk1 hk2 hkord)

/-- 伙伴 q 标记数 ≤ `v_q(N)`。 -/
theorem markCountQ22_partner_le_padicVal
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    markCountQ22 Y₀ ≤ padicValNat q X₀.card := by
  have hY₀ : Y₀.Nonempty := by
    rw [← Finset.card_pos, ← hpair.card_eq]
    exact Finset.card_pos.mpr hX₀
  have h := markCountQ22_le_padicVal hq hr hqr hY₀
    (spectralPair₂₂_symm hpair)
  rwa [← hpair.card_eq] at h

/-- 伙伴 r 标记数 ≤ `v_r(N)`。 -/
theorem markCountR22_partner_le_padicVal
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀) :
    markCountR22 Y₀ ≤ padicValNat r X₀.card := by
  have hY₀ : Y₀.Nonempty := by
    rw [← Finset.card_pos, ← hpair.card_eq]
    exact Finset.card_pos.mpr hX₀
  have h := markCountR22_le_padicVal hq hr hqr hY₀
    (spectralPair₂₂_symm hpair)
  rwa [← hpair.card_eq] at h

/-- **逐深度标记数和界（q 轴）**：任意深度 `d ≤ 2`，
`pureCount X₀ d + pureCount Y₀ (2-d) ≤ v_q(N)`
（`PureListReflection.pureCount_add_le_padicValNat` 的两轴形式）。 -/
theorem pureCount_add_le_q22
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    {d : ℕ} (hd : d ≤ 2) :
    pureCount (X₀.image TwoPrime.embedFstAxis) d
      + pureCount (Y₀.image TwoPrime.embedFstAxis) (2 - d)
      ≤ padicValNat q X₀.card := by
  have hcop : Nat.Coprime q (r ^ 2 * r ^ 0) := by
    simpa using ((Nat.coprime_primes hq hr).mpr hqr).pow_right 2
  have h := PureListReflection.pureCount_add_le_padicValNat
    (m := r ^ 2) (n := r ^ 0) (r := q) (B := 2) hq hcop
    (TwoPrime.spectralPair_embedFstAxis hpair) (hX₀.image _) hd
  rwa [Finset.card_image_of_injective _
    TwoPrime.embedFstAxis_injective] at h

/-- **逐深度标记数和界（r 轴，镜像）**。 -/
theorem pureCount_add_le_r22
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    {d : ℕ} (hd : d ≤ 2) :
    pureCount (X₀.image TwoPrime.embedSndAxis) d
      + pureCount (Y₀.image TwoPrime.embedSndAxis) (2 - d)
      ≤ padicValNat r X₀.card := by
  have hcop : Nat.Coprime r (q ^ 2 * q ^ 0) := by
    simpa using ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right 2
  have h := PureListReflection.pureCount_add_le_padicValNat
    (m := q ^ 2) (n := q ^ 0) (r := r) (B := 2) hr hcop
    (TwoPrime.spectralPair_embedSndAxis hpair) (hX₀.image _) hd
  rwa [Finset.card_image_of_injective _
    TwoPrime.embedSndAxis_injective] at h

/-- **伙伴型式二分**：伙伴要么一轴纯表全满，要么同满足
标记型式分类（整除与点数界只依赖 `N`，两岸相同）。 -/
theorem partner_full_or_pattern22
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hdiv : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
      (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) :
    FullTableQ22 Y₀ ∨ FullTableR22 Y₀ ∨ MarkPattern22 q r Y₀ := by
  classical
  by_cases hQ : FullTableQ22 Y₀
  · exact Or.inl hQ
  · by_cases hR : FullTableR22 Y₀
    · exact Or.inr (Or.inl hR)
    · refine Or.inr (Or.inr ?_)
      have hY₀ : Y₀.Nonempty := by
        rw [← Finset.card_pos, ← hpair.card_eq]
        exact Finset.card_pos.mpr hX₀
      have hdivY : (q ≠ 2 ∧ r ≠ 2 ∧ q ∣ Y₀.card ∧ r ∣ Y₀.card) ∨
          (q = 2 ∧ r ∣ Y₀.card) ∨ (r = 2 ∧ q ∣ Y₀.card) := by
        rw [← hpair.card_eq]
        exact hdiv
      exact markPattern22_of_core hq hr hqr hY₀
        (spectralPair₂₂_symm hpair) hdivY hQ hR

/-! ## 2. support 点数公式与型式分支判定 -/

/-- **support 点数形状**：`N = q^a · r^b`，`a,b` 为固定岸
两轴标记数。无混合坏对的必要条件（见下条）。 -/
def SupportShape22 (q r : ℕ) [NeZero q] [NeZero r]
    (X₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  X₀.card = q ^ markCountQ22 X₀ * r ^ markCountR22 X₀

/-- **无混合坏对 ⇒ 点数形状**：经 support 等价与
`cardinality_of_support`。这是 207 §B reflection 的点数面：
共同补集存在时点数被固定岸标记表完全决定。 -/
theorem supportShape22_of_noMixedBadPair
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (hbad : NoMixedBadPair22 X₀ Y₀) :
    SupportShape22 q r X₀ := by
  classical
  obtain ⟨s, hsge, hsprime⟩ := Nat.exists_infinite_primes (q + r + 1)
  letI : NeZero s := ⟨hsprime.ne_zero⟩
  have hsup : CRTBox.Support (Y₀.image (embed22 s))
      (X₀.image (embed22 s)) :=
    (support₂_iff_noMixedBadPair22 hq hr hsprime hpair).mpr hbad
  have hY₀ : Y₀.Nonempty := by
    rw [← Finset.card_pos, ← hpair.card_eq]
    exact Finset.card_pos.mpr hX₀
  have hprime : ∀ i, Nat.Prime (CRTBox.axes q r s i) := by
    intro i
    fin_cases i
    · simpa [CRTBox.axes] using hq
    · simpa [CRTBox.axes] using hr
    · simpa [CRTBox.axes] using hsprime
  have hcard := SupportTiling.cardinality_of_support
    (CRTBox.axes q r s) (CRTBox.axes 2 2 0) hprime
    (BranchCover.axes_injective_of_ne hqr (by omega) (by omega))
    (Finset.Nonempty.map (hY₀.image (embed22 s)))
    (by simp [Finset.card_image_of_injective _ embed22_injective,
      hpair.card_eq])
    hsup
  rw [Fin.prod_univ_three] at hcard
  have hm0 : (SupportTiling.marks (CRTBox.axes q r s)
      (CRTBox.axes 2 2 0)
      (CRTBox.boxImage (X₀.image (embed22 s))) 0).card
      = markCountQ22 X₀ :=
    marks_card_eq_pureCount rfl
      (fun k => pureZero_embed22_axis_zero.trans
        pureMark_embedFstAxis_iff.symm)
  have hm1 : (SupportTiling.marks (CRTBox.axes q r s)
      (CRTBox.axes 2 2 0)
      (CRTBox.boxImage (X₀.image (embed22 s))) 1).card
      = markCountR22 X₀ :=
    marks_card_eq_pureCount rfl
      (fun k => pureZero_embed22_axis_one.trans
        pureMark_embedSndAxis_iff.symm)
  have hm2 : (SupportTiling.marks (CRTBox.axes q r s)
      (CRTBox.axes 2 2 0)
      (CRTBox.boxImage (X₀.image (embed22 s))) 2).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro j _
    have hj := j.isLt
    simp [CRTBox.axes] at hj
  rw [hm0, hm1, hm2] at hcard
  simp only [pow_zero, mul_one, Finset.card_map,
    Finset.card_image_of_injective _ embed22_injective,
    ← hpair.card_eq] at hcard
  exact hcard

/-- 型式 `(1,1)` 且 `N ≠ q·r` 时无混合坏对为假。 -/
theorem not_noMixedBadPair_of_pattern11_card_ne
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (ha : markCountQ22 X₀ = 1) (hb : markCountR22 X₀ = 1)
    (hN : X₀.card ≠ q * r) :
    ¬ NoMixedBadPair22 X₀ Y₀ :=
  fun hbad => hN (by
    have h := supportShape22_of_noMixedBadPair hq hr hqr hX₀ hpair hbad
    rw [SupportShape22, ha, hb, pow_one, pow_one] at h
    exact h)

/-- 型式 `(1,0)` 且 `q < N` 时无混合坏对为假。特别地双奇
整除核心下 `q·r ∣ N` 蕴含 `q < N`，该分支的原核心内容
等价于这种真谱对不存在。 -/
theorem not_noMixedBadPair_of_pattern10_card_gt
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (ha : markCountQ22 X₀ = 1) (hb : markCountR22 X₀ = 0)
    (hN : q < X₀.card) :
    ¬ NoMixedBadPair22 X₀ Y₀ :=
  fun hbad => by
    have h := supportShape22_of_noMixedBadPair hq hr hqr hX₀ hpair hbad
    rw [SupportShape22, ha, hb, pow_one, pow_zero, mul_one] at h
    omega

/-- 型式 `(0,1)` 且 `r < N` 时无混合坏对为假（镜像）。 -/
theorem not_noMixedBadPair_of_pattern01_card_gt
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (ha : markCountQ22 X₀ = 0) (hb : markCountR22 X₀ = 1)
    (hN : r < X₀.card) :
    ¬ NoMixedBadPair22 X₀ Y₀ :=
  fun hbad => by
    have h := supportShape22_of_noMixedBadPair hq hr hqr hX₀ hpair hbad
    rw [SupportShape22, ha, hb, pow_zero, pow_one, one_mul] at h
    omega

/-- 例外型式 `(0,0), N=3` 时无混合坏对为假：形状要求
`N = 1`。故例外分支的原核心内容等价于例外真谱对不存在，
第六批保留的例外在此定性。 -/
theorem not_noMixedBadPair_of_exception
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hX₀ : X₀.Nonempty) (hpair : IsSpectralPair₂₂ X₀ Y₀)
    (ha : markCountQ22 X₀ = 0) (hb : markCountR22 X₀ = 0)
    (hN : X₀.card = 3) :
    ¬ NoMixedBadPair22 X₀ Y₀ :=
  fun hbad => by
    have h := supportShape22_of_noMixedBadPair hq hr hqr hX₀ hpair hbad
    rw [SupportShape22, ha, hb, pow_zero, pow_zero, mul_one, hN] at h
    omega

/-! ## 3. 核心分裂：形状情形 / 非形状不存在性 -/

/-- **形状情形核心（未证）**：`SupportCore22'` 限制到点数
形状 `N = q^a r^b` 的情形——真混合坏对排除只剩这里
（型式下即 `N = qr` / `N = q` / `N = r`）。 -/
def SupportCore22Shape (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        MarkPattern22 q r X₀ → SupportShape22 q r X₀ →
        NoMixedBadPair22 X₀ Y₀

/-- **非形状不存在性核心（未证）**：点数非形状时核心情形
真谱对不存在。型式 `(1,0)/(0,1)` 双奇分支与例外型式
全部落在此（见 §2 判定），即 Song–Wang 核心的不存在性面。 -/
def SupportCore22NoShape (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
  q.Prime → r.Prime → q ≠ r →
    ∀ (s : ℕ) [NeZero s], s.Prime → q ≠ s → r ≠ s →
      ∀ X₀ Y₀ : Finset (ZMod (q ^ 2) × ZMod (r ^ 2)),
        X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
        ((q ≠ 2 ∧ r ≠ 2 ∧ q ∣ X₀.card ∧ r ∣ X₀.card) ∨
          (q = 2 ∧ r ∣ X₀.card) ∨ (r = 2 ∧ q ∣ X₀.card)) →
        X₀.card ≤ q ^ 2 * r → X₀.card ≤ r ^ 2 * q →
        ¬ FullTableQ22 X₀ → ¬ FullTableR22 X₀ →
        MarkPattern22 q r X₀ → ¬ SupportShape22 q r X₀ →
        False

/-- **分裂等价**：形状 + 非形状两核心合起来恰是原
`SupportCore22'`，不多不少。 -/
theorem supportCore22'_iff_shape_noShape :
    (SupportCore22Shape q r ∧ SupportCore22NoShape q r)
      ↔ SupportCore22' q r := by
  constructor
  · rintro ⟨hshape, hnoshape⟩ hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀
      hpair hdiv hle1 hle2 hfullQ hfullR hpattern
    by_cases hshapeN : SupportShape22 q r X₀
    · exact hshape hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR hpattern hshapeN
    · exact (hnoshape hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR hpattern hshapeN).elim
  · intro hcore
    constructor
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR hpattern _
      exact hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv
        hle1 hle2 hfullQ hfullR hpattern
    · intro hq hr hqr s _ hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
        hfullQ hfullR hpattern hnoshape
      exact hnoshape (supportShape22_of_noMixedBadPair hq hr hqr
        hX₀ hpair
        (hcore hq hr hqr s hs hqs hrs X₀ Y₀ hX₀ hpair hdiv hle1 hle2
          hfullQ hfullR hpattern))

/-- 分裂两核心 ⇒ 完整 canonical 供给（经第六批组装）。 -/
theorem twoPrimeCanonicalSupply22_of_shape_noShape
    (hshape : SupportCore22Shape q r)
    (hnoshape : SupportCore22NoShape q r) :
    TwoPrimeCanonicalSupply22 q r :=
  twoPrimeCanonicalSupply22_of_supportCore22'
    (supportCore22'_iff_shape_noShape.mp ⟨hshape, hnoshape⟩)


/-! ## 4. Red 三轴标记数、cap、赋值界、型式 -/

/-- `Red` 固定岸 q 轴标记数（轮换到第三轴后取 `pureCount`）。 -/
noncomputable def markCountQRed (X' : Finset (Red q r t)) : ℕ :=
  pureCount ((X'.image redToG).image
    (FiberSaturation.axisRotate q r t 2 2 1)) 2

/-- `Red` 固定岸 r 轴标记数（交换后两轴）。 -/
noncomputable def markCountRRed (X' : Finset (Red q r t)) : ℕ :=
  pureCount ((X'.image redToG).image
    (FiberSaturation.axisSwap23 q r t 2 2 1)) 2

/-- `Red` 固定岸 t 轴标记数（第三轴，指数 1）。 -/
noncomputable def markCountTRed (X' : Finset (Red q r t)) : ℕ :=
  pureCount (X'.image redToG) 1

theorem pureMark_rotate_iff {X' : Finset (Red q r t)} {k : ℕ} :
    PureMark ((X'.image redToG).image
        (FiberSaturation.axisRotate q r t 2 2 1)) k
      ↔ CRTBox.PureZero (X'.image redToG) 0 k := by
  rw [CRTBox.pureZero_iff, PureMark,
    Finset.sum_image
      (FiberSaturation.axisRotate q r t 2 2 1).injective.injOn,
    Finset.sum_image redToG.injective.injOn,
    Finset.sum_image redToG.injective.injOn]
  exact Iff.rfl

theorem pureMark_swap23_iff {X' : Finset (Red q r t)} {k : ℕ} :
    PureMark ((X'.image redToG).image
        (FiberSaturation.axisSwap23 q r t 2 2 1)) k
      ↔ CRTBox.PureZero (X'.image redToG) 1 k := by
  rw [CRTBox.pureZero_iff, PureMark,
    Finset.sum_image
      (FiberSaturation.axisSwap23 q r t 2 2 1).injective.injOn,
    Finset.sum_image redToG.injective.injOn,
    Finset.sum_image redToG.injective.injOn]
  exact Iff.rfl

theorem pureMark_red_iff {X' : Finset (Red q r t)} {k : ℕ} :
    PureMark (X'.image redToG) k
      ↔ CRTBox.PureZero (X'.image redToG) 2 k := by
  rw [CRTBox.pureZero_iff, PureMark,
    Finset.sum_image redToG.injective.injOn,
    Finset.sum_image redToG.injective.injOn]
  exact Iff.rfl

theorem markCountQRed_le_two (X' : Finset (Red q r t)) :
    markCountQRed X' ≤ 2 :=
  FiberSaturation.pureCount_le _

theorem markCountRRed_le_two (X' : Finset (Red q r t)) :
    markCountRRed X' ≤ 2 :=
  FiberSaturation.pureCount_le _

theorem markCountTRed_le_one (X' : Finset (Red q r t)) :
    markCountTRed X' ≤ 1 :=
  FiberSaturation.pureCount_le _

theorem fullTableQRed_iff_markCount_eq_two
    {X' : Finset (Red q r t)} :
    FullTableQRed X' ↔ markCountQRed X' = 2 := by
  rw [markCountQRed, pureCount_two_eq_two_iff,
    pureMark_rotate_iff, pureMark_rotate_iff]
  constructor
  · intro h
    exact ⟨h 1 le_rfl (by norm_num), h 2 (by norm_num) le_rfl⟩
  · rintro ⟨h1, h2⟩ k hk1 hk2
    interval_cases k
    · exact h1
    · exact h2

theorem fullTableRRed_iff_markCount_eq_two
    {X' : Finset (Red q r t)} :
    FullTableRRed X' ↔ markCountRRed X' = 2 := by
  rw [markCountRRed, pureCount_two_eq_two_iff,
    pureMark_swap23_iff, pureMark_swap23_iff]
  constructor
  · intro h
    exact ⟨h 1 le_rfl (by norm_num), h 2 (by norm_num) le_rfl⟩
  · rintro ⟨h1, h2⟩ k hk1 hk2
    interval_cases k
    · exact h1
    · exact h2

theorem fullTableTRed_iff_markCount_eq_one
    {X' : Finset (Red q r t)} :
    FullTableTRed X' ↔ markCountTRed X' = 1 := by
  classical
  constructor
  · intro h
    have hmark : PureMark (X'.image redToG) 1 :=
      pureMark_red_iff.mpr (h 1 le_rfl le_rfl)
    rw [markCountTRed, pureCount, pureMarks]
    simp [Finset.filter_singleton, hmark]
  · intro h k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    apply pureMark_red_iff.mp
    by_contra hnot
    rw [markCountTRed, pureCount, pureMarks] at h
    simp [Finset.filter_singleton, hnot] at h

/-- q 轴标记数 ≤ `v_q(N)`（有伙伴时）。 -/
theorem markCountQRed_le_padicVal
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') :
    markCountQRed X' ≤ padicValNat q X'.card := by
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hcop : Nat.Coprime q (r ^ 2 * t ^ 1) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hq hr).mpr hqr).pow_right 2)
      (((Nat.coprime_primes hq ht).mpr hqt).pow_right 1)
  have h := FiberSaturation.pureCount_le_padicVal
    (m := r ^ 2) (n := t ^ 1) (ℓ := q) (B := 2) hq hcop
    (FiberSaturation.spectralPair_rotate
      (spectralPair_image_redToG hs).symm)
    ((hY'.image _).image _)
  rw [Finset.card_image_of_injective _
      (FiberSaturation.axisRotate q r t 2 2 1).injective,
    Finset.card_image_of_injective _ redToG.injective,
    ← hs.card_eq] at h
  exact h

/-- r 轴标记数 ≤ `v_r(N)`。 -/
theorem markCountRRed_le_padicVal
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hrt : r ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') :
    markCountRRed X' ≤ padicValNat r X'.card := by
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hcop : Nat.Coprime r (q ^ 2 * t ^ 1) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right 2)
      (((Nat.coprime_primes hr ht).mpr hrt).pow_right 1)
  have h := FiberSaturation.pureCount_le_padicVal
    (m := q ^ 2) (n := t ^ 1) (ℓ := r) (B := 2) hr hcop
    (FiberSaturation.spectralPair_swap23
      (spectralPair_image_redToG hs).symm)
    ((hY'.image _).image _)
  rw [Finset.card_image_of_injective _
      (FiberSaturation.axisSwap23 q r t 2 2 1).injective,
    Finset.card_image_of_injective _ redToG.injective,
    ← hs.card_eq] at h
  exact h

/-- t 轴标记数 ≤ `v_t(N)`。 -/
theorem markCountTRed_le_padicVal
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqt : q ≠ t) (hrt : r ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y') :
    markCountTRed X' ≤ padicValNat t X'.card := by
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hcop : Nat.Coprime t (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right
      (((Nat.coprime_primes ht hq).mpr (Ne.symm hqt)).pow_right 2)
      (((Nat.coprime_primes ht hr).mpr (Ne.symm hrt)).pow_right 2)
  have h := FiberSaturation.pureCount_le_padicVal
    (m := q ^ 2) (n := r ^ 2) (ℓ := t) (B := 1) ht hcop
    (spectralPair_image_redToG hs).symm (hY'.image _)
  rw [Finset.card_image_of_injective _ redToG.injective,
    ← hs.card_eq] at h
  exact h

/-- **q 轴纤维 cap（Red）**：`N ≤ r²·t·q^a`。 -/
theorem card_le_of_markCountQRed
    (hq : q.Prime) (_hr : r.Prime) (_ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y') :
    X'.card ≤ r ^ 2 * t * q ^ markCountQRed X' := by
  have h := FiberSaturation.card_le_of_pureCount
    (m := r ^ 2) (n := t ^ 1) (ℓ := q) (B := 2) hq
    (FiberSaturation.spectralPair_rotate
      (spectralPair_image_redToG hs).symm)
  rw [Finset.card_image_of_injective _
      (FiberSaturation.axisRotate q r t 2 2 1).injective,
    Finset.card_image_of_injective _ redToG.injective,
    ← hs.card_eq] at h
  simpa [markCountQRed] using h

/-- **r 轴纤维 cap（Red）**：`N ≤ q²·t·r^b`。 -/
theorem card_le_of_markCountRRed
    (_hq : q.Prime) (hr : r.Prime) (_ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y') :
    X'.card ≤ q ^ 2 * t * r ^ markCountRRed X' := by
  have h := FiberSaturation.card_le_of_pureCount
    (m := q ^ 2) (n := t ^ 1) (ℓ := r) (B := 2) hr
    (FiberSaturation.spectralPair_swap23
      (spectralPair_image_redToG hs).symm)
  rw [Finset.card_image_of_injective _
      (FiberSaturation.axisSwap23 q r t 2 2 1).injective,
    Finset.card_image_of_injective _ redToG.injective,
    ← hs.card_eq] at h
  simpa [markCountRRed] using h

/-- **t 轴纤维 cap（Red）**：`N ≤ q²·r²·t^c`。 -/
theorem card_le_of_markCountTRed
    (_hq : q.Prime) (_hr : r.Prime) (ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y') :
    X'.card ≤ q ^ 2 * r ^ 2 * t ^ markCountTRed X' := by
  have h := FiberSaturation.card_le_of_pureCount
    (m := q ^ 2) (n := r ^ 2) (ℓ := t) (B := 1) ht
    (spectralPair_image_redToG hs).symm
  rw [Finset.card_image_of_injective _ redToG.injective,
    ← hs.card_eq] at h
  simpa [markCountTRed] using h

/-- **Red 标记型式**：非双轴全满时至多一轴全满的四种形状。 -/
def MarkPatternRed (X' : Finset (Red q r t)) : Prop :=
  (markCountQRed X' = 2 ∧ markCountRRed X' ≤ 1 ∧
      markCountTRed X' = 0) ∨
    (markCountRRed X' = 2 ∧ markCountQRed X' ≤ 1 ∧
      markCountTRed X' = 0) ∨
    (markCountTRed X' = 1 ∧ markCountQRed X' ≤ 1 ∧
      markCountRRed X' ≤ 1) ∨
    (markCountQRed X' ≤ 1 ∧ markCountRRed X' ≤ 1 ∧
      markCountTRed X' = 0)

/-- 非双轴全满 ⇒ 标记型式。 -/
theorem markPatternRed_of_not_twoFull
    {X' : Finset (Red q r t)} (h : ¬ TwoFullRed X') :
    MarkPatternRed X' := by
  have ha := markCountQRed_le_two X'
  have hb := markCountRRed_le_two X'
  have hc := markCountTRed_le_one X'
  have hnotQR : ¬ (markCountQRed X' = 2 ∧ markCountRRed X' = 2) :=
    fun hh => h (Or.inl
      ⟨fullTableQRed_iff_markCount_eq_two.mpr hh.1,
        fullTableRRed_iff_markCount_eq_two.mpr hh.2⟩)
  have hnotQT : ¬ (markCountQRed X' = 2 ∧ markCountTRed X' = 1) :=
    fun hh => h (Or.inr (Or.inl
      ⟨fullTableQRed_iff_markCount_eq_two.mpr hh.1,
        fullTableTRed_iff_markCount_eq_one.mpr hh.2⟩))
  have hnotRT : ¬ (markCountRRed X' = 2 ∧ markCountTRed X' = 1) :=
    fun hh => h (Or.inr (Or.inr
      ⟨fullTableRRed_iff_markCount_eq_two.mpr hh.1,
        fullTableTRed_iff_markCount_eq_one.mpr hh.2⟩))
  unfold MarkPatternRed
  omega

/-- **双轴全满 ⇒ support（Red）**：第六批三支打包。 -/
theorem support_red_of_twoFull
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    {X' Y' : Finset (Red q r t)} (hs : IsSpectralPair X' Y')
    (hfull : TwoFullRed X') :
    CRTBox.Support (Y'.image redToG) (X'.image redToG) := by
  rcases hfull with ⟨hQ, hR⟩ | ⟨hQ, hT⟩ | ⟨hR, hT⟩
  · exact support_red_of_fullQR hq hr ht hs hQ hR
  · exact support_red_of_fullQT hq hr ht hs hQ hT
  · exact TwoPrimeV7.support_of_fullAxisOne_axisTwo hq hr ht
      (spectralPair_image_redToG hs).symm hR hT

/-- **support 点数公式（Red）**：support 时
`N = q^a · r^b · t^c`，`a,b,c` 为固定岸三轴标记数。 -/
theorem card_eq_pow_markCountRed_of_support
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    {X' Y' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    (hsup : CRTBox.Support (Y'.image redToG) (X'.image redToG)) :
    X'.card = q ^ markCountQRed X' * r ^ markCountRRed X'
      * t ^ markCountTRed X' := by
  classical
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have hprime : ∀ i, Nat.Prime (CRTBox.axes q r t i) := by
    intro i
    fin_cases i
    · simpa [CRTBox.axes] using hq
    · simpa [CRTBox.axes] using hr
    · simpa [CRTBox.axes] using ht
  have hcard := SupportTiling.cardinality_of_support
    (CRTBox.axes q r t) (CRTBox.axes 2 2 1) hprime
    (BranchCover.axes_injective_of_ne hqr hqt hrt)
    (Finset.Nonempty.map (hY'.image redToG))
    (by simp [Finset.card_image_of_injective _ redToG.injective,
      hs.card_eq])
    hsup
  rw [Fin.prod_univ_three] at hcard
  have hm0 : (SupportTiling.marks (CRTBox.axes q r t)
      (CRTBox.axes 2 2 1)
      (CRTBox.boxImage (X'.image redToG)) 0).card
      = markCountQRed X' :=
    marks_card_eq_pureCount rfl
      (fun k => pureMark_rotate_iff.symm)
  have hm1 : (SupportTiling.marks (CRTBox.axes q r t)
      (CRTBox.axes 2 2 1)
      (CRTBox.boxImage (X'.image redToG)) 1).card
      = markCountRRed X' :=
    marks_card_eq_pureCount rfl
      (fun k => pureMark_swap23_iff.symm)
  have hm2 : (SupportTiling.marks (CRTBox.axes q r t)
      (CRTBox.axes 2 2 1)
      (CRTBox.boxImage (X'.image redToG)) 2).card
      = markCountTRed X' :=
    marks_card_eq_pureCount rfl
      (fun k => pureMark_red_iff.symm)
  rw [hm0, hm1, hm2] at hcard
  simp only [Finset.card_map,
    Finset.card_image_of_injective _ redToG.injective,
    ← hs.card_eq] at hcard
  exact hcard


/-! ## 5. 显式饱和补集与奇饱和共同补集 -/

/-- **显式饱和补集（第三轴版）**：`N = m·n·ℓ^v`、
`v = v_ℓ(N) ≤ B` 时，`freeComplement Y`（只依赖对岸 `Y`
的纯标记表）真铺砌 `X`。这是
`FiberSaturation.tiles_of_saturated_third` 的显式补集版：
补集被命名，故同一固定岸的全部伙伴共用同一补集。 -/
theorem tilesWith_freeComplement_of_saturated_third
    {m n ℓ B v : ℕ} [NeZero m] [NeZero n] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ (m * n))
    {X Y : Finset (G m n ℓ B)} (hs : IsSpectralPair X Y)
    (hX : X.Nonempty) (hvB : v ≤ B)
    (hcard : X.card = m * n * ℓ ^ v)
    (hval : padicValNat ℓ X.card = v) :
    TilesWith X ↑(FiberSaturation.freeComplement Y) := by
  classical
  have hmn : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
  have hpc_le : pureCount Y B ≤ v := by
    have h := FiberSaturation.pureCount_le_padicVal hℓ hcop hs hX
    rwa [hval] at h
  have hpc_ge : v ≤ pureCount Y B := by
    have h := FiberSaturation.card_le_of_pureCount hℓ hs
    rw [hcard] at h
    have h2 : ℓ ^ v ≤ ℓ ^ pureCount Y B :=
      Nat.le_of_mul_le_mul_left h hmn
    exact (Nat.pow_le_pow_iff_right hℓ.one_lt).mp h2
  have hpc : pureCount Y B = v := le_antisymm hpc_le hpc_ge
  have hbij : Function.Bijective
      (fun a : X × ↑(FiberSaturation.freeComplement Y) =>
        a.1.val + a.2.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro ⟨x, t⟩ ⟨z, u⟩ h
      have ht := FiberSaturation.mem_freeComplement.mp t.property
      have hu := FiberSaturation.mem_freeComplement.mp u.property
      have hH1 : x.val.1 = z.val.1 := by
        have h1 := congrArg (fun w : G m n ℓ B => w.1) h
        simp only [Prod.fst_add, ht.1, hu.1, add_zero] at h1
        exact h1
      have hH2 : x.val.2.1 = z.val.2.1 := by
        have h2 := congrArg (fun w : G m n ℓ B => w.2.1) h
        simp only [Prod.snd_add, Prod.fst_add, ht.2.1, hu.2.1,
          add_zero] at h2
        exact h2
      have hxz : x.val = z.val := by
        by_contra hne
        have hδne : x.val.2.2 - z.val.2.2 ≠ 0 := by
          intro he
          apply hne
          exact Prod.ext hH1 (Prod.ext hH2 (sub_eq_zero.mp he))
        have hdvd : addOrderOf (x.val.2.2 - z.val.2.2) ∣ ℓ ^ B := by
          have h1 : addOrderOf (x.val.2.2 - z.val.2.2)
              ∣ Fintype.card (ZMod (ℓ ^ B)) := addOrderOf_dvd_card
          rwa [ZMod.card] at h1
        obtain ⟨k, hkB, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp only [pow_zero] at hk
            have h1 : (1 : ℕ) • (x.val.2.2 - z.val.2.2) = 0 :=
              addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
            simp at h1
            exact absurd h1 hδne
          · exact hpos
        have hmark : PureMark Y k :=
          pureMark_of_same_H hℓ hs x.property z.property hne
            hH1 hH2 hk1 hkB hk
        let j : Fin B := ⟨B - k, by omega⟩
        have hj : j ∈ FiberSaturation.markedPositions Y := by
          rw [FiberSaturation.mem_markedPositions]
          have hBj : B - j.val = k := by simp [j]; omega
          rw [hBj]
          exact hmark
        have h3 := congrArg (fun w : G m n ℓ B => w.2.2) h
        simp only [Prod.snd_add] at h3
        have hord : addOrderOf (u.val.2.2 - t.val.2.2)
            = ℓ ^ (B - j.val) := by
          have heq : u.val.2.2 - t.val.2.2
              = x.val.2.2 - z.val.2.2 := by
            rw [sub_eq_sub_iff_add_eq_add]
            exact (add_comm u.val.2.2 z.val.2.2).trans h3.symm
          rw [heq, hk]
          congr 1
          simp [j]
          omega
        exact SupportTiling.digit_ne_of_order hℓ.one_lt
          u.val.2.2 t.val.2.2 j hord
          (by rw [hu.2.2 j hj, ht.2.2 j hj])
      exact Prod.ext (Subtype.ext hxz) (Subtype.ext (by
        have h' : x.val + t.val = z.val + u.val := h
        rw [hxz] at h'
        exact add_left_cancel h'))
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
        hcard, FiberSaturation.card_freeComplement, hpc]
      have hG : Fintype.card (G m n ℓ B) = m * (n * ℓ ^ B) := by
        simp [G, Fintype.card_prod, ZMod.card]
      have hpow : ℓ ^ v * ℓ ^ (B - v) = ℓ ^ B := by
        rw [← pow_add, Nat.add_sub_cancel' hvB]
      rw [hG]
      calc m * n * ℓ ^ v * ℓ ^ (B - v)
          = m * n * (ℓ ^ v * ℓ ^ (B - v)) := by ring
        _ = m * (n * ℓ ^ B) := by rw [hpow]; ring
  intro z
  obtain ⟨a, ha⟩ := hbij.surjective z
  exact ⟨a, ha, fun b hb => hbij.injective (hb.trans ha.symm)⟩

/-- **奇饱和点数形状**：r 轴饱和 `N = q²·t·r^{v_r}` 或
q 轴饱和 `N = r²·t·q^{v_q}`（赋值 ≤ 2）。 -/
def SaturatedOddCard (q r t N : ℕ) : Prop :=
  (padicValNat r N ≤ 2 ∧ N = q ^ 2 * t * r ^ padicValNat r N) ∨
    (padicValNat q N ≤ 2 ∧ N = r ^ 2 * t * q ^ padicValNat q N)

/-- **奇饱和 ⇒ 共同补集**：饱和形状时自由位补集只依赖
固定岸 `X'` 的标记表，铺砌一切伙伴。这是 note-207 §A
共指标终端在 Red 形状的共同补集形式。 -/
theorem exists_commonComplement_of_saturatedOddCard
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    {X' : Finset (Red q r t)} (hX' : X'.Nonempty)
    (hsat : SaturatedOddCard q r t X'.card) :
    ∃ C' : Set (Red q r t),
      ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
        TilesWith Y' C' := by
  classical
  rcases hsat with ⟨hv, hcardN⟩ | ⟨hv, hcardN⟩
  · -- r 轴饱和：交换后两轴，补集为自由位补集的原像
    refine ⟨(fun x : Red q r t =>
        FiberSaturation.axisSwap23 q r t 2 2 1 (redToG x)) ⁻¹'
        ↑(FiberSaturation.freeComplement
          ((X'.image redToG).image
            (FiberSaturation.axisSwap23 q r t 2 2 1))),
      fun Y' hs => ?_⟩
    have hY' : Y'.Nonempty := by
      rw [← Finset.card_pos, ← hs.card_eq]
      exact Finset.card_pos.mpr hX'
    refine tilesWith_preimage
      (fun x : Red q r t =>
        FiberSaturation.axisSwap23 q r t 2 2 1 (redToG x))
      (fun a b => by simp [map_add]) (fun a b => by simp [map_sub])
      ((FiberSaturation.axisSwap23 q r t 2 2 1).injective.comp
        redToG.injective).injOn ?_
    have himg : Y'.image (fun x : Red q r t =>
          FiberSaturation.axisSwap23 q r t 2 2 1 (redToG x))
        = (Y'.image redToG).image
          (FiberSaturation.axisSwap23 q r t 2 2 1) := by
      rw [Finset.image_image]
      congr 1
    rw [himg]
    have hcop : Nat.Coprime r (q ^ 2 * t ^ 1) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow_right 2)
        (((Nat.coprime_primes hr ht).mpr hrt).pow_right 1)
    refine tilesWith_freeComplement_of_saturated_third
      (m := q ^ 2) (n := t ^ 1) (ℓ := r) (B := 2)
      (v := padicValNat r X'.card) hr hcop
      (FiberSaturation.spectralPair_swap23
        (spectralPair_image_redToG hs).symm)
      ((hY'.image _).image _) hv ?_ ?_
    · rw [Finset.card_image_of_injective _
          (FiberSaturation.axisSwap23 q r t 2 2 1).injective,
        Finset.card_image_of_injective _ redToG.injective,
        ← hs.card_eq]
      conv_lhs => rw [hcardN]
      ring
    · rw [Finset.card_image_of_injective _
          (FiberSaturation.axisSwap23 q r t 2 2 1).injective,
        Finset.card_image_of_injective _ redToG.injective,
        ← hs.card_eq]
  · -- q 轴饱和：轮换三轴
    refine ⟨(fun x : Red q r t =>
        FiberSaturation.axisRotate q r t 2 2 1 (redToG x)) ⁻¹'
        ↑(FiberSaturation.freeComplement
          ((X'.image redToG).image
            (FiberSaturation.axisRotate q r t 2 2 1))),
      fun Y' hs => ?_⟩
    have hY' : Y'.Nonempty := by
      rw [← Finset.card_pos, ← hs.card_eq]
      exact Finset.card_pos.mpr hX'
    refine tilesWith_preimage
      (fun x : Red q r t =>
        FiberSaturation.axisRotate q r t 2 2 1 (redToG x))
      (fun a b => by simp [map_add]) (fun a b => by simp [map_sub])
      ((FiberSaturation.axisRotate q r t 2 2 1).injective.comp
        redToG.injective).injOn ?_
    have himg : Y'.image (fun x : Red q r t =>
          FiberSaturation.axisRotate q r t 2 2 1 (redToG x))
        = (Y'.image redToG).image
          (FiberSaturation.axisRotate q r t 2 2 1) := by
      rw [Finset.image_image]
      congr 1
    rw [himg]
    have hcop : Nat.Coprime q (r ^ 2 * t ^ 1) :=
      Nat.Coprime.mul_right
        (((Nat.coprime_primes hq hr).mpr hqr).pow_right 2)
        (((Nat.coprime_primes hq ht).mpr hqt).pow_right 1)
    refine tilesWith_freeComplement_of_saturated_third
      (m := r ^ 2) (n := t ^ 1) (ℓ := q) (B := 2)
      (v := padicValNat q X'.card) hq hcop
      (FiberSaturation.spectralPair_rotate
        (spectralPair_image_redToG hs).symm)
      ((hY'.image _).image _) hv ?_ ?_
    · rw [Finset.card_image_of_injective _
          (FiberSaturation.axisRotate q r t 2 2 1).injective,
        Finset.card_image_of_injective _ redToG.injective,
        ← hs.card_eq]
      conv_lhs => rw [hcardN]
      ring
    · rw [Finset.card_image_of_injective _
          (FiberSaturation.axisRotate q r t 2 2 1).injective,
        Finset.card_image_of_injective _ redToG.injective,
        ← hs.card_eq]

/-! ## 6. 奇剩余收缩：饱和排除 + 型式/cap/赋值界 -/

/-- **奇剩余核心收缩版（未证）**：`OddRemainingCore6` 多排除
饱和点数形状（已由共同补集无条件闭合），并带三轴标记型式、
三轴 cap 与标记数赋值界（均由任一伙伴导出）。note-202
结构 + 207 §C/D carry 的剩余内容在此。 -/
def OddRemainingCore7 (q r t : ℕ) [NeZero q] [NeZero r] [NeZero t] :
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
      ∃ C' : Set (Red q r t),
        ∀ Y' : Finset (Red q r t), IsSpectralPair X' Y' →
          TilesWith Y' C'

/-- **奇剩余收缩**：`OddRemainingCore7` ⇒
`OddRemainingCore6`。饱和走共同补集；无伙伴时空真；
有伙伴时型式/cap/赋值界逐项导出。 -/
theorem oddRemainingCore6_of_core7
    (hcore : OddRemainingCore7 q r t) :
    OddRemainingCore6 q r t := by
  classical
  intro hq hr ht ht2 hqr htq htr X' hX' htN hsat_card hfull_card
    htwo hlarge
  by_cases hsat : SaturatedOddCard q r t X'.card
  · exact exists_commonComplement_of_saturatedOddCard hq hr ht hqr
      (Ne.symm htq) (Ne.symm htr) hX' hsat
  · by_cases hex : ∃ Y' : Finset (Red q r t),
        IsSpectralPair X' Y'
    · obtain ⟨Y₀, hs₀⟩ := hex
      exact hcore hq hr ht ht2 hqr htq htr X' hX' htN hsat_card
        hfull_card htwo hlarge ⟨Y₀, hs₀⟩
        (markPatternRed_of_not_twoFull htwo)
        (card_le_of_markCountQRed hq hr ht hs₀)
        (card_le_of_markCountRRed hq hr ht hs₀)
        (card_le_of_markCountTRed hq hr ht hs₀)
        (markCountQRed_le_padicVal hq hr ht hqr (Ne.symm htq) hX' hs₀)
        (markCountRRed_le_padicVal hq hr ht hqr (Ne.symm htr) hX' hs₀)
        (markCountTRed_le_padicVal hq hr ht (Ne.symm htq)
          (Ne.symm htr) hX' hs₀)
        hsat
    · exact ⟨∅, fun Y' hs => absurd ⟨Y', hs⟩ hex⟩

/-- 奇收缩版 ⇒ `OddRemainingSupply'`（经第六批组装）。 -/
theorem oddRemainingSupply'_of_core7
    (hcore : OddRemainingCore7 q r t) :
    OddRemainingSupply' q r t :=
  oddRemainingSupply'_of_core6 (oddRemainingCore6_of_core7 hcore)


/-! ## 7. 二元剩余收缩：双岸各自非双满 -/

theorem padicValNat_r_eq_of_card_shape
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hr2 : r ≠ 2)
    {b N : ℕ} (hN : N = q ^ 2 * 2 * r ^ b) :
    padicValNat r N = b := by
  letI : Fact r.Prime := ⟨hr⟩
  have hrq : ¬ r ∣ q ^ 2 := by
    intro hd
    have h1 : r ∣ q := hr.dvd_of_dvd_pow hd
    have h2 : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr hq).mp h1
    exact hqr h2.symm
  have hr2' : ¬ r ∣ 2 := by
    intro hd
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h2 := hr.two_le
    omega
  rw [hN, padicValNat.mul
      (mul_ne_zero (pow_ne_zero 2 hq.ne_zero) (by norm_num))
      (pow_ne_zero b hr.ne_zero),
    padicValNat.mul (pow_ne_zero 2 hq.ne_zero) (by norm_num),
    padicValNat.eq_zero_of_not_dvd hrq,
    padicValNat.eq_zero_of_not_dvd hr2',
    padicValNat.prime_pow]
  simp

theorem padicValNat_q_eq_of_card_shape
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hq2 : q ≠ 2)
    {a N : ℕ} (hN : N = r ^ 2 * 2 * q ^ a) :
    padicValNat q N = a := by
  letI : Fact q.Prime := ⟨hq⟩
  have hqr' : ¬ q ∣ r ^ 2 := by
    intro hd
    have h1 : q ∣ r := hq.dvd_of_dvd_pow hd
    have h2 : q = r :=
      (Nat.prime_dvd_prime_iff_eq hq hr).mp h1
    exact hqr h2
  have hq2' : ¬ q ∣ 2 := by
    intro hd
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h2 := hq.two_le
    omega
  rw [hN, padicValNat.mul
      (mul_ne_zero (pow_ne_zero 2 hr.ne_zero) (by norm_num))
      (pow_ne_zero a hq.ne_zero),
    padicValNat.mul (pow_ne_zero 2 hr.ne_zero) (by norm_num),
    padicValNat.eq_zero_of_not_dvd hqr',
    padicValNat.eq_zero_of_not_dvd hq2',
    padicValNat.prime_pow]
  simp

/-- **二元双岸非双满**：核心假设（点数非 `q²r²`、非满群、
非饱和）下任一岸双轴全满都不可能——support 点数公式迫使
点数饱和或被排除。第六批只排除双岸同时双满，此处加强为
各自非双满。 -/
theorem not_twoFullRed_of_binary_hyps
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hqr : q ≠ r)
    {X' Y' : Finset (Red q r 2)} (hX' : X'.Nonempty)
    (hs : IsSpectralPair X' Y')
    (hsat_card : X'.card ≠ q ^ 2 * r ^ 2)
    (hfull_card : X'.card ≠ Fintype.card (Red q r 2))
    (hnsat : ¬ SaturatedBinaryCard q r X'.card) :
    ¬ TwoFullRed X' ∧ ¬ TwoFullRed Y' := by
  classical
  have hY' : Y'.Nonempty := by
    rw [← Finset.card_pos, ← hs.card_eq]
    exact Finset.card_pos.mpr hX'
  have key : ∀ Z W : Finset (Red q r 2), Z.Nonempty →
      IsSpectralPair Z W → Z.card = X'.card → ¬ TwoFullRed Z := by
    intro Z W hZ hsZW hcardZ htwo
    have hN := card_eq_pow_markCountRed_of_support hq hr
      Nat.prime_two hqr hq2 hr2 hZ hsZW
      (support_red_of_twoFull hq hr Nat.prime_two hsZW htwo)
    have ha := markCountQRed_le_two Z
    have hb := markCountRRed_le_two Z
    have hc := markCountTRed_le_one Z
    rcases htwo with ⟨hQ, hR⟩ | ⟨hQ, hT⟩ | ⟨hR, hT⟩
    · -- q/r 双满：N = q²r² 或满群，皆被排除
      have ha2 := fullTableQRed_iff_markCount_eq_two.mp hQ
      have hb2 := fullTableRRed_iff_markCount_eq_two.mp hR
      rw [ha2, hb2] at hN
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hc0 | hc1
      · apply hsat_card
        rw [← hcardZ, hN, hc0]
        simp
      · apply hfull_card
        rw [← hcardZ, hN, hc1]
        simp [Red, Fintype.card_prod, ZMod.card]
        ring
    · -- q/t 双满：N = q²·2·r^b，饱和
      have ha2 := fullTableQRed_iff_markCount_eq_two.mp hQ
      have hc1 := fullTableTRed_iff_markCount_eq_one.mp hT
      rw [ha2, hc1, pow_one] at hN
      apply hnsat
      have hcardX : X'.card
          = q ^ 2 * 2 * r ^ markCountRRed Z := by
        rw [← hcardZ, hN]
        ring
      refine Or.inl ⟨?_, ?_⟩
      · rw [padicValNat_r_eq_of_card_shape hq hr hqr hr2 hcardX]
        exact hb
      · rw [padicValNat_r_eq_of_card_shape hq hr hqr hr2 hcardX]
        exact hcardX
    · -- r/t 双满：N = r²·2·q^a，饱和
      have hb2 := fullTableRRed_iff_markCount_eq_two.mp hR
      have hc1 := fullTableTRed_iff_markCount_eq_one.mp hT
      rw [hb2, hc1, pow_one] at hN
      apply hnsat
      have hcardX : X'.card
          = r ^ 2 * 2 * q ^ markCountQRed Z := by
        rw [← hcardZ, hN]
        ring
      refine Or.inr ⟨?_, ?_⟩
      · rw [padicValNat_q_eq_of_card_shape hq hr hqr hq2 hcardX]
        exact ha
      · rw [padicValNat_q_eq_of_card_shape hq hr hqr hq2 hcardX]
        exact hcardX
  exact ⟨key X' Y' hX' hs rfl,
    key Y' X' hY' hs.symm hs.card_eq.symm⟩

/-- **二元剩余核心收缩版（未证）**：`BinaryRemainingCore6`
的非双岸双满加强为双岸各自非双满，并带双岸标记型式与
固定岸 cap/赋值界。 -/
def BinaryRemainingCore7 (q r : ℕ) [NeZero q] [NeZero r] : Prop :=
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
      TilesG X' ∧ TilesG Y'

/-- **二元剩余收缩**：`BinaryRemainingCore7` ⇒
`BinaryRemainingCore6`。双岸非双满由点数公式导出，
型式/cap/赋值界逐项导出。 -/
theorem binaryRemainingCore6_of_core7
    (hcore : BinaryRemainingCore7 q r) :
    BinaryRemainingCore6 q r := by
  intro hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat_card hfull_card
    hlarge _htwo hnsat
  obtain ⟨htwoX, htwoY⟩ := not_twoFullRed_of_binary_hyps hq hr
    hq2 hr2 hqr hX' hs hsat_card hfull_card hnsat
  exact hcore hq hr hq2 hr2 hqr X' Y' hX' hs h1 hsat_card
    hfull_card hlarge htwoX htwoY hnsat
    (markPatternRed_of_not_twoFull htwoX)
    (markPatternRed_of_not_twoFull htwoY)
    (card_le_of_markCountQRed hq hr Nat.prime_two hs)
    (card_le_of_markCountRRed hq hr Nat.prime_two hs)
    (card_le_of_markCountTRed hq hr Nat.prime_two hs)
    (markCountQRed_le_padicVal hq hr Nat.prime_two hqr hq2 hX' hs)
    (markCountRRed_le_padicVal hq hr Nat.prime_two hqr hr2 hX' hs)
    (markCountTRed_le_padicVal hq hr Nat.prime_two hq2 hr2 hX' hs)

/-- 二元收缩版 ⇒ `BinaryRemainingSupply'`（经第六批组装）。 -/
theorem binaryRemainingSupply'_of_core7
    (hcore : BinaryRemainingCore7 q r) :
    BinaryRemainingSupply' q r :=
  binaryRemainingSupply'_of_core6 (binaryRemainingCore6_of_core7 hcore)

/-! ## 8. 含 2 真调用例 -/

/-- 例一（canonical 含 2，`(q,r)=(2,5)`）：形状分裂两核心
真调用完整 canonical 供给；型式 `(0,1)` 且 `N>5` 时
无混合坏对为假（该分支等价于不存在性）。 -/
theorem example_canonical7_25 :
    ((SupportCore22Shape 2 5 ∧ SupportCore22NoShape 2 5)
      → TwoPrimeCanonicalSupply22 2 5) ∧
    (∀ X₀ Y₀ : Finset (ZMod (2 ^ 2) × ZMod (5 ^ 2)),
      X₀.Nonempty → IsSpectralPair₂₂ X₀ Y₀ →
      markCountQ22 X₀ = 0 → markCountR22 X₀ = 1 →
      5 < X₀.card → ¬ NoMixedBadPair22 X₀ Y₀) :=
  ⟨fun h => twoPrimeCanonicalSupply22_of_shape_noShape h.1 h.2,
    fun X₀ Y₀ hX₀ hpair ha hb hN =>
      not_noMixedBadPair_of_pattern01_card_gt (by decide) (by decide)
        (by decide) hX₀ hpair ha hb hN⟩

/-- 例二（奇含 2，`(q,r,t)=(2,5,3)`）：奇收缩版真调用；
饱和点数 `N=60=2²·3·5¹` 时共同补集无条件。 -/
theorem example_odd7_253 :
    (OddRemainingCore7 2 5 3 → OddRemainingSupply' 2 5 3) ∧
    (∀ X' : Finset (Red 2 5 3), X'.Nonempty → X'.card = 60 →
      ∃ C' : Set (Red 2 5 3),
        ∀ Y' : Finset (Red 2 5 3), IsSpectralPair X' Y' →
          TilesWith Y' C') := by
  refine ⟨oddRemainingSupply'_of_core7, fun X' hX' hN => ?_⟩
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hval : padicValNat 5 60 = 1 := by
    apply le_antisymm
    · by_contra h
      push Not at h
      have hdvd : (5 : ℕ) ^ 2 ∣ 60 :=
        (padicValNat_dvd_iff_le (by norm_num)).mpr h
      norm_num at hdvd
    · exact (padicValNat_dvd_iff_le (by norm_num)).mp (by norm_num)
  refine exists_commonComplement_of_saturatedOddCard (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hX' (Or.inl ⟨?_, ?_⟩)
  · rw [hN, hval]
    norm_num
  · rw [hN, hval]
    norm_num

/-- 例三（二元，`(q,r)=(3,5)`）：二元收缩版真调用；
核心假设下双岸各自非双满无条件。 -/
theorem example_binary7_35 :
    (BinaryRemainingCore7 3 5 → BinaryRemainingSupply' 3 5) ∧
    (∀ X' Y' : Finset (Red 3 5 2), X'.Nonempty →
      IsSpectralPair X' Y' → X'.card ≠ 3 ^ 2 * 5 ^ 2 →
      X'.card ≠ Fintype.card (Red 3 5 2) →
      ¬ SaturatedBinaryCard 3 5 X'.card →
      ¬ TwoFullRed X' ∧ ¬ TwoFullRed Y') :=
  ⟨binaryRemainingSupply'_of_core7,
    fun X' Y' hX' hs h1 h2 h3 =>
      not_twoFullRed_of_binary_hyps (by decide) (by decide)
        (by decide) (by decide) (by decide) hX' hs h1 h2 h3⟩

/-! ## 验收：签名与公理 -/

#check @marks_card_eq_pureCount
#check @injOn_fst_of_markCountR22_eq_zero
#check @injOn_snd_of_markCountQ22_eq_zero
#check @pureCount_add_le_q22
#check @pureCount_add_le_r22
#check @partner_full_or_pattern22
#check @SupportShape22
#check @supportShape22_of_noMixedBadPair
#check @not_noMixedBadPair_of_pattern11_card_ne
#check @not_noMixedBadPair_of_pattern10_card_gt
#check @not_noMixedBadPair_of_pattern01_card_gt
#check @not_noMixedBadPair_of_exception
#check @SupportCore22Shape
#check @SupportCore22NoShape
#check @supportCore22'_iff_shape_noShape
#check @twoPrimeCanonicalSupply22_of_shape_noShape
#check @markCountQRed
#check @markCountRRed
#check @markCountTRed
#check @markPatternRed_of_not_twoFull
#check @support_red_of_twoFull
#check @card_eq_pow_markCountRed_of_support
#check @tilesWith_freeComplement_of_saturated_third
#check @SaturatedOddCard
#check @exists_commonComplement_of_saturatedOddCard
#check @OddRemainingCore7
#check @oddRemainingCore6_of_core7
#check @not_twoFullRed_of_binary_hyps
#check @BinaryRemainingCore7
#check @binaryRemainingCore6_of_core7
#check @example_canonical7_25
#check @example_odd7_253
#check @example_binary7_35

#print axioms marks_card_eq_pureCount
#print axioms injOn_fst_of_markCountR22_eq_zero
#print axioms pureCount_add_le_q22
#print axioms partner_full_or_pattern22
#print axioms supportShape22_of_noMixedBadPair
#print axioms not_noMixedBadPair_of_pattern10_card_gt
#print axioms not_noMixedBadPair_of_exception
#print axioms supportCore22'_iff_shape_noShape
#print axioms twoPrimeCanonicalSupply22_of_shape_noShape
#print axioms markPatternRed_of_not_twoFull
#print axioms card_eq_pow_markCountRed_of_support
#print axioms tilesWith_freeComplement_of_saturated_third
#print axioms exists_commonComplement_of_saturatedOddCard
#print axioms oddRemainingCore6_of_core7
#print axioms oddRemainingSupply'_of_core7
#print axioms not_twoFullRed_of_binary_hyps
#print axioms binaryRemainingCore6_of_core7
#print axioms binaryRemainingSupply'_of_core7
#print axioms example_canonical7_25
#print axioms example_odd7_253
#print axioms example_binary7_35

end PaqBRC.SquareBatch7B
