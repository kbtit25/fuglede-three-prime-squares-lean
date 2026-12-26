module

public import PaqBRC.FourierDuality
public import PaqBRC.HeightSeparation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# 三平方支线 A：无满阶差 ⇒ 完整低位星形 ⇒ 双方不可能

纸稿：`~/workspace/fuglede_square/纸稿/note-222.md` §1、
`note-212.md` §1、§§3–4、`note-213.md` §1。
输入：三不同素数 `p q r`（可含 2），真实谱对
`IsSpectralPair X Y`，`X Y ⊆ ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`，
双方无满阶差、双方无低位标签缺失。
产物：先证低位支撑分类（unary / 中心三臂星形 / 二标签四面体），
排除 unary 与四面体得双方真实完整低位星形（中心可空），
再接相位分离（mask，note-212 §4）与边缘饱和形状
（note-213 §1）证双方都没有满阶差不可能。
下一站：coordinator 把本文件集成进 `PaqBRC.lean`；本支线不处理
缺标签降阶（note-222 §0）与恰一侧/两侧有满阶差分支（§2、§3）。
-/

namespace PaqBRC.SquareStar

open Finset


instance (ℓ : ℕ) [NeZero ℓ] : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne ℓ)⟩

/-! ## 1. 语义锁定：最低位、最顶位、满阶差 -/

/-- 单轴最低位标签：坐标 mod 素数（指数 2 时即保留前缀）。 -/
def lowLab (ℓ : ℕ) [NeZero ℓ] (u : ZMod (ℓ ^ 2)) : Fin ℓ :=
  ⟨u.val % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩

/-- 单轴最顶位标签：坐标除以素数的商。 -/
def topLab (ℓ : ℕ) [NeZero ℓ] (u : ZMod (ℓ ^ 2)) : Fin ℓ :=
  ⟨u.val / ℓ, by
    have h : u.val < ℓ * ℓ := by simpa [pow_two] using u.val_lt
    exact Nat.div_lt_of_lt_mul h⟩

/-- 三轴最低位三元组。 -/
def lowTriple {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) : Fin p × Fin q × Fin r :=
  (lowLab p x.1, lowLab q x.2.1, lowLab r x.2.2)

/-- 三轴最顶位三元组。 -/
def topTriple {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) : Fin p × Fin q × Fin r :=
  (topLab p x.1, topLab q x.2.1, topLab r x.2.2)

/-- 满阶差：两真实点最低三元组三位全不同（等价于三坐标差都是
满平方阶，见 `fullDiff_iff_addOrderOf`）。 -/
def FullDiff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (x x' : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) : Prop :=
  (lowTriple x).1 ≠ (lowTriple x').1 ∧
  (lowTriple x).2.1 ≠ (lowTriple x').2.1 ∧
  (lowTriple x).2.2 ≠ (lowTriple x').2.2

/-- 纯顶比较：最低三元组相同、最顶位恰一位不同。 -/
def PureTopDiff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (x x' : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) : Prop :=
  lowTriple x = lowTriple x' ∧
  (((topTriple x).1 ≠ (topTriple x').1 ∧ (topTriple x).2.1 = (topTriple x').2.1 ∧
      (topTriple x).2.2 = (topTriple x').2.2) ∨
   ((topTriple x).1 = (topTriple x').1 ∧ (topTriple x).2.1 ≠ (topTriple x').2.1 ∧
      (topTriple x).2.2 = (topTriple x').2.2) ∨
   ((topTriple x).1 = (topTriple x').1 ∧ (topTriple x).2.1 = (topTriple x').2.1 ∧
      (topTriple x).2.2 ≠ (topTriple x').2.2))

/-- 无满阶差。 -/
def NoFullDiff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (X : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ¬ FullDiff x x'

/-- 无低位标签缺失：每轴每标签都出现。 -/
def FullMarginal {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (X : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))) : Prop :=
  (∀ a : Fin p, ∃ x ∈ X, (lowTriple x).1 = a) ∧
  (∀ b : Fin q, ∃ x ∈ X, (lowTriple x).2.1 = b) ∧
  (∀ c : Fin r, ∃ x ∈ X, (lowTriple x).2.2 = c)

/-- 低位支撑。 -/
def LowSupport {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (X : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))) :
    Finset (Fin p × Fin q × Fin r) :=
  X.image lowTriple

/-- 单轴：最低标签不同 ⇔ 差的阶为满平方 `ℓ^2`。 -/
theorem addOrderOf_sub_eq_sq_iff {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ]
    (u u' : ZMod (ℓ ^ 2)) :
    addOrderOf (u' - u) = ℓ ^ 2 ↔ lowLab ℓ u ≠ lowLab ℓ u' := by
  haveI : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 hℓ.ne_zero⟩
  set d := u' - u with hd
  have hcast : (ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) d).val
      = d.val % ℓ := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hlow : lowLab ℓ u ≠ lowLab ℓ u' ↔ ¬ ℓ ∣ d.val := by
    constructor
    · intro h hdvd
      apply h
      apply Fin.ext
      show u.val % ℓ = u'.val % ℓ
      have h1 : (ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) d) = 0 := by
        apply ZMod.val_injective
        rw [hcast, ZMod.val_zero, Nat.mod_eq_zero_of_dvd hdvd]
      have h2 := congrArg (ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ))
        (show u' = u + d by rw [hd]; abel)
      rw [map_add, h1, add_zero] at h2
      have h3 := congrArg ZMod.val h2
      simp only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at h3
      exact h3.symm
    · intro h heq
      apply h
      have heq' : u.val % ℓ = u'.val % ℓ := congrArg Fin.val heq
      have h2 : (ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) d) = 0 := by
        have h3 := congrArg (ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ))
          (show u' = u + d by rw [hd]; abel)
        rw [map_add] at h3
        have h4 : ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) u' =
            ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) u := by
          apply ZMod.val_injective
          simp only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
          exact heq'.symm
        rw [h4] at h3
        have h5 := congrArg (fun t => t - ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) u) h3
        simpa using h5.symm
      have h5 := congrArg ZMod.val h2
      rw [hcast, ZMod.val_zero] at h5
      exact Nat.dvd_of_mod_eq_zero h5
  rw [hlow]
  constructor
  · intro hord hdvd
    -- ℓ • d = 0 而阶为 ℓ^2 > ℓ，矛盾
    have hsmul : ℓ • d = 0 := by
      rw [nsmul_eq_mul]
      have : (ℓ : ZMod (ℓ ^ 2)) * d = ((ℓ * d.val : ℕ) : ZMod (ℓ ^ 2)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [this, ZMod.natCast_eq_zero_iff]
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by rw [hk, pow_two]; ring⟩
    have hdvd2 : addOrderOf d ∣ ℓ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
    rw [hord] at hdvd2
    have := Nat.le_of_dvd hℓ.pos hdvd2
    nlinarith [hℓ.two_le]
  · intro hndvd
    have hdvd : addOrderOf d ∣ ℓ ^ 2 := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
    rcases Nat.lt_or_ge k 2 with hklt | hkge
    · exfalso
      apply hndvd
      have hsmul : ℓ • d = 0 := by
        have h1 : addOrderOf d ∣ ℓ := by
          rw [hk]
          exact ⟨ℓ ^ (1 - k), by rw [← pow_add, Nat.add_sub_cancel' (by omega), pow_one]⟩
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp h1
      rw [nsmul_eq_mul] at hsmul
      have h2 : ((ℓ * d.val : ℕ) : ZMod (ℓ ^ 2)) = 0 := by
        have : (ℓ : ZMod (ℓ ^ 2)) * d = ((ℓ * d.val : ℕ) : ZMod (ℓ ^ 2)) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [this] at hsmul
        exact hsmul
      rw [ZMod.natCast_eq_zero_iff] at h2
      obtain ⟨m, hm⟩ := h2
      exact ⟨m, by
        have : ℓ * d.val = ℓ * (ℓ * m) := by rw [hm, pow_two]; ring
        exact Nat.mul_left_cancel hℓ.pos this⟩
    · have : k = 2 := by omega
      rw [hk, this]

/-- 满阶差 ⇔ 三坐标差都是满平方阶。 -/
theorem fullDiff_iff_addOrderOf {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (x x' : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    FullDiff x x' ↔ addOrderOf (x'.1 - x.1) = p ^ 2 ∧
      addOrderOf (x'.2.1 - x.2.1) = q ^ 2 ∧ addOrderOf (x'.2.2 - x.2.2) = r ^ 2 := by
  simp only [FullDiff, lowTriple]
  rw [addOrderOf_sub_eq_sq_iff hp, addOrderOf_sub_eq_sq_iff hq, addOrderOf_sub_eq_sq_iff hr]

/-! ## 2. note-212 §1 低位支撑分类 -/

/-- 两三元组至少一坐标相同。 -/
def CoordIntersect {α β γ : Type*} (s t : α × β × γ) : Prop :=
  s.1 = t.1 ∨ s.2.1 = t.2.1 ∨ s.2.2 = t.2.2

/-- 支撑两两坐标相交（无满阶差的支撑形式）。 -/
def PairwiseIntersecting {α β γ : Type*} (S : Finset (α × β × γ)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, CoordIntersect s t

/-- 至少两坐标与中心相同（星形臂/中心）。 -/
def TwoEq {α β γ : Type*} (c s : α × β × γ) : Prop :=
  (c.1 = s.1 ∧ c.2.1 = s.2.1) ∨ (c.1 = s.1 ∧ c.2.2 = s.2.2) ∨
  (c.2.1 = s.2.1 ∧ c.2.2 = s.2.2)

/-- unary：一轴常值。 -/
def IsUnary {α β γ : Type*} (S : Finset (α × β × γ)) : Prop :=
  (∀ s ∈ S, ∀ t ∈ S, s.1 = t.1) ∨ (∀ s ∈ S, ∀ t ∈ S, s.2.1 = t.2.1) ∨
  (∀ s ∈ S, ∀ t ∈ S, s.2.2 = t.2.2)

/-- 中心三臂星形（中心可不在支撑内）。 -/
def IsStar {α β γ : Type*} (S : Finset (α × β × γ)) : Prop :=
  ∃ c, ∀ s ∈ S, TwoEq c s

/-- 二标签四面体（每轴至多两标签；只取排除所需的界）。 -/
def IsTetra {α β γ : Type*} (S : Finset (α × β × γ)) : Prop :=
  ∃ a0 a1 b0 b1 c0 c1, ∀ s ∈ S,
    (s.1 = a0 ∨ s.1 = a1) ∧ (s.2.1 = b0 ∨ s.2.1 = b1) ∧ (s.2.2 = c0 ∨ s.2.2 = c1)

/-- 分类核心模式：两点前两坐标不同、第三坐标相同（note-212 §1）。 -/
theorem classification_aux {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {S : Finset (α × β × γ)} (hint : PairwiseIntersecting S)
    {a0 a1 : α} {b0 b1 : β} {c0 : γ}
    (hw0 : (a0, b0, c0) ∈ S) (hw1 : (a1, b1, c0) ∈ S)
    (ha : a0 ≠ a1) (hb : b0 ≠ b1) :
    (∀ s ∈ S, s.2.2 = c0) ∨ IsStar S ∨ IsTetra S := by
  -- 第三坐标异于 c0 的点必是交叉角
  have crossed : ∀ s ∈ S, s.2.2 ≠ c0 →
      (s.1 = a0 ∧ s.2.1 = b1) ∨ (s.1 = a1 ∧ s.2.1 = b0) := by
    intro s hs hc
    have h0 := hint s hs _ hw0
    have h1 := hint s hs _ hw1
    simp only [CoordIntersect] at h0 h1
    rcases h0 with h | h | h
    · rcases h1 with h' | h' | h'
      · exact absurd (h.symm.trans h') ha
      · exact Or.inl ⟨h, h'⟩
      · exact absurd h' hc
    · rcases h1 with h' | h' | h'
      · exact Or.inr ⟨h', h⟩
      · exact absurd (h.symm.trans h') hb
      · exact absurd h' hc
    · exact absurd h hc
  by_cases hall : ∀ s ∈ S, s.2.2 = c0
  · exact Or.inl hall
  push_neg at hall
  obtain ⟨s0, hs0, hc0⟩ := hall
  -- 只有一种交叉角类型时是星形，中心为该交叉角在 c0 层
  have star_one : ∀ (a : α) (b : β) (t : α × β × γ),
      t ∈ S → t.2.2 ≠ c0 → t.1 = a → t.2.1 = b →
      (∀ s ∈ S, s.2.2 ≠ c0 → s.1 = a ∧ s.2.1 = b) → IsStar S := by
    intro a b t ht htc hta htb htype
    refine ⟨(a, b, c0), fun s hs => ?_⟩
    by_cases hs3 : s.2.2 = c0
    · have h := hint s hs t ht
      simp only [CoordIntersect, hta, htb] at h
      rcases h with h | h | h
      · exact Or.inr (Or.inl ⟨h.symm, hs3.symm⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs3.symm⟩)
      · exact absurd h (by rw [hs3]; exact Ne.symm htc)
    · obtain ⟨h1, h2⟩ := htype s hs hs3
      exact Or.inl ⟨h1.symm, h2.symm⟩
  by_cases hboth : (∃ t ∈ S, t.2.2 ≠ c0 ∧ t.1 = a0 ∧ t.2.1 = b1) ∧
      (∃ u ∈ S, u.2.2 ≠ c0 ∧ u.1 = a1 ∧ u.2.1 = b0)
  · -- 两种交叉角都在：四面体
    obtain ⟨⟨t, ht, htc, ht1, ht2⟩, ⟨u, hu, huc, hu1, hu2⟩⟩ := hboth
    have htu : t.2.2 = u.2.2 := by
      have h := hint t ht u hu
      simp only [CoordIntersect, ht1, ht2, hu1, hu2] at h
      rcases h with h | h | h
      · exact absurd h ha
      · exact absurd h (Ne.symm hb)
      · exact h
    refine Or.inr (Or.inr ⟨a0, a1, b0, b1, c0, t.2.2, fun s hs => ?_⟩)
    by_cases hs3 : s.2.2 = c0
    · have h1 := hint s hs t ht
      have h2 := hint s hs u hu
      simp only [CoordIntersect, ht1, ht2, hu1, hu2] at h1 h2
      have hne1 : s.2.2 ≠ t.2.2 := by rw [hs3]; exact Ne.symm htc
      have hne2 : s.2.2 ≠ u.2.2 := by rw [hs3]; exact Ne.symm huc
      refine ⟨?_, ?_, Or.inl hs3⟩
      · rcases h1 with h | h | h
        · exact Or.inl h
        · rcases h2 with h' | h' | h'
          · exact Or.inr h'
          · exact absurd (h.symm.trans h') (Ne.symm hb)
          · exact absurd h' hne2
        · exact absurd h hne1
      · rcases h1 with h | h | h
        · rcases h2 with h' | h' | h'
          · exact absurd (h.symm.trans h') ha
          · exact Or.inl h'
          · exact absurd h' hne2
        · exact Or.inr h
        · exact absurd h hne1
    · rcases crossed s hs hs3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h := hint s hs u hu
        simp only [CoordIntersect, h1, h2, hu1, hu2] at h
        have hs3' : s.2.2 = t.2.2 := by
          rcases h with h | h | h
          · exact absurd h ha
          · exact absurd h (Ne.symm hb)
          · rw [h, htu]
        exact ⟨Or.inl h1, Or.inr h2, Or.inr hs3'⟩
      · have h := hint s hs t ht
        simp only [CoordIntersect, h1, h2, ht1, ht2] at h
        have hs3' : s.2.2 = t.2.2 := by
          rcases h with h | h | h
          · exact absurd h (Ne.symm ha)
          · exact absurd h hb
          · exact h
        exact ⟨Or.inr h1, Or.inl h2, Or.inr hs3'⟩
  · -- 至多一种交叉角类型
    rcases crossed s0 hs0 hc0 with ⟨h01, h02⟩ | ⟨h01, h02⟩
    · have hnot : ¬ ∃ u ∈ S, u.2.2 ≠ c0 ∧ u.1 = a1 ∧ u.2.1 = b0 :=
        fun hu => hboth ⟨⟨s0, hs0, hc0, h01, h02⟩, hu⟩
      refine Or.inr (Or.inl (star_one a0 b1 s0 hs0 hc0 h01 h02 fun s hs hs3 => ?_))
      rcases crossed s hs hs3 with h | h
      · exact h
      · exact absurd ⟨s, hs, hs3, h.1, h.2⟩ hnot
    · have hnot : ¬ ∃ t ∈ S, t.2.2 ≠ c0 ∧ t.1 = a0 ∧ t.2.1 = b1 :=
        fun ht => hboth ⟨ht, ⟨s0, hs0, hc0, h01, h02⟩⟩
      refine Or.inr (Or.inl (star_one a1 b0 s0 hs0 hc0 h01 h02 fun s hs hs3 => ?_))
      rcases crossed s hs hs3 with h | h
      · exact absurd ⟨s, hs, hs3, h.1, h.2⟩ hnot
      · exact h

/-- 低位支撑分类（note-212 §1）：两两坐标相交 ⇒ unary / 星形 / 四面体。 -/
theorem classification {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {S : Finset (α × β × γ)} (hint : PairwiseIntersecting S) :
    IsUnary S ∨ IsStar S ∨ IsTetra S := by
  by_cases h2 : ∃ s ∈ S, ∃ t ∈ S,
      (s.1 ≠ t.1 ∧ s.2.1 ≠ t.2.1 ∧ s.2.2 = t.2.2) ∨
      (s.2.1 ≠ t.2.1 ∧ s.2.2 ≠ t.2.2 ∧ s.1 = t.1) ∨
      (s.1 ≠ t.1 ∧ s.2.2 ≠ t.2.2 ∧ s.2.1 = t.2.1)
  · obtain ⟨s, hs, t, ht, hpat⟩ := h2
    rcases hpat with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
    · -- 模式一：前两坐标不同，第三相同
      have hw1 : (t.1, t.2.1, s.2.2) ∈ S := by
        have : (t.1, t.2.1, s.2.2) = t := by simp [Prod.ext_iff, h3]
        rw [this]; exact ht
      have hs' : (s.1, s.2.1, s.2.2) = s := rfl
      rcases classification_aux hint (S := S) (a0 := s.1) (a1 := t.1) (b0 := s.2.1)
          (b1 := t.2.1) (c0 := s.2.2) (by rw [hs']; exact hs) hw1 h1 h2' with
        h | h | h
      · exact Or.inl (Or.inr (Or.inr fun u hu v hv => by rw [h u hu, h v hv]))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · -- 模式二：后两坐标不同，第一相同；循环置换坐标
      let f : α × β × γ → β × γ × α := fun u => (u.2.1, u.2.2, u.1)
      have hint' : PairwiseIntersecting (S.image f) := by
        intro u hu v hv
        obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
        have h := hint u' hu' v' hv'
        simp only [CoordIntersect, f] at h ⊢
        tauto
      have hw0 : (s.2.1, s.2.2, s.1) ∈ S.image f := mem_image_of_mem f hs
      have hw1 : (t.2.1, t.2.2, s.1) ∈ S.image f := by
        have : (t.2.1, t.2.2, s.1) = f t := by simp [f, h3]
        rw [this]; exact mem_image_of_mem f ht
      rcases classification_aux hint' hw0 hw1 h1 h2' with h | h | h
      · refine Or.inl (Or.inl fun u hu v hv => ?_)
        have hu' := h (f u) (mem_image_of_mem f hu)
        have hv' := h (f v) (mem_image_of_mem f hv)
        simp only [f] at hu' hv'
        rw [hu', hv']
      · obtain ⟨c, hc⟩ := h
        refine Or.inr (Or.inl ⟨(c.2.2, c.1, c.2.1), fun u hu => ?_⟩)
        have hcu := hc (f u) (mem_image_of_mem f hu)
        simp only [TwoEq, f] at hcu ⊢
        tauto
      · obtain ⟨b0, b1, c0', c1', a0, a1, hb⟩ := h
        refine Or.inr (Or.inr ⟨a0, a1, b0, b1, c0', c1', fun u hu => ?_⟩)
        have hbu := hb (f u) (mem_image_of_mem f hu)
        simp only [f] at hbu
        tauto
    · -- 模式三：第一、三坐标不同，第二相同；交换后两坐标
      let f : α × β × γ → α × γ × β := fun u => (u.1, u.2.2, u.2.1)
      have hint' : PairwiseIntersecting (S.image f) := by
        intro u hu v hv
        obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
        have h := hint u' hu' v' hv'
        simp only [CoordIntersect, f] at h ⊢
        tauto
      have hw0 : (s.1, s.2.2, s.2.1) ∈ S.image f := mem_image_of_mem f hs
      have hw1 : (t.1, t.2.2, s.2.1) ∈ S.image f := by
        have : (t.1, t.2.2, s.2.1) = f t := by simp [f, h3]
        rw [this]; exact mem_image_of_mem f ht
      rcases classification_aux hint' hw0 hw1 h1 h2' with h | h | h
      · refine Or.inl (Or.inr (Or.inl fun u hu v hv => ?_))
        have hu' := h (f u) (mem_image_of_mem f hu)
        have hv' := h (f v) (mem_image_of_mem f hv)
        simp only [f] at hu' hv'
        rw [hu', hv']
      · obtain ⟨c, hc⟩ := h
        refine Or.inr (Or.inl ⟨(c.1, c.2.2, c.2.1), fun u hu => ?_⟩)
        have hcu := hc (f u) (mem_image_of_mem f hu)
        simp only [TwoEq, f] at hcu ⊢
        tauto
      · obtain ⟨a0, a1, c0', c1', b0, b1, hb⟩ := h
        refine Or.inr (Or.inr ⟨a0, a1, b0, b1, c0', c1', fun u hu => ?_⟩)
        have hbu := hb (f u) (mem_image_of_mem f hu)
        simp only [f] at hbu
        tauto
  · -- 所有点对至多一位不同 ⇒ unary
    have key : ∀ s ∈ S, ∀ t ∈ S,
        ¬ (s.1 ≠ t.1 ∧ s.2.1 ≠ t.2.1) ∧ ¬ (s.1 ≠ t.1 ∧ s.2.2 ≠ t.2.2) ∧
        ¬ (s.2.1 ≠ t.2.1 ∧ s.2.2 ≠ t.2.2) := by
      intro s hs t ht
      have h := hint s hs t ht
      simp only [CoordIntersect] at h
      refine ⟨fun ⟨h1, h2'⟩ => ?_, fun ⟨h1, h2'⟩ => ?_, fun ⟨h1, h2'⟩ => ?_⟩
      · apply h2
        refine ⟨s, hs, t, ht, ?_⟩
        rcases h with h | h | h
        · exact absurd h h1
        · exact absurd h h2'
        · exact Or.inl ⟨h1, h2', h⟩
      · apply h2
        refine ⟨s, hs, t, ht, ?_⟩
        rcases h with h | h | h
        · exact absurd h h1
        · exact Or.inr (Or.inr ⟨h1, h2', h⟩)
        · exact absurd h h2'
      · apply h2
        refine ⟨s, hs, t, ht, ?_⟩
        rcases h with h | h | h
        · exact Or.inr (Or.inl ⟨h1, h2', h⟩)
        · exact absurd h h1
        · exact absurd h h2'
    by_cases hconst : ∀ s ∈ S, ∀ t ∈ S, s.1 = t.1
    · exact Or.inl (Or.inl hconst)
    push_neg at hconst
    obtain ⟨s, hs, t, ht, hst⟩ := hconst
    refine Or.inl (Or.inr (Or.inl fun u hu v hv => ?_))
    -- 第二坐标常值：与 s 比较
    have h2const : ∀ u ∈ S, u.2.1 = s.2.1 := by
      intro u hu
      by_cases hu1 : u.1 = s.1
      · have h1 := (key u hu t ht).1
        have h2' := (key s hs t ht).1
        by_contra hne
        apply h1
        constructor
        · rw [hu1]; exact hst
        · intro heq
          apply hne
          rw [heq]
          by_contra hne2
          exact h2' ⟨hst, fun e => hne2 e.symm⟩
      · by_contra hne
        exact (key u hu s hs).1 ⟨hu1, hne⟩
    rw [h2const u hu, h2const v hv]

/-- 按轴取低位三元组坐标（轴序 `![p,q,r]`）。 -/
def coordLow {p q r : ℕ} (i : Fin 3) (t : Fin p × Fin q × Fin r) :
    Fin (![p, q, r] i) :=
  Fin.cases t.1 (fun j => Fin.cases t.2.1
    (fun k => Fin.cases t.2.2 (fun j0 => j0.elim0) k) j) i

theorem coordLow_zero {p q r : ℕ} (t : Fin p × Fin q × Fin r) :
    coordLow 0 t = t.1 := rfl

theorem coordLow_one {p q r : ℕ} (t : Fin p × Fin q × Fin r) :
    coordLow 1 t = t.2.1 := rfl

theorem coordLow_two {p q r : ℕ} (t : Fin p × Fin q × Fin r) :
    coordLow 2 t = t.2.2 := rfl

/-- 无满阶差 + 无标签缺失 ⇒ 真实完整低位星形（中心可空）：
排除 unary 与四面体（note-222 §1、note-212 §1）。 -/
theorem exists_center_fullStar {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hnd : NoFullDiff X) (hm : FullMarginal X) :
    ∃ c : Fin p × Fin q × Fin r,
      (∀ x ∈ X, TwoEq c (lowTriple x)) ∧
      ∀ i : Fin 3, ∀ a : Fin (![p, q, r] i), a ≠ coordLow i c →
        ∃ x ∈ X, coordLow i (lowTriple x) = a ∧
          ∀ j : Fin 3, j ≠ i → coordLow j (lowTriple x) = coordLow j c := by
  classical
  set S := LowSupport X with hS
  have hint : PairwiseIntersecting S := by
    intro s hs t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    by_contra h
    exact hnd x hx y hy ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)),
      fun e => h (Or.inr (Or.inr e))⟩
  have hmarg1 : ∀ a : Fin p, ∃ s ∈ S, s.1 = a := by
    intro a
    obtain ⟨x, hx, hxa⟩ := hm.1 a
    exact ⟨lowTriple x, mem_image_of_mem _ hx, hxa⟩
  have hmarg2 : ∀ b : Fin q, ∃ s ∈ S, s.2.1 = b := by
    intro b
    obtain ⟨x, hx, hxb⟩ := hm.2.1 b
    exact ⟨lowTriple x, mem_image_of_mem _ hx, hxb⟩
  have hmarg3 : ∀ c : Fin r, ∃ s ∈ S, s.2.2 = c := by
    intro c
    obtain ⟨x, hx, hxc⟩ := hm.2.2 c
    exact ⟨lowTriple x, mem_image_of_mem _ hx, hxc⟩
  -- unary 与满边际矛盾（每轴至少两标签）
  have not_unary : ¬ IsUnary S := by
    rintro (h | h | h)
    · obtain ⟨s, hs, hs1⟩ := hmarg1 0
      obtain ⟨t, ht, ht1⟩ := hmarg1 1
      have := h s hs t ht
      rw [hs1, ht1] at this
      have hval := congrArg Fin.val this
      simp [Fin.val_one, Nat.mod_eq_of_lt hp.one_lt] at hval
    · obtain ⟨s, hs, hs1⟩ := hmarg2 0
      obtain ⟨t, ht, ht1⟩ := hmarg2 1
      have := h s hs t ht
      rw [hs1, ht1] at this
      have hval := congrArg Fin.val this
      simp [Fin.val_one, Nat.mod_eq_of_lt hq.one_lt] at hval
    · obtain ⟨s, hs, hs1⟩ := hmarg3 0
      obtain ⟨t, ht, ht1⟩ := hmarg3 1
      have := h s hs t ht
      rw [hs1, ht1] at this
      have hval := congrArg Fin.val this
      simp [Fin.val_one, Nat.mod_eq_of_lt hr.one_lt] at hval
  -- 四面体每轴至多两标签，与某个 >2 的素数轴满边际矛盾
  have tetra_le : IsTetra S → p ≤ 2 ∧ q ≤ 2 ∧ r ≤ 2 := by
    rintro ⟨a0, a1, b0, b1, c0, c1, hb⟩
    have himg1 : S.image Prod.fst = univ := by
      ext a
      simp only [mem_image, mem_univ, iff_true]
      obtain ⟨s, hs, hsa⟩ := hmarg1 a
      exact ⟨s, hs, hsa⟩
    have hsub1 : S.image Prod.fst ⊆ {a0, a1} := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
      rcases (hb s hs).1 with h | h <;> simp [h]
    have himg2 : S.image (fun s => s.2.1) = univ := by
      ext b
      simp only [mem_image, mem_univ, iff_true]
      obtain ⟨s, hs, hsb⟩ := hmarg2 b
      exact ⟨s, hs, hsb⟩
    have hsub2 : S.image (fun s => s.2.1) ⊆ {b0, b1} := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
      rcases (hb s hs).2.1 with h | h <;> simp [h]
    have himg3 : S.image (fun s => s.2.2) = univ := by
      ext c
      simp only [mem_image, mem_univ, iff_true]
      obtain ⟨s, hs, hsc⟩ := hmarg3 c
      exact ⟨s, hs, hsc⟩
    have hsub3 : S.image (fun s => s.2.2) ⊆ {c0, c1} := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
      rcases (hb s hs).2.2 with h | h <;> simp [h]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (univ : Finset (Fin p)).card ≤ ({a0, a1} : Finset (Fin p)).card :=
        himg1 ▸ card_le_card hsub1
      simp only [card_univ, Fintype.card_fin] at h1
      exact h1.trans (by
        calc ({a0, a1} : Finset (Fin p)).card ≤ ({a1} : Finset (Fin p)).card + 1 :=
              card_insert_le _ _
          _ = 2 := by simp)
    · have h1 : (univ : Finset (Fin q)).card ≤ ({b0, b1} : Finset (Fin q)).card :=
        himg2 ▸ card_le_card hsub2
      simp only [card_univ, Fintype.card_fin] at h1
      exact h1.trans (by
        calc ({b0, b1} : Finset (Fin q)).card ≤ ({b1} : Finset (Fin q)).card + 1 :=
              card_insert_le _ _
          _ = 2 := by simp)
    · have h1 : (univ : Finset (Fin r)).card ≤ ({c0, c1} : Finset (Fin r)).card :=
        himg3 ▸ card_le_card hsub3
      simp only [card_univ, Fintype.card_fin] at h1
      exact h1.trans (by
        calc ({c0, c1} : Finset (Fin r)).card ≤ ({c1} : Finset (Fin r)).card + 1 :=
              card_insert_le _ _
          _ = 2 := by simp)
  have not_tetra : ¬ IsTetra S := by
    intro h
    obtain ⟨h1, h2, h3⟩ := tetra_le h
    have := hp.two_le
    have := hq.two_le
    omega
  rcases classification hint with h | h | h
  · exact absurd h not_unary
  · obtain ⟨c, hc⟩ := h
    refine ⟨c, fun x hx => hc _ (mem_image_of_mem _ hx), ?_⟩
    -- 三臂标签都在支撑内
    have arm1 : ∀ a : Fin p, a ≠ c.1 → ∃ x ∈ X, lowTriple x = (a, c.2.1, c.2.2) := by
      intro a ha
      obtain ⟨s, hs, hs1⟩ := hmarg1 a
      have hcs := hc s hs
      obtain ⟨x, hx, hxs⟩ := mem_image.mp hs
      refine ⟨x, hx, ?_⟩
      rw [hxs]
      rcases hcs with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd (h1.trans hs1) (Ne.symm ha)
      · exact absurd (h1.trans hs1) (Ne.symm ha)
      · simp [Prod.ext_iff, hs1, h1.symm, h2.symm]
    have arm2 : ∀ b : Fin q, b ≠ c.2.1 → ∃ x ∈ X, lowTriple x = (c.1, b, c.2.2) := by
      intro b hb
      obtain ⟨s, hs, hs2⟩ := hmarg2 b
      have hcs := hc s hs
      obtain ⟨x, hx, hxs⟩ := mem_image.mp hs
      refine ⟨x, hx, ?_⟩
      rw [hxs]
      rcases hcs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact absurd (h2.trans hs2) (Ne.symm hb)
      · simp [Prod.ext_iff, hs2, h1.symm, h2.symm]
      · exact absurd (h1.trans hs2) (Ne.symm hb)
    have arm3 : ∀ d : Fin r, d ≠ c.2.2 → ∃ x ∈ X, lowTriple x = (c.1, c.2.1, d) := by
      intro d hd
      obtain ⟨s, hs, hs3⟩ := hmarg3 d
      have hcs := hc s hs
      obtain ⟨x, hx, hxs⟩ := mem_image.mp hs
      refine ⟨x, hx, ?_⟩
      rw [hxs]
      rcases hcs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, hs3, h1.symm, h2.symm]
      · exact absurd (h2.trans hs3) (Ne.symm hd)
      · exact absurd (h2.trans hs3) (Ne.symm hd)
    intro i a ha
    fin_cases i
    · obtain ⟨x, hx, hlow⟩ := arm1 a (by simpa [coordLow_zero] using ha)
      refine ⟨x, hx, by change (lowTriple x).1 = a; rw [hlow], fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · change (lowTriple x).2.1 = c.2.1; rw [hlow]
      · change (lowTriple x).2.2 = c.2.2; rw [hlow]
    · obtain ⟨x, hx, hlow⟩ := arm2 a (by simpa [coordLow_one] using ha)
      refine ⟨x, hx, by change (lowTriple x).2.1 = a; rw [hlow], fun j hj => ?_⟩
      fin_cases j
      · change (lowTriple x).1 = c.1; rw [hlow]
      · exact absurd rfl hj
      · change (lowTriple x).2.2 = c.2.2; rw [hlow]
    · obtain ⟨x, hx, hlow⟩ := arm3 a (by simpa [coordLow_two] using ha)
      refine ⟨x, hx, by change (lowTriple x).2.2 = a; rw [hlow], fun j hj => ?_⟩
      fin_cases j
      · change (lowTriple x).1 = c.1; rw [hlow]
      · change (lowTriple x).2.1 = c.2.1; rw [hlow]
      · exact absurd rfl hj
  · exact absurd h not_tetra



/-! ## 3. 轴对称模型：`∀ i : Fin 3, ZMod (ℓ i ^ 2)`，中心平移到 0 -/

section PiModel

variable {ℓ : Fin 3 → ℕ} [∀ i, NeZero (ℓ i)]

/-- 三轴平方环境（轴序任意，`ℓ` 为三不同素数）。 -/
abbrev Pt (ℓ : Fin 3 → ℕ) := ∀ i, ZMod (ℓ i ^ 2)

/-- 第 `i` 轴最低位标签（mod `ℓ i`）。 -/
def lowZ (i : Fin 3) (x : Pt ℓ) : ZMod (ℓ i) :=
  ZMod.castHom (dvd_pow_self (ℓ i) (by norm_num : (2 : ℕ) ≠ 0)) (ZMod (ℓ i)) (x i)

/-- 第 `i` 轴最顶位标签。 -/
def topF (i : Fin 3) (x : Pt ℓ) : Fin (ℓ i) := topLab (ℓ i) (x i)

theorem lowZ_val (i : Fin 3) (x : Pt ℓ) : (lowZ i x).val = (x i).val % ℓ i := by
  simp only [lowZ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

theorem lowZ_sub (i : Fin 3) (x y : Pt ℓ) : lowZ i (x - y) = lowZ i x - lowZ i y := by
  simp [lowZ]

theorem lowZ_add (i : Fin 3) (x y : Pt ℓ) : lowZ i (x + y) = lowZ i x + lowZ i y := by
  simp [lowZ]

/-- 乘积 Fourier 核。 -/
noncomputable def charPi (x y : Pt ℓ) : ℂ := ∏ i, ZMod.stdAddChar (x i * y i)

theorem charPi_add_left (a b y : Pt ℓ) :
    charPi (a + b) y = charPi a y * charPi b y := by
  simp only [charPi, Pi.add_apply, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem charPi_add_right (x a b : Pt ℓ) :
    charPi x (a + b) = charPi x a * charPi x b := by
  simp only [charPi, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem charPi_neg_left (a y : Pt ℓ) : charPi (-a) y = (charPi a y)⁻¹ := by
  have h : charPi (-a) y * charPi a y = 1 := by
    rw [← charPi_add_left]
    simp [charPi]
  exact eq_inv_of_mul_eq_one_left h

/-- 谱对的差形式：两方向正交和都写成差的特征和（平移不变）。 -/
def SpectralPi (X Y : Finset (Pt ℓ)) : Prop :=
  X.card = Y.card ∧
  (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ∑ x ∈ X, charPi x (z - y) = 0) ∧
  (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∑ y ∈ Y, charPi (x' - x) y = 0)

/-- 中心为 0 的完整三臂星形：至多一轴最低位非零，且每轴每非零
标签都有臂点；中心格可空。 -/
def FullStarPi (X : Finset (Pt ℓ)) : Prop :=
  (∀ x ∈ X, ∀ i j : Fin 3, i ≠ j → lowZ i x = 0 ∨ lowZ j x = 0) ∧
  (∀ i : Fin 3, ∀ a : ZMod (ℓ i), a ≠ 0 →
    ∃ x ∈ X, lowZ i x = a ∧ ∀ j : Fin 3, j ≠ i → lowZ j x = 0)

/-- 中心格。 -/
def centerCell (X : Finset (Pt ℓ)) : Finset (Pt ℓ) :=
  X.filter fun x => ∀ i, lowZ i x = 0

/-- 第 `i` 轴臂（最低位仅该轴可非零且非零）。 -/
def armCell (X : Finset (Pt ℓ)) (i : Fin 3) : Finset (Pt ℓ) :=
  X.filter fun x => lowZ i x ≠ 0 ∧ ∀ j, j ≠ i → lowZ j x = 0

/-- 第 `i` 轴标签 `a` 的格（`a ≠ 0` 时是臂格）。 -/
def cell (X : Finset (Pt ℓ)) (i : Fin 3) (a : ZMod (ℓ i)) : Finset (Pt ℓ) :=
  X.filter fun x => lowZ i x = a ∧ ∀ j, j ≠ i → lowZ j x = 0

def centerCount (X : Finset (Pt ℓ)) : ℕ := (centerCell X).card

def cellCount (X : Finset (Pt ℓ)) (i : Fin 3) (a : ZMod (ℓ i)) : ℕ :=
  (cell X i a).card

/-- 第 `i` 轴臂总点数。 -/
def armTot (X : Finset (Pt ℓ)) (i : Fin 3) : ℕ :=
  ∑ a ∈ univ.filter (fun a : ZMod (ℓ i) => a ≠ 0), cellCount X i a

/-- 第 `i` 轴标签 1 的格点数（均匀时即每非零标签格点数）。 -/
def aCount (X : Finset (Pt ℓ)) (i : Fin 3) : ℕ := cellCount X i 1

/-- 第 `i` 轴臂格均匀。 -/
def Uniform (X : Finset (Pt ℓ)) (i : Fin 3) : Prop :=
  ∀ a : ZMod (ℓ i), a ≠ 0 → cellCount X i a = aCount X i

theorem mem_cell {X : Finset (Pt ℓ)} {i : Fin 3} {a : ZMod (ℓ i)} {x : Pt ℓ} :
    x ∈ cell X i a ↔ x ∈ X ∧ lowZ i x = a ∧ ∀ j, j ≠ i → lowZ j x = 0 := by
  simp [cell]

theorem mem_armCell {X : Finset (Pt ℓ)} {i : Fin 3} {x : Pt ℓ} :
    x ∈ armCell X i ↔ x ∈ X ∧ lowZ i x ≠ 0 ∧ ∀ j, j ≠ i → lowZ j x = 0 := by
  simp [armCell]

theorem mem_centerCell {X : Finset (Pt ℓ)} {x : Pt ℓ} :
    x ∈ centerCell X ↔ x ∈ X ∧ ∀ i, lowZ i x = 0 := by
  simp [centerCell]

/-- 星形分解：中心格与三臂不交并。 -/
theorem star_partition {X : Finset (Pt ℓ)}
    (hstar : ∀ x ∈ X, ∀ i j : Fin 3, i ≠ j → lowZ i x = 0 ∨ lowZ j x = 0) :
    X = centerCell X ∪ univ.biUnion (fun i => armCell X i) := by
  ext x
  simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_centerCell, mem_armCell]
  constructor
  · intro hx
    by_cases hall : ∀ i, lowZ i x = 0
    · exact Or.inl ⟨hx, hall⟩
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      refine Or.inr ⟨i, hx, hi, fun j hj => ?_⟩
      rcases hstar x hx i j (Ne.symm hj) with h | h
      · exact absurd h hi
      · exact h
  · rintro (⟨hx, -⟩ | ⟨i, hx, -, -⟩) <;> exact hx

theorem center_arm_disjoint {X : Finset (Pt ℓ)} {i : Fin 3} :
    Disjoint (centerCell X) (armCell X i) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (mem_armCell.mp hx').2.1 ((mem_centerCell.mp hx).2 i)

theorem arm_arm_disjoint {X : Finset (Pt ℓ)} {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (armCell X i) (armCell X j) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (mem_armCell.mp hx).2.1 ((mem_armCell.mp hx').2.2 i hij)

/-- 星形上任意函数的分解求和。 -/
theorem sum_star_partition {X : Finset (Pt ℓ)}
    (hstar : ∀ x ∈ X, ∀ i j : Fin 3, i ≠ j → lowZ i x = 0 ∨ lowZ j x = 0)
    (f : Pt ℓ → ℂ) :
    ∑ x ∈ X, f x = (∑ x ∈ centerCell X, f x) +
      ∑ i, ∑ x ∈ armCell X i, f x := by
  have hpart := congrArg (fun s : Finset (Pt ℓ) => ∑ x ∈ s, f x) (star_partition hstar)
  have hdisj : Disjoint (centerCell X) (univ.biUnion (fun i => armCell X i)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hx'
    exact (mem_armCell.mp hi).2.1 ((mem_centerCell.mp hx).2 i)
  have hpair : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (fun i => armCell X i) :=
    fun i _ j _ hij => arm_arm_disjoint hij
  rw [sum_union hdisj, sum_biUnion hpair] at hpart
  exact hpart

/-- 臂总点数 = 臂格基数。 -/
theorem armTot_eq_card_armCell (X : Finset (Pt ℓ)) (i : Fin 3) :
    armTot X i = (armCell X i).card := by
  classical
  rw [armTot, card_eq_sum_card_fiberwise (s := armCell X i)
    (t := univ.filter (fun a : ZMod (ℓ i) => a ≠ 0)) (f := fun x => lowZ i x)]
  · apply sum_congr rfl
    intro a ha
    rw [mem_filter] at ha
    show (cell X i a).card = _
    congr 1
    ext x
    simp only [mem_filter, mem_cell, mem_armCell]
    constructor
    · rintro ⟨hx, hlow, hother⟩
      exact ⟨⟨hx, by rw [hlow]; exact ha.2, hother⟩, hlow⟩
    · rintro ⟨⟨hx, -, hother⟩, hlow⟩
      exact ⟨hx, hlow, hother⟩
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact (mem_armCell.mp hx).2.1

/-- 星形点数分解：`N = 中心 + Σ 臂`。 -/
theorem card_star_partition {X : Finset (Pt ℓ)}
    (hstar : ∀ x ∈ X, ∀ i j : Fin 3, i ≠ j → lowZ i x = 0 ∨ lowZ j x = 0) :
    X.card = centerCount X + ∑ i, armTot X i := by
  have h := sum_star_partition hstar (fun _ => (1 : ℂ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have h' : (X.card : ℂ) = centerCount X + ∑ i, armTot X i := by
    rw [h, Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [armTot_eq_card_armCell]
  exact_mod_cast h'

/-! ### 相位公式 -/

/-- `stdAddChar b` 是 `addOrderOf b` 次原始根。 -/
theorem stdAddChar_prim {n : ℕ} [NeZero n] (b : ZMod n) :
    IsPrimitiveRoot (ZMod.stdAddChar b) (addOrderOf b) := by
  constructor
  · have hz : addOrderOf b • b = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [← AddChar.map_nsmul_eq_pow, hz, AddChar.map_zero_eq_one]
  · intro m hm
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one]
    exact hm

/-- 单轴素数阶相位根 `ζ_ℓ = stdAddChar (ℓ : ZMod (ℓ^2))`。 -/
noncomputable def ωroot (ℓ : ℕ) [NeZero ℓ] : ℂ := ZMod.stdAddChar ((ℓ : ℕ) : ZMod (ℓ ^ 2))

theorem ωroot_ne_zero (ℓ : ℕ) [NeZero ℓ] : ωroot ℓ ≠ 0 := by
  simp [ωroot, ZMod.stdAddChar_apply]

theorem addOrderOf_natCast_prime_sq {ℓ : ℕ} (hℓ : ℓ.Prime) :
    addOrderOf ((ℓ : ℕ) : ZMod (ℓ ^ 2)) = ℓ := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul, ← Nat.cast_mul, show ℓ * ℓ = ℓ ^ 2 by ring, ZMod.natCast_self]
  · have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl (addOrderOf ((ℓ : ℕ) : ZMod (ℓ ^ 2))))
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    have h2 : addOrderOf ((ℓ : ℕ) : ZMod (ℓ ^ 2)) * ℓ = (ℓ * m) * ℓ := by
      rw [hm]; ring
    exact Nat.mul_right_cancel hℓ.pos h2

theorem prim_ωroot {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) : IsPrimitiveRoot (ωroot ℓ) ℓ := by
  simpa [ωroot, addOrderOf_natCast_prime_sq hℓ] using
    stdAddChar_prim ((ℓ : ℕ) : ZMod (ℓ ^ 2))

/-- 同最低位两点的单轴相位：只依赖顶位差与对岸最低位。 -/
theorem axisPhase_sameLow {ℓ : ℕ} [NeZero ℓ] {u u' v : ZMod (ℓ ^ 2)}
    (hlow : ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) u =
      ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) u') :
    ZMod.stdAddChar ((u' - u) * v) =
      ωroot ℓ ^ ((((topLab ℓ u').val : ℤ) - (topLab ℓ u).val) *
        ((ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) v).val : ℤ)) := by
  have hval : ∀ w : ZMod (ℓ ^ 2),
      w = ((w.val % ℓ : ℕ) : ZMod (ℓ ^ 2)) + (w.val / ℓ) • ((ℓ : ℕ) : ZMod (ℓ ^ 2)) := by
    intro w
    conv_lhs => rw [← ZMod.natCast_zmod_val w, ← Nat.mod_add_div w.val ℓ]
    push_cast [nsmul_eq_mul]
    ring
  have hlowval : u.val % ℓ = u'.val % ℓ := by
    have h := congrArg ZMod.val hlow
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] using h
  have hdiff : u' - u =
      (((topLab ℓ u').val : ℤ) - (topLab ℓ u).val) • ((ℓ : ℕ) : ZMod (ℓ ^ 2)) := by
    conv_lhs => rw [hval u', hval u, hlowval]
    show _ = (((u'.val / ℓ : ℕ) : ℤ) - ((u.val / ℓ : ℕ) : ℤ)) • ((ℓ : ℕ) : ZMod (ℓ ^ 2))
    simp only [sub_zsmul, zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast, Int.cast_sub]
    ring
  have hprod : (u' - u) * v =
      ((((topLab ℓ u').val : ℤ) - (topLab ℓ u).val) * v.val) • ((ℓ : ℕ) : ZMod (ℓ ^ 2)) := by
    rw [hdiff, zsmul_eq_mul, zsmul_eq_mul]
    conv_lhs => rw [← ZMod.natCast_zmod_val v]
    push_cast
    ring
  rw [hprod, AddChar.map_zsmul_eq_zpow]
  -- 指数 mod ℓ 约化：v.val ≡ (castHom v).val (mod ℓ)
  have hcastval : (ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) v).val
      = v.val % ℓ := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hexp : (((topLab ℓ u').val : ℤ) - (topLab ℓ u).val) * v.val =
      (((topLab ℓ u').val : ℤ) - (topLab ℓ u).val) *
        (ZMod.castHom (dvd_pow_self ℓ (by norm_num : (2 : ℕ) ≠ 0)) (ZMod ℓ) v).val +
      (ℓ : ℤ) * ((((topLab ℓ u').val : ℤ) - (topLab ℓ u).val) * ((v.val / ℓ : ℕ) : ℤ)) := by
    rw [hcastval]
    have h : (v.val : ℤ) = ((v.val % ℓ : ℕ) : ℤ) + (ℓ : ℤ) * ((v.val / ℓ : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div v.val ℓ).symm
    rw [h]; ring
  show ωroot ℓ ^ _ = _
  rw [hexp, zpow_add₀ (ωroot_ne_zero ℓ), zpow_mul (ωroot ℓ) (ℓ : ℤ) _]
  have hω : ωroot ℓ ^ (ℓ : ℤ) = 1 := by
    rw [zpow_natCast, ωroot, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ← Nat.cast_mul, show ℓ * ℓ = ℓ ^ 2 by ring, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  rw [hω, one_zpow, mul_one]

end PiModel


section Mask

variable {ℓ : Fin 3 → ℕ} [∀ i, NeZero (ℓ i)]
variable (hℓprime : ∀ i, (ℓ i).Prime) (hℓinj : Function.Injective ℓ)

theorem ωroot_pow_self (m : ℕ) [NeZero m] : ωroot m ^ m = 1 := by
  rw [ωroot, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← Nat.cast_mul,
    show m * m = m ^ 2 by ring, ZMod.natCast_self, AddChar.map_zero_eq_one]

/-- 顶位差的自然数代表 `(b + ℓ - a) % ℓ`。 -/
def topDiffNat (m : ℕ) (a b : Fin m) : ℕ := (b.val + m - a.val) % m

theorem topDiffNat_lt {m : ℕ} (hm : 0 < m) (a b : Fin m) : topDiffNat m a b < m :=
  Nat.mod_lt _ hm

theorem topDiffNat_eq_zero_iff {m : ℕ} (hm : 0 < m) (a b : Fin m) :
    topDiffNat m a b = 0 ↔ a = b := by
  unfold topDiffNat
  by_cases h : a.val ≤ b.val
  · have he : (b.val + m - a.val) % m = b.val - a.val := by
      have : b.val + m - a.val = (b.val - a.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by
        have := b.isLt; omega)]
    rw [he]
    constructor
    · intro h0
      apply Fin.ext
      omega
    · intro hab
      rw [hab]
      simp
  · have he : (b.val + m - a.val) % m = b.val + m - a.val :=
      Nat.mod_eq_of_lt (by have := a.isLt; omega)
    rw [he]
    constructor
    · intro h0
      omega
    · intro hab
      rw [hab] at h
      exact absurd le_rfl h

theorem ωroot_pow_topDiffNat {m : ℕ} [NeZero m] (a b : Fin m) (k : ℕ) :
    ωroot m ^ ((((b.val : ℤ) - a.val)) * k) =
      (ωroot m ^ topDiffNat m a b) ^ k := by
  by_cases h : a.val ≤ b.val
  · have he : topDiffNat m a b = b.val - a.val := by
      unfold topDiffNat
      have h1 : b.val + m - a.val = (b.val - a.val) + m := by
        have := NeZero.pos m; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
    have hexp : (((b.val : ℤ) - a.val)) * k = ((topDiffNat m a b * k : ℕ) : ℤ) := by
      rw [he]
      push_cast [Nat.cast_sub h]
      ring
    rw [hexp, zpow_natCast, pow_mul]
  · have he : topDiffNat m a b = b.val + m - a.val := by
      unfold topDiffNat
      exact Nat.mod_eq_of_lt (by have := a.isLt; have := NeZero.pos m; omega)
    have hexp : (((b.val : ℤ) - a.val)) * k =
        ((topDiffNat m a b * k : ℕ) : ℤ) - (m : ℤ) * k := by
      rw [he]
      have h1 : ((b.val + m - a.val : ℕ) : ℤ) = b.val + m - a.val := by
        have ha := a.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [Nat.cast_mul, h1]
      push_cast
      ring
    rw [hexp, zpow_sub₀ (ωroot_ne_zero m), zpow_natCast, pow_mul,
      zpow_mul (ωroot m) (m : ℤ) (k : ℤ), show ωroot m ^ (m : ℤ) = 1 by
        rw [zpow_natCast]; exact ωroot_pow_self m, one_zpow, div_one]

/-- 同低位比较的相位（自然数指数版）。 -/
theorem charPi_sameLow {x x' y : Pt ℓ} (hlow : ∀ i, lowZ i x = lowZ i x') :
    charPi (x' - x) y = ∏ i,
      (ωroot (ℓ i) ^ topDiffNat (ℓ i) (topF i x) (topF i x')) ^ (lowZ i y).val := by
  unfold charPi
  apply prod_congr rfl
  intro i _
  have h := axisPhase_sameLow (u := x i) (u' := x' i) (v := y i) (hlow i)
  rw [show (x' - x) i = x' i - x i from rfl, h]
  exact ωroot_pow_topDiffNat _ _ _

/-- 低位为零的单轴相位。 -/
theorem axisPhase_lowZero {m : ℕ} [NeZero m] {u w : ZMod (m ^ 2)}
    (hu : ZMod.castHom (dvd_pow_self m (by norm_num : (2 : ℕ) ≠ 0)) (ZMod m) u = 0) :
    ZMod.stdAddChar (u * w) = ωroot m ^
      ((topLab m u).val *
        (ZMod.castHom (dvd_pow_self m (by norm_num : (2 : ℕ) ≠ 0)) (ZMod m) w).val) := by
  have h := axisPhase_sameLow (u := (0 : ZMod (m ^ 2))) (u' := u) (v := w) (by
    simp [hu])
  rw [sub_zero] at h
  rw [h]
  have htop : (topLab m (0 : ZMod (m ^ 2))).val = 0 := by
    simp [topLab]
  rw [htop]
  simp only [Nat.cast_zero, sub_zero, ← Nat.cast_mul, zpow_natCast]

/-- 单位根在分圆扩域内。 -/
theorem root_mem_adjoin {H : ℕ} [NeZero H] {η z : ℂ}
    (hη : IsPrimitiveRoot η H) (hz : z ^ H = 1) :
    z ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) := by
  obtain ⟨i, -, hi⟩ := hη.eq_pow_of_pow_eq_one hz
  rw [← hi]
  exact pow_mem (IntermediateField.subset_adjoin ℚ {η} (Set.mem_singleton η)) _

/-- 素数根和系数全等（HeightSeparation 在 `D = 0, H = 1` 的特化）。 -/
theorem coeff_eq_prime_root_sum {m : ℕ} (hm : m.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (M : Fin m → ℕ)
    (hsum : ∑ j : Fin m, (M j : ℂ) * ζ ^ j.val = 0) :
    ∀ j k : Fin m, M j = M k := by
  classical
  haveI : NeZero m := ⟨hm.ne_zero⟩
  let K := IntermediateField.adjoin ℚ ({(1 : ℂ)} : Set ℂ)
  let c : Fin m → K := fun j => ⟨(M j : ℂ), by
    have hmem : algebraMap ℚ ℂ (M j : ℚ) ∈ K := IntermediateField.algebraMap_mem K _
    simpa using hmem⟩
  let h : Fin m → Fin (m ^ (0 + 1)) := fun j => ⟨j.val, by simpa using j.isLt⟩
  have hη : IsPrimitiveRoot (1 : ℂ) 1 := ⟨by simp, fun l _ => one_dvd l⟩
  have hz : ∑ j : Fin m, (c j : ℂ) * ζ ^ (h j).val = 0 := by
    simpa [c, h, K] using hsum
  intro j k
  have heq := HeightSeparation.equal_top_digit_coefficients m 0 1 hm
    (Nat.coprime_one_right m) ζ 1 (by simpa using hζ) hη h c hz 0 j.val k.val
    (by simp) j.isLt k.isLt
  simp only [pow_zero, one_mul, zero_add] at heq
  rw [sum_eq_single j (fun i _ hi => by
        simp only [h]
        exact if_neg (fun e => hi (Fin.ext e))) (by simp),
    sum_eq_single k (fun i _ hi => by
        simp only [h]
        exact if_neg (fun e => hi (Fin.ext e))) (by simp)] at heq
  simp only [h, ↓reduceIte] at heq
  have hcoe := congrArg Subtype.val heq
  simp only [c] at hcoe
  exact_mod_cast hcoe

theorem geom_sum_ZMod {m : ℕ} [NeZero m] (hm : 1 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∑ a : ZMod m, ξ ^ a.val = 0 := by
  have hbij : ∑ a : ZMod m, ξ ^ a.val = ∑ i : Fin m, ξ ^ i.val := by
    apply Finset.sum_bij (fun a _ => ⟨a.val, a.val_lt⟩)
    · intro a _
      exact mem_univ _
    · intro a _ b _ hab
      exact ZMod.val_injective m (congrArg Fin.val hab)
    · intro i _
      refine ⟨(i.val : ZMod m), mem_univ _, ?_⟩
      simp [ZMod.val_cast_of_lt i.isLt]
    · intro a _
      rfl
  rw [hbij, Fin.sum_univ_eq_sum_range (fun i => ξ ^ i) m]
  exact hξ.geom_sum_eq_zero hm

/-- 素数与其它轴素数幂乘积互素。 -/
theorem coprime_prime_prod_pow (hℓprime : ∀ i, (ℓ i).Prime) (hℓinj : Function.Injective ℓ)
    {i : Fin 3} {s : Finset (Fin 3)} (hi : i ∉ s)
    (e : ℕ) (he : 0 < e) :
    Nat.Coprime (ℓ i) (∏ j ∈ s, (ℓ j) ^ e) := by
  apply (hℓprime i).coprime_iff_not_dvd.mpr
  intro hdvd
  rw [Prime.dvd_finset_prod_iff (hℓprime i).prime] at hdvd
  obtain ⟨j, hj, hd⟩ := hdvd
  have hd' : ℓ i ∣ ℓ j := (hℓprime i).dvd_of_dvd_pow hd
  rcases (Nat.dvd_prime (hℓprime j)).mp hd' with h1 | h1
  · exact (hℓprime i).ne_one h1
  · exact hi (hℓinj h1 ▸ hj)

/-- 臂相位和。 -/
noncomputable def armPhaseSum (Y : Finset (Pt ℓ)) (j : Fin 3) (e : ℕ) : ℂ :=
  ∑ y ∈ armCell Y j, (ωroot (ℓ j) ^ e) ^ (lowZ j y).val

theorem armPhaseSum_eq_sum_cell (Y : Finset (Pt ℓ)) (j : Fin 3) (e : ℕ) :
    armPhaseSum Y j e = ∑ a ∈ univ.filter (fun a : ZMod (ℓ j) => a ≠ 0),
      (cellCount Y j a : ℂ) * (ωroot (ℓ j) ^ e) ^ a.val := by
  classical
  unfold armPhaseSum
  rw [← sum_fiberwise_of_maps_to (s := armCell Y j)
    (t := univ.filter (fun a : ZMod (ℓ j) => a ≠ 0)) (g := fun y => lowZ j y)
    (f := fun y => (ωroot (ℓ j) ^ e) ^ (lowZ j y).val) (by
      intro y hy
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      exact (mem_armCell.mp hy).2.1)]
  apply sum_congr rfl
  intro a ha
  rw [mem_filter] at ha
  have hcell : (armCell Y j).filter (fun y => lowZ j y = a) = cell Y j a := by
    ext y
    simp only [mem_filter, mem_armCell, mem_cell]
    constructor
    · rintro ⟨⟨hy, -, hother⟩, hlow⟩
      exact ⟨hy, hlow, hother⟩
    · rintro ⟨hy, hlow, hother⟩
      exact ⟨⟨hy, by rw [hlow]; exact ha.2, hother⟩, hlow⟩
  rw [hcell, sum_congr rfl (g := fun _ => (ωroot (ℓ j) ^ e) ^ a.val)
    (fun y hy => by rw [(mem_cell.mp hy).2.1]), sum_const, nsmul_eq_mul]
  rfl

theorem armPhaseSum_zero (Y : Finset (Pt ℓ)) (j : Fin 3) :
    armPhaseSum Y j 0 = armTot Y j := by
  simp [armPhaseSum, armTot_eq_card_armCell]

theorem armPhaseSum_uniform (hℓprime : ∀ i, (ℓ i).Prime) {Y : Finset (Pt ℓ)} {j : Fin 3} {e : ℕ}
    (he : e ≠ 0) (helt : e < ℓ j) (huni : Uniform Y j) :
    armPhaseSum Y j e = -(aCount Y j : ℂ) := by
  have hprim : IsPrimitiveRoot (ωroot (ℓ j) ^ e) (ℓ j) := by
    apply (prim_ωroot (hℓprime j)).pow_of_coprime e
    apply Nat.coprime_comm.mp
    apply (Nat.Prime.coprime_iff_not_dvd (hℓprime j)).mpr
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [armPhaseSum_eq_sum_cell]
  have hsum : ∑ a ∈ univ.filter (fun a : ZMod (ℓ j) => a ≠ 0),
      (ωroot (ℓ j) ^ e) ^ a.val = -1 := by
    have htot := geom_sum_ZMod (hℓprime j).one_lt hprim
    have hsplit := add_sum_erase univ (fun a : ZMod (ℓ j) => (ωroot (ℓ j) ^ e) ^ a.val)
      (mem_univ (0 : ZMod (ℓ j)))
    simp only [ZMod.val_zero, pow_zero] at hsplit
    have hfilter : univ.filter (fun a : ZMod (ℓ j) => a ≠ 0) = univ \ {0} := by
      ext a
      simp
    rw [hfilter, Finset.sdiff_singleton_eq_erase]
    linear_combination hsplit + htot
  have hterm : ∀ a ∈ univ.filter (fun a : ZMod (ℓ j) => a ≠ 0),
      (cellCount Y j a : ℂ) * (ωroot (ℓ j) ^ e) ^ a.val =
      (aCount Y j : ℂ) * (ωroot (ℓ j) ^ e) ^ a.val := by
    intro a ha
    rw [mem_filter] at ha
    rw [huni a ha.2]
  calc ∑ a ∈ univ.filter (fun a : ZMod (ℓ j) => a ≠ 0),
        (cellCount Y j a : ℂ) * (ωroot (ℓ j) ^ e) ^ a.val
      = (aCount Y j : ℂ) * ∑ a ∈ univ.filter (fun a : ZMod (ℓ j) => a ≠ 0),
          (ωroot (ℓ j) ^ e) ^ a.val := by
        rw [Finset.mul_sum]
        exact sum_congr rfl hterm
    _ = -(aCount Y j : ℂ) := by rw [hsum]; ring

/-- mask 单轴分离（note-212 §4 + note-213 §1 的相位分离）：
同低位比较在轴 `i` 顶位不同 ⇒ 对岸 `i` 臂格均匀，且
`a_i = 中心 + Σ_{j≠i} 臂相位和`。 -/
theorem mask_axis (hℓprime : ∀ i, (ℓ i).Prime) (hℓinj : Function.Injective ℓ)
    {X Y : Finset (Pt ℓ)} (hsp : SpectralPi X Y) (hY : FullStarPi Y)
    {x x' : Pt ℓ} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x')
    (hlow : ∀ i, lowZ i x = lowZ i x')
    {i : Fin 3} (htop : topF i x ≠ topF i x') :
    Uniform Y i ∧ (aCount Y i : ℂ) = centerCount Y +
      ∑ j ∈ univ \ {i}, armPhaseSum Y j (topDiffNat (ℓ j) (topF j x) (topF j x')) := by
  classical
  set e : Fin 3 → ℕ := fun j => topDiffNat (ℓ j) (topF j x) (topF j x') with hedef
  have hei : e i ≠ 0 := by
    simp only [hedef]
    exact fun h0 => htop ((topDiffNat_eq_zero_iff (hℓprime i).pos _ _).mp h0)
  have hei_lt : e i < ℓ i := topDiffNat_lt (hℓprime i).pos _ _
  have hprimω : IsPrimitiveRoot (ωroot (ℓ i) ^ e i) (ℓ i) := by
    apply (prim_ωroot (hℓprime i)).pow_of_coprime
    apply Nat.coprime_comm.mp
    apply (Nat.Prime.coprime_iff_not_dvd (hℓprime i)).mpr
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set H := ∏ j ∈ univ \ {i}, ℓ j with hHdef
  haveI : NeZero H := ⟨Finset.prod_ne_zero_iff.mpr
    (fun j _ => (hℓprime j).ne_zero)⟩
  have hprimη : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod H)) H := by
    have h := stdAddChar_prim (1 : ZMod H)
    rwa [ZMod.addOrderOf_one] at h
  have hcop : Nat.Coprime (ℓ i) H := by
    have h := coprime_prime_prod_pow hℓprime hℓinj (s := univ \ {i})
      (by intro hi; rw [mem_sdiff, mem_singleton] at hi; exact hi.2 rfl) 1 one_pos
    simpa only [hHdef, pow_one] using h
  -- 分离系数：其它轴相位乘积，落在 Q(ζ_H)
  let c : Y → IntermediateField.adjoin ℚ ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
    fun y => ⟨∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y.val).val, by
      apply root_mem_adjoin hprimη
      rw [← prod_pow]
      apply prod_eq_one
      intro j hj
      have hdvd : ℓ j ∣ H := Finset.dvd_prod_of_mem _ hj
      obtain ⟨k, hk⟩ := hdvd
      rw [← pow_mul, ← pow_mul, hk,
        show e j * ((lowZ j y.val).val * (ℓ j * k)) =
          ℓ j * (e j * (lowZ j y.val).val * k) by ring,
        pow_mul, ωroot_pow_self, one_pow]⟩
  let h : Y → Fin (ℓ i ^ (0 + 1)) :=
    fun y => ⟨(lowZ i y.val).val, by simpa using (lowZ i y.val).val_lt⟩
  have hz : ∑ y : Y, (c y : ℂ) * (ωroot (ℓ i) ^ e i) ^ (h y).val = 0 := by
    have hterm : ∀ y : Y, (c y : ℂ) * (ωroot (ℓ i) ^ e i) ^ (h y).val =
        charPi (x' - x) y.val := by
      intro y
      rw [charPi_sameLow hlow, ← Finset.mul_prod_erase univ
        (fun j => (ωroot (ℓ j) ^ e j) ^ (lowZ j y.val).val) (mem_univ i)]
      simp only [c, h]
      rw [Finset.sdiff_singleton_eq_erase, mul_comm]
    rw [sum_congr rfl (fun y _ => hterm y), Finset.sum_coe_sort]
    exact hsp.2.2 x hx x' hx' hne
  -- 分组和相等
  have hgroup : ∀ b b' : ℕ, b < ℓ i → b' < ℓ i →
      (∑ y ∈ Y.filter (fun y => (lowZ i y).val = b),
        ∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val) =
      ∑ y ∈ Y.filter (fun y => (lowZ i y).val = b'),
        ∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val := by
    intro b b' hb hb'
    have heq := HeightSeparation.equal_top_digit_coefficients (ℓ i) 0 H
      (hℓprime i) hcop (ωroot (ℓ i) ^ e i) (ZMod.stdAddChar (1 : ZMod H))
      (by simpa using hprimω) hprimη h c hz 0 b b' (pow_pos (hℓprime i).pos 0) hb hb'
    have hcoe := congrArg Subtype.val heq
    simp only [IntermediateField.coe_sum, apply_ite, IntermediateField.coe_zero,
      pow_zero, one_mul, zero_add, h, c] at hcoe
    have convert : ∀ b : ℕ,
        (∑ a : Y, if (lowZ i a.val).val = b then
          ∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j a.val).val else 0) =
        ∑ y ∈ Y.filter (fun y => (lowZ i y).val = b),
          ∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val := by
      intro b
      rw [Finset.sum_coe_sort Y
        (fun y => if (lowZ i y).val = b then
          ∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val else 0),
        Finset.sum_filter]
    rw [convert b, convert b'] at hcoe
    exact hcoe
  -- 非零标签分组和 = 格点数
  have heval_ne : ∀ a : ZMod (ℓ i), a ≠ 0 →
      (∑ y ∈ Y.filter (fun y => (lowZ i y).val = a.val),
        ∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val) =
      cellCount Y i a := by
    intro a ha
    have hfilter : Y.filter (fun y => (lowZ i y).val = a.val) = cell Y i a := by
      ext y
      simp only [mem_filter, mem_cell]
      constructor
      · rintro ⟨hy, hval⟩
        have hlow_i : lowZ i y = a := ZMod.val_injective _ hval
        refine ⟨hy, hlow_i, fun j hj => ?_⟩
        rcases hY.1 y hy i j (Ne.symm hj) with h0 | h0
        · exact absurd (hlow_i ▸ h0) ha
        · exact h0
      · rintro ⟨hy, hlow_i, -⟩
        exact ⟨hy, by rw [hlow_i]⟩
    rw [hfilter]
    have hterm : ∀ y ∈ cell Y i a,
        (∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val) = 1 := by
      intro y hy
      apply prod_eq_one
      intro j hj
      rw [mem_sdiff, mem_singleton] at hj
      have h0 : lowZ j y = 0 := (mem_cell.mp hy).2.2 j hj.2
      simp [h0]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
    rfl
  -- 零标签分组和 = 中心 + 其它臂相位和
  have heval_zero :
      (∑ y ∈ Y.filter (fun y => (lowZ i y).val = 0),
        ∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val) =
      centerCount Y + ∑ j ∈ univ \ {i}, armPhaseSum Y j (e j) := by
    have hfilter : Y.filter (fun y => (lowZ i y).val = 0) =
        Y.filter (fun y => lowZ i y = 0) := by
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨hy, hval⟩
        exact ⟨hy, ZMod.val_injective (ℓ i)
          (show (lowZ i y).val = (0 : ZMod (ℓ i)).val by rw [hval, ZMod.val_zero])⟩
      · rintro ⟨hy, h0⟩
        exact ⟨hy, by rw [h0, ZMod.val_zero]⟩
    rw [hfilter]
    set Y0 := Y.filter (fun y => lowZ i y = 0) with hY0
    have hstar0 : ∀ y ∈ Y0, ∀ a b : Fin 3, a ≠ b →
        lowZ a y = 0 ∨ lowZ b y = 0 :=
      fun y hy => hY.1 y (mem_filter.mp hy).1
    rw [sum_star_partition hstar0]
    have hcenter : centerCell Y0 = centerCell Y := by
      ext y
      simp only [mem_centerCell, hY0, mem_filter]
      constructor
      · rintro ⟨⟨hy, -⟩, hall⟩
        exact ⟨hy, hall⟩
      · rintro ⟨hy, hall⟩
        exact ⟨⟨hy, hall i⟩, hall⟩
    have harm_i : armCell Y0 i = ∅ := by
      ext y
      simp only [mem_armCell, hY0, mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨-, h0⟩, hne0, -⟩
      exact hne0 h0
    have harm_j : ∀ j : Fin 3, j ≠ i → armCell Y0 j = armCell Y j := by
      intro j hj
      ext y
      simp only [mem_armCell, hY0, mem_filter]
      constructor
      · rintro ⟨⟨hy, -⟩, hne0, hother⟩
        exact ⟨hy, hne0, hother⟩
      · rintro ⟨hy, hne0, hother⟩
        exact ⟨⟨hy, hother i (Ne.symm hj)⟩, hne0, hother⟩
    have hterm_center : ∀ y ∈ centerCell Y,
        (∏ j ∈ univ \ {i}, (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val) = 1 := by
      intro y hy
      apply prod_eq_one
      intro j _
      simp [(mem_centerCell.mp hy).2 j]
    have hterm_arm : ∀ j : Fin 3, j ≠ i → ∀ y ∈ armCell Y j,
        (∏ k ∈ univ \ {i}, (ωroot (ℓ k) ^ e k) ^ (lowZ k y).val) =
        (ωroot (ℓ j) ^ e j) ^ (lowZ j y).val := by
      intro j hj y hy
      apply Finset.prod_eq_single j
      · intro k hk hkj
        rw [mem_sdiff, mem_singleton] at hk
        have h0 : lowZ k y = 0 := (mem_armCell.mp hy).2.2 k hkj
        simp [h0]
      · intro hj'
        exfalso
        apply hj'
        simp [hj]
    rw [hcenter, sum_congr rfl hterm_center, sum_const, nsmul_eq_mul, mul_one]
    have hsplit : ∑ j, ∑ y ∈ armCell Y0 j,
        (∏ k ∈ univ \ {i}, (ωroot (ℓ k) ^ e k) ^ (lowZ k y).val) =
        ∑ j ∈ univ \ {i}, ∑ y ∈ armCell Y0 j,
          (∏ k ∈ univ \ {i}, (ωroot (ℓ k) ^ e k) ^ (lowZ k y).val) := by
      rw [← add_sum_erase univ _ (mem_univ i), harm_i]
      simp
    rw [hsplit]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_sdiff, mem_singleton] at hj
    rw [harm_j j hj.2]
    exact sum_congr rfl (hterm_arm j hj.2)
  -- 均匀与方程
  haveI : Fact (1 < ℓ i) := ⟨(hℓprime i).one_lt⟩
  have hone_val : (1 : ZMod (ℓ i)).val = 1 := ZMod.val_one (ℓ i)
  have hone_ne : (1 : ZMod (ℓ i)) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [hone_val, ZMod.val_zero] at this
    exact one_ne_zero this
  constructor
  · intro a ha
    have h1 := hgroup a.val 1 a.val_lt (hℓprime i).one_lt
    rw [heval_ne a ha, ← hone_val, heval_ne 1 hone_ne] at h1
    exact_mod_cast h1
  · have h1 := hgroup 1 0 (hℓprime i).one_lt (hℓprime i).pos
    rw [← hone_val, heval_ne 1 hone_ne, heval_zero] at h1
    exact h1

/-- mask 组装（note-212 §4）：同低位比较的顶位差支撑 `S` 非空、
`S` 上臂格均匀、且 `N = Σ_{j∈S} ℓ_j a_j`。 -/
theorem mask (hℓprime : ∀ i, (ℓ i).Prime) (hℓinj : Function.Injective ℓ)
    {X Y : Finset (Pt ℓ)} (hsp : SpectralPi X Y) (hY : FullStarPi Y)
    {x x' : Pt ℓ} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x')
    (hlow : ∀ i, lowZ i x = lowZ i x') :
    (univ.filter (fun i => topF i x ≠ topF i x')).Nonempty ∧
    (∀ i ∈ univ.filter (fun i => topF i x ≠ topF i x'), Uniform Y i) ∧
    Y.card = ∑ i ∈ univ.filter (fun i => topF i x ≠ topF i x'),
      ℓ i * aCount Y i := by
  classical
  set S := univ.filter (fun i => topF i x ≠ topF i x') with hSdef
  have hmemS : ∀ i, i ∈ S ↔ topF i x ≠ topF i x' := by
    intro i
    simp [S]
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    funext i
    have htop : topF i x = topF i x' := by
      by_contra hne'
      have : i ∈ S := (hmemS i).mpr hne'
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty i)
    -- 低位与顶位都同 ⇒ 坐标同
    have hval : (x i).val = (x' i).val := by
      have h1 : (x i).val % ℓ i = (x' i).val % ℓ i := by
        have h := congrArg ZMod.val (hlow i)
        simpa only [lowZ_val] using h
      have h2 : (x i).val / ℓ i = (x' i).val / ℓ i := congrArg Fin.val htop
      have e1 : (x i).val = (x i).val % ℓ i + ℓ i * ((x' i).val / ℓ i) := by
        rw [← h2]
        exact (Nat.mod_add_div (x i).val (ℓ i)).symm
      have e2 : (x' i).val = (x' i).val % ℓ i + ℓ i * ((x' i).val / ℓ i) :=
        (Nat.mod_add_div (x' i).val (ℓ i)).symm
      omega
    exact ZMod.val_injective _ hval
  have huni : ∀ i ∈ S, Uniform Y i := by
    intro i hi
    exact (mask_axis hℓprime hℓinj hsp hY hx hx' hne hlow ((hmemS i).mp hi)).1
  obtain ⟨i0, hi0⟩ := hSne
  have heq := (mask_axis hℓprime hℓinj hsp hY hx hx' hne hlow
    ((hmemS i0).mp hi0)).2
  -- 臂相位和求值
  have hphase : ∀ j ∈ univ \ {i0},
      armPhaseSum Y j (topDiffNat (ℓ j) (topF j x) (topF j x')) =
      if j ∈ S then -(aCount Y j : ℂ) else (armTot Y j : ℂ) := by
    intro j _
    by_cases hjS : j ∈ S
    · rw [if_pos hjS]
      apply armPhaseSum_uniform hℓprime _ (topDiffNat_lt (hℓprime j).pos _ _)
        (huni j hjS)
      exact fun h0 => ((hmemS j).mp hjS)
        ((topDiffNat_eq_zero_iff (hℓprime j).pos _ _).mp h0)
    · rw [if_neg hjS]
      have htop : topF j x = topF j x' := by
        by_contra hne'
        exact hjS ((hmemS j).mpr hne')
      have he0 : topDiffNat (ℓ j) (topF j x) (topF j x') = 0 :=
        (topDiffNat_eq_zero_iff (hℓprime j).pos _ _).mpr htop
      rw [he0, armPhaseSum_zero]
  rw [sum_congr rfl hphase] at heq
  -- 分拆求和：S\{i0} 与 univ\S
  have hsplit : ∑ j ∈ univ \ {i0},
        (if j ∈ S then -(aCount Y j : ℂ) else (armTot Y j : ℂ)) =
      (∑ j ∈ S \ {i0}, -(aCount Y j : ℂ)) +
      ∑ j ∈ univ \ S, (armTot Y j : ℂ) := by
    have hunion : univ \ {i0} = (S \ {i0}) ∪ (univ \ S) := by
      ext j
      simp only [mem_sdiff, mem_univ, mem_singleton, mem_union, true_and]
      constructor
      · intro hj
        by_cases hjS : j ∈ S
        · exact Or.inl ⟨hjS, hj⟩
        · exact Or.inr hjS
      · rintro (⟨-, hj⟩ | hjS)
        · exact hj
        · intro hji
          rw [hji] at hjS
          exact hjS hi0
    rw [hunion, sum_union]
    · congr 1
      · apply sum_congr rfl
        intro j hj
        rw [mem_sdiff] at hj
        rw [if_pos hj.1]
      · apply sum_congr rfl
        intro j hj
        rw [mem_sdiff] at hj
        rw [if_neg hj.2]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [mem_sdiff] at hj1 hj2
      exact hj2.2 hj1.1
  rw [hsplit] at heq
  have hC : (∑ j ∈ S, (aCount Y j : ℂ)) =
      centerCount Y + ∑ j ∈ univ \ S, (armTot Y j : ℂ) := by
    have hsumS : (∑ j ∈ S, (aCount Y j : ℂ)) =
        aCount Y i0 + ∑ j ∈ S \ {i0}, (aCount Y j : ℂ) := by
      rw [← Nat.cast_sum, ← add_sum_erase S (fun j => aCount Y j) hi0]
      push_cast
      rw [Finset.sdiff_singleton_eq_erase]
    have hneg : ∑ j ∈ S \ {i0}, -(aCount Y j : ℂ) =
        -(∑ j ∈ S \ {i0}, (aCount Y j : ℂ)) := by
      rw [Finset.sum_neg_distrib]
    rw [hneg] at heq
    linear_combination heq + hsumS
  have hSsum : ∑ j ∈ S, aCount Y j =
      centerCount Y + ∑ j ∈ univ \ S, armTot Y j := by
    have h := hC
    rw [← Nat.cast_sum, ← Nat.cast_sum] at h
    exact_mod_cast h
  -- 均匀臂总点数
  have harmTot_uni : ∀ j ∈ S, armTot Y j = (ℓ j - 1) * aCount Y j := by
    intro j hj
    rw [armTot, sum_congr rfl (g := fun _ => aCount Y j) (by
      intro a ha
      rw [mem_filter] at ha
      exact huni j hj a ha.2), sum_const, smul_eq_mul]
    congr 1
    have hfilter : univ.filter (fun a : ZMod (ℓ j) => a ≠ 0) = univ \ {0} := by
      ext a
      simp
    rw [hfilter, Finset.card_sdiff_of_subset (by simp), card_univ, ZMod.card]
    simp
  refine ⟨⟨i0, hi0⟩, huni, ?_⟩
  have hcard := card_star_partition hY.1 (X := Y)
  have hcompl : (∑ j ∈ S, armTot Y j) + ∑ j ∈ univ \ S, armTot Y j =
      ∑ j, armTot Y j := Finset.sum_add_sum_compl S _
  have hℓa : ∑ j ∈ S, ℓ j * aCount Y j =
      (∑ j ∈ S, aCount Y j) + ∑ j ∈ S, armTot Y j := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [harmTot_uni j hj]
    obtain ⟨n, hn⟩ : ∃ n, ℓ j = n + 1 := ⟨ℓ j - 1, by
      have := (hℓprime j).pos; omega⟩
    rw [hn]
    simp [Nat.add_mul, add_mul]
    ring
  omega


/-- 边缘饱和形状（note-213 §1）：臂格要么本轴顶位齐全，
要么某个本轴顶位切片在另两轴顶位上都满射。中心可空。 -/
theorem shape (hℓprime : ∀ i, (ℓ i).Prime) (hℓinj : Function.Injective ℓ)
    {X Y : Finset (Pt ℓ)} (hsp : SpectralPi X Y)
    (hX : FullStarPi X) (hY : FullStarPi Y)
    {i : Fin 3} {a : ZMod (ℓ i)} (ha : a ≠ 0)
    (hcell : (cell X i a).Nonempty) :
    (∀ t : Fin (ℓ i), ∃ x ∈ cell X i a, topF i x = t) ∨
    ∃ t : Fin (ℓ i), (∃ x ∈ cell X i a, topF i x = t) ∧
      ∀ j : Fin 3, j ≠ i → ∀ s : Fin (ℓ j),
        ∃ x ∈ cell X i a, topF i x = t ∧ topF j x = s := by
  classical
  by_cases hsurj : ∀ t : Fin (ℓ i), ∃ x ∈ cell X i a, topF i x = t
  · exact Or.inl hsurj
  right
  push_neg at hsurj
  obtain ⟨tmiss, htmiss⟩ := hsurj
  obtain ⟨x0, hx0cell⟩ := hcell
  refine ⟨topF i x0, ⟨x0, hx0cell, rfl⟩, fun j hj s => ?_⟩
  -- 对岸臂点比较：Y_i 标签 1 对 Y_j 标签 1
  have hone_ne : ∀ k : Fin 3, (1 : ZMod (ℓ k)) ≠ 0 := by
    intro k h0
    haveI : Fact (1 < ℓ k) := ⟨(hℓprime k).one_lt⟩
    have hval : (1 : ZMod (ℓ k)).val = 1 := ZMod.val_one (ℓ k)
    have := congrArg ZMod.val h0
    rw [hval, ZMod.val_zero] at this
    exact one_ne_zero this
  obtain ⟨y, hy, hyi, hyother⟩ := hY.2 i 1 (hone_ne i)
  obtain ⟨z, hz, hzj, hzother⟩ := hY.2 j 1 (hone_ne j)
  have hyne : y ≠ z := by
    intro heq
    have h1 : lowZ i z = 0 := hzother i (Ne.symm hj)
    rw [← heq, hyi] at h1
    exact hone_ne i h1
  have hsum : ∑ x ∈ X, charPi x (z - y) = 0 := hsp.2.1 y hy z hz hyne
  -- 轴 i 相对分离（D = 1）
  set H := ∏ k ∈ univ \ {i}, (ℓ k) ^ 2 with hHdef
  haveI : NeZero H := ⟨Finset.prod_ne_zero_iff.mpr
    (fun k _ => pow_ne_zero 2 (hℓprime k).ne_zero)⟩
  have hprimη : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod H)) H := by
    have h := stdAddChar_prim (1 : ZMod H)
    rwa [ZMod.addOrderOf_one] at h
  have hcop : Nat.Coprime (ℓ i) H := by
    have h := coprime_prime_prod_pow hℓprime hℓinj (s := univ \ {i})
      (by intro hi; rw [mem_sdiff, mem_singleton] at hi; exact hi.2 rfl) 2 two_pos
    simpa only [hHdef] using h
  have hord : addOrderOf (z i - y i) = ℓ i ^ 2 := by
    rw [addOrderOf_sub_eq_sq_iff (hℓprime i) (y i) (z i)]
    intro heq
    have hval := congrArg Fin.val heq
    have h1 : (lowLab (ℓ i) (y i)).val = 1 := by
      show (y i).val % ℓ i = 1
      have h := congrArg ZMod.val hyi
      rw [lowZ_val] at h
      haveI : Fact (1 < ℓ i) := ⟨(hℓprime i).one_lt⟩
      rwa [ZMod.val_one] at h
    have h2 : (lowLab (ℓ i) (z i)).val = 0 := by
      show (z i).val % ℓ i = 0
      have h := congrArg ZMod.val (hzother i (Ne.symm hj))
      rwa [lowZ_val, ZMod.val_zero] at h
    rw [h1, h2] at hval
    exact one_ne_zero hval
  have hprimω : IsPrimitiveRoot (ZMod.stdAddChar (z i - y i)) (ℓ i ^ (1 + 1)) := by
    have h := stdAddChar_prim (z i - y i)
    rw [hord] at h
    simpa [pow_two] using h
  let c : X → IntermediateField.adjoin ℚ ({ZMod.stdAddChar (1 : ZMod H)} : Set ℂ) :=
    fun x => ⟨∏ k ∈ univ \ {i}, ZMod.stdAddChar (x.val k * (z k - y k)), by
      apply root_mem_adjoin hprimη
      rw [← prod_pow]
      apply prod_eq_one
      intro k hk
      have hdvd : ℓ k ^ 2 ∣ H := Finset.dvd_prod_of_mem _ hk
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, pow_mul]
      have h1 : ZMod.stdAddChar (x.val k * (z k - y k)) ^ (ℓ k ^ 2) = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
      rw [h1, one_pow]⟩
  let h : X → Fin (ℓ i ^ (1 + 1)) :=
    fun x => ⟨(x.val i).val, by
      have hlt := (x.val i).val_lt
      simpa [pow_two] using hlt⟩
  have hzsep : ∑ x : X, (c x : ℂ) *
      ZMod.stdAddChar (z i - y i) ^ (h x).val = 0 := by
    have hterm : ∀ x : X, (c x : ℂ) *
        ZMod.stdAddChar (z i - y i) ^ (h x).val = charPi x.val (z - y) := by
      intro x
      unfold charPi
      rw [← Finset.mul_prod_erase univ
        (fun k => ZMod.stdAddChar (x.val k * (z - y) k)) (mem_univ i)]
      simp only [c, h, Pi.sub_apply]
      rw [Finset.sdiff_singleton_eq_erase, mul_comm]
      congr 1
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [sum_congr rfl (fun x _ => hterm x),
      Finset.sum_coe_sort X (fun x => charPi x (z - y))]
    exact hsum
  -- 分组和：固定低位 a 与顶位 b 的格切片
  have hgroup : ∀ b b' : Fin (ℓ i),
      (∑ x ∈ X.filter (fun x => lowZ i x = a ∧ topF i x = b),
        ∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k))) =
      ∑ x ∈ X.filter (fun x => lowZ i x = a ∧ topF i x = b'),
        ∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k)) := by
    intro b b'
    have heq := HeightSeparation.equal_top_digit_coefficients (ℓ i) 1 H
      (hℓprime i) hcop (ZMod.stdAddChar (z i - y i))
      (ZMod.stdAddChar (1 : ZMod H)) hprimω hprimη h c hzsep
      a.val b.val b'.val (by simpa using a.val_lt) b.isLt b'.isLt
    have hcoe := congrArg Subtype.val heq
    simp only [IntermediateField.coe_sum, apply_ite, IntermediateField.coe_zero,
      pow_one, h, c] at hcoe
    have hcond : ∀ (x : Pt ℓ) (b : Fin (ℓ i)),
        ((x i).val = a.val + ℓ i * b.val) ↔ (lowZ i x = a ∧ topF i x = b) := by
      intro x b
      have hdecomp : (x i).val = (lowZ i x).val + ℓ i * (topF i x).val := by
        rw [lowZ_val]
        exact (Nat.mod_add_div (x i).val (ℓ i)).symm
      constructor
      · intro hval
        have hlow : lowZ i x = a := by
          apply ZMod.val_injective
          have hmod : (x i).val % ℓ i = a.val := by
            rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.val_lt]
          rw [lowZ_val]
          exact hmod
        have htop : topF i x = b := by
          apply Fin.ext
          show (x i).val / ℓ i = b.val
          rw [hval, Nat.add_mul_div_left _ _ (hℓprime i).pos,
            Nat.div_eq_of_lt a.val_lt, zero_add]
        exact ⟨hlow, htop⟩
      · rintro ⟨hlow, htop⟩
        rw [hdecomp, hlow, htop]
    have convert : ∀ b : Fin (ℓ i),
        (∑ x : X, if (x.val i).val = a.val + ℓ i * b.val then
          ∏ k ∈ univ \ {i}, ZMod.stdAddChar (x.val k * (z k - y k)) else 0) =
        ∑ x ∈ X.filter (fun x => lowZ i x = a ∧ topF i x = b),
          ∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k)) := by
      intro b
      rw [Finset.sum_coe_sort X
        (fun x => if (x i).val = a.val + ℓ i * b.val then
          ∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k)) else 0),
        Finset.sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hc : lowZ i x = a ∧ topF i x = b
      · rw [if_pos ((hcond x b).mpr hc), if_pos hc]
      · rw [if_neg (fun hv => hc ((hcond x b).mp hv)), if_neg hc]
    rw [convert b, convert b'] at hcoe
    exact hcoe
  -- 缺失顶位切片为空 ⇒ t0 切片分组和为零
  have hmiss0 : (∑ x ∈ X.filter (fun x => lowZ i x = a ∧ topF i x = tmiss),
      ∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k))) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [mem_filter] at hx
    exfalso
    apply htmiss x
    · rw [mem_cell]
      refine ⟨hx.1, hx.2.1, fun k hk => ?_⟩
      rcases hX.1 x hx.1 i k (Ne.symm hk) with h0 | h0
      · exact absurd (hx.2.1 ▸ h0) ha
      · exact h0
    · exact hx.2.2
  have ht0 : (∑ x ∈ X.filter (fun x => lowZ i x = a ∧ topF i x = topF i x0),
      ∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k))) = 0 := by
    rw [← hmiss0]
    exact hgroup _ _
  -- 切片相位化简为 ωroot^(top_j)
  set slice := (cell X i a).filter (fun x => topF i x = topF i x0) with hslicedef
  have hslice_eq : X.filter (fun x => lowZ i x = a ∧ topF i x = topF i x0) =
      slice := by
    ext x
    simp only [mem_filter, mem_cell, hslicedef]
    constructor
    · rintro ⟨hx, hlow, htop⟩
      refine ⟨⟨hx, hlow, fun k hk => ?_⟩, htop⟩
      rcases hX.1 x hx i k (Ne.symm hk) with h0 | h0
      · exact absurd (hlow ▸ h0) ha
      · exact h0
    · rintro ⟨⟨hx, hlow, -⟩, htop⟩
      exact ⟨hx, hlow, htop⟩
  have hterm_slice : ∀ x ∈ slice,
      (∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k))) =
      ωroot (ℓ j) ^ (topF j x).val := by
    intro x hx
    have hxcell : x ∈ cell X i a := (mem_filter.mp hx).1
    calc (∏ k ∈ univ \ {i}, ZMod.stdAddChar (x k * (z k - y k)))
        = ZMod.stdAddChar (x j * (z j - y j)) := by
          apply Finset.prod_eq_single j
          · intro k hk hkj
            rw [mem_sdiff, mem_singleton] at hk
            have hxlow : lowZ k x = 0 := (mem_cell.mp hxcell).2.2 k hk.2
            have hphase := axisPhase_lowZero (u := x k) (w := z k - y k) hxlow
            rw [hphase]
            have hcast : ZMod.castHom (dvd_pow_self (ℓ k) (by norm_num : (2 : ℕ) ≠ 0))
                (ZMod (ℓ k)) (z k - y k) = 0 := by
              show lowZ k (z - y) = 0
              rw [lowZ_sub, hzother k hkj, hyother k hk.2, sub_zero]
            simp [hcast]
          · intro hj'
            exfalso
            apply hj'
            simp [hj]
      _ = ωroot (ℓ j) ^ (topF j x).val := by
          have hxlow : lowZ j x = 0 := (mem_cell.mp hxcell).2.2 j hj
          have hphase := axisPhase_lowZero (u := x j) (w := z j - y j) hxlow
          rw [hphase]
          have hcast : ZMod.castHom (dvd_pow_self (ℓ j) (by norm_num : (2 : ℕ) ≠ 0))
              (ZMod (ℓ j)) (z j - y j) = 1 := by
            show lowZ j (z - y) = 1
            rw [lowZ_sub, hzj, hyother j hj, sub_zero]
          haveI : Fact (1 < ℓ j) := ⟨(hℓprime j).one_lt⟩
          rw [hcast]
          simp only [ZMod.val_one, mul_one, topF]
  have hslice_sum : ∑ x ∈ slice, ωroot (ℓ j) ^ (topF j x).val = 0 := by
    rw [← ht0, hslice_eq]
    exact sum_congr rfl (fun x hx => (hterm_slice x hx).symm)
  -- 按 top_j 分组，系数全等 ⇒ 切片满射
  set M : Fin (ℓ j) → ℕ := fun s' => (slice.filter (fun x => topF j x = s')).card
    with hMdef
  have hMsum : ∑ s' : Fin (ℓ j), (M s' : ℂ) * ωroot (ℓ j) ^ s'.val = 0 := by
    have h := sum_fiberwise_of_maps_to (s := slice) (t := univ)
      (g := fun x => topF j x) (f := fun x => ωroot (ℓ j) ^ (topF j x).val)
      (fun x _ => mem_univ _)
    rw [hslice_sum] at h
    rw [← h]
    apply sum_congr rfl
    intro s' _
    rw [sum_congr rfl (g := fun _ => ωroot (ℓ j) ^ s'.val)
      (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
  have hMeq := coeff_eq_prime_root_sum (hℓprime j) (prim_ωroot (hℓprime j)) M hMsum
  have hx0slice : x0 ∈ slice := mem_filter.mpr ⟨hx0cell, rfl⟩
  have hMpos : 0 < M (topF j x0) := by
    rw [hMdef]
    apply Finset.card_pos.mpr
    exact ⟨x0, mem_filter.mpr ⟨hx0slice, rfl⟩⟩
  have hMs : 0 < M s := by
    rw [hMeq s (topF j x0)]
    exact hMpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hMs
  rw [mem_filter] at hx
  exact ⟨x, (mem_filter.mp hx.1).1, (mem_filter.mp hx.1).2, hx.2⟩


/-! ### 双方完整星形不可能（note-213 §1 + note-212 §4） -/

theorem one_ne_axis (hℓprime : ∀ i, (ℓ i).Prime) (k : Fin 3) :
    (1 : ZMod (ℓ k)) ≠ 0 := by
  intro h0
  haveI : Fact (1 < ℓ k) := ⟨(hℓprime k).one_lt⟩
  have hval : (1 : ZMod (ℓ k)).val = 1 := ZMod.val_one (ℓ k)
  have := congrArg ZMod.val h0
  rw [hval, ZMod.val_zero] at this
  exact one_ne_zero this

theorem cell_one_nonempty (hℓprime : ∀ i, (ℓ i).Prime)
    {X : Finset (Pt ℓ)} (hX : FullStarPi X) (i : Fin 3) :
    (cell X i 1).Nonempty := by
  obtain ⟨x, hx, hxi, hxother⟩ := hX.2 i 1 (one_ne_axis hℓprime i)
  exact ⟨x, mem_cell.mpr ⟨hx, hxi, hxother⟩⟩

theorem aCount_pos (hℓprime : ∀ i, (ℓ i).Prime)
    {Y : Finset (Pt ℓ)} (hY : FullStarPi Y) (i : Fin 3) :
    0 < aCount Y i :=
  Finset.card_pos.mpr (cell_one_nonempty hℓprime hY i)

theorem cell_low_eq {X : Finset (Pt ℓ)} {i : Fin 3} {a : ZMod (ℓ i)}
    {x x' : Pt ℓ} (hx : x ∈ cell X i a) (hx' : x' ∈ cell X i a) :
    ∀ k, lowZ k x = lowZ k x' := by
  intro k
  by_cases hk : k = i
  · rw [hk, (mem_cell.mp hx).2.1, (mem_cell.mp hx').2.1]
  · rw [(mem_cell.mp hx).2.2 k hk, (mem_cell.mp hx').2.2 k hk]

theorem card_le_of_injOn_top {s : Finset (Pt ℓ)} {i : Fin 3}
    (h : Set.InjOn (topF i) (s : Set (Pt ℓ))) : s.card ≤ ℓ i := by
  calc s.card = (s.image (topF i)).card := (card_image_of_injOn h).symm
    _ ≤ (univ : Finset (Fin (ℓ i))).card := card_le_card (subset_univ _)
    _ = ℓ i := by simp

theorem card_eq_of_injOn_surj_top {s : Finset (Pt ℓ)} {i : Fin 3}
    (hinj : Set.InjOn (topF i) (s : Set (Pt ℓ)))
    (hsurj : ∀ t : Fin (ℓ i), ∃ x ∈ s, topF i x = t) :
    s.card = ℓ i := by
  have himg : s.image (topF i) = univ := by
    ext t
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨x, hx, hxt⟩ := hsurj t
    exact ⟨x, hx, hxt⟩
  calc s.card = (s.image (topF i)).card := (card_image_of_injOn hinj).symm
    _ = ℓ i := by rw [himg]; simp

theorem le_card_of_surj_top {s : Finset (Pt ℓ)} {i : Fin 3}
    (hsurj : ∀ t : Fin (ℓ i), ∃ x ∈ s, topF i x = t) :
    ℓ i ≤ s.card := by
  have himg : s.image (topF i) = univ := by
    ext t
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨x, hx, hxt⟩ := hsurj t
    exact ⟨x, hx, hxt⟩
  calc ℓ i = (univ : Finset (Fin (ℓ i))).card := by simp
    _ = (s.image (topF i)).card := by rw [himg]
    _ ≤ s.card := card_image_le

theorem armTot_uniform {Y : Finset (Pt ℓ)} {j : Fin 3} (huni : Uniform Y j) :
    armTot Y j = (ℓ j - 1) * aCount Y j := by
  rw [armTot, sum_congr rfl (g := fun _ => aCount Y j) (by
    intro a ha
    rw [mem_filter] at ha
    exact huni a ha.2), sum_const, smul_eq_mul]
  congr 1
  have hfilter : univ.filter (fun a : ZMod (ℓ j) => a ≠ 0) = univ \ {0} := by
    ext a
    simp
  rw [hfilter, Finset.card_sdiff_of_subset (by simp), card_univ, ZMod.card]
  simp

theorem mul_eq_add_sub_one_mul {m a : ℕ} (hm : 0 < m) :
    m * a = a + (m - 1) * a := by
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [hn]
  simp [Nat.add_mul, add_mul]
  ring

/-- 双方真实完整低位星形（中心可空）不可能。 -/
theorem fullStarPair_impossible (hℓprime : ∀ i, (ℓ i).Prime)
    (hℓinj : Function.Injective ℓ)
    {X Y : Finset (Pt ℓ)} (hsp : SpectralPi X Y)
    (hX : FullStarPi X) (hY : FullStarPi Y) : False := by
  classical
  -- 最大素数轴 L 与另两轴 B C
  obtain ⟨L, -, hLmax⟩ := Finset.exists_max_image univ ℓ ⟨0, mem_univ 0⟩
  have hcard2 : (univ \ {L}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (by simp), card_univ, Fintype.card_fin,
      card_singleton]
  obtain ⟨B, C, hBCne, hBCset⟩ := Finset.card_eq_two.mp hcard2
  have hBmem : B ∈ univ \ {L} := by
    rw [hBCset]; simp
  have hCmem : C ∈ univ \ {L} := by
    rw [hBCset]; simp
  rw [mem_sdiff, mem_singleton] at hBmem hCmem
  have hBL : B ≠ L := hBmem.2
  have hCL : C ≠ L := hCmem.2
  have hℓB : ℓ B < ℓ L := by
    have hle := hLmax B (mem_univ B)
    have hne : ℓ B ≠ ℓ L := fun h => hBL (hℓinj h)
    omega
  have hℓC : ℓ C < ℓ L := by
    have hle := hLmax C (mem_univ C)
    have hne : ℓ C ≠ ℓ L := fun h => hCL (hℓinj h)
    omega
  have hℓBC : ℓ B ≠ ℓ C := fun h => hBCne (hℓinj h)
  have haxes : ∀ i : Fin 3, i = L ∨ i = B ∨ i = C := by
    have hset : ({L, B, C} : Finset (Fin 3)) = univ := by
      apply Finset.eq_univ_of_card
      rw [card_insert_of_notMem (by simp [Ne.symm hBL, Ne.symm hCL]),
        card_insert_of_notMem (by simp [hBCne]), card_singleton,
        Fintype.card_fin]
    intro i
    have : i ∈ ({L, B, C} : Finset (Fin 3)) := by rw [hset]; exact mem_univ i
    simpa using this
  have hcellL : (cell X L 1).Nonempty := cell_one_nonempty hℓprime hX L
  have hshapeL := shape hℓprime hℓinj hsp hX hY (one_ne_axis hℓprime L) hcellL
  -- mask 记号
  set SOf : Pt ℓ → Pt ℓ → Finset (Fin 3) :=
    fun x x' => univ.filter (fun i => topF i x ≠ topF i x') with hSOfdef
  have hmemSOf : ∀ (x x' : Pt ℓ) (i : Fin 3),
      i ∈ SOf x x' ↔ topF i x ≠ topF i x' := by
    intro x x' i
    simp [SOf]
  have hmask : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (∀ k, lowZ k x = lowZ k x') →
      (SOf x x').Nonempty ∧ (∀ i ∈ SOf x x', Uniform Y i) ∧
      Y.card = ∑ i ∈ SOf x x', ℓ i * aCount Y i :=
    fun x hx x' hx' hne hlow => mask hℓprime hℓinj hsp hY hx hx' hne hlow
  have hterm_pos : ∀ i : Fin 3, 0 < ℓ i * aCount Y i :=
    fun i => Nat.mul_pos (hℓprime i).pos (aCount_pos hℓprime hY i)
  have hfin01 : ∀ k : Fin 3, (0 : Fin (ℓ k)) ≠ 1 := by
    intro k h01
    have hval := congrArg Fin.val h01
    rw [Fin.val_one', Nat.mod_eq_of_lt (hℓprime k).one_lt] at hval
    simp at hval
  by_cases hpure : ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      (∀ k, lowZ k x = lowZ k x') ∧ ∃ A, SOf x x' = {A}
  · -- 纯顶比较存在 ⇒ 所有比较都是同一纯轴，与形状矛盾
    obtain ⟨x, hx, x', hx', hne, hlow, A, hSA⟩ := hpure
    obtain ⟨-, huniA, hcardA⟩ := hmask x hx x' hx' hne hlow
    rw [hSA, sum_singleton] at hcardA
    have huni_A : Uniform Y A := huniA A (by rw [hSA]; simp)
    have hall : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (∀ k, lowZ k u = lowZ k v) →
        SOf u v = {A} := by
      intro u hu v hv huv hlowuv
      obtain ⟨hSne, huniS, hcardS⟩ := hmask u hu v hv huv hlowuv
      by_contra hSne'
      by_cases hAS : A ∈ SOf u v
      · -- S 含 A 且更大：和严格更大
        obtain ⟨D, hDS, hDA⟩ : ∃ D ∈ SOf u v, D ≠ A := by
          by_contra hcon
          push_neg at hcon
          apply hSne'
          apply Finset.eq_singleton_iff_unique_mem.mpr
          exact ⟨hAS, hcon⟩
        have hsum_ge : ℓ A * aCount Y A + ℓ D * aCount Y D ≤
            ∑ i ∈ SOf u v, ℓ i * aCount Y i := by
          rw [← add_sum_erase _ _ hAS]
          have hle : ℓ D * aCount Y D ≤
              ∑ i ∈ (SOf u v).erase A, ℓ i * aCount Y i :=
            single_le_sum (f := fun i => ℓ i * aCount Y i) (fun i _ => Nat.zero_le _) (mem_erase.mpr ⟨hDA, hDS⟩)
          omega
        have hDpos := hterm_pos D
        omega
      · -- S 不含 A：每项 < ℓ_A * 臂总，和 < N
        have hterm_lt : ∀ j ∈ SOf u v,
            ℓ j * aCount Y j < ℓ A * armTot Y j := by
          intro j hj
          have hjA : j ≠ A := fun h => hAS (h ▸ hj)
          have hℓne : ℓ A ≠ ℓ j := fun h => hjA (hℓinj h).symm
          have hlt : ℓ j < ℓ A * (ℓ j - 1) := by
            by_cases hj2 : ℓ j = 2
            · have hA3 : 3 ≤ ℓ A := by
                have := (hℓprime A).two_le
                omega
              rw [hj2]
              simp
              omega
            · have hj3 : 3 ≤ ℓ j := by
                have := (hℓprime j).two_le
                omega
              have hA2 : 2 ≤ ℓ A := (hℓprime A).two_le
              calc ℓ j < 2 * (ℓ j - 1) := by omega
                _ ≤ ℓ A * (ℓ j - 1) :=
                    Nat.mul_le_mul_right _ hA2
          rw [armTot_uniform (huniS j hj)]
          calc ℓ j * aCount Y j < (ℓ A * (ℓ j - 1)) * aCount Y j :=
                Nat.mul_lt_mul_of_pos_right hlt (aCount_pos hℓprime hY j)
            _ = ℓ A * ((ℓ j - 1) * aCount Y j) := by ring
        have hsum_lt : ∑ j ∈ SOf u v, ℓ j * aCount Y j <
            ℓ A * ∑ j ∈ SOf u v, armTot Y j := by
          rw [Finset.mul_sum]
          exact Finset.sum_lt_sum_of_nonempty hSne hterm_lt
        have hsum_arm_le : ∑ j ∈ SOf u v, armTot Y j ≤ aCount Y A := by
          have hsub : SOf u v ⊆ univ \ {A} := by
            intro j hj
            rw [mem_sdiff, mem_singleton]
            exact ⟨mem_univ j, fun h => hAS (h ▸ hj)⟩
          have hle : ∑ j ∈ SOf u v, armTot Y j ≤
              ∑ j ∈ univ \ {A}, armTot Y j :=
            sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Nat.zero_le _)
          have hpart := card_star_partition hY.1 (X := Y)
          have herase : armTot Y A + ∑ j ∈ univ.erase A, armTot Y j =
              ∑ j, armTot Y j := add_sum_erase univ _ (mem_univ A)
          rw [Finset.sdiff_singleton_eq_erase] at hle
          have harmA := armTot_uniform huni_A
          have hmul := mul_eq_add_sub_one_mul (a := aCount Y A) (hℓprime A).pos
          omega
        have hℓApos : 0 < ℓ A := (hℓprime A).pos
        nlinarith [hsum_lt, hsum_arm_le, hcardS, hcardA,
          Nat.mul_le_mul_left (ℓ A) hsum_arm_le]
    -- 形状给出异于 A 的顶位差
    have hcard2A : (univ \ {A}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (by simp), card_univ, Fintype.card_fin,
        card_singleton]
    obtain ⟨B', C', hB'C'ne, hB'C'set⟩ := Finset.card_eq_two.mp hcard2A
    have hB'mem : B' ∈ univ \ {A} := by rw [hB'C'set]; simp
    have hC'mem : C' ∈ univ \ {A} := by rw [hB'C'set]; simp
    rw [mem_sdiff, mem_singleton] at hB'mem hC'mem
    have hB'A : B' ≠ A := hB'mem.2
    have hC'A : C' ≠ A := hC'mem.2
    have hshapeB := shape hℓprime hℓinj hsp hX hY (one_ne_axis hℓprime B')
      (cell_one_nonempty hℓprime hX B')
    rcases hshapeB with hsurj | ⟨t, -, hproj⟩
    · obtain ⟨u, hu, hu0⟩ := hsurj 0
      obtain ⟨v, hv, hv1⟩ := hsurj 1
      have hne_uv : u ≠ v := by
        intro heq
        rw [heq, hv1] at hu0
        exact hfin01 B' hu0.symm
      have hS := hall u (mem_cell.mp hu).1 v (mem_cell.mp hv).1 hne_uv
        (cell_low_eq hu hv)
      have hB'in : B' ∈ SOf u v := by
        rw [hmemSOf, hu0, hv1]
        exact hfin01 B'
      rw [hS] at hB'in
      simp at hB'in
      exact hB'A hB'in
    · obtain ⟨u, hu, -, hu0⟩ := hproj C' (Ne.symm hB'C'ne) 0
      obtain ⟨v, hv, -, hv1⟩ := hproj C' (Ne.symm hB'C'ne) 1
      have hne_uv : u ≠ v := by
        intro heq
        rw [heq, hv1] at hu0
        exact hfin01 C' hu0.symm
      have hS := hall u (mem_cell.mp hu).1 v (mem_cell.mp hv).1 hne_uv
        (cell_low_eq hu hv)
      have hC'in : C' ∈ SOf u v := by
        rw [hmemSOf, hu0, hv1]
        exact hfin01 C'
      rw [hS] at hC'in
      simp at hC'in
      exact hC'A hC'in
  by_cases htriple : ∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧
      (∀ k, lowZ k x = lowZ k x') ∧ SOf x x' = univ
  · -- 三轴顶位差存在 ⇒ 每格每轴单射，与最大轴形状矛盾
    obtain ⟨x, hx, x', hx', hne, hlow, hSuniv⟩ := htriple
    obtain ⟨-, -, hcard_univ⟩ := hmask x hx x' hx' hne hlow
    rw [hSuniv] at hcard_univ
    have hdiff_all : ∀ (i : Fin 3) (a : ZMod (ℓ i)),
        ∀ u ∈ cell X i a, ∀ v ∈ cell X i a, u ≠ v →
        ∀ k, topF k u ≠ topF k v := by
      intro i a u hu v hv huv k htopk
      obtain ⟨hSne, -, hcardS⟩ := hmask u (mem_cell.mp hu).1 v
        (mem_cell.mp hv).1 huv (cell_low_eq hu hv)
      have hkS : k ∉ SOf u v := by
        rw [hmemSOf]
        exact not_not_intro htopk
      have hcompl : (∑ j ∈ SOf u v, ℓ j * aCount Y j) +
          ∑ j ∈ univ \ SOf u v, ℓ j * aCount Y j =
          ∑ j, ℓ j * aCount Y j := Finset.sum_add_sum_compl _ _
      have hpos : 0 < ∑ j ∈ univ \ SOf u v, ℓ j * aCount Y j :=
        Finset.sum_pos (fun j _ => hterm_pos j)
          ⟨k, by rw [mem_sdiff]; exact ⟨mem_univ k, hkS⟩⟩
      omega
    rcases hshapeL with hsurj | ⟨t, -, hproj⟩
    · have hle1 : ℓ L ≤ (cell X L 1).card := le_card_of_surj_top hsurj
      have hle2 : (cell X L 1).card ≤ ℓ B := by
        apply card_le_of_injOn_top
        intro u hu v hv htopB
        rw [Finset.mem_coe] at hu hv
        by_contra huv
        exact hdiff_all L 1 u hu v hv huv B htopB
      omega
    · set slice := (cell X L 1).filter (fun x => topF L x = t) with hslicedef
      have hcardB : slice.card = ℓ B := by
        apply card_eq_of_injOn_surj_top
        · intro u hu v hv htopB
          rw [Finset.mem_coe] at hu hv
          by_contra huv
          exact hdiff_all L 1 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
            huv B htopB
        · intro s
          obtain ⟨u, hu, hut, huB⟩ := hproj B hBL s
          exact ⟨u, mem_filter.mpr ⟨hu, hut⟩, huB⟩
      have hcardC : slice.card = ℓ C := by
        apply card_eq_of_injOn_surj_top
        · intro u hu v hv htopC
          rw [Finset.mem_coe] at hu hv
          by_contra huv
          exact hdiff_all L 1 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
            huv C htopC
        · intro s
          obtain ⟨u, hu, hut, huC⟩ := hproj C hCL s
          exact ⟨u, mem_filter.mpr ⟨hu, hut⟩, huC⟩
      omega
  · -- 无纯、无三轴：每比较恰两轴顶位差
    have hcard2_of : ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
        (∀ k, lowZ k u = lowZ k v) → (SOf u v).card = 2 := by
      intro u hu v hv huv hlowuv
      obtain ⟨hSne, -, -⟩ := hmask u hu v hv huv hlowuv
      have hle3 : (SOf u v).card ≤ 3 := by
        calc (SOf u v).card ≤ (univ : Finset (Fin 3)).card :=
              card_le_card (subset_univ _)
          _ = 3 := by simp
      have hne0 : (SOf u v).card ≠ 0 :=
        Finset.card_pos.mpr hSne |>.ne'
      have hne1 : (SOf u v).card ≠ 1 := by
        intro h1
        obtain ⟨A, hSA⟩ := Finset.card_eq_one.mp h1
        exact hpure ⟨u, hu, v, hv, huv, hlowuv, A, hSA⟩
      have hne3 : (SOf u v).card ≠ 3 := by
        intro h3
        have hSuniv : SOf u v = univ := by
          apply Finset.eq_univ_of_card
          rw [h3, Fintype.card_fin]
        exact htriple ⟨u, hu, v, hv, huv, hlowuv, hSuniv⟩
      omega
    rcases hshapeL with hsurj | ⟨t, -, hproj⟩
    · -- 最大轴顶位齐全：Hamming 距离 1 的 L 个对落在一条线
      have hsurj' : ∀ t : Fin (ℓ L), ∃ x, x ∈ cell X L 1 ∧ topF L x = t :=
        fun t => by
          obtain ⟨x, hx, hxt⟩ := hsurj t
          exact ⟨x, hx, hxt⟩
      choose f hfcell hftop using hsurj'
      have hhamming : ∀ t t' : Fin (ℓ L), t ≠ t' →
          (topF B (f t) ≠ topF B (f t') ∧ topF C (f t) = topF C (f t')) ∨
          (topF C (f t) ≠ topF C (f t') ∧ topF B (f t) = topF B (f t')) := by
        intro t t' htt'
        have hne_f : f t ≠ f t' := by
          intro heq
          apply htt'
          rw [← hftop t, ← hftop t', heq]
        have hcard := hcard2_of (f t) (mem_cell.mp (hfcell t)).1
          (f t') (mem_cell.mp (hfcell t')).1 hne_f
          (cell_low_eq (hfcell t) (hfcell t'))
        have hLmem : L ∈ SOf (f t) (f t') := by
          rw [hmemSOf, hftop t, hftop t']
          exact htt'
        by_cases hB : topF B (f t) ≠ topF B (f t')
        · left
          refine ⟨hB, ?_⟩
          by_contra hC
          have hSuniv : SOf (f t) (f t') = univ := by
            apply Finset.eq_univ_of_forall
            intro i
            rcases haxes i with rfl | rfl | rfl
            · exact hLmem
            · rw [hmemSOf]; exact hB
            · rw [hmemSOf]; exact hC
          rw [hSuniv] at hcard
          simp at hcard
        · right
          refine ⟨?_, not_not.mp hB⟩
          by_contra hC
          have hsub : SOf (f t) (f t') ⊆ {L} := by
            intro i hi
            rcases haxes i with rfl | rfl | rfl
            · simp
            · rw [hmemSOf] at hi
              exact absurd hi hB
            · rw [hmemSOf] at hi
              exact absurd hC hi
          have := card_le_card hsub
          simp at this
          omega
      by_cases htype1 : ∃ t : Fin (ℓ L),
          topF B (f t) ≠ topF B (f 0) ∧ topF C (f t) = topF C (f 0)
      · by_cases htype2 : ∃ t : Fin (ℓ L),
            topF C (f t) ≠ topF C (f 0) ∧ topF B (f t) = topF B (f 0)
        · obtain ⟨t1, ht1B, ht1C⟩ := htype1
          obtain ⟨t2, ht2C, ht2B⟩ := htype2
          have ht12 : t1 ≠ t2 := by
            intro heq
            rw [heq, ht2B] at ht1B
            exact ht1B rfl
          rcases hhamming t1 t2 ht12 with ⟨-, hCeq⟩ | ⟨-, hBeq⟩
          · apply ht2C
            rw [← ht1C, hCeq]
          · apply ht1B
            rw [← ht2B, hBeq]
        · -- 无第二型 ⇒ C 坐标常值 ⇒ B 坐标单射 ⇒ ℓ L ≤ ℓ B，矛盾
          have hCconst : ∀ t : Fin (ℓ L), topF C (f t) = topF C (f 0) := by
            intro t
            by_cases ht0 : t = 0
            · rw [ht0]
            · rcases hhamming t 0 ht0 with ⟨-, hCeq⟩ | ⟨hCne, hBeq⟩
              · exact hCeq
              · exact absurd ⟨t, hCne, hBeq⟩ htype2
          have hinj : Function.Injective (fun t => topF B (f t)) := by
            intro t t' heq
            by_contra htt'
            rcases hhamming t t' htt' with ⟨hBne, -⟩ | ⟨hCne, -⟩
            · exact hBne heq
            · apply hCne
              rw [hCconst t, hCconst t']
          have hle := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin] at hle
          omega
      · -- 无第一型 ⇒ B 坐标常值 ⇒ C 坐标单射 ⇒ ℓ L ≤ ℓ C，矛盾
        have hBconst : ∀ t : Fin (ℓ L), topF B (f t) = topF B (f 0) := by
          intro t
          by_cases ht0 : t = 0
          · rw [ht0]
          · rcases hhamming t 0 ht0 with ⟨hBne, hCeq⟩ | ⟨-, hBeq⟩
            · exact absurd ⟨t, hBne, hCeq⟩ htype1
            · exact hBeq
        have hinj : Function.Injective (fun t => topF C (f t)) := by
          intro t t' heq
          by_contra htt'
          rcases hhamming t t' htt' with ⟨hBne, -⟩ | ⟨hCne, -⟩
          · apply hBne
            rw [hBconst t, hBconst t']
          · exact hCne heq
        have hle := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at hle
        omega
    · -- 最大轴顶位缺失：切片在 B、C 上都单射满射 ⇒ ℓ B = ℓ C，矛盾
      set slice := (cell X L 1).filter (fun x => topF L x = t) with hslicedef
      have hdiff_slice : ∀ u ∈ slice, ∀ v ∈ slice, u ≠ v →
          topF B u ≠ topF B v ∧ topF C u ≠ topF C v := by
        intro u hu v hv huv
        have hcard := hcard2_of u (mem_cell.mp (mem_filter.mp hu).1).1
          v (mem_cell.mp (mem_filter.mp hv).1).1 huv
          (cell_low_eq (mem_filter.mp hu).1 (mem_filter.mp hv).1)
        have hLnot : L ∉ SOf u v := by
          rw [hmemSOf, (mem_filter.mp hu).2, (mem_filter.mp hv).2]
          exact not_not_intro rfl
        constructor
        · intro hBeq
          have hBnot : B ∉ SOf u v := by
            rw [hmemSOf]
            exact not_not_intro hBeq
          have hsub : SOf u v ⊆ {C} := by
            intro i hi
            rcases haxes i with rfl | rfl | rfl
            · exact absurd hi hLnot
            · exact absurd hi hBnot
            · simp
          have := card_le_card hsub
          simp at this
          omega
        · intro hCeq
          have hCnot : C ∉ SOf u v := by
            rw [hmemSOf]
            exact not_not_intro hCeq
          have hsub : SOf u v ⊆ {B} := by
            intro i hi
            rcases haxes i with rfl | rfl | rfl
            · exact absurd hi hLnot
            · simp
            · exact absurd hi hCnot
          have := card_le_card hsub
          simp at this
          omega
      have hcardB : slice.card = ℓ B := by
        apply card_eq_of_injOn_surj_top
        · intro u hu v hv htopB
          rw [Finset.mem_coe] at hu hv
          by_contra huv
          exact (hdiff_slice u hu v hv huv).1 htopB
        · intro s
          obtain ⟨u, hu, hut, huB⟩ := hproj B hBL s
          exact ⟨u, mem_filter.mpr ⟨hu, hut⟩, huB⟩
      have hcardC : slice.card = ℓ C := by
        apply card_eq_of_injOn_surj_top
        · intro u hu v hv htopC
          rw [Finset.mem_coe] at hu hv
          by_contra huv
          exact (hdiff_slice u hu v hv huv).2 htopC
        · intro s
          obtain ⟨u, hu, hut, huC⟩ := hproj C hCL s
          exact ⟨u, mem_filter.mpr ⟨hu, hut⟩, huC⟩
      omega

end Mask


/-! ## 4. 三元组模型到轴对称模型的桥（中心平移） -/

section Bridge

variable {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]

instance : ∀ i, NeZero (![p, q, r] i) := fun i => by
  fin_cases i
  · exact inferInstanceAs (NeZero p)
  · exact inferInstanceAs (NeZero q)
  · exact inferInstanceAs (NeZero r)

/-- 三元组点到轴对称点的坐标重排。 -/
def ePt (x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) : Pt ![p, q, r] :=
  fun i => Fin.cases x.1 (fun j => Fin.cases x.2.1
    (fun k => Fin.cases x.2.2 (fun j0 => j0.elim0) k) j) i

theorem ePt_injective : Function.Injective (ePt (p := p) (q := q) (r := r)) := by
  intro x y h
  have h0 : x.1 = y.1 := congrFun h 0
  have h1 : x.2.1 = y.2.1 := congrFun h 1
  have h2 : x.2.2 = y.2.2 := congrFun h 2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem charPi_ePt (x y : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    charPi (ePt x) (ePt y) = productChar x y := by
  unfold charPi productChar
  rw [Fin.prod_univ_three]
  rfl

theorem ePt_sub (x y : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    ePt (x - y) = ePt x - ePt y := by
  funext i
  fin_cases i <;> rfl

theorem lowZ_ePt_val (i : Fin 3)
    (x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    (lowZ i (ePt x)).val = (coordLow i (lowTriple x)).val := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [lowZ_val, coordLow_zero]; simp only [ePt, lowTriple, lowLab,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rfl
  · rw [lowZ_val, coordLow_one]; simp only [ePt, lowTriple, lowLab,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rfl
  · rw [lowZ_val, coordLow_two]; simp only [ePt, lowTriple, lowLab,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rfl

/-- 中心低位标签的平移向量。 -/
def dOf (c : Fin p × Fin q × Fin r) : Pt ![p, q, r] :=
  fun i => ((coordLow i c).val : ZMod (![p, q, r] i ^ 2))

theorem lowZ_dOf (i : Fin 3) (c : Fin p × Fin q × Fin r) :
    lowZ i (dOf c) = ((coordLow i c).val : ZMod (![p, q, r] i)) := by
  simp [lowZ, dOf]

theorem lowZ_ePt_sub_dOf_eq_zero_iff (i : Fin 3)
    (x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))
    (c : Fin p × Fin q × Fin r) :
    lowZ i (ePt x - dOf c) = 0 ↔ coordLow i (lowTriple x) = coordLow i c := by
  rw [lowZ_sub, lowZ_dOf, sub_eq_zero]
  constructor
  · intro h
    apply Fin.ext
    have hval := congrArg ZMod.val h
    rw [lowZ_ePt_val, ZMod.val_cast_of_lt (coordLow i c).isLt] at hval
    exact hval
  · intro h
    apply ZMod.val_injective
    rw [lowZ_ePt_val, ZMod.val_cast_of_lt (coordLow i c).isLt, h]

/-- 平移后的完整星形（中心 0，中心格可空）。 -/
theorem fullStarPi_translated
    {X : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))}
    {c : Fin p × Fin q × Fin r}
    (hstar : ∀ x ∈ X, TwoEq c (lowTriple x))
    (harm : ∀ i : Fin 3, ∀ a : Fin (![p, q, r] i), a ≠ coordLow i c →
      ∃ x ∈ X, coordLow i (lowTriple x) = a ∧
        ∀ j : Fin 3, j ≠ i → coordLow j (lowTriple x) = coordLow j c) :
    FullStarPi ((X.image ePt).image (· - dOf c)) := by
  classical
  constructor
  · intro x' hx' i j hij
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    rw [lowZ_ePt_sub_dOf_eq_zero_iff, lowZ_ePt_sub_dOf_eq_zero_iff]
    have htwo := hstar x hx
    fin_cases i <;> fin_cases j <;>
      simp only [coordLow, TwoEq] at htwo ⊢ <;> tauto
  · intro i a ha
    -- 原标签 a' = a + 中心标签 (mod ℓ i)，非中心
    set a' : Fin (![p, q, r] i) :=
      ⟨(a.val + (coordLow i c).val) % ![p, q, r] i,
        Nat.mod_lt _ (NeZero.pos _)⟩ with ha'def
    have ha'ne : a' ≠ coordLow i c := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [ha'def] at hval
      have ha0 : a.val ≠ 0 := by
        intro h0
        apply ha
        apply ZMod.val_injective
        rw [h0, ZMod.val_zero]
      have h1 := a.val_lt
      have h2 := (coordLow i c).isLt
      by_cases hsum : a.val + (coordLow i c).val < ![p, q, r] i
      · rw [Nat.mod_eq_of_lt hsum] at hval
        omega
      · have hmod : (a.val + (coordLow i c).val) % ![p, q, r] i =
            a.val + (coordLow i c).val - ![p, q, r] i := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval
        omega
    obtain ⟨x, hx, hlow_i, hlow_other⟩ := harm i a' ha'ne
    refine ⟨ePt x - dOf c, mem_image_of_mem _ (mem_image_of_mem _ hx), ?_, ?_⟩
    · rw [lowZ_sub, lowZ_dOf]
      have hlow_ePt : lowZ i (ePt x) = (a'.val : ZMod (![p, q, r] i)) := by
        apply ZMod.val_injective
        rw [lowZ_ePt_val, hlow_i, ZMod.val_cast_of_lt a'.isLt]
      rw [hlow_ePt]
      have hcast : (a'.val : ZMod (![p, q, r] i)) =
          a + ((coordLow i c).val : ZMod (![p, q, r] i)) := by
        show (((a.val + (coordLow i c).val) % ![p, q, r] i : ℕ) :
            ZMod (![p, q, r] i)) = _
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast, add_sub_cancel_right]
    · intro j hj
      rw [lowZ_ePt_sub_dOf_eq_zero_iff]
      exact hlow_other j hj

theorem star_stdAddChar_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar b =
      ZMod.stdAddChar (b - a) := by
  have eq : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  calc star (ZMod.stdAddChar a) * ZMod.stdAddChar b
      = star (ZMod.stdAddChar a) * ZMod.stdAddChar (a + (b - a)) := by
        congr 2
        abel
    _ = ZMod.stdAddChar (b - a) := by
        rw [AddChar.map_add_eq_mul, ← mul_assoc, eq, one_mul]

theorem productChar_sub_right
    (x y z : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    productChar x (z - y) = star (productChar x y) * productChar x z := by
  have h1 := star_stdAddChar_mul (x.1 * y.1) (x.1 * z.1)
  have h2 := star_stdAddChar_mul (x.2.1 * y.2.1) (x.2.1 * z.2.1)
  have h3 := star_stdAddChar_mul (x.2.2 * y.2.2) (x.2.2 * z.2.2)
  unfold productChar
  simp only [Prod.fst_sub, Prod.snd_sub, star_mul]
  rw [show x.1 * (z.1 - y.1) = x.1 * z.1 - x.1 * y.1 by ring,
    show x.2.1 * (z.2.1 - y.2.1) = x.2.1 * z.2.1 - x.2.1 * y.2.1 by ring,
    show x.2.2 * (z.2.2 - y.2.2) = x.2.2 * z.2.2 - x.2.2 * y.2.2 by ring,
    ← h1, ← h2, ← h3]
  ring

theorem productChar_sub_left
    (x x' y : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    productChar (x' - x) y = star (productChar x y) * productChar x' y := by
  have h1 := star_stdAddChar_mul (x.1 * y.1) (x'.1 * y.1)
  have h2 := star_stdAddChar_mul (x.2.1 * y.2.1) (x'.2.1 * y.2.1)
  have h3 := star_stdAddChar_mul (x.2.2 * y.2.2) (x'.2.2 * y.2.2)
  unfold productChar
  simp only [Prod.fst_sub, Prod.snd_sub, star_mul]
  rw [show (x'.1 - x.1) * y.1 = x'.1 * y.1 - x.1 * y.1 by ring,
    show (x'.2.1 - x.2.1) * y.2.1 = x'.2.1 * y.2.1 - x.2.1 * y.2.1 by ring,
    show (x'.2.2 - x.2.2) * y.2.2 = x'.2.2 * y.2.2 - x.2.2 * y.2.2 by ring,
    ← h1, ← h2, ← h3]
  ring

theorem productChar_comm
    (x y : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    productChar x y = productChar y x := by
  unfold productChar
  rw [mul_comm x.1 y.1, mul_comm x.2.1 y.2.1, mul_comm x.2.2 y.2.2]

/-- 平移后的谱对（差形式）。 -/
theorem spectralPi_translated
    {X Y : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hs : IsSpectralPair X Y) (cX cY : Fin p × Fin q × Fin r) :
    SpectralPi ((X.image ePt).image (· - dOf cX))
      ((Y.image ePt).image (· - dOf cY)) := by
  classical
  have hsub_inj : ∀ d : Pt ![p, q, r],
      Function.Injective (fun x : Pt ![p, q, r] => x - d) := by
    intro d u v h
    have := congrArg (· + d) h
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (hsub_inj _),
      card_image_of_injective _ (hsub_inj _),
      card_image_of_injective _ ePt_injective,
      card_image_of_injective _ ePt_injective]
    exact hs.card_eq
  · intro y' hy' z' hz' hyz'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    have hyz : y ≠ z := by
      intro heq
      apply hyz'
      rw [heq]
    rw [sum_image (fun a _ b _ h => hsub_inj _ h),
      sum_image (fun a _ b _ h => ePt_injective h)]
    have hdiff : (ePt z - dOf cY) - (ePt y - dOf cY) = ePt z - ePt y := by
      funext i
      simp only [Pi.sub_apply]
      abel
    rw [hdiff]
    have hterm : ∀ x ∈ X, charPi (ePt x - dOf cX) (ePt z - ePt y) =
        charPi (-dOf cX) (ePt z - ePt y) *
          (star (productChar x y) * productChar x z) := by
      intro x _
      have h1 : ePt x - dOf cX = (-dOf cX) + ePt x := by
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        abel
      rw [h1, charPi_add_left, ← ePt_sub, charPi_ePt, productChar_sub_right]
    rw [sum_congr rfl hterm, ← Finset.mul_sum]
    have horth : ∑ x ∈ X, star (productChar x y) * productChar x z = 0 :=
      hs.orthogonal y hy z hz hyz
    rw [horth, mul_zero]
  · intro x' hx' x'' hx'' hxx'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx''
    obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hu
    have hxx : x ≠ x2 := by
      intro heq
      apply hxx'
      rw [heq]
    rw [sum_image (fun a _ b _ h => hsub_inj _ h),
      sum_image (fun a _ b _ h => ePt_injective h)]
    have hdiff : (ePt x2 - dOf cX) - (ePt x - dOf cX) = ePt x2 - ePt x := by
      funext i
      simp only [Pi.sub_apply]
      abel
    rw [hdiff]
    have hterm : ∀ y ∈ Y, charPi (ePt x2 - ePt x) (ePt y - dOf cY) =
        (star (productChar x y) * productChar x2 y) *
          charPi (ePt x2 - ePt x) (-dOf cY) := by
      intro y _
      have h1 : ePt y - dOf cY = ePt y + (-dOf cY) := by
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        abel
      rw [h1, charPi_add_right, ← ePt_sub, charPi_ePt, productChar_sub_left]
    rw [sum_congr rfl hterm, ← Finset.sum_mul]
    have horth : ∑ y ∈ Y, star (productChar x y) * productChar x2 y = 0 := by
      have h := hs.symm.orthogonal x hx x2 hx2 hxx
      unfold Selector.gram at h
      exact (Finset.sum_congr rfl (fun y _ => by
        rw [productChar_comm y x, productChar_comm y x2])).trans h
    rw [horth, zero_mul]

end Bridge

/-! ## 5. 主定理：双方无满阶差且无标签缺失不可能 -/

/-- 双方都无满阶差、都无低位标签缺失 ⇒ 双方真实完整低位星形
（中心可空，note-222 §1 前半）。 -/
theorem both_fullStar_of_noFullDiff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hXnd : NoFullDiff X) (hYnd : NoFullDiff Y)
    (hXm : FullMarginal X) (hYm : FullMarginal Y) :
    (∃ c : Fin p × Fin q × Fin r,
      (∀ x ∈ X, TwoEq c (lowTriple x)) ∧
      ∀ i : Fin 3, ∀ a : Fin (![p, q, r] i), a ≠ coordLow i c →
        ∃ x ∈ X, coordLow i (lowTriple x) = a ∧
          ∀ j : Fin 3, j ≠ i → coordLow j (lowTriple x) = coordLow j c) ∧
    (∃ c : Fin p × Fin q × Fin r,
      (∀ y ∈ Y, TwoEq c (lowTriple y)) ∧
      ∀ i : Fin 3, ∀ a : Fin (![p, q, r] i), a ≠ coordLow i c →
        ∃ y ∈ Y, coordLow i (lowTriple y) = a ∧
          ∀ j : Fin 3, j ≠ i → coordLow j (lowTriple y) = coordLow j c) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  exact ⟨exists_center_fullStar hp hq hr hpq hpr hqr hXnd hXm,
    exists_center_fullStar hp hq hr hpq hpr hqr hYnd hYm⟩

/-- **主定理**（note-222 §1、note-212 §§1,3–4、note-213 §1）：
三不同素数（含 2）三平方环境中，真实谱对双方不可能都没有
满阶差且都没有低位标签缺失。中心可空，不添条件。 -/
theorem both_noFullDiff_impossible {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {X Y : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))}
    (hs : IsSpectralPair X Y)
    (hXnd : NoFullDiff X) (hYnd : NoFullDiff Y)
    (hXm : FullMarginal X) (hYm : FullMarginal Y) : False := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨⟨cX, hXstar, hXarm⟩, ⟨cY, hYstar, hYarm⟩⟩ :=
    both_fullStar_of_noFullDiff hp hq hr hpq hpr hqr hXnd hYnd hXm hYm
  have hprimes : ∀ i, (![p, q, r] i).Prime := by
    intro i
    fin_cases i
    · simpa using hp
    · simpa using hq
    · simpa using hr
  have hinj : Function.Injective ![p, q, r] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  exact fullStarPair_impossible hprimes hinj
    (spectralPi_translated hs cX cY)
    (fullStarPi_translated hXstar hXarm)
    (fullStarPi_translated hYstar hYarm)

/-! ## 6. 含 2 的可满足例（分类测试，非谱对冒充） -/

/-- 完整星形低位支撑例（p=2,q=3,r=5，中心空）：两两相交、
星形、每轴标签齐全。 -/
theorem example_star_support :
    PairwiseIntersecting
      ({(1, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2),
        (0, 0, 3), (0, 0, 4)} : Finset (Fin 2 × Fin 3 × Fin 5)) ∧
    IsStar
      ({(1, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2),
        (0, 0, 3), (0, 0, 4)} : Finset (Fin 2 × Fin 3 × Fin 5)) := by
  unfold PairwiseIntersecting IsStar CoordIntersect TwoEq
  decide

/-- 四面体低位支撑例（每轴至多两标签，边际不全）。 -/
theorem example_tetra_support :
    PairwiseIntersecting
      ({(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)} :
        Finset (Fin 2 × Fin 3 × Fin 5)) ∧
    IsTetra
      ({(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)} :
        Finset (Fin 2 × Fin 3 × Fin 5)) := by
  constructor
  · unfold PairwiseIntersecting CoordIntersect
    decide
  · exact ⟨0, 1, 0, 1, 0, 1, by decide⟩

/-- unary 低位支撑例。 -/
theorem example_unary_support :
    PairwiseIntersecting
      ({(0, 0, 0), (1, 0, 0)} : Finset (Fin 2 × Fin 3 × Fin 5)) ∧
    IsUnary
      ({(0, 0, 0), (1, 0, 0)} : Finset (Fin 2 × Fin 3 × Fin 5)) := by
  constructor
  · unfold PairwiseIntersecting CoordIntersect
    decide
  · exact Or.inr (Or.inl (by decide))

/-- 实际点集例（2,3,5 平方环境）：无满阶差 + 无标签缺失
（中心空的完整星形点集；不是谱对）。 -/
theorem example_star_points :
    NoFullDiff
      ({(1, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2),
        (0, 0, 3), (0, 0, 4)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2))) ∧
    FullMarginal
      ({(1, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2),
        (0, 0, 3), (0, 0, 4)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2))) := by
  constructor
  · unfold NoFullDiff FullDiff lowTriple lowLab
    set_option maxRecDepth 16384 in decide
  · unfold FullMarginal lowTriple lowLab
    decide

/-- 满阶差例：最低三位全不同，三坐标差阶为 4、9、25。 -/
theorem example_fullDiff :
    FullDiff ((0, 0, 0) : ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2))
      ((1, 1, 1) : ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2)) ∧
    addOrderOf ((1 : ZMod (2 ^ 2)) - 0) = 2 ^ 2 ∧
    addOrderOf ((1 : ZMod (3 ^ 2)) - 0) = 3 ^ 2 ∧
    addOrderOf ((1 : ZMod (5 ^ 2)) - 0) = 5 ^ 2 := by
  have h : FullDiff ((0, 0, 0) : ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2))
      ((1, 1, 1) : ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2)) := by
    unfold FullDiff lowTriple lowLab
    decide
  refine ⟨h, ?_⟩
  exact (fullDiff_iff_addOrderOf (by decide) (by decide)
    (by decide) _ _).mp h

/-- 单点谱对例（缺标签，故不与主定理矛盾）。 -/
theorem example_singleton_spectral :
    IsSpectralPair ({(0, 0, 0)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2)))
      ({(0, 0, 0)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2))) ∧
    ¬ FullMarginal ({(0, 0, 0)} :
        Finset (ZMod (2 ^ 2) × ZMod (3 ^ 2) × ZMod (5 ^ 2))) := by
  constructor
  · refine ⟨rfl, fun y hy z hz hyz => ?_⟩
    simp at hy hz
    exact absurd (hy.trans hz.symm) hyz
  · unfold FullMarginal lowTriple lowLab
    decide

#print axioms classification
#print axioms exists_center_fullStar
#print axioms mask
#print axioms shape
#print axioms fullStarPair_impossible
#print axioms both_noFullDiff_impossible
#print axioms example_star_points


end PaqBRC.SquareStar
